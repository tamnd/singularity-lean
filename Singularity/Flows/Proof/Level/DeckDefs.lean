/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Singularity.Flows.Proof.Level.HullDefs

/-!
# Deck transformations and quotient coordinates of a power series model

This file is item F21a of the plan for Statement F (issue #1434). It sets up the deck transformations of a power series model at level `j` (`Singularity.Model.PowerSeriesModel`), and the three kinds of quotient coordinates on its base polydisc. As in `Level/HullDefs.lean`, absolute values are given by a real valuation `w` of the large field `P`.

* Sums and composition. A family `g` has the sum `y` (`Singularity.Polydisc.HasValuedSum`) when its finite partial sums converge to `y`. The value of a series at a point (`Singularity.Polydisc.valueAt`) and the composition `f ∘ δ` of a series with a family of series in `j` variables (`Singularity.Polydisc.comp`) are such sums, taken coefficientwise. They need not have constant term `0`, so the composition moves points of the open unit polydisc.
* Quotient polydiscs. A family `W` of `j` series is a quotient polydisc (`Singularity.Polydisc.IsQuotientPolydisc`) when it has integral coefficients and constant terms `0`, its Jacobian has constant absolute value, the bounded series form a finite free module over the bounded series in `W` with an orthonormal basis, and `p^e`-th powers of integral series are close to series in `W`. An Artin-Schreier tower (`Singularity.Polydisc.IsArtinSchreierTower`) is built from automorphisms fixing the origin by the substitutions `X_a ↦ X_a^p - π^(p-1) X_a`.
* The base map. For `m < j`, `Φ(t_m)` involves only the base variables. Its series in the `j` base variables is `baseMap S hj m` (`Singularity.Model.PowerSeriesModel.baseMap`).
* Fibres. Over a point `a` of the open unit polydisc in the base variables, the restriction of `Φ(h)` to the fibre is a series in the `n - j` fibre variables (`Singularity.Model.restrictFibreAt`). Two points have the same base value when the base map agrees on them, and the same fibre norms when, moreover, the sup norms of all combinations `∑_s c_s Φ(h_s)` restricted to the two fibres agree.
* Deck transformations. A deck transformation (`Singularity.Model.PowerSeriesModel.IsDeckTransformation`) is a unit polydisc automorphism `δ` of the base polydisc that commutes with the base map and preserves the sup norms of all combinations `∑_s c_s(X) Φ(h_s)` with bounded coefficients in the base variables.
* Quotient coordinates. For the kinds `top`, `inv` and `flat` (`Singularity.Model.QuotientKind`), quotient coordinates (`Singularity.Model.PowerSeriesModel.IsQuotientCoordinates`) are a quotient polydisc `W` from an Artin-Schreier tower, through which the base map factors, such that two points of the open unit polydisc have the same image under `W` exactly when they are equal (`top`), have the same fibre norms and are related by a deck transformation (`inv`), or have the same base value (`flat`), also after base change to big extensions, where the image of `W` is again a quotient polydisc.
* The deck properties (`Singularity.Model.PowerSeriesModel.DeckProperties`): two deck transformations that agree at one point of the open unit polydisc are equal, every deck transformation has an inverse, deck transformations keep fibre norms, compose, move points by less than `1`, are finite up to every displacement `ρ < 1`, act homogeneously and commute with base change, where freeness and the fibre norms hold over big extensions as well.

## Main definitions

* `Singularity.Polydisc.HasValuedSum`, `Singularity.Polydisc.valuedSum`, `Singularity.Polydisc.valueAt` and `Singularity.Polydisc.comp`.
* `Singularity.Polydisc.jacobian`, `Singularity.Polydisc.IsQuotientPolydisc` and `Singularity.Polydisc.IsArtinSchreierTower`.
* `Singularity.Model.PowerSeriesModel.baseMap`, `Singularity.Model.PowerSeriesModel.SameBaseValue` and `Singularity.Model.PowerSeriesModel.HasSameFibreNorms`.
* `Singularity.Model.PowerSeriesModel.IsDeckTransformation` and `Singularity.Model.PowerSeriesModel.DeckTransformationsFinite`.
* `Singularity.Model.QuotientKind`, `Singularity.Model.PowerSeriesModel.IsQuotientCoordinates` and `Singularity.Model.PowerSeriesModel.HasQuotientCoordinates`.
* `Singularity.Model.PowerSeriesModel.DeckProperties`.

## Main results

* `Singularity.Polydisc.HasValuedSum.unique` and `Singularity.Polydisc.HasValueAt.valueAt_eq`: sums and values are unique.
* `Singularity.Model.PowerSeriesModel.HasSameFibreNorms.sameBaseValue`: points with the same fibre norms have the same base value.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Sum

variable {P ι : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The family `g` has the sum `y` for the absolute value `w`: for every `ε > 0` there is a finite set `S` such that every finite `T ⊇ S` gives a partial sum within `ε` of `y`. -/
def HasValuedSum (g : ι → P) (y : P) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ S : Finset ι, ∀ T : Finset ι, S ⊆ T → w (y - ∑ i ∈ T, g i) < ε

open Classical in
/-- The sum of the family `g` for the absolute value `w`, and `0` if there is none. -/
def valuedSum (g : ι → P) : P :=
  if h : ∃ y, HasValuedSum w g y then h.choose else 0

open Classical in
/-- The value of the series `f` at the point `z` (`Singularity.Polydisc.HasValueAt`), and `0` if there is none. -/
def valueAt {σ : Type*} (z : σ → P) (f : MvPowerSeries σ P) : P :=
  if h : ∃ y, HasValueAt w z f y then h.choose else 0

/-- The point `z` lies in the open unit polydisc: `|z_i| < 1` for every `i`. -/
def InOpenUnitPolydisc {σ : Type*} (z : σ → P) : Prop :=
  ∀ i, w (z i) < 1

/-- The series `f` has integral coefficients: every coefficient has absolute value at most `1`. -/
def HasIntegralCoeffs {σ : Type*} (f : MvPowerSeries σ P) : Prop :=
  ∀ u, w (coeff u f) ≤ 1

variable {w}

/-- A sum is unique. -/
theorem HasValuedSum.unique {g : ι → P} {y y' : P} (h : HasValuedSum w g y)
    (h' : HasValuedSum w g y') : y = y' := by
  classical
  by_contra hne
  have hpos : 0 < w (y - y') := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact hne
  obtain ⟨S, hS⟩ := h _ hpos
  obtain ⟨S', hS'⟩ := h' _ hpos
  set s := ∑ i ∈ S ∪ S', g i
  have h1 := hS (S ∪ S') Finset.subset_union_left
  have h2 := hS' (S ∪ S') Finset.subset_union_right
  have : y - y' = (y - s) - (y' - s) := by ring
  have h3 := w.map_sub (y - s) (y' - s)
  rw [← this] at h3
  exact absurd (h3.trans_lt (max_lt h1 h2)) (lt_irrefl _)

/-- The sum of a family with a sum `y` is `y`. -/
theorem HasValuedSum.valuedSum_eq {g : ι → P} {y : P} (h : HasValuedSum w g y) :
    valuedSum w g = y := by
  rw [valuedSum]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact absurd ⟨y, h⟩ hex

/-- The value of a series with a value `y` at `z` is `y`. -/
theorem HasValueAt.valueAt_eq {σ : Type*} {z : σ → P} {f : MvPowerSeries σ P} {y : P}
    (h : HasValueAt w z f y) : valueAt w z f = y := by
  rw [valueAt]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact absurd ⟨y, h⟩ hex

/-- The value of a constant is the constant. -/
theorem valueAt_C {σ : Type*} (z : σ → P) (c : P) : valueAt w z (C c : MvPowerSeries σ P) = c :=
  (hasValueAt_C z c).valueAt_eq

end Sum

section Comp

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {j : ℕ}

/-- The composition `f ∘ δ` of the series `f` in `j` variables with the family `δ` of `j` series in `j` variables: its coefficient at `u` is the sum over `v` of `a_v` times the coefficient at `u` of `δ^v`. The family `δ` may have nonzero constant terms. -/
def comp (δ : Fin j → MvPowerSeries (Fin j) P) (f : MvPowerSeries (Fin j) P) :
    MvPowerSeries (Fin j) P :=
  fun u => valuedSum w fun v : Fin j →₀ ℕ => coeff v f * coeff u (v.prod fun i e => δ i ^ e)

/-- The composition `δ ∘ δ'` of two families of `j` series in `j` variables. -/
def compFamily (δ δ' : Fin j → MvPowerSeries (Fin j) P) : Fin j → MvPowerSeries (Fin j) P :=
  fun m => comp w δ (δ' m)

/-- The largest displacement `sup_m |δ_m - X_m|` of the family `δ` on the closed unit polydisc. -/
def displacementNorm (δ : Fin j → MvPowerSeries (Fin j) P) : ℝ :=
  ⨆ m, unitNorm w (δ m - X m)

/-- The Jacobian determinant `det (∂τ_a / ∂X_b)` of the family `τ`. -/
def jacobian (τ : Fin j → MvPowerSeries (Fin j) P) : MvPowerSeries (Fin j) P :=
  Matrix.det (Matrix.of fun a b => pderiv b (τ a))

/-- The series `f` has constant absolute value on the closed unit polydisc: its constant term is nonzero and dominates every coefficient. -/
def HasConstantNorm (f : MvPowerSeries (Fin j) P) : Prop :=
  constantCoeff f ≠ 0 ∧ ∀ u, w (coeff u f) ≤ w (constantCoeff f)

/-- The family `W` of `j` series in `j` variables is a quotient polydisc for the prime `p`.

* Each `W_m` has integral coefficients and constant term `0`, and the Jacobian of `W` has constant absolute value.
* Freeness: there are integral series `b_1, ..., b_d` such that every bounded series is `∑_i c_i(W) b_i` with bounded `c_i`, and the sup norm of each `c_i` is at most the sup norm of `∑_i c_i(W) b_i`.
* Frobenius: there are `e` and `c < 1` such that for every integral `f` some integral `g` has `|f^(p^e) - g(W)| ≤ c` on the closed unit polydisc. -/
def IsQuotientPolydisc (p : ℕ) (W : Fin j → MvPowerSeries (Fin j) P) : Prop :=
  (∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0) ∧ HasConstantNorm w (jacobian W) ∧
    (∃ (d : ℕ) (b : Fin d → MvPowerSeries (Fin j) P), (∀ i, HasIntegralCoeffs w (b i)) ∧
      (∀ f, IsUnitBounded w f → ∃ c : Fin d → MvPowerSeries (Fin j) P,
        (∀ i, IsUnitBounded w (c i)) ∧ f = ∑ i, subst W (c i) * b i) ∧
      ∀ c : Fin d → MvPowerSeries (Fin j) P, (∀ i, IsUnitBounded w (c i)) →
        ∀ i, unitNorm w (c i) ≤ unitNorm w (∑ i', subst W (c i') * b i')) ∧
    ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f, HasIntegralCoeffs w f → ∃ g, HasIntegralCoeffs w g ∧
      unitNorm w (f ^ p ^ e - subst W g) ≤ c

/-- The Artin-Schreier substitution in the variable `X_a`: `X_a ↦ X_a^p - π^(p-1) X_a`, and the other variables are kept. -/
def artinSchreierSubst (p : ℕ) (a : Fin j) (π : P) : Fin j → MvPowerSeries (Fin j) P :=
  fun m => if m = a then X m ^ p - C (π ^ (p - 1)) * X m else X m

/-- The family `W` is an Artin-Schreier tower of height `r`: an automorphism of the closed unit polydisc fixing the origin (height `0`), or a tower of height `r` followed by an Artin-Schreier substitution with `0 < |π| < 1` and an automorphism fixing the origin. -/
inductive IsArtinSchreierTower (p : ℕ) : ℕ → (Fin j → MvPowerSeries (Fin j) P) → Prop
  | base (V : Fin j → MvPowerSeries (Fin j) P) : IsUnitPolydiscAutomorphism w V →
      (∀ m, constantCoeff (V m) = 0) → IsArtinSchreierTower p 0 V
  | step (r : ℕ) (W : Fin j → MvPowerSeries (Fin j) P) (a : Fin j) (π : P)
      (V : Fin j → MvPowerSeries (Fin j) P) : IsArtinSchreierTower p r W → π ≠ 0 → w π < 1 →
      IsUnitPolydiscAutomorphism w V → (∀ m, constantCoeff (V m) = 0) →
      IsArtinSchreierTower p (r + 1) fun m => subst W (subst (artinSchreierSubst p a π) (V m))

end Comp

end Polydisc

namespace Model

open Polydisc Hull

section Fibre

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {n j : ℕ} (hj : j ≤ n)

/-- The series `f` in the `j` base variables as a series in all `n` variables. -/
def extendVars (f : MvPowerSeries (Fin j) P) : MvPowerSeries (Fin n) P :=
  subst (fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P)) f

/-- The coefficient of the series `f` in `n` variables at the monomial `I` in the fibre variables, as a series in the `j` base variables. -/
def frameCoeff (f : MvPowerSeries (Fin n) P) (I : FibreIndex n j →₀ ℕ) : MvPowerSeries (Fin j) P :=
  fun J => coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) f

/-- The restriction of the series `f` in `n` variables to the fibre over the point `a` of the base polydisc: a series in the fibre variables, whose coefficient at `I` is the value at `a` of `frameCoeff hj f I`. -/
def restrictFibreAt (a : Fin j → P) (f : MvPowerSeries (Fin n) P) :
    MvPowerSeries (FibreIndex n j) P :=
  fun I => valueAt w a (frameCoeff hj f I)

end Fibre

/-- The three kinds of quotient coordinates: `top` separates all points of the open unit polydisc, `inv` identifies points with the same fibre norms (the quotient by deck transformations), and `flat` identifies points with the same base value. -/
inductive QuotientKind
  | top
  | inv
  | flat
  deriving DecidableEq

namespace PowerSeriesModel

section Deck

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  (S : PowerSeriesModel p w η t j) (hj : j ≤ n)

/-- The base map: for `m < j`, the series `Φ(t_m)` in the `j` base variables. -/
def baseMap (m : Fin j) : MvPowerSeries (Fin j) P :=
  frameCoeff hj (S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩) 0

/-- The sup norm on the fibre over `a` of the combination `∑_s c_s Φ(h_s)`. -/
def fibreNorm (a : Fin j → P) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) : ℝ :=
  unitNorm w (∑ s, c s • restrictFibreAt w hj a (S.Φ (h s)))

/-- The sup norm of the combination `∑_s c_s(X) Φ(h_s)` with coefficients `c_s` in the base variables. -/
def tensorNorm {r : ℕ} (c : Fin r → MvPowerSeries (Fin j) P) (h : Fin r → S.M) : ℝ :=
  unitNorm w (∑ s, extendVars hj (c s) * S.Φ (h s))

/-- The points `a` and `a'` of the open unit polydisc have the same base value. -/
def SameBaseValue (a a' : Fin j → P) : Prop :=
  InOpenUnitPolydisc w a ∧ InOpenUnitPolydisc w a' ∧
    ∀ m, valueAt w a (S.baseMap hj m) = valueAt w a' (S.baseMap hj m)

/-- The points `a` and `a'` have the same base value and the same fibre norms: every combination `∑_s c_s Φ(h_s)` has the same sup norm on the two fibres. -/
def HasSameFibreNorms (a a' : Fin j → P) : Prop :=
  S.SameBaseValue hj a a' ∧
    ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → S.M), S.fibreNorm hj a c h = S.fibreNorm hj a' c h

/-- The family `δ` of `j` series in the base variables is a deck transformation: a unit polydisc automorphism that commutes with the base map and preserves the sup norm of every combination `∑_s c_s(X) Φ(h_s)` with bounded `c_s`. -/
def IsDeckTransformation (δ : Fin j → MvPowerSeries (Fin j) P) : Prop :=
  IsUnitPolydiscAutomorphism w δ ∧ (∀ m, comp w δ (S.baseMap hj m) = S.baseMap hj m) ∧
    ∀ (r : ℕ) (c : Fin r → MvPowerSeries (Fin j) P) (h : Fin r → S.M), (∀ s, IsUnitBounded w (c s)) →
      S.tensorNorm hj (fun s => comp w δ (c s)) h = S.tensorNorm hj c h

/-- The model has finitely many deck transformations. -/
def DeckTransformationsFinite : Prop :=
  {δ | S.IsDeckTransformation hj δ}.Finite

/-- The relation on the open unit polydisc of the kind `κ`: equality for `top`; for `inv`, the same fibre norms and related by a deck transformation; the same base value for `flat`. -/
def QuotientRel : QuotientKind → (Fin j → P) → (Fin j → P) → Prop
  | .top => fun a a' => InOpenUnitPolydisc w a ∧ a = a'
  | .inv => fun a a' => S.HasSameFibreNorms hj a a' ∧
      ∃ δ, S.IsDeckTransformation hj δ ∧ a' = fun m => valueAt w a (δ m)
  | .flat => S.SameBaseValue hj

/-- The model `S'` over a big extension `E` is the base change of `S`: it expands the same subfield, and its virtual coordinates are those of `S` with coefficients mapped to `E`. -/
def IsBaseChange (E : BigIsometricExtension k w) (S' : PowerSeriesModel p E.val (E.i.comp η) t j) :
    Prop :=
  S'.M = S.M ∧ ∀ (h : S.M) (h' : S'.M), (h' : K) = h →
    S'.Φ h' = MvPowerSeries.map (E.i : P →+* E.Q) (S.Φ h)

/-- Quotient coordinates of the kind `κ` for the model `S` at level `j`.

* `W` is a quotient polydisc, obtained from an Artin-Schreier tower, and its image over every big extension is again a quotient polydisc.
* The base map factors through `W`: `baseMap m = β_m(W)` with bounded `β_m`.
* Separation: two points of the open unit polydisc have the same image under `W` exactly when they are related by `QuotientRel κ`, also over every big extension, for the base change of `S`. -/
structure IsQuotientCoordinates (κ : QuotientKind) (W β : Fin j → MvPowerSeries (Fin j) P) :
    Prop where
  isQuotientPolydisc : IsQuotientPolydisc w p W
  isQuotientPolydisc_baseChange : ∀ E : BigIsometricExtension k w,
    IsQuotientPolydisc E.val p fun m => MvPowerSeries.map (E.i : P →+* E.Q) (W m)
  exists_isArtinSchreierTower : ∃ r, IsArtinSchreierTower w p r W
  baseMap_eq : ∀ m, IsUnitBounded w (β m) ∧ S.baseMap hj m = subst W (β m)
  separates : ∀ a a', InOpenUnitPolydisc w a → InOpenUnitPolydisc w a' →
    ((∀ m, valueAt w a (W m) = valueAt w a' (W m)) ↔ S.QuotientRel hj κ a a')
  separates_baseChange : ∀ (E : BigIsometricExtension k w)
    (S' : PowerSeriesModel p E.val (E.i.comp η) t j), S.IsBaseChange E S' →
    ∀ a a' : Fin j → E.Q, InOpenUnitPolydisc E.val a → InOpenUnitPolydisc E.val a' →
      ((∀ m, valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (W m)) =
          valueAt E.val a' (MvPowerSeries.map (E.i : P →+* E.Q) (W m))) ↔
        S'.QuotientRel hj κ a a')

/-- The model has quotient coordinates of the kind `κ`. -/
def HasQuotientCoordinates (κ : QuotientKind) : Prop :=
  ∃ W β, S.IsQuotientCoordinates hj κ W β

end Deck

section Homogeneous

variable (k : Type u) {P : Type u} [Field k] [Field P] [Algebra k P] (w : Valuation P ℝ≥0) {j : ℕ}

/-- The automorphism `τ` of the closed unit polydisc of `Q` and the isometric ring automorphism `g` of `Q` conjugate `β'` to `β` and the set `Δ'` of families to `Δ`: `β' ∘ τ = g(β)`, and every `δ ∈ Δ` matches some `δ' ∈ Δ'` with `δ' ∘ τ = τ ∘ g(δ)`, and conversely. -/
def IsConjugatePair {Q : Type*} [Field Q] (v : Valuation Q ℝ≥0) (g : Q ≃+* Q)
    (τ β β' : Fin j → MvPowerSeries (Fin j) Q) (Δ Δ' : Set (Fin j → MvPowerSeries (Fin j) Q)) :
    Prop :=
  (∀ x, v (g x) = v x) ∧ IsUnitPolydiscAutomorphism v τ ∧
    (∀ m, comp v τ (β' m) = MvPowerSeries.map (g : Q →+* Q) (β m)) ∧
    (∀ δ ∈ Δ, ∃ δ' ∈ Δ', ∀ m, comp v τ (δ' m) =
      comp v (fun a => MvPowerSeries.map (g : Q →+* Q) (δ a)) (τ m)) ∧
    ∀ δ' ∈ Δ', ∃ δ ∈ Δ, ∀ m, comp v τ (δ' m) =
      comp v (fun a => MvPowerSeries.map (g : Q →+* Q) (δ a)) (τ m)

/-- Homogeneity of the base map `β` and the set `Δ` of families: over every big extension `E`, every point `a` of the open unit polydisc is the centre of an automorphism `τ` which, with an isometric automorphism of `E`, conjugates `β` and `Δ` to themselves. -/
def IsHomogeneousEverywhere (β : Fin j → MvPowerSeries (Fin j) P)
    (Δ : Set (Fin j → MvPowerSeries (Fin j) P)) : Prop :=
  ∀ (E : BigIsometricExtension k w) (a : Fin j → E.Q), InOpenUnitPolydisc E.val a →
    ∃ (g : E.Q ≃+* E.Q) (τ : Fin j → MvPowerSeries (Fin j) E.Q),
      (∀ m, constantCoeff (τ m) = a m) ∧
      IsConjugatePair E.val g τ (fun m => MvPowerSeries.map (E.i : P →+* E.Q) (β m))
        (fun m => MvPowerSeries.map (E.i : P →+* E.Q) (β m))
        ((fun δ m => MvPowerSeries.map (E.i : P →+* E.Q) (δ m)) '' Δ)
        ((fun δ m => MvPowerSeries.map (E.i : P →+* E.Q) (δ m)) '' Δ)

end Homogeneous

section Properties

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  (S : PowerSeriesModel p w η t j) (hj : j ≤ n)

/-- The deck properties of the model `S` at level `j`.

* Freeness: two deck transformations that take the same value at a point of the open unit polydisc are equal.
* Inverses: every deck transformation `δ` has a deck transformation `ε` with `ε ∘ δ = X`.
* Deck transformations keep the fibre norms of points of the open unit polydisc, and they compose.
* Displacement: every deck transformation moves by less than `1`, and for every `ρ < 1` only finitely many move by at most `ρ`.
* Homogeneity: the base map with the deck transformations of displacement at most `ρ` is homogeneous everywhere.
* Base change: over a big extension, the deck transformations of the base change are the images of those of `S`, two of them that take the same value at a point of the open unit polydisc are equal, and they keep fibre norms. -/
structure DeckProperties : Prop where
  free : ∀ a, InOpenUnitPolydisc w a → ∀ δ δ', S.IsDeckTransformation hj δ →
    S.IsDeckTransformation hj δ' →
    ((fun m => valueAt w a (δ m)) = fun m => valueAt w a (δ' m)) → δ = δ'
  exists_inv : ∀ δ, S.IsDeckTransformation hj δ →
    ∃ ε, S.IsDeckTransformation hj ε ∧ compFamily w δ ε = fun m => X m
  hasSameFibreNorms : ∀ δ, S.IsDeckTransformation hj δ → ∀ a, InOpenUnitPolydisc w a →
    S.HasSameFibreNorms hj a fun m => valueAt w a (δ m)
  compFamily : ∀ δ δ', S.IsDeckTransformation hj δ → S.IsDeckTransformation hj δ' →
    S.IsDeckTransformation hj (compFamily w δ δ')
  displacementNorm_lt : ∀ δ, S.IsDeckTransformation hj δ → displacementNorm w δ < 1
  finite : ∀ ρ : ℝ, ρ < 1 →
    {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ ρ}.Finite
  isHomogeneousEverywhere : ∀ ρ : ℝ, IsHomogeneousEverywhere k w (S.baseMap hj)
    {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ ρ}
  baseChange : ∀ (E : BigIsometricExtension k w)
    (S' : PowerSeriesModel p E.val (E.i.comp η) t j), S.IsBaseChange E S' →
    (∀ δ', S'.IsDeckTransformation hj δ' ↔ ∃ δ, S.IsDeckTransformation hj δ ∧
      δ' = fun m => MvPowerSeries.map (E.i : P →+* E.Q) (δ m)) ∧
    (∀ a, InOpenUnitPolydisc E.val a → ∀ δ₁' δ₂', S'.IsDeckTransformation hj δ₁' →
      S'.IsDeckTransformation hj δ₂' →
      ((fun m => valueAt E.val a (δ₁' m)) = fun m => valueAt E.val a (δ₂' m)) → δ₁' = δ₂') ∧
    ∀ δ', S'.IsDeckTransformation hj δ' → ∀ a, InOpenUnitPolydisc E.val a →
      S'.HasSameFibreNorms hj a fun m => valueAt E.val a (δ' m)

end Properties

section Basic

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- Points with the same fibre norms have the same base value. -/
theorem HasSameFibreNorms.sameBaseValue {a a' : Fin j → P} (h : S.HasSameFibreNorms hj a a') :
    S.SameBaseValue hj a a' :=
  h.1

/-- Having the same base value is symmetric. -/
theorem SameBaseValue.symm {a a' : Fin j → P} (h : S.SameBaseValue hj a a') :
    S.SameBaseValue hj a' a :=
  ⟨h.2.1, h.1, fun m => (h.2.2 m).symm⟩

/-- Having the same fibre norms is symmetric. -/
theorem HasSameFibreNorms.symm {a a' : Fin j → P} (h : S.HasSameFibreNorms hj a a') :
    S.HasSameFibreNorms hj a' a :=
  ⟨h.1.symm, fun r c g => (h.2 r c g).symm⟩

/-- A point of the open unit polydisc has the same fibre norms as itself. -/
theorem hasSameFibreNorms_refl {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    S.HasSameFibreNorms hj a a :=
  ⟨⟨ha, ha, fun _ => rfl⟩, fun _ _ _ => rfl⟩

/-- Every relation of quotient coordinates relates only points of the open unit polydisc. -/
theorem QuotientRel.inOpenUnitPolydisc {κ : QuotientKind} {a a' : Fin j → P}
    (h : S.QuotientRel hj κ a a') : InOpenUnitPolydisc w a ∧ InOpenUnitPolydisc w a' := by
  cases κ with
  | top => exact ⟨h.1, h.2 ▸ h.1⟩
  | inv => exact ⟨h.1.1.1, h.1.1.2.1⟩
  | flat => exact ⟨h.1, h.2.1⟩

end Basic

end PowerSeriesModel

end Model

end Singularity
