/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.FibreValue
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Level.Isometric.TowerDivision
import Singularity.Flows.Proof.Model.VirtualBoxOrthogonal

/-!
# The base parts of an automorphism of the model respect the quotient relations

This file is part (c-ii) of step F26-8 of item F26 of the plan for Statement F (issue #1434), lemmas F2 and F3 of the descent `Singularity.Model.LevelTower.TaylorData.BaseDescent` (paragraph *The inputs at one level.* of the subsection "The descent on levels" of Section 19.3).

Let `φ` and `ψ` be isometric embeddings of the big extension `E` into a big extension `E'` which agree on `η'(K)`, and let `ρ` be integral series without constant terms in all `n` variables which turn `φ(Φ'(h))` into `ψ(Φ'(h))`, where `Φ'` is the expansion of the model `S'` of Taylor data over a state frame. The base components of `ρ` are `extendVars` of their parts `r_m = frameCoeff hj (ρ m) 0` in the base variables (`Singularity.Model.LevelTower.TaylorData.extendVars_frameCoeff_of_subst_map`). The map `a ↦ r(a)` of the open unit polydisc in the base variables sends points related by `S'.map ψ` to points related by `S'.map φ`, for each kind of quotient coordinates (lemma F2). So for quotient coordinates `W'` of `S'`, the series `φ(W') ∘ r` take the same value at two points where `ψ(W')` does (lemma F3).

## Main results

* `Singularity.Model.valueAt_subst`: the value of `f(r)` at `a` is the value of `f` at `r(a)`.
* `Singularity.Model.sum_smul_restrictFibreAt`: restriction to a fibre commutes with linear combinations of bounded series.
* `Singularity.Model.unitNorm_restrictFibreAt_subst_le` and `Singularity.Model.unitNorm_restrictFibreAt_le_subst`: the sup norms of `F(ρ)` on the fibre over `a` and of `F` on the fibre over `r(a)` compare, in both directions when `ρ` has an inverse.
* `Singularity.Model.IsUnitPolydiscAutomorphism.of_subst_eq_X`: integral series without constant terms with an integral inverse form a unit polydisc automorphism.
* `Singularity.Model.LevelTower.TaylorData.exists_subst_inverse` and `Singularity.Model.LevelTower.TaylorData.subst_frameCoeff_frameCoeff`: `ρ` has an inverse `ρ'`, and their base parts are inverse.
* `Singularity.Model.LevelTower.TaylorData.fibreNorm_map_valueAt`: the fibre norms of `S'.map φ` at `r(a)` are those of `S'.map ψ` at `a`.
* `Singularity.Model.LevelTower.TaylorData.tensorNorm_map_subst`: the tensor norms of `S'.map φ` at `c` are those of `S'.map ψ` at `c(r)`.
* `Singularity.Model.LevelTower.TaylorData.exists_isDeckTransformation_map`: a deck transformation `δ` of `S'.map ψ` gives a deck transformation `r ∘ δ ∘ r'` of `S'.map φ`, which moves `r(a)` to `r(δ(a))`.
* `Singularity.Model.LevelTower.TaylorData.quotientRel_valueAt`: lemma F2, `r` maps points related by `S'.map ψ` to points related by `S'.map φ`.
* `Singularity.Model.LevelTower.TaylorData.valueAt_subst_W'_eq`: lemma F3, `φ(W') ∘ r` is constant on the fibres of `ψ(W')`.

## Proof

Values. For a family `r` with integral coefficients and constant terms `0`, the value of `f(r)` at `a` is the value of `f` at `r(a)` (`Singularity.Polydisc.HasValueAt.subst`), and `r(a)` lies in the open unit polydisc. Since `ρ_m = extendVars hj r_m` for `m < j`, the point `ρ(a, y)` has base coordinates `r(a)`.

Base values. The base map of `S'.map χ` is `χ` of the base map of `S'`, and `φ(baseMap) ∘ r = ψ(baseMap)` (`Singularity.Model.LevelTower.TaylorData.subst_frameCoeff_baseMap`). So the base values of `S'.map φ` at `r(a)` are those of `S'.map ψ` at `a`. This settles the kind `flat`, and the kind `top` is equality.

Fibre norms. Let `ρ'` be the series for `φ` and `ψ` exchanged (`Singularity.Model.LevelTower.TaylorData.exists_subst_lift_rho`), with base parts `r'`. Both `ρ ∘ ρ'` and `ρ' ∘ ρ` fix the virtual coordinates, so they are the variables. Taking base parts, `r' ∘ r = X`, so `r'(r(a)) = a`. For a combination `F = ∑_s c_s φ(Φ'(h_s))` we have `F(ρ) = ∑_s c_s ψ(Φ'(h_s))`. A value of `F(ρ)` at `(a, y)` is the value of `F` at `ρ(a, y) = (r(a), y'')`, and a value of `F` at `(r(a), y'')` is the value of `F(ρ)` at `ρ'(r(a), y'') = (a, y)`. Over a large valued field the sup norm on a fibre is the supremum of the values there (`Singularity.Model.unitNorm_restrictFibreAt_le_iff`), so the two sup norms agree. Restriction to a fibre is linear on bounded series, so these are the fibre norms.

Decks. The linear parts of `r` and `r'` are inverse matrices with integral entries, so their determinants are units and `r` is a unit polydisc automorphism. Substituting it keeps the sup norm (`Singularity.Model.unitNorm_subst_of_isUnitPolydiscAutomorphism`), and `F(ρ)` is the combination for `ψ` with coefficients `c(r)`, so the tensor norms of `S'.map φ` at `c` are those of `S'.map ψ` at `c(r)`. For a deck transformation `δ` of `S'.map ψ`, the composite `δ'' = r ∘ δ ∘ r'` satisfies `f(δ'')(r) = f(r)(δ)`. Since `r'` undoes `r`, this transports the base map and tensor norm conditions from `δ` to `δ''`, and evaluating gives `δ''(r(a)) = r(δ(a))`.

F3. By the separation property of `W'` over `E'` with the embedding `ψ`, two points where `ψ(W')` agrees are related by `S'.map ψ`. By F2 their images under `r` are related by `S'.map φ`, and the separation property over `E'` with the embedding `φ` shows that `φ(W')` agrees at them. The values of `φ(W') ∘ r` are these values.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Generic

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A bounded series has its value at every point of the open unit polydisc, over a spherically
complete field. -/
private theorem hasValueAt_valueAt' {σ : Type*} [Fintype σ] (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    HasValueAt w z f (valueAt w z f) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf hz
  rwa [hy.valueAt_eq]

/-- The values of a family with integral coefficients and constant terms `0` at a point of the open
unit polydisc form a point of the open unit polydisc. -/
theorem inOpenUnitPolydisc_valueAt_of_constantCoeff {σ σ' : Type*} [Fintype σ']
    (hsc : IsSphericallyComplete w) {r : σ → MvPowerSeries σ' P}
    (hr : ∀ m, HasIntegralCoeffs w (r m)) (hr0 : ∀ m, constantCoeff (r m) = 0) {a : σ' → P}
    (ha : InOpenUnitPolydisc w a) : InOpenUnitPolydisc w fun m => valueAt w a (r m) :=
  inOpenUnitPolydisc_valueAt hsc hr (fun m => by rw [hr0, map_zero]; exact zero_lt_one) ha

/-- **Values of a substitution.** For a family `r` with integral coefficients and constant terms
`0` and a bounded series `f`, the value of `f(r)` at a point `a` of the open unit polydisc is the
value of `f` at the point `r(a)`. -/
theorem valueAt_subst {σ σ' : Type*} [Fintype σ] [Fintype σ'] (hsc : IsSphericallyComplete w)
    {r : σ → MvPowerSeries σ' P} (hr : ∀ m, HasIntegralCoeffs w (r m))
    (hr0 : ∀ m, constantCoeff (r m) = 0) {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    {a : σ' → P} (ha : InOpenUnitPolydisc w a) :
    valueAt w a (subst r f) = valueAt w (fun m => valueAt w a (r m)) f :=
  (HasValueAt.subst hsc hr hr0 hf ha (fun m => hasValueAt_valueAt' hsc (hr m).isUnitBounded ha)
    (hasValueAt_valueAt' hsc hf (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hr hr0 ha))).valueAt_eq

/-- **A substitution with an integral left inverse is an automorphism.** If `r` has integral
coefficients and constant terms `0`, and `r'(r) = X` for a family `r'` with integral coefficients,
then `r` is an automorphism of the closed unit polydisc: the linear parts satisfy `B A = 1`, and
both determinants have absolute value at most `1`. -/
theorem IsUnitPolydiscAutomorphism.of_subst_eq_X {σ : Type*} [Fintype σ] [DecidableEq σ]
    {r r' : σ → MvPowerSeries σ P} (hr : ∀ m, HasIntegralCoeffs w (r m))
    (hr0 : ∀ m, constantCoeff (r m) = 0) (hr' : ∀ m, HasIntegralCoeffs w (r' m))
    (h : ∀ m, subst r (r' m) = X m) : IsUnitPolydiscAutomorphism w r := by
  classical
  refine ⟨fun a u => hr a u, fun a => by rw [hr0, map_zero]; exact zero_lt_one, ?_⟩
  have hBA : (Matrix.of fun a b => coeff (Finsupp.single b 1) (r' a)) *
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (r a)) = 1 := by
    ext a b
    have hab := congrArg (coeff (Finsupp.single b 1)) (h a)
    rw [coeff_single_subst hr0, coeff_X] at hab
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hab,
      Finsupp.single_left_inj one_ne_zero]
    by_cases hb : a = b <;> simp [hb, Ne.symm]
  have hdet := congrArg (fun M => w M.det) hBA
  simp only [Matrix.det_mul, map_mul, Matrix.det_one, map_one] at hdet
  have hA := Model.valuation_det_le_one (w := w)
    (M := Matrix.of fun a b => coeff (Finsupp.single b 1) (r a)) fun a b => hr a _
  have hB := Model.valuation_det_le_one (w := w)
    (M := Matrix.of fun a b => coeff (Finsupp.single b 1) (r' a)) fun a b => hr' a _
  refine le_antisymm hA (not_lt.1 fun hlt => ?_)
  exact (lt_of_le_of_lt (mul_le_of_le_one_left zero_le hB) hlt).ne hdet

variable {n j : ℕ} (hj : j ≤ n)

/-- The base parts `r_m = frameCoeff hj (ρ m) 0` of integral series `ρ` without constant terms
have integral coefficients and constant terms `0`. -/
private theorem frameCoeff_props {ρ : Fin n → MvPowerSeries (Fin n) P}
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0) (hρ : ∀ l u, w (coeff u (ρ l)) ≤ 1) (m : Fin j) :
    HasIntegralCoeffs w (frameCoeff hj (ρ (Fin.castLE hj m)) 0) ∧
      constantCoeff (frameCoeff hj (ρ (Fin.castLE hj m)) 0) = 0 := by
  refine ⟨fun J => hρ _ _, ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_frameCoeff, Finsupp.mapDomain_zero,
    Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply, hρ0]

/-- The value of `extendVars hj f` at `(a, y)` is the value of `f` at `a`. -/
theorem HasValueAt.extendVars_fibrePoint (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) {y : FibreIndex n j → P} (hy : InOpenUnitPolydisc w y) {v : P}
    (h : HasValueAt w a f v) : HasValueAt w (fibrePoint hj a y) (extendVars hj f) v := by
  classical
  unfold extendVars
  refine HasValueAt.subst hsc (fun m u => by rw [coeff_X]; split_ifs <;> simp)
    (fun m => constantCoeff_X _) hf (inOpenUnitPolydisc_fibrePoint hj ha hy) (fun m => ?_) h
  have := hasValueAt_X (w := w) (fibrePoint hj a y) (Fin.castLE hj m)
  rwa [fibrePoint_castLE] at this

/-- If the base components of `ρ` are `extendVars hj` of `r` and `r(a) = c`, then the values of
`ρ` at `(a, y)` form the point with base coordinates `c` and the same fibre coordinates. -/
private theorem values_eq_fibrePoint (hsc : IsSphericallyComplete w)
    {ρ : Fin n → MvPowerSeries (Fin n) P} {r : Fin j → MvPowerSeries (Fin j) P}
    (hr : ∀ m, IsUnitBounded w (r m)) (hρr : ∀ m, ρ (Fin.castLE hj m) = extendVars hj (r m))
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a) {y : FibreIndex n j → P}
    (hy : InOpenUnitPolydisc w y) {c : Fin j → P} (hc : ∀ m, valueAt w a (r m) = c m) :
    (fun l => valueAt w (fibrePoint hj a y) (ρ l)) =
      fibrePoint hj c fun i => valueAt w (fibrePoint hj a y) (ρ i) := by
  funext l
  by_cases h : (l : ℕ) < j
  · obtain ⟨m, rfl⟩ : ∃ m : Fin j, Fin.castLE hj m = l := ⟨⟨l, h⟩, rfl⟩
    rw [fibrePoint_castLE, hρr, ← hc]
    exact (HasValueAt.extendVars_fibrePoint hj hsc (hr m) ha hy
      (hasValueAt_valueAt' hsc (hr m) ha)).valueAt_eq
  · obtain ⟨i, rfl⟩ : ∃ i : FibreIndex n j, i.1 = l := ⟨⟨l, not_lt.1 h⟩, rfl⟩
    exact (fibrePoint_val hj c (fun i => valueAt w (fibrePoint hj a y) (ρ i)) i).symm

/-- Finite combinations of bounded series are bounded. -/
private theorem isUnitBounded_sum_smul {σ : Type*} {r : ℕ} (c : Fin r → P)
    {G : Fin r → MvPowerSeries σ P} (hG : ∀ s, IsUnitBounded w (G s)) :
    IsUnitBounded w (∑ s, c s • G s) := by
  choose C hC using fun s => (hG s).exists_le
  refine isUnitBounded_of_le (C := ∑ s, w (c s) * C s) fun u => ?_
  rw [map_sum]
  refine Valuation.map_sum_le w fun s _ => ?_
  rw [coeff_smul, map_mul]
  have h1 : w (c s) * w (coeff u (G s)) ≤ w (c s) * C s := by
    gcongr
    exact hC s u
  exact h1.trans (Finset.single_le_sum (f := fun s => w (c s) * C s) (fun _ _ => bot_le)
    (Finset.mem_univ s))

/-- **Restriction to a fibre is linear** on bounded series, over a spherically complete field. -/
theorem sum_smul_restrictFibreAt (hsc : IsSphericallyComplete w) {r : ℕ} (c : Fin r → P)
    {G : Fin r → MvPowerSeries (Fin n) P} (hG : ∀ s, IsUnitBounded w (G s)) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    ∑ s, c s • restrictFibreAt w hj a (G s) = restrictFibreAt w hj a (∑ s, c s • G s) := by
  ext I
  have hsum : frameCoeff hj (∑ s, c s • G s) I = ∑ s, C (c s) * frameCoeff hj (G s) I := by
    ext J
    simp only [coeff_frameCoeff, map_sum, coeff_smul, coeff_C_mul]
  have hv := HasValueAt.sum (t := Finset.univ) fun s _ =>
    (hasValueAt_valueAt' hsc (IsUnitBounded.frameCoeff hj (hG s) I).1 ha).C_mul (c s)
  rw [← hsum] at hv
  rw [map_sum, show coeff I (restrictFibreAt w hj a (∑ s, c s • G s)) =
    valueAt w a (frameCoeff hj (∑ s, c s • G s) I) from rfl, hv.valueAt_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_smul]
  rfl

variable {k : Type*} [Field k] [Algebra k P]

/-- **Fibre norms along a substitution.** Let `ρ` have integral coefficients and constant terms
`0`, with base components `extendVars hj r_m`. Over a large valued field, the sup norm of `F(ρ)` on
the fibre over `a` is at most the sup norm of `F` on the fibre over `r(a)`. -/
theorem unitNorm_restrictFibreAt_subst_le (hP : IsLargeValuedField k w)
    {ρ : Fin n → MvPowerSeries (Fin n) P} (hρ : ∀ l, HasIntegralCoeffs w (ρ l))
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0) {r : Fin j → MvPowerSeries (Fin j) P}
    (hr : ∀ m, HasIntegralCoeffs w (r m)) (hr0 : ∀ m, constantCoeff (r m) = 0)
    (hρr : ∀ m, ρ (Fin.castLE hj m) = extendVars hj (r m)) {F : MvPowerSeries (Fin n) P}
    (hF : IsUnitBounded w F) (hFρ : IsUnitBounded w (subst ρ F)) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    unitNorm w (restrictFibreAt w hj a (subst ρ F)) ≤
      unitNorm w (restrictFibreAt w hj (fun m => valueAt w a (r m)) F) := by
  have hsc := hP.isSphericallyComplete
  have hra := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hr hr0 ha
  refine (unitNorm_restrictFibreAt_le_iff hj hP hFρ ha).2 fun y hy z hz => ?_
  have hx := inOpenUnitPolydisc_fibrePoint hj ha hy
  have hb := fun l => hasValueAt_valueAt' hsc (hρ l).isUnitBounded hx
  have hbD := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hρ hρ0 hx
  have heq := values_eq_fibrePoint hj hsc (fun m => (hr m).isUnitBounded) hρr ha hy
    (c := fun m => valueAt w a (r m)) fun _ => rfl
  obtain ⟨z', hz'⟩ := exists_hasValueAt hsc hF hbD
  rw [hz.unique (HasValueAt.subst hsc hρ hρ0 hF hx hb hz')]
  exact (unitNorm_restrictFibreAt_le_iff hj hP hF hra).1 le_rfl _ (fun i => hbD i) z'
    (Eq.mp (congrArg (fun q => HasValueAt w q F z') heq) hz')

/-- **Fibre norms along an invertible substitution.** Let `ρ` and `ρ'` have integral coefficients
and constant terms `0`, with `ρ(ρ') = X`, and let the base components of `ρ'` be `extendVars hj r'_m`
with `r'(r) = X`. Over a large valued field, the sup norm of `F` on the fibre over `r(a)` is at
most the sup norm of `F(ρ)` on the fibre over `a`. -/
theorem unitNorm_restrictFibreAt_le_subst (hP : IsLargeValuedField k w)
    {ρ ρ' : Fin n → MvPowerSeries (Fin n) P} (hρ : ∀ l, HasIntegralCoeffs w (ρ l))
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0) (hρ' : ∀ l, HasIntegralCoeffs w (ρ' l))
    (hρ'0 : ∀ l, constantCoeff (ρ' l) = 0) {r r' : Fin j → MvPowerSeries (Fin j) P}
    (hr : ∀ m, HasIntegralCoeffs w (r m)) (hr0 : ∀ m, constantCoeff (r m) = 0)
    (hr' : ∀ m, HasIntegralCoeffs w (r' m))
    (hρ'r : ∀ m, ρ' (Fin.castLE hj m) = extendVars hj (r' m))
    (hρρ' : ∀ l, subst ρ' (ρ l) = X l) (hrr' : ∀ m, subst r (r' m) = X m)
    {F : MvPowerSeries (Fin n) P} (hF : IsUnitBounded w F) (hFρ : IsUnitBounded w (subst ρ F))
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    unitNorm w (restrictFibreAt w hj (fun m => valueAt w a (r m)) F) ≤
      unitNorm w (restrictFibreAt w hj a (subst ρ F)) := by
  classical
  have hsc := hP.isSphericallyComplete
  have hra := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hr hr0 ha
  refine (unitNorm_restrictFibreAt_le_iff hj hP hF hra).2 fun y'' hy'' z hz => ?_
  have hx'' := inOpenUnitPolydisc_fibrePoint hj hra hy''
  have hb' := fun l => hasValueAt_valueAt' hsc (hρ' l).isUnitBounded hx''
  have hb'D := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hρ' hρ'0 hx''
  -- `ρ'(r(a), y'')` has base coordinates `r'(r(a)) = a`.
  have heq := values_eq_fibrePoint hj hsc (fun m => (hr' m).isUnitBounded) hρ'r hra hy''
    (c := a) fun m => by
      rw [← valueAt_subst hsc hr hr0 (hr' m).isUnitBounded ha, hrr' m]
      exact (hasValueAt_X a m).valueAt_eq
  -- `ρ(ρ'(r(a), y'')) = (r(a), y'')`.
  have hρb' : ∀ l, HasValueAt w (fun l => valueAt w (fibrePoint hj _ y'') (ρ' l)) (ρ l)
      (fibrePoint hj (fun m => valueAt w a (r m)) y'' l) := fun l => by
    obtain ⟨v, hv⟩ := exists_hasValueAt hsc (hρ l).isUnitBounded hb'D
    have h1 := HasValueAt.subst hsc hρ' hρ'0 (hρ l).isUnitBounded hx'' hb' hv
    rw [hρρ' l] at h1
    rwa [← h1.unique (hasValueAt_X _ l)]
  have hz' := HasValueAt.subst hsc hρ hρ0 hF hb'D hρb' hz
  exact (unitNorm_restrictFibreAt_le_iff hj hP hFρ ha).1 le_rfl _ (fun i => hb'D i) z
    (Eq.mp (congrArg (fun q => HasValueAt w q (subst ρ F) z) heq) hz')

end Generic

section Model

variable {k K P Q : Type u} [Field k] [Field K] [Field P] [Field Q] [Algebra k K] [Algebra k P]
  [Algebra k Q] {p : ℕ} {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K}

/-- The base map of a model mapped along `χ` is `χ` of the base map. -/
theorem PowerSeriesModel.baseMap_map (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (χ : P →ₐ[k] Q) (hχ : ∀ x, w' (χ x) = w x) (m : Fin j) :
    (S.map χ hχ).baseMap hj m = MvPowerSeries.map (χ : P →+* Q) (S.baseMap hj m) :=
  rfl

end Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData) [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p]
  {v : Valuation K ℝ≥0} {s : ℕ} {E' : BigIsometricExtension k E.val} {φ ψ : E.Q →ₐ[k] E'.Q}

omit [CharP P p] [PerfectRing P p] in
/-- **Base values along the base parts.** Under the hypotheses of `BaseDescent` over a state
frame, the base values of `S'.map φ` at the point `r(a)` are the base values of `S'.map ψ` at `a`,
where `r_m = frameCoeff hj (ρ m) 0`. -/
theorem valueAt_baseMap_map (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) {ρ : Fin n → MvPowerSeries (Fin n) E'.Q}
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0) (hρ : ∀ l u, E'.val (coeff u (ρ l)) ≤ 1)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    {a : Fin j → E'.Q} (ha : InOpenUnitPolydisc E'.val a) (m : Fin j) :
    valueAt E'.val (fun m' => valueAt E'.val a (frameCoeff hj (ρ (Fin.castLE hj m')) 0))
        ((Y.S'.map φ hφ).baseMap hj m) = valueAt E'.val a ((Y.S'.map ψ hψ).baseMap hj m) := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  rw [baseMap_map, baseMap_map, ← valueAt_subst E'.isLarge.isSphericallyComplete
    (fun m' => (frameCoeff_props hj hρ0 hρ m').1) (fun m' => (frameCoeff_props hj hρ0 hρ m').2)
    (IsUnitBounded.map_of_isometry (φ : E.Q →+* E'.Q) hφ
      (show IsUnitBounded E.val (Y.S'.baseMap hj m) from
        (IsUnitBounded.frameCoeff hj (isUnitBounded_of_le (Y.S'.valuation_coeff_Φ_le _)) 0).1)) ha,
    Y.subst_frameCoeff_baseMap hS φ ψ ρ hρ0 hρΦ m]

/-- **The inverse substitution.** Under the hypotheses of `BaseDescent` over a state frame, there
are integral series `ρ'` without constant terms which turn `ψ(Φ'(h))` back into `φ(Φ'(h))`, and
`ρ'(ρ) = ρ(ρ') = X`, since both fix the virtual coordinates. -/
theorem exists_subst_inverse (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h))
    {ρ : Fin n → MvPowerSeries (Fin n) E'.Q} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) :
    ∃ ρ' : Fin n → MvPowerSeries (Fin n) E'.Q, (∀ l, constantCoeff (ρ' l) = 0) ∧
      (∀ l u, E'.val (coeff u (ρ' l)) ≤ 1) ∧
      (∀ h, subst ρ' (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
        MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) ∧
      (fun l => subst ρ' (ρ l)) = X ∧ (fun l => subst ρ (ρ' l)) = X := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p := charP_of_injective_ringHom (E'.i : E.Q →+* E'.Q).injective p
  obtain ⟨ρ', hρ'0, hρ', hρ'Φ, -⟩ :=
    Y.exists_subst_lift_rho ψ φ hS hψ hφ fun h => (hφψ h).symm
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hsρ' := hasSubst_of_constantCoeff_zero hρ'0
  refine ⟨ρ', hρ'0, hρ', hρ'Φ, ?_, ?_⟩
  · refine (Y.S'.isVirtualCoordinates.map φ hφ).subst_injective
      (fun l => constantCoeff_subst_eq_zero hsρ' hρ'0 (hρ0 l)) (fun l => constantCoeff_X l)
      fun h => ?_
    rw [AlgHom.comp_apply, mapAlgHom_apply, ← subst_comp_subst_apply hsρ hsρ', hρΦ, hρ'Φ,
      subst_self]
    rfl
  · refine (Y.S'.isVirtualCoordinates.map ψ hψ).subst_injective
      (fun l => constantCoeff_subst_eq_zero hsρ hρ0 (hρ'0 l)) (fun l => constantCoeff_X l)
      fun h => ?_
    rw [AlgHom.comp_apply, mapAlgHom_apply, ← subst_comp_subst_apply hsρ' hsρ, hρ'Φ, hρΦ,
      subst_self]
    rfl

omit [CharP P p] [PerfectRing P p] in
/-- **Base parts of inverse substitutions.** If `ρ` turns `φ(Φ'(h))` into `ψ(Φ'(h))`, `ρ'` turns
`ψ(Φ'(h))` into `φ(Φ'(h))`, and `ρ(ρ') = X`, then the base parts satisfy `r(r') = X`, where
`r_m = frameCoeff hj (ρ m) 0` and `r'_m = frameCoeff hj (ρ' m) 0`. -/
theorem subst_frameCoeff_frameCoeff (hS : StateFrame k p v t s) (φ ψ : E.Q →ₐ[k] E'.Q)
    {ρ ρ' : Fin n → MvPowerSeries (Fin n) E'.Q} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    (hρ'0 : ∀ l, constantCoeff (ρ' l) = 0)
    (hρ'Φ : ∀ h, subst ρ' (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h))
    (hρ'ρ : (fun l => subst ρ (ρ' l)) = X) (m : Fin j) :
    subst (fun m' => frameCoeff hj (ρ (Fin.castLE hj m')) 0)
      (frameCoeff hj (ρ' (Fin.castLE hj m)) 0) = X m := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have hsX : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) E'.Q) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  apply extendVars_injective hj
  have h1 := congrFun hρ'ρ (Fin.castLE hj m)
  rw [Y.extendVars_frameCoeff_of_subst_map hS ψ φ ρ' hρ'0 hρ'Φ m,
    Y.subst_extendVars_eq hS φ ψ ρ hρ0 hρΦ] at h1
  rw [h1, extendVars, subst_X hsX]

/-- **Fibre norms along the base parts.** Under the hypotheses of `BaseDescent` over a state frame,
the fibre norms of `S'.map φ` at the point `r(a)` are the fibre norms of `S'.map ψ` at `a`, where
`r_m = frameCoeff hj (ρ m) 0`. -/
theorem fibreNorm_map_valueAt (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h))
    {ρ : Fin n → MvPowerSeries (Fin n) E'.Q} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ l u, E'.val (coeff u (ρ l)) ≤ 1)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    {a : Fin j → E'.Q} (ha : InOpenUnitPolydisc E'.val a) {r : ℕ} (c : Fin r → E'.Q)
    (h : Fin r → Y.S'.M) :
    (Y.S'.map φ hφ).fibreNorm hj
        (fun m => valueAt E'.val a (frameCoeff hj (ρ (Fin.castLE hj m)) 0)) c h =
      (Y.S'.map ψ hψ).fibreNorm hj a c h := by
  classical
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have hsc := E'.isLarge.isSphericallyComplete
  obtain ⟨ρ', hρ'0, hρ', hρ'Φ, hρρ', hρ'ρ⟩ := Y.exists_subst_inverse hS hφ hψ hφψ hρ0 hρΦ
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hrr' := Y.subst_frameCoeff_frameCoeff hS φ ψ hρ0 hρΦ hρ'0 hρ'Φ hρ'ρ
  have hF : ∀ χ : E.Q →ₐ[k] E'.Q, (∀ x, E'.val (χ x) = E.val x) →
      ∀ s, IsUnitBounded E'.val (MvPowerSeries.map (χ : E.Q →+* E'.Q) (Y.S'.Φ (h s))) :=
    fun χ hχ s => IsUnitBounded.map_of_isometry _ hχ
      (isUnitBounded_of_le (Y.S'.valuation_coeff_Φ_le (h s)))
  have hFρ : subst ρ (∑ s, c s • MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ (h s))) =
      ∑ s, c s • MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ (h s)) := by
    rw [← coe_substAlgHom hsρ, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, coe_substAlgHom, hρΦ]
  have hra := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc
    (fun m => (frameCoeff_props hj hρ0 hρ m).1) (fun m => (frameCoeff_props hj hρ0 hρ m).2) ha
  show unitNorm E'.val (∑ s, c s • restrictFibreAt E'.val hj _
      (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ (h s)))) =
    unitNorm E'.val (∑ s, c s • restrictFibreAt E'.val hj a
      (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ (h s))))
  rw [sum_smul_restrictFibreAt hj hsc c (hF φ hφ) hra,
    sum_smul_restrictFibreAt hj hsc c (hF ψ hψ) ha,
    ← hFρ]
  have hb := isUnitBounded_sum_smul c (hF φ hφ)
  have hbρ : IsUnitBounded E'.val
      (subst ρ (∑ s, c s • MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ (h s)))) := by
    rw [hFρ]
    exact isUnitBounded_sum_smul c (hF ψ hψ)
  have hρI : ∀ l, HasIntegralCoeffs E'.val (ρ l) := fun l u => hρ l u
  have hρ'I : ∀ l, HasIntegralCoeffs E'.val (ρ' l) := fun l u => hρ' l u
  exact le_antisymm
    (unitNorm_restrictFibreAt_le_subst hj E'.isLarge hρI hρ0 hρ'I hρ'0
      (fun m => (frameCoeff_props hj hρ0 hρ m).1) (fun m => (frameCoeff_props hj hρ0 hρ m).2)
      (fun m => (frameCoeff_props hj hρ'0 hρ' m).1)
      (Y.extendVars_frameCoeff_of_subst_map hS ψ φ ρ' hρ'0 hρ'Φ) (congrFun hρρ') hrr' hb hbρ ha)
    (unitNorm_restrictFibreAt_subst_le hj E'.isLarge hρI hρ0
      (fun m => (frameCoeff_props hj hρ0 hρ m).1) (fun m => (frameCoeff_props hj hρ0 hρ m).2)
      (Y.extendVars_frameCoeff_of_subst_map hS φ ψ ρ hρ0 hρΦ) hb hbρ ha)

/-- **Tensor norms along the base parts.** Under the hypotheses of `BaseDescent` over a state
frame, the sup norm of `∑_s c_s(X) Φ(h_s)` for `S'.map φ` is the sup norm of
`∑_s c_s(r) Φ(h_s)` for `S'.map ψ`, where `r_m = frameCoeff hj (ρ m) 0`: substituting `ρ`, an
automorphism of the closed unit polydisc, keeps the sup norm. -/
theorem tensorNorm_map_subst (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h))
    {ρ : Fin n → MvPowerSeries (Fin n) E'.Q} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ l u, E'.val (coeff u (ρ l)) ≤ 1)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    {r : ℕ} (c : Fin r → MvPowerSeries (Fin j) E'.Q) (hc : ∀ s, IsUnitBounded E'.val (c s))
    (h : Fin r → Y.S'.M) :
    (Y.S'.map φ hφ).tensorNorm hj c h = (Y.S'.map ψ hψ).tensorNorm hj
      (fun s => subst (fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0) (c s)) h := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  obtain ⟨ρ', -, hρ', -, -, hρ'ρ⟩ := Y.exists_subst_inverse hS hφ hψ hφψ hρ0 hρΦ
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hb : IsUnitBounded E'.val
      (∑ s, extendVars hj (c s) * MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ (h s))) := by
    simpa using isUnitBounded_sum_smul (fun _ => (1 : E'.Q)) fun s =>
      (unitNorm_extendVars hj (hc s)).1.mul (IsUnitBounded.map_of_isometry _ hφ
        (isUnitBounded_of_le (Y.S'.valuation_coeff_Φ_le (h s))))
  show unitNorm E'.val (∑ s, extendVars hj (c s) *
      MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ (h s))) =
    unitNorm E'.val (∑ s, extendVars hj (subst (fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0)
      (c s)) * MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ (h s)))
  rw [← unitNorm_subst_of_isUnitPolydiscAutomorphism (IsUnitPolydiscAutomorphism.of_subst_eq_X
    (fun l u => hρ l u) hρ0 (fun l u => hρ' l u) (congrFun hρ'ρ)) hρ0 hb, ← coe_substAlgHom hsρ,
    map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [map_mul, coe_substAlgHom, Y.subst_extendVars_eq hS φ ψ ρ hρ0 hρΦ, hρΦ]

omit hp [CharP K p] [CharP P p] [PerfectRing P p] in
/-- Conjugating a deck transformation `δ` of `S'.map ψ` by a substitution `r` with inverse `r'`
that carries the base map and the tensor norms of `S'.map φ` to those of `S'.map ψ` gives the deck
transformation `r ∘ δ ∘ r'` of `S'.map φ`, which moves `r(a)` to `r(δ(a))`. -/
private theorem isDeckTransformation_conj (hsc : IsSphericallyComplete E'.val)
    (hφ : ∀ x, E'.val (φ x) = E.val x) (hψ : ∀ x, E'.val (ψ x) = E.val x)
    {r r' : Fin j → MvPowerSeries (Fin j) E'.Q} (hr : ∀ m, HasIntegralCoeffs E'.val (r m))
    (hr0 : ∀ m, constantCoeff (r m) = 0) (hr' : ∀ m, HasIntegralCoeffs E'.val (r' m))
    (hr'0 : ∀ m, constantCoeff (r' m) = 0) (hrr' : ∀ m, subst r (r' m) = X m)
    (hr'r : ∀ m, subst r' (r m) = X m)
    (hbase : ∀ m, subst r (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj m)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.baseMap hj m))
    (htensor : ∀ {q : ℕ} (c : Fin q → MvPowerSeries (Fin j) E'.Q) (h : Fin q → Y.S'.M),
      (∀ s, IsUnitBounded E'.val (c s)) →
        (Y.S'.map φ hφ).tensorNorm hj c h =
          (Y.S'.map ψ hψ).tensorNorm hj (fun s => subst r (c s)) h)
    {δ : Fin j → MvPowerSeries (Fin j) E'.Q} (hδ : (Y.S'.map ψ hψ).IsDeckTransformation hj δ) :
    (Y.S'.map φ hφ).IsDeckTransformation hj (compFamily E'.val (compFamily E'.val r' δ) r) ∧
      ∀ a, InOpenUnitPolydisc E'.val a → ∀ m,
        valueAt E'.val (fun i => valueAt E'.val a (r i))
            (compFamily E'.val (compFamily E'.val r' δ) r m) =
          valueAt E'.val (fun i => valueAt E'.val a (δ i)) (r m) := by
  have hraut := IsUnitPolydiscAutomorphism.of_subst_eq_X hr hr0 hr' hrr'
  have hr'aut := IsUnitPolydiscAutomorphism.of_subst_eq_X hr' hr'0 hr hr'r
  have hδi : ∀ m, HasIntegralCoeffs E'.val (δ m) := fun m => hδ.1.1 m
  have hA := hr'aut.compFamily hsc hδ.1
  have hD := hA.compFamily hsc hraut
  have hDi : ∀ m, HasIntegralCoeffs E'.val (compFamily E'.val (compFamily E'.val r' δ) r m) :=
    fun m => hD.1 m
  have hX : ∀ {r r' : Fin j → MvPowerSeries (Fin j) E'.Q}, (∀ m, constantCoeff (r m) = 0) →
      (∀ m, subst r (r' m) = X m) → compFamily E'.val r r' = fun m => X m :=
    fun h0 h => funext fun m => (comp_eq_subst h0 _).trans (h m)
  -- `r ∘ (r ∘ δ ∘ r') = δ ∘ r`.
  have hrA : compFamily E'.val r (compFamily E'.val r' δ) = δ := funext fun i => by
    change comp E'.val r (comp E'.val r' (δ i)) = δ i
    rw [← comp_compFamily hsc hr hraut.2.1 hr' hr'aut.2.1 (hδi i).isUnitBounded, hX hr0 hrr',
      comp_X]
  have hrD : compFamily E'.val r (compFamily E'.val (compFamily E'.val r' δ) r) =
      compFamily E'.val δ r := funext fun m => by
    change comp E'.val r (comp E'.val (compFamily E'.val r' δ) (r m)) = comp E'.val δ (r m)
    rw [← comp_compFamily hsc hr hraut.2.1 (fun i => hA.1 i) hA.2.1 (hr m).isUnitBounded, hrA]
  have hmove : ∀ f, IsUnitBounded E'.val f →
      subst r (comp E'.val (compFamily E'.val (compFamily E'.val r' δ) r) f) =
        comp E'.val δ (subst r f) := fun f hf => by
    rw [← comp_eq_subst (w := E'.val) hr0, ← comp_eq_subst (w := E'.val) hr0,
      ← comp_compFamily hsc hr hraut.2.1 hDi hD.2.1 hf, hrD,
      comp_compFamily hsc hδi hδ.1.2.1 hr hraut.2.1 hf]
  have hinj : ∀ f, IsUnitBounded E'.val f → comp E'.val r' (subst r f) = f := fun f hf => by
    rw [← comp_eq_subst (w := E'.val) hr0, ← comp_compFamily hsc hr' hr'aut.2.1 hr hraut.2.1 hf,
      hX hr'0 hr'r, comp_X]
  have hsubst : ∀ f, IsUnitBounded E'.val f → IsUnitBounded E'.val (subst r f) := fun f hf => by
    rw [← comp_eq_subst (w := E'.val) hr0]
    exact IsUnitBounded.comp hr hf
  refine ⟨⟨hD, fun m => ?_, fun q c h hc => ?_⟩, fun a ha m => ?_⟩
  · have hb : IsUnitBounded E'.val (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj m)) :=
      IsUnitBounded.map_of_isometry (φ : E.Q →+* E'.Q) hφ
        (IsUnitBounded.frameCoeff hj (isUnitBounded_of_le (Y.S'.valuation_coeff_Φ_le _)) 0).1
    change comp E'.val _ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj m)) =
      MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.baseMap hj m)
    have hδb : comp E'.val δ (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.baseMap hj m)) =
        MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.baseMap hj m) := hδ.2.1 m
    rw [← hinj _ (IsUnitBounded.comp hDi hb), hmove _ hb, hbase, hδb, ← hbase, hinj _ hb]
  · have hDc : ∀ s, IsUnitBounded E'.val (comp E'.val
        (compFamily E'.val (compFamily E'.val r' δ) r) (c s)) := fun s =>
      IsUnitBounded.comp hDi (hc s)
    rw [htensor _ h hDc, htensor _ h hc]
    simp only [hmove _ (hc _)]
    exact hδ.2.2 q _ h fun s => hsubst _ (hc s)
  · rw [← valueAt_comp hsc hr hraut.2.1 (hDi m).isUnitBounded ha,
      ← valueAt_comp hsc hδi hδ.1.2.1 (hr m).isUnitBounded ha]
    exact congrArg _ (congrFun hrD m)

/-- **Deck transformations along the base parts.** Under the hypotheses of `BaseDescent` over a
state frame, let `r_m = frameCoeff hj (ρ m) 0` be the base parts of `ρ`. Every deck transformation
`δ` of `S'.map ψ` gives a deck transformation `δ'` of `S'.map φ` with `δ'(r(a)) = r(δ(a))` on the
open unit polydisc. -/
theorem exists_isDeckTransformation_map (hS : StateFrame k p v t s)
    (hφ : ∀ x, E'.val (φ x) = E.val x) (hψ : ∀ x, E'.val (ψ x) = E.val x)
    (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) {ρ : Fin n → MvPowerSeries (Fin n) E'.Q}
    (hρ0 : ∀ l, constantCoeff (ρ l) = 0) (hρ : ∀ l u, E'.val (coeff u (ρ l)) ≤ 1)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    {δ : Fin j → MvPowerSeries (Fin j) E'.Q} (hδ : (Y.S'.map ψ hψ).IsDeckTransformation hj δ) :
    ∃ δ', (Y.S'.map φ hφ).IsDeckTransformation hj δ' ∧ ∀ a, InOpenUnitPolydisc E'.val a → ∀ m,
      valueAt E'.val (fun m' => valueAt E'.val a (frameCoeff hj (ρ (Fin.castLE hj m')) 0))
          (δ' m) =
        valueAt E'.val (fun i => valueAt E'.val a (δ i))
          (frameCoeff hj (ρ (Fin.castLE hj m)) 0) := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  obtain ⟨ρ', hρ'0, hρ', hρ'Φ, hρρ', hρ'ρ⟩ := Y.exists_subst_inverse hS hφ hψ hφψ hρ0 hρΦ
  exact ⟨_, Y.isDeckTransformation_conj E'.isLarge.isSphericallyComplete hφ hψ
    (fun m => (frameCoeff_props hj hρ0 hρ m).1) (fun m => (frameCoeff_props hj hρ0 hρ m).2)
    (fun m => (frameCoeff_props hj hρ'0 hρ' m).1) (fun m => (frameCoeff_props hj hρ'0 hρ' m).2)
    (Y.subst_frameCoeff_frameCoeff hS φ ψ hρ0 hρΦ hρ'0 hρ'Φ hρ'ρ)
    (Y.subst_frameCoeff_frameCoeff hS ψ φ hρ'0 hρ'Φ hρ0 hρΦ hρρ')
    (Y.subst_frameCoeff_baseMap hS φ ψ ρ hρ0 hρΦ)
    (fun c h hc => Y.tensorNorm_map_subst hS hφ hψ hφψ hρ0 hρ hρΦ c hc h) hδ⟩

/-- **Lemma F2: the base parts respect the quotient relation.** Under the hypotheses of
`BaseDescent` over a state frame, let `r_m = frameCoeff hj (ρ m) 0` be the base parts of `ρ`. If
two points `a` and `a'` are related by `S'.map ψ` for the kind `κ`, then `r(a)` and `r(a')` are
related by `S'.map φ`. -/
theorem quotientRel_valueAt (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h))
    {ρ : Fin n → MvPowerSeries (Fin n) E'.Q} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ l u, E'.val (coeff u (ρ l)) ≤ 1)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    (κ : QuotientKind) {a a' : Fin j → E'.Q} (hrel : (Y.S'.map ψ hψ).QuotientRel hj κ a a') :
    (Y.S'.map φ hφ).QuotientRel hj κ
      (fun m => valueAt E'.val a (frameCoeff hj (ρ (Fin.castLE hj m)) 0))
      (fun m => valueAt E'.val a' (frameCoeff hj (ρ (Fin.castLE hj m)) 0)) := by
  obtain ⟨ha, ha'⟩ := hrel.inOpenUnitPolydisc
  have hra := fun {b : Fin j → E'.Q} (hb : InOpenUnitPolydisc E'.val b) =>
    inOpenUnitPolydisc_valueAt_of_constantCoeff E'.isLarge.isSphericallyComplete
      (fun m => (frameCoeff_props hj hρ0 hρ m).1) (fun m => (frameCoeff_props hj hρ0 hρ m).2) hb
  have hbase : (Y.S'.map ψ hψ).SameBaseValue hj a a' →
      (Y.S'.map φ hφ).SameBaseValue hj
        (fun m => valueAt E'.val a (frameCoeff hj (ρ (Fin.castLE hj m)) 0))
        (fun m => valueAt E'.val a' (frameCoeff hj (ρ (Fin.castLE hj m)) 0)) := fun h =>
    ⟨hra ha, hra ha', fun m => by
      rw [Y.valueAt_baseMap_map hS hφ hψ hρ0 hρ hρΦ ha, Y.valueAt_baseMap_map hS hφ hψ hρ0 hρ hρΦ ha',
        h.2.2 m]⟩
  cases κ with
  | top =>
    obtain ⟨-, rfl⟩ := hrel
    exact ⟨hra ha, rfl⟩
  | inv =>
    obtain ⟨hf, δ, hδ, rfl⟩ := hrel
    obtain ⟨δ', hδ', he⟩ := Y.exists_isDeckTransformation_map hS hφ hψ hφψ hρ0 hρ hρΦ hδ
    refine ⟨⟨hbase hf.1, fun r c h => ?_⟩, δ', hδ', funext fun m => (he a ha m).symm⟩
    exact (Y.fibreNorm_map_valueAt hS hφ hψ hφψ hρ0 hρ hρΦ ha c h).trans
      ((hf.2 r c h).trans (Y.fibreNorm_map_valueAt hS hφ hψ hφψ hρ0 hρ hρΦ ha' c h).symm)
  | flat => exact hbase hrel

/-- **Lemma F3: `φ(W') ∘ r` is constant on the fibres of `ψ(W')`.** Under the hypotheses of
`BaseDescent` over a state frame, let `W', β'` be quotient coordinates of `S'` and let
`r_m = frameCoeff hj (ρ m) 0` be the base parts of `ρ`. If `ψ(W')` takes the same value at two
points `a` and `a'` of the open unit polydisc, then so does `φ(W') ∘ r`. -/
theorem valueAt_subst_W'_eq (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h))
    {ρ : Fin n → MvPowerSeries (Fin n) E'.Q} (hρ0 : ∀ l, constantCoeff (ρ l) = 0)
    (hρ : ∀ l u, E'.val (coeff u (ρ l)) ≤ 1)
    (hρΦ : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h))
    {κ : QuotientKind} (hq : Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β') {a a' : Fin j → E'.Q}
    (ha : InOpenUnitPolydisc E'.val a) (ha' : InOpenUnitPolydisc E'.val a')
    (h : ∀ m, valueAt E'.val a (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' m)) =
      valueAt E'.val a' (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' m))) :
    ∀ i, valueAt E'.val a (subst (fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0)
        (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i))) =
      valueAt E'.val a' (subst (fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0)
        (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i))) := by
  have hsc := E'.isLarge.isSphericallyComplete
  have hr := fun m => (frameCoeff_props hj hρ0 hρ m).1
  have hr0 := fun m => (frameCoeff_props hj hρ0 hρ m).2
  have hrel := (hq.separates_baseChange { E' with i := ψ, val_i := hψ } (Y.S'.map ψ hψ)
    (Y.S'.isBaseChange_map { E' with i := ψ, val_i := hψ }) a a' ha ha').1 h
  have hrel' := Y.quotientRel_valueAt hS hφ hψ hφψ hρ0 hρ hρΦ κ hrel
  have h' := (hq.separates_baseChange { E' with i := φ, val_i := hφ } (Y.S'.map φ hφ)
    (Y.S'.isBaseChange_map { E' with i := φ, val_i := hφ }) _ _
    (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hr hr0 ha)
    (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hr hr0 ha')).2 hrel'
  intro i
  have hW := (HasIntegralCoeffs.map_of_isometry (φ : E.Q →+* E'.Q) hφ
    (hq.isQuotientPolydisc.1 i).1).isUnitBounded
  rw [valueAt_subst hsc hr hr0 hW ha, valueAt_subst hsc hr hr0 hW ha']
  exact h' i

end TaylorData

end LevelTower

end Model

end Singularity
