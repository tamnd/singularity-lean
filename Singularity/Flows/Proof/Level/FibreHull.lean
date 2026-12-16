/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Flows.Proof.Level.LevelData
import Singularity.Flows.Proof.Polydisc.Inverse

/-!
# The fibre hull of a power series model

This file is item F20b of the plan for Statement F (issue #1434), part 1. Let `S` be a power
series model at level `j` (`Singularity.Model.PowerSeriesModel`) over an embedding `η : K → P`
into a valued field `(P, w)`, and let `0 < |π| < 1`. It builds the expansion `ex` of a polydisc
hull of the subfield `M` of `S` over the base field, lying over the fibre restriction of the
virtual coordinates `Φ` of `S` shrunk to the polydisc of radius `|π|`. It proves every field of
`Singularity.Hull.PolydiscHull` except the two homogeneity fields `exists_equiv` and
`unitNorm_invariant`, which are the later parts of item F20b.

* Shrunk fibre restriction. `Singularity.Model.shrinkFibre n j π` sends a series in `n`
  variables to its restriction to the fibre variables `X_j, ..., X_{n-1}`, renumbered from `0` by
  `Singularity.Model.fibreEquiv` and shrunk to radius `|π|`: the coefficient at `I` becomes
  `π^|I|` times the coefficient at the corresponding fibre exponent. Composed with `Φ` it is the
  `k`-algebra map `Ψ = Singularity.Model.PowerSeriesModel.shrunkFibre S π`.
* Fibre hull data. `Singularity.Model.PowerSeriesModel.FibreHullData S π` holds an expansion
  `ex` with all the fields of a polydisc hull over the base field except homogeneity, a bound
  `κ < 1` with `|[X^u] ex(h)| ≤ κ |η(h)|` for `u ≠ 0`, and a unit polydisc automorphism `c`
  fixing the origin with `ex(h)(c) = Ψ(h)`. It also records the radius `ρ > 1` of a polydisc on
  which `ex(h)` stays bounded by `|η(h)|`, the bound `κ |π| |η(h)|` on the coefficients of degree
  at least `2`, and for every `c > 1` each variable `X_l` as a combination `∑_s b_s ex(h_s)` up to
  order `2` with `|b_s| |π| |η(h_s)| ≤ c`. With the two homogeneity fields it gives a polydisc
  hull (`Singularity.Model.PowerSeriesModel.FibreHullData.toHull`), which lies over the shrunk
  fibre restriction (`Singularity.Model.PowerSeriesModel.FibreHullData.isFibreHull_toHull`).
* Existence. `Singularity.Model.PowerSeriesModel.exists_fibreHullData`: fibre hull data exist
  for `p > 1` and `0 < |π| < 1`.

## The construction

Put `q = |π|`, pick `x > 1` with `q x² = 1` and put `κ = q x < 1`. Virtual coordinates at the
exponent bound `p` give for each fibre variable `X_{j+l}` elements `h_s ∈ M` and `a_s ∈ P` with
`|a_s| |η(h_s)| ≤ x`, such that `F_l = ∑_s a_s Φ(h_s)` agrees with `X_{j+l}` at every monomial
with exponents below `p`, so at the constant and the linear monomials. Put
`τ_l = π⁻¹ Ψ(F_l)`, a combination of the `Ψ(h_s)`. Then `τ_l = X_l + e_l`, where `e_l` has order
at least `2` and its coefficient at `I` has absolute value at most `q^(|I|-1) x`. On the polydisc
of radius `x` this gives `|e_l|_x ≤ x`, so the formal inverse `σ` of `X + e` (item F8) satisfies
`|σ_l|_x ≤ x`. Put `ex(h) = Ψ(h)(σ)`.

* `ex(h) - η(h)` is the substitution of `σ` into `Ψ(h) - η(h)`, whose terms on the polydisc of
  radius `x` are at most `(q x)^|I| |η(h)| ≤ κ |η(h)|`. So every term of `ex(h) - η(h)` on this
  polydisc is at most `κ |η(h)|`. Since `x > 1` the coefficients of `ex(h)` tend to `0`, and every
  nonconstant one has absolute value at most `κ |η(h)|`.
* The automorphism is `c = X + e = τ`: its coefficients have absolute value at most `1`, its
  linear part is the identity and `ex(h)(c) = Ψ(h)(σ(τ)) = Ψ(h)`.
* `X_l = τ_l(σ) = π⁻¹ ∑_s a_s ex(h_s)` lies in the span of the `ex(h)`.
* The radius is `ρ = x`. A coefficient of degree at least `2` is at most `κ |η(h)| x^(-2)`, and
  `x^(-2) = q`, which gives the bound `κ |π| |η(h)|`.
* For `c > 1`, virtual coordinates with the bound `c` give `F_l = ∑_s a_s Φ(h_s)` as above with
  `|a_s| |η(h_s)| ≤ c`. Then `π⁻¹ Ψ(F_l)` agrees with `X_l` up to order `2`, and so does its
  substitution `∑_s π⁻¹ a_s ex(h_s)` of `σ`, since `σ_l - X_l` has order at least `2`.
* For `m < j` the series `Φ(t_m)` has no fibre variable, so `Ψ` and `ex` are constant on `t_m`,
  hence on the base field `k(t_0, ..., t_{j-1})`, which these elements generate.

## Main definitions

* `Singularity.Model.fibreEquiv`, `Singularity.Model.shrinkFibre` and
  `Singularity.Model.PowerSeriesModel.shrunkFibre`.
* `Singularity.Hull.IsHomogeneousExpansion` and `Singularity.Hull.IsInvariantExpansion`: the
  homogeneity fields of a polydisc hull, as properties of an expansion.
* `Singularity.Model.PowerSeriesModel.FibreHullData S π` and its hull
  `Singularity.Model.PowerSeriesModel.FibreHullData.toHull`.

## Main results

* `Singularity.Model.coeff_shrinkFibre`: the coefficients of the shrunk fibre restriction.
* `Singularity.Model.PowerSeriesModel.FibreHullData.isFibreHull_toHull`: the hull lies over the
  shrunk fibre restriction.
* `Singularity.Model.PowerSeriesModel.exists_fibreHullData`: fibre hull data exist.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Hull

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  (w : Valuation P ℝ≥0)

/-- The expansion `ex : M → P[[X_0, ..., X_{m-1}]]` is homogeneous: the field `exists_equiv` of a
polydisc hull (`Singularity.Hull.PolydiscHull`). For every big extension `Q` and every point `z`
of the closed unit polydisc of `Q` there is an automorphism `g` of `Q`, trivial on the graded
ring, with `g(η(h)) = ex(h)(z)` for all `h`, which preserves the sup norm of every combination
`∑_s c_s ex(h_s)` when it is applied to the coefficients `c_s`. -/
def IsHomogeneousExpansion (η : K →ₐ[k] P) {M : IntermediateField k K} {m : ℕ}
    (ex : M →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ (E : BigIsometricExtension k w) (z : Fin m → E.Q), (∀ l, E.val (z l) ≤ 1) →
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      (∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) (g (E.i (η h)))) ∧
      ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
        unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s))) =
          unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s)))

/-- Every isometry of a big extension fixing `η(M)` preserves the sup norms of the combinations
of the series `ex(h)`: the field `unitNorm_invariant` of a polydisc hull
(`Singularity.Hull.PolydiscHull`). -/
def IsInvariantExpansion (η : K →ₐ[k] P) {M : IntermediateField k K} {m : ℕ}
    (ex : M →ₐ[k] MvPowerSeries (Fin m) P) : Prop :=
  ∀ (E : BigIsometricExtension k w) (g : E.Q ≃ₐ[k] E.Q),
    IsIsometryFixing E.val (Set.range fun h : M => E.i (η h)) g →
      ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
        unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s))) =
          unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s)))

end Hull

namespace Model

open Polydisc Hull

section Shrink

/-- The fibre variables at level `j` numbered from `0`: the `l`-th one is `X_{j+l}`. -/
def fibreEquiv (n j : ℕ) : Fin (n - j) ≃ FibreIndex n j where
  toFun l := ⟨⟨l + j, by have := l.2; omega⟩, show j ≤ (l : ℕ) + j from Nat.le_add_left _ _⟩
  invFun i := ⟨i.1 - j, by have := i.1.2; have := i.2; omega⟩
  left_inv l := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv i := Subtype.ext (Fin.ext (Nat.sub_add_cancel i.2))

/-- The embedding of the hull variables into the variables of a model at level `j`. -/
def fibreEmb (n j : ℕ) : Fin (n - j) ↪ Fin n :=
  ⟨fun l => (fibreEquiv n j l).1, fun _ _ h => (fibreEquiv n j).injective (Subtype.ext h)⟩

variable {n j : ℕ}

theorem fibreEmb_injective :
    Function.Injective fun l : Fin (n - j) => (fibreEquiv n j l).1 :=
  (fibreEmb n j).injective

/-- Each exponent of the image of a fibre exponent is at most its degree. -/
theorem mapDomain_fibre_le_degree (I : Fin (n - j) →₀ ℕ) (i : Fin n) :
    Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I i ≤ I.degree :=
  (Finsupp.le_degree i _).trans (Finsupp.degree_mapDomain _ I).le

variable {R : Type*} [CommRing R]

/-- The coefficient of `X_{j+l}` at the image of a fibre exponent `I` is that of `X_l` at `I`. -/
theorem coeff_mapDomain_fibre_X (I : Fin (n - j) →₀ ℕ) (l : Fin (n - j)) :
    coeff (Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I)
        (X (fibreEquiv n j l).1 : MvPowerSeries (Fin n) R) = coeff I (X l) := by
  have h := congrArg (coeff I) (killCompl_X (R := R) (e := fibreEmb n j) l)
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain] at h
  exact h

/-- The restriction of a series in `n` variables to the fibre variables `X_j, ..., X_{n-1}`,
renumbered from `0` (`Singularity.Model.fibreEquiv`) and shrunk to the polydisc of radius `|π|`.
The other variables are set to `0`. -/
def shrinkFibre (n j : ℕ) (π : R) :
    MvPowerSeries (Fin n) R →ₐ[R] MvPowerSeries (Fin (n - j)) R :=
  (rescaleAlgHom fun _ => π).comp (killCompl (fibreEmb n j))

/-- The coefficient of the shrunk fibre restriction at `I` is `π^|I|` times the coefficient at
the corresponding fibre exponent. -/
theorem coeff_shrinkFibre (π : R) (f : MvPowerSeries (Fin n) R) (I : Fin (n - j) →₀ ℕ) :
    coeff I (shrinkFibre n j π f) =
      π ^ I.degree * coeff (Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I) f := by
  rw [shrinkFibre, AlgHom.comp_apply, rescaleAlgHom_apply, coeff_rescale, coeff_killCompl,
    Finsupp.embDomain_eq_mapDomain, Finsupp.prod, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_apply]
  rfl

end Shrink

section Term

variable {P σ : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- On the polydisc of radius `ρ` the term of exponent `t` is `|a_t| ρ^|t|`. -/
theorem gaussTerm_const_radius (ρ : ℝ≥0) (f : MvPowerSeries σ P) (t : σ →₀ ℕ) :
    gaussTerm (seminormOfValuation w (RingHom.id P)) (fun _ => (ρ : ℝ)) f t =
      ((w (coeff t f) * ρ ^ t.degree : ℝ≥0) : ℝ) := by
  simp only [gaussTerm, seminormOfValuation_apply, RingHom.id_apply, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, NNReal.coe_mul, NNReal.coe_pow]

end Term

section FibreHull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

namespace PowerSeriesModel

variable (S : PowerSeriesModel p w η t j)

/-- The virtual coordinates of the model restricted to the fibre over the origin and shrunk to
the polydisc of radius `|π|` (`Singularity.Model.shrinkFibre`). -/
def shrunkFibre (π : P) : S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P :=
  ((shrinkFibre n j π).restrictScalars k).comp S.Φ

theorem shrunkFibre_apply (π : P) (h : S.M) : S.shrunkFibre π h = shrinkFibre n j π (S.Φ h) :=
  rfl

theorem coeff_shrunkFibre (π : P) (h : S.M) (I : Fin (n - j) →₀ ℕ) :
    coeff I (S.shrunkFibre π h) =
      π ^ I.degree * coeff (Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I) (S.Φ h) :=
  coeff_shrinkFibre π (S.Φ h) I

/-- Fibre hull data of the model `S` for `π`: an expansion `ex` of the subfield `M` in the
`n - j` fibre variables with every field of a polydisc hull over the base field
`k(t_0, ..., t_{j-1})` except homogeneity, a bound `κ < 1` on its nonconstant coefficients
relative to `|η(h)|`, which are also at most `|π| |η(h)|`, and a unit polydisc automorphism `c`
fixing the origin that carries `ex` to the shrunk fibre restriction `Ψ` of `Φ`
(`Singularity.Model.PowerSeriesModel.shrunkFibre`). It also records a radius `ρ > 1` on which
`ex(h)` stays bounded by `|η(h)|`, the bound `κ |π| |η(h)|` on the coefficients of degree at least
`2`, and, for every `c > 1`, each variable as a combination of the `ex(h)` up to order `2` with
coefficients `b` such that `|b| |π| |η(h)| ≤ c`. -/
structure FibreHullData (π : P) where
  /-- The expansion of the elements of `M`. -/
  ex : S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P
  isUnitRestricted : ∀ h, IsUnitRestricted w (ex h)
  constantCoeff_ex : ∀ h, constantCoeff (ex h) = η h
  /-- The bound on the nonconstant coefficients. -/
  κ : ℝ≥0
  κ_lt_one : κ < 1
  valuation_coeff_le : ∀ h u, u ≠ 0 → w (coeff u (ex h)) ≤ κ * w (η h)
  /-- The nonconstant coefficients are also at most `|π| |η(h)|`. -/
  valuation_coeff_le_pi : ∀ h u, u ≠ 0 → w (coeff u (ex h)) ≤ w π * w (η h)
  ex_of_mem : ∀ h : S.M, (h : K) ∈ baseField k t j → ex h = C (η h)
  X_mem_span : ∀ l, (X l : MvPowerSeries (Fin (n - j)) P) ∈ Submodule.span P (Set.range ex)
  /-- The automorphism carrying `ex` to the shrunk fibre restriction. -/
  c : Fin (n - j) → MvPowerSeries (Fin (n - j)) P
  isUnitPolydiscAutomorphism : IsUnitPolydiscAutomorphism w c
  constantCoeff_c : ∀ l, constantCoeff (c l) = 0
  subst_c : ∀ h, subst c (ex h) = S.shrunkFibre π h
  /-- A radius `ρ > 1` of a polydisc on which the expansion stays bounded by `|η(h)|`. -/
  ρ : ℝ≥0
  one_lt_ρ : 1 < ρ
  valuation_coeff_mul_le : ∀ h u, w (coeff u (ex h)) * ρ ^ u.degree ≤ w (η h)
  /-- The coefficients of degree at least `2` are at most `κ |π| |η(h)|`. -/
  valuation_coeff_le_of_two_le : ∀ h u, 2 ≤ u.degree → w (coeff u (ex h)) ≤ κ * w π * w (η h)
  /-- For every `c > 1` each variable is, up to order `2`, a combination of the `ex(h)` with
  coefficients `b` such that `|b| |π| |η(h)| ≤ c`. -/
  exists_sum_ex : ∀ c : ℝ≥0, 1 < c → ∀ l, ∃ (r : ℕ) (b : Fin r → P) (h : Fin r → S.M),
    (∀ s, w (b s) * (w π * w (η (h s))) ≤ c) ∧ 2 ≤ (∑ s, b s • ex (h s) - X l).order

namespace FibreHullData

variable {S} {π : P} (D : S.FibreHullData π)

/-- The nonconstant coefficients of `ex(h)`, `h ≠ 0`, have absolute value less than `|η(h)|`. -/
theorem valuation_coeff_lt (h : S.M) (hh : h ≠ 0) (u : Fin (n - j) →₀ ℕ) (hu : u ≠ 0) :
    w (coeff u (D.ex h)) < w (η h) := by
  have hpos : 0 < w (η h) := by
    refine pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 fun h0 => hh ?_)
    exact Subtype.ext ((map_eq_zero η).1 h0)
  calc w (coeff u (D.ex h)) ≤ D.κ * w (η h) := D.valuation_coeff_le h u hu
    _ < 1 * w (η h) := mul_lt_mul_of_pos_right D.κ_lt_one hpos
    _ = w (η h) := one_mul _

/-- Fibre hull data with the two homogeneity fields give a polydisc hull of `M` over the base
field. -/
def toHull (hequiv : IsHomogeneousExpansion w η D.ex) (hinv : IsInvariantExpansion w η D.ex) :
    PolydiscHull w η S.M (baseField k t j) (n - j) where
  ex := D.ex
  isUnitRestricted := D.isUnitRestricted
  constantCoeff_ex := D.constantCoeff_ex
  valuation_coeff_lt := D.valuation_coeff_lt
  ex_of_mem := D.ex_of_mem
  X_mem_span := D.X_mem_span
  exists_equiv := hequiv
  unitNorm_invariant := hinv

/-- The polydisc hull of fibre hull data lies over the shrunk fibre restriction of the model. -/
theorem isFibreHull_toHull (hequiv : IsHomogeneousExpansion w η D.ex)
    (hinv : IsInvariantExpansion w η D.ex) : S.IsFibreHull π (D.toHull hequiv hinv) :=
  ⟨fibreEquiv n j, S.shrunkFibre π,
    ⟨D.c, D.isUnitPolydiscAutomorphism, D.constantCoeff_c, D.subst_c⟩, S.coeff_shrunkFibre π⟩

end FibreHullData

/-- For `m < j` the shrunk fibre restriction of `Φ(t_m)` is the constant `η(t_m)`. -/
theorem shrunkFibre_base (π : P) (i : BaseIndex n j) :
    S.shrunkFibre π ⟨t i, S.base_mem i⟩ = C (η (t i)) := by
  ext I
  rw [coeff_shrunkFibre, coeff_C]
  split_ifs with hI
  · subst hI
    rw [Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, S.constantCoeff_Φ,
      map_zero, pow_zero, one_mul]
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hI
    have hl' : I l ≠ 0 := by simpa using hl
    refine mul_eq_zero_of_right _ (S.coeff_Φ_base_eq_zero i (i := (fibreEquiv n j l).1) ?_
      (fibreEquiv n j l).2)
    rwa [Finsupp.mapDomain_apply_of_injective fibreEmb_injective]

/-- The shrunk fibre restriction is constant on the base field `k(t_0, ..., t_{j-1})`. -/
theorem shrunkFibre_of_mem_baseField (π : P) (h : S.M) (hh : (h : K) ∈ baseField k t j) :
    S.shrunkFibre π h = C (η h) := by
  have hB : baseField k t j ≤ S.M := by
    rw [baseField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    exact S.base_mem ⟨i, hi⟩
  have key : (S.shrunkFibre π).comp (IntermediateField.inclusion hB) =
      (IsScalarTower.toAlgHom k P (MvPowerSeries (Fin (n - j)) P)).comp
        (η.comp (baseField k t j).val) := by
    refine IntermediateField.algHom_ext_of_eq_adjoin k (S := baseField k t j) rfl ?_
    rintro _ ⟨i, hi, rfl⟩
    exact S.shrunkFibre_base π ⟨i, hi⟩
  exact AlgHom.congr_fun key ⟨h, hh⟩

/-- A series that agrees with the fibre variable `X_{j+l}` on the exponents below `p`, shrunk and
divided by `π`, agrees with `X_l` up to order `2`. -/
theorem two_le_order_shrinkFibre_sub (hp : 1 < p) {π : P} (hπ : π ≠ 0) (l : Fin (n - j))
    {F : MvPowerSeries (Fin n) P} (hF : ∀ u : Fin n →₀ ℕ, (∀ i, u i < p ^ 1) →
      coeff u F = coeff u (X (fibreEquiv n j l).1 : MvPowerSeries (Fin n) P)) :
    2 ≤ (π⁻¹ • shrinkFibre n j π F - X l).order := by
  have h0 : ∀ I : Fin (n - j) →₀ ℕ, I.degree ≤ 1 →
      coeff I (π⁻¹ • shrinkFibre n j π F - X l) = 0 := by
    intro I hI
    have hu : ∀ i, Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I i < p ^ 1 := fun i =>
      lt_of_le_of_lt ((mapDomain_fibre_le_degree I i).trans hI) (by rwa [pow_one])
    rw [map_sub, coeff_smul, coeff_shrinkFibre, hF _ hu, coeff_mapDomain_fibre_X, sub_eq_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI with h0 | h1
    · rw [(Finsupp.degree_eq_zero_iff I).1 h0, coeff_zero_X, mul_zero, mul_zero]
    · rw [h1, pow_one, inv_mul_cancel_left₀ hπ]
  have := nat_le_order (f := π⁻¹ • shrinkFibre n j π F - X l) (n := 2) fun d hd =>
    h0 d (by omega)
  exact_mod_cast this

/-- **Fibre hull data** (item F20b, part 1). For `p > 1` and `0 < |π| < 1` every power series
model at level `j` has fibre hull data for `π`: an expansion `ex` with every field of a polydisc
hull over the base field except homogeneity, carried to the shrunk fibre restriction of `Φ` by a
unit polydisc automorphism fixing the origin. -/
theorem exists_fibreHullData (hp : 1 < p) {π : P} (hπ0 : 0 < w π) (hπ1 : w π < 1) :
    Nonempty (S.FibreHullData π) := by
  set v := seminormOfValuation w (RingHom.id P) with hv_def
  have hv : IsNonarchimedean v := isNonarchimedean_seminormOfValuation w
  have hπ : π ≠ 0 := (Valuation.ne_zero_iff w).1 hπ0.ne'
  -- The parameters: `x > 1` with `q x² = 1` and `κ = q x < 1`, for `q = |π|`.
  set q := w π with hq_def
  set x : ℝ≥0 := NNReal.sqrt q⁻¹ with hx_def
  have hx1 : 1 < x := by
    rw [hx_def, ← NNReal.sqrt_one]
    exact NNReal.sqrt_lt_sqrt.2 ((one_lt_inv₀ hπ0).2 hπ1)
  set κ := q * x with hκ
  have hκx : κ * x = 1 := by
    rw [hκ, mul_assoc, hx_def, NNReal.mul_self_sqrt, mul_inv_cancel₀ hπ0.ne']
  have hκ1 : κ < 1 := by
    by_contra hc
    have h1 : 1 * x ≤ κ * x := mul_le_mul_of_nonneg_right (not_lt.1 hc) zero_le
    rw [one_mul, hκx] at h1
    exact absurd hx1 (not_lt.2 h1)
  have hxR : (0 : ℝ) < x := by exact_mod_cast zero_lt_one.trans hx1
  have hr : ∀ _ : Fin (n - j), (0 : ℝ) < (fun _ => (x : ℝ)) 0 := fun _ => hxR
  -- Lifts of the fibre variables from the virtual coordinates.
  choose r hs a ha hsum using fun l : Fin (n - j) =>
    S.isVirtualCoordinates.exists_sum 1 (fibreEquiv n j l).1 x hx1
  obtain ⟨F, hF⟩ : ∃ F : Fin (n - j) → MvPowerSeries (Fin n) P,
      ∀ l, F l = ∑ s, a l s • S.Φ (hs l s) := ⟨_, fun _ => rfl⟩
  have hFc : ∀ l u, w (coeff u (F l)) ≤ x := by
    intro l u
    rw [hF l, map_sum]
    refine w.map_sum_le fun s _ => ?_
    rw [coeff_smul, map_mul]
    exact (mul_le_mul_of_nonneg_left (S.valuation_coeff_Φ_le (hs l s) u) zero_le).trans (ha l s)
  -- `τ_l = π⁻¹ Ψ(F_l) = X_l + e_l`.
  obtain ⟨e, he⟩ : ∃ e : Fin (n - j) → MvPowerSeries (Fin (n - j)) P,
      ∀ l, e l = π⁻¹ • shrinkFibre n j π (F l) - X l := ⟨_, fun _ => rfl⟩
  have hcoeffτ : ∀ l I, coeff I (π⁻¹ • shrinkFibre n j π (F l)) = π⁻¹ *
      (π ^ I.degree * coeff (Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I) (F l)) :=
    fun l I => by rw [coeff_smul, coeff_shrinkFibre]
  have he0 : ∀ l (I : Fin (n - j) →₀ ℕ), I.degree ≤ 1 → coeff I (e l) = 0 := by
    intro l I hI
    have hu : ∀ i, Finsupp.mapDomain (fun l => (fibreEquiv n j l).1) I i < p ^ 1 := fun i =>
      lt_of_le_of_lt ((mapDomain_fibre_le_degree I i).trans hI) (by rwa [pow_one])
    rw [he l, map_sub, hcoeffτ, hF l, hsum l _ hu, coeff_mapDomain_fibre_X, sub_eq_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hI with h0 | h1
    · rw [(Finsupp.degree_eq_zero_iff I).1 h0, coeff_zero_X, mul_zero, mul_zero]
    · rw [h1, pow_one, inv_mul_cancel_left₀ hπ]
  have he2 : ∀ l, 2 ≤ (e l).order := fun l => by
    have := nat_le_order (f := e l) (n := 2) fun d hd => he0 l d (by omega)
    exact_mod_cast this
  have heb : ∀ l (I : Fin (n - j) →₀ ℕ) (d : ℕ), I.degree = d + 2 →
      w (coeff I (e l)) ≤ q ^ (d + 1) * x := by
    intro l I d hd
    have hX : coeff I (X l : MvPowerSeries (Fin (n - j)) P) = 0 := by
      rw [coeff_X, ite_eq_right]
      rintro rfl
      rw [Finsupp.degree_single] at hd
      omega
    rw [he l, map_sub, hX, sub_zero, hcoeffτ, hd, map_mul, map_mul, map_inv₀, map_pow, ← hq_def,
      pow_succ', mul_assoc, inv_mul_cancel_left₀ hπ0.ne']
    exact mul_le_mul_of_nonneg_left (hFc l _) zero_le
  have heterm : ∀ l I, w (coeff I (e l)) * x ^ I.degree ≤ x := by
    intro l I
    by_cases hI : I.degree ≤ 1
    · rw [he0 l I hI, map_zero, zero_mul]
      exact zero_le
    obtain ⟨d, hd⟩ : ∃ d, I.degree = d + 2 := ⟨I.degree - 2, by omega⟩
    calc w (coeff I (e l)) * x ^ I.degree ≤ q ^ (d + 1) * x * x ^ I.degree :=
          mul_le_mul_of_nonneg_right (heb l I d hd) zero_le
      _ = κ ^ (d + 1) * (x * x) := by rw [hd, hκ]; ring
      _ ≤ κ * (x * x) :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hκ1.le (by omega)) zero_le
      _ = x := by rw [← mul_assoc, hκx, one_mul]
  have he1 : ∀ l I, w (coeff I (e l)) ≤ 1 := by
    intro l I
    by_cases hI : I.degree ≤ 1
    · rw [he0 l I hI, map_zero]
      exact zero_le
    obtain ⟨d, hd⟩ : ∃ d, I.degree = d + 2 := ⟨I.degree - 2, by omega⟩
    calc w (coeff I (e l)) ≤ q ^ (d + 1) * x := heb l I d hd
      _ = q ^ d * κ := by rw [hκ]; ring
      _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le hπ1.le) hκ1.le
      _ = 1 := one_mul 1
  -- The inverse `σ` of `X + e` on the polydisc of radius `x`.
  have hbe : ∀ l, IsGaussBounded v (fun _ => (x : ℝ)) (e l) := fun l =>
    ⟨x, fun I => by rw [gaussTerm_const_radius]; exact_mod_cast heterm l I⟩
  have hle : ∀ l, gaussNorm v (fun _ => (x : ℝ)) (e l) ≤ (fun _ => (x : ℝ)) l := fun l =>
    gaussNorm_le_of_forall_le hxR.le fun I => by
      rw [gaussTerm_const_radius]; exact_mod_cast heterm l I
  have hσ := gaussNorm_inverse_le hv hr he2 hbe hle
  have hsσ : HasSubst (inverse e) := hasSubst_inverse he2
  have hsc : HasSubst fun l => X l + e l :=
    hasSubst_of_constantCoeff_zero (constantCoeff_X_add he2)
  -- The expansion.
  obtain ⟨ex, hex⟩ : ∃ ex : S.M →ₐ[k] MvPowerSeries (Fin (n - j)) P,
      ∀ h, ex h = subst (inverse e) (S.shrunkFibre π h) :=
    ⟨((substAlgHom hsσ).restrictScalars k).comp (S.shrunkFibre π), fun h => by simp⟩
  obtain ⟨g, hg⟩ : ∃ g : S.M → MvPowerSeries (Fin (n - j)) P,
      ∀ h, g h = S.shrunkFibre π h - C (η h) := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ h, constantCoeff (g h) = 0 := fun h => by
    rw [hg, map_sub, constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_shrunkFibre,
      Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, S.constantCoeff_Φ,
      map_zero, pow_zero, one_mul, sub_self]
  have hgterm : ∀ h I, w (coeff I (g h)) * x ^ I.degree ≤ κ * w (η h) := by
    intro h I
    by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, hg0, map_zero, zero_mul]
      exact zero_le
    have hd : I.degree ≠ 0 := fun h0 => hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    rw [hg, map_sub, coeff_C, ite_eq_right hI, sub_zero, coeff_shrunkFibre, map_mul, map_pow,
      ← hq_def]
    calc q ^ I.degree * w (coeff _ (S.Φ h)) * x ^ I.degree ≤
          q ^ I.degree * w (η h) * x ^ I.degree := by
          gcongr
          exact S.valuation_coeff_Φ_le h _
      _ = κ ^ I.degree * w (η h) := by rw [hκ]; ring
      _ ≤ κ * w (η h) := mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hκ1.le hd) zero_le
  have hbg : ∀ h, IsGaussBounded v (fun _ => (x : ℝ)) (g h) := fun h =>
    ⟨κ * w (η h), fun I => by rw [gaussTerm_const_radius]; exact_mod_cast hgterm h I⟩
  have hgn : ∀ h, gaussNorm v (fun _ => (x : ℝ)) (g h) ≤ κ * w (η h) := fun h =>
    gaussNorm_le_of_forall_le (by positivity) fun I => by
      rw [gaussTerm_const_radius]; exact_mod_cast hgterm h I
  have hexg : ∀ h, ex h = C (η h) + subst (inverse e) (g h) := fun h => by
    have h1 := map_sub (substAlgHom hsσ) (S.shrunkFibre π h) (C (η h))
    rw [substAlgHom_apply, substAlgHom_apply, substAlgHom_apply, subst_C] at h1
    rw [hex, hg, h1]
    abel
  have hsterm : ∀ h I, w (coeff I (subst (inverse e) (g h))) * x ^ I.degree ≤ κ * w (η h) := by
    intro h I
    have h1 := (gaussTerm_subst_le hv hr hsσ (fun i => (hσ i).1) (fun i => (hσ i).2) (hbg h)
      I).trans (hgn h)
    rw [gaussTerm_const_radius] at h1
    exact_mod_cast h1
  refine ⟨{
    ex := ex
    isUnitRestricted := ?_
    constantCoeff_ex := ?_
    κ := κ
    κ_lt_one := hκ1
    valuation_coeff_le := ?_
    valuation_coeff_le_pi := ?_
    ex_of_mem := ?_
    X_mem_span := ?_
    c := fun l => X l + e l
    isUnitPolydiscAutomorphism := ?_
    constantCoeff_c := ?_
    subst_c := ?_
    ρ := x
    one_lt_ρ := hx1
    valuation_coeff_mul_le := ?_
    valuation_coeff_le_of_two_le := ?_
    exists_sum_ex := ?_ }⟩
  · -- The coefficients tend to `0`.
    intro h
    have hb : IsGaussBounded v (fun _ => (x : ℝ)) (ex h) := by
      rw [hexg]
      refine IsGaussBounded.add hv hr ⟨w (η h), fun I => ?_⟩
        (IsGaussBounded.subst hv hr hsσ (fun i => (hσ i).1) (fun i => (hσ i).2) (hbg h))
      rw [gaussTerm_const_radius, coeff_C]
      split_ifs with hI
      · simp [hI]
      · simp
    have h2 : IsGaussRestricted v (fun _ : Fin (n - j) => (x : ℝ)⁻¹ * x) (ex h) :=
      hb.isGaussRestricted_mul_radius (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hx1))
    rwa [show (fun _ : Fin (n - j) => (x : ℝ)⁻¹ * x) = 1 from
      funext fun _ => inv_mul_cancel₀ hxR.ne'] at h2
  · -- The constant terms.
    intro h
    rw [hexg, map_add, constantCoeff_C,
      constantCoeff_subst_eq_zero hsσ (constantCoeff_inverse he2) (hg0 h), add_zero]
  · -- The nonconstant coefficients.
    intro h u hu
    rw [hexg, map_add, coeff_C, ite_eq_right hu, zero_add]
    exact (le_mul_of_one_le_right zero_le (one_le_pow₀ hx1.le)).trans (hsterm h u)
  · -- The nonconstant coefficients are at most `|π| |η(h)|`, since `x ≤ x^|u|` and `κ = q x`.
    intro h u hu
    have hd : u.degree ≠ 0 := fun h0 => hu ((Finsupp.degree_eq_zero_iff u).1 h0)
    have h1 : w (coeff u (ex h)) * x ≤ q * w (η h) * x :=
      calc w (coeff u (ex h)) * x ≤ w (coeff u (ex h)) * x ^ u.degree :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hx1.le hd) zero_le
        _ ≤ κ * w (η h) := by
            rw [hexg, map_add, coeff_C, ite_eq_right hu, zero_add]
            exact hsterm h u
        _ = q * w (η h) * x := by rw [hκ]; ring
    exact le_of_mul_le_mul_right h1 (zero_lt_one.trans hx1)
  · -- The base field.
    intro h hh
    rw [hex, S.shrunkFibre_of_mem_baseField π h hh, subst_C]
  · -- The variables lie in the span.
    intro l
    have h1 : X l + e l = π⁻¹ • ∑ s, a l s • S.shrunkFibre π (hs l s) := by
      rw [he l, add_sub_cancel, hF l, map_sum]
      simp only [map_smul, shrunkFibre_apply]
    have h2 : (X l : MvPowerSeries (Fin (n - j)) P) = π⁻¹ • ∑ s, a l s • ex (hs l s) := by
      rw [← subst_inverse he2 l, h1, ← substAlgHom_apply hsσ, map_smul, map_sum]
      simp only [map_smul, substAlgHom_apply, hex]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨hs l s, rfl⟩))
  · -- The automorphism.
    refine ⟨fun l I => ?_, fun l => ?_, ?_⟩
    · rw [map_add]
      refine (w.map_add _ _).trans (max_le ?_ (he1 l I))
      rw [coeff_X]
      split_ifs <;> simp
    · rw [constantCoeff_X_add he2 l, map_zero]
      exact zero_lt_one
    · have hM : Matrix.of (fun a b : Fin (n - j) =>
          coeff (Finsupp.single b 1) (X a + e a : MvPowerSeries (Fin (n - j)) P)) = 1 := by
        ext a b
        rw [Matrix.of_apply, map_add, he0 a _ (by simp), add_zero, coeff_X, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          simp
        · rw [ite_eq_right fun h => hab ((Finsupp.single_left_inj one_ne_zero).1 h).symm,
            ite_eq_right hab]
      rw [hM, Matrix.det_one, map_one]
  · exact constantCoeff_X_add he2
  · intro h
    rw [hex, subst_comp_subst_apply hsσ hsc,
      show (fun s => subst (fun l => X l + e l) (inverse e s)) =
        (X : Fin (n - j) → MvPowerSeries (Fin (n - j)) P) from funext (subst_inverse_left he2)]
    exact congrFun subst_self _
  · -- The bound on the polydisc of radius `x`.
    intro h u
    by_cases hu : u = 0
    · rw [hu, coeff_zero_eq_constantCoeff_apply, hexg, map_add, constantCoeff_C,
        constantCoeff_subst_eq_zero hsσ (constantCoeff_inverse he2) (hg0 h), add_zero,
        (Finsupp.degree_eq_zero_iff _).2 rfl, pow_zero, mul_one]
    · rw [hexg, map_add, coeff_C, ite_eq_right hu, zero_add]
      exact (hsterm h u).trans (mul_le_of_le_one_left zero_le hκ1.le)
  · -- The coefficients of degree at least `2`, since `q x² = 1`.
    intro h u hu
    have hxx : x * x * q = 1 := by
      rw [hx_def, NNReal.mul_self_sqrt, inv_mul_cancel₀ hπ0.ne']
    have h1 : w (coeff u (ex h)) * x ^ u.degree ≤ κ * w (η h) := by
      rw [hexg, map_add, coeff_C, ite_eq_right (fun h0 => by simp [h0] at hu), zero_add]
      exact hsterm h u
    calc w (coeff u (ex h)) = w (coeff u (ex h)) * (x * x) * q := by rw [mul_assoc, hxx, mul_one]
      _ ≤ w (coeff u (ex h)) * x ^ u.degree * q := by
          gcongr
          rw [← pow_two]
          exact pow_le_pow_right₀ hx1.le hu
      _ ≤ κ * w (η h) * q := mul_le_mul_of_nonneg_right h1 zero_le
      _ = κ * w π * w (η h) := by rw [hq_def]; ring
  · -- The variables up to order `2`.
    intro c hc l
    obtain ⟨r', hs', a', ha', hsum'⟩ :=
      S.isVirtualCoordinates.exists_sum 1 (fibreEquiv n j l).1 c hc
    refine ⟨r', fun s => π⁻¹ * a' s, hs', fun s => ?_, ?_⟩
    · rw [map_mul, map_inv₀, ← hq_def, mul_mul_mul_comm, inv_mul_cancel₀ hπ0.ne', one_mul]
      exact ha' s
    · have hG := two_le_order_shrinkFibre_sub hp hπ l hsum'
      have e1 : ∑ s, (π⁻¹ * a' s) • ex (hs' s) =
          subst (inverse e) (π⁻¹ • shrinkFibre n j π (∑ s, a' s • S.Φ (hs' s))) := by
        rw [← substAlgHom_apply hsσ]
        simp only [map_smul, map_sum, Finset.smul_sum, substAlgHom_apply, hex, shrunkFibre_apply,
          smul_smul]
      rw [e1, ← add_sub_cancel (X l) (π⁻¹ • shrinkFibre n j π (∑ s, a' s • S.Φ (hs' s))),
        ← substAlgHom_apply hsσ, map_add, substAlgHom_apply, substAlgHom_apply, subst_X hsσ,
        add_sub_right_comm]
      exact (le_min (two_le_order_inverse_sub_X he2 l)
        (two_le_order_subst (constantCoeff_inverse he2) hG)).trans (min_order_le_add (R := P))

end PowerSeriesModel

end FibreHull

end Model

end Singularity
