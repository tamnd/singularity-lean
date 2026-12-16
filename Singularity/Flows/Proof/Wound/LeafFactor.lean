/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafTower

/-!
# The formal part of leaf discs

Part of item F41 of the plan for Statement F (issue #1434, Handbook Section 19.3). The `factor`
clause of a leaf disc (`Singularity.Model.IsLeafDisc`) asks that every integral solution `(a, f)`
of `W(a) = U(f)` be `(u(θ), A(θ))` for an integral `θ`. Everything except the integrality of `θ`
is formal when `W` is injective on series without constant terms and `A` has a nonzero linear
coefficient: `θ` is `B(f)` for the compositional inverse `B` of `A`, and then `W(u(θ)) = U(A(θ))`
forces `a = u(θ)`.

The Artin-Schreier substitution is injective in this sense: if `a^p - c a = b^p - c b` with
`c ≠ 0`, `p ≥ 2` and no constant terms, then `(a - b)(S - c) = 0` for a series `S` without
constant term, and `S - c` is a unit.

## Main results

* `Singularity.Polydisc.eq_of_pow_sub_C_mul_eq`: formal uniqueness of Artin-Schreier solutions.
* `Singularity.Polydisc.IsFormallyInjective`, and
  `Singularity.Polydisc.isFormallyInjective_artinSchreierSubst`.
* `Singularity.Polydisc.eq_of_subst_eq_subst`: `A(θ) = A(θ')` forces `θ = θ'`, so the `θ` of a
  leaf disc is unique.
* `Singularity.Model.IsLeafDisc.of_integral`: a leaf disc from the formal data and the integrality
  of `θ`.
* `Singularity.Model.IsArtinSchreierLeaf.of_integral`: the same for Artin-Schreier leaves.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

section ArtinSchreier

variable {Q σ : Type*} [Field Q]

/-- **Formal uniqueness of Artin-Schreier solutions.** If `a^p - c a = b^p - c b` for series `a`
and `b` without constant terms, with `c ≠ 0` and `p ≥ 2`, then `a = b`. No characteristic is
needed: `a^p - b^p = S (a - b)` for a series `S` without constant term, and `S - c` is a unit. -/
theorem eq_of_pow_sub_C_mul_eq {p : ℕ} (hp : 2 ≤ p) {c : Q} (hc : c ≠ 0)
    {a b : MvPowerSeries σ Q} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (h : a ^ p - C c * a = b ^ p - C c * b) : a = b := by
  have hS : constantCoeff (∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i)) = 0 := by
    simp only [map_sum, map_mul, map_pow, ha, hb]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact mul_eq_zero_of_right _ (zero_pow (by omega))
    · exact mul_eq_zero_of_left (zero_pow hi.ne') _
  have hu : IsUnit (∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i) - C c) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, hS, constantCoeff_C, zero_sub,
      isUnit_iff_ne_zero, neg_ne_zero]
    exact hc
  have hm : (∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i) - C c) * (a - b) = 0 := by
    linear_combination geom_sum₂_mul a b p + h
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 hm)

end ArtinSchreier

section Injective

variable {P : Type u} [Field P] {j : ℕ}

/-- `W` is injective on families of series without constant terms, after any embedding of `P` into
a field `Q` and in any number of variables.

Not vacuous: the identity family `X` is formally injective, since `X(a) = a`, while the zero
family is not when `j ≥ 1`, since `0(a) = 0(0)` for every `a`. -/
def IsFormallyInjective (W : Fin j → MvPowerSeries (Fin j) P) : Prop :=
  ∀ (Q : Type u) [Field Q] (i : P →+* Q) (m' : ℕ) (a b : Fin j → MvPowerSeries (Fin m') Q),
    (∀ m, constantCoeff (a m) = 0) → (∀ m, constantCoeff (b m) = 0) →
    (∀ m, subst a (MvPowerSeries.map i (W m)) = subst b (MvPowerSeries.map i (W m))) → a = b

/-- Substitution into the Artin-Schreier substitution. -/
theorem subst_map_artinSchreierSubst {Q τ : Type*} [Field Q] (i : P →+* Q) (p : ℕ) (a₀ : Fin j)
    (π : P) {a : Fin j → MvPowerSeries τ Q} (ha : HasSubst a) (m : Fin j) :
    subst a (MvPowerSeries.map i (artinSchreierSubst p a₀ π m)) =
      if m = a₀ then a m ^ p - C (i π ^ (p - 1)) * a m else a m := by
  unfold artinSchreierSubst
  split_ifs <;> simp [subst_sub ha, subst_mul ha, subst_pow ha, subst_X ha, map_C]

/-- The Artin-Schreier substitution with `π ≠ 0` is formally injective. -/
theorem isFormallyInjective_artinSchreierSubst {p : ℕ} (hp : 2 ≤ p) {π : P} (hπ : π ≠ 0)
    (a₀ : Fin j) : IsFormallyInjective (artinSchreierSubst p a₀ π) := by
  intro Q _ i m' a b ha hb h
  funext m
  have hm := h m
  rw [subst_map_artinSchreierSubst i p a₀ π (hasSubst_of_constantCoeff_zero ha),
    subst_map_artinSchreierSubst i p a₀ π (hasSubst_of_constantCoeff_zero hb)] at hm
  split_ifs at hm with h₀
  · exact eq_of_pow_sub_C_mul_eq hp (pow_ne_zero _ ((map_ne_zero i).2 hπ)) (ha m) (hb m) hm
  · exact hm

end Injective

section Inverse

variable {Q τ : Type*} [Field Q]

/-- A series `A` without constant term and with a nonzero linear coefficient is injective under
substitution: `A(θ) = A(θ')` forces `θ = θ'`, by composing with the compositional inverse. -/
theorem eq_of_subst_eq_subst {A : PowerSeries Q} (hA0 : PowerSeries.constantCoeff A = 0)
    (hA1 : PowerSeries.coeff 1 A ≠ 0) {θ θ' : MvPowerSeries τ Q} (hθ : constantCoeff θ = 0)
    (hθ' : constantCoeff θ' = 0) (h : PowerSeries.subst θ A = PowerSeries.subst θ' A) :
    θ = θ' := by
  have hu : IsUnit (PowerSeries.coeff 1 A) := isUnit_iff_ne_zero.2 hA1
  have hB := PowerSeries.HasSubst.substInvOfIsUnit A hu
  have hA := PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  have key : ∀ t : MvPowerSeries τ Q, constantCoeff t = 0 →
      PowerSeries.subst (PowerSeries.subst t A) (A.substInvOfIsUnit hu) = t := fun t ht => by
    rw [← PowerSeries.subst_comp_subst_apply hA (PowerSeries.HasSubst.of_constantCoeff_zero ht),
      PowerSeries.subst_substInvOfIsUnit_left A hA0 hu,
      PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero ht)]
  rw [← key θ hθ, h, key θ' hθ']

end Inverse

end Polydisc

namespace Model

open Polydisc

section Factor

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}
  {W : Fin j → MvPowerSeries (Fin j) P} {U u : Fin j → PowerSeries P} {A : PowerSeries P}

/-- **Leaf discs from integrality.** If `W` is formally injective, the formal clauses of a leaf
disc hold, and every `θ` with `A(θ) = f` and `u(θ) = a` for an integral solution `(a, f)` of
`W(a) = U(f)` is integral, then `(u, A)` is a leaf disc. The `θ` is `B(f)` for the compositional
inverse `B` of `A`, and `u(θ) = a` because `W(u(θ)) = U(A(θ)) = U(f) = W(a)`. -/
theorem IsLeafDisc.of_integral (hW : IsFormallyInjective W)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m))
    (hA : PowerSeries.constantCoeff A = 0 ∧ HasIntegralCoeffs w A)
    (hunit : ∃ e, w (PowerSeries.coeff e A) = 1) (h1 : PowerSeries.coeff 1 A ≠ 0)
    (hsub : ∀ m, subst u (W m) = PowerSeries.subst A (U m))
    (hθ : ∀ (Q : Type u) [Field Q] (w' : Valuation Q ℝ≥0) (i : P →+* Q), (∀ x, w' (i x) = w x) →
      ∀ (m' : ℕ) (a : Fin j → MvPowerSeries (Fin m') Q) (f θ : MvPowerSeries (Fin m') Q),
      (∀ m, constantCoeff (a m) = 0 ∧ HasIntegralCoeffs w' (a m)) →
      constantCoeff f = 0 → HasIntegralCoeffs w' f →
      (∀ m, subst a (MvPowerSeries.map i (W m)) = PowerSeries.subst f (PowerSeries.map i (U m))) →
      constantCoeff θ = 0 → PowerSeries.subst θ (PowerSeries.map i A) = f →
      (∀ m, a m = PowerSeries.subst θ (PowerSeries.map i (u m))) → HasIntegralCoeffs w' θ) :
    IsLeafDisc w W U u A := by
  refine ⟨hu, hA, hunit, h1, hsub, ?_⟩
  intro Q _ w' i hi m' a f ha hf0 hfi hWU
  set A' := PowerSeries.map i A
  have hA0 : PowerSeries.constantCoeff A' = 0 := by
    simp [A', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hA.1]
  have hA1 : IsUnit (PowerSeries.coeff 1 A') := by
    rw [isUnit_iff_ne_zero, PowerSeries.coeff_map]
    exact (map_ne_zero i).2 h1
  have hfs := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  set θ := PowerSeries.subst f (A'.substInvOfIsUnit hA1)
  have hθ0 : constantCoeff θ = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hf0 _ (PowerSeries.constantCoeff_substInvOfIsUnit _ _)
  have hθs := PowerSeries.HasSubst.of_constantCoeff_zero hθ0
  have hθA : PowerSeries.subst θ A' = f := by
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit _ hA1) hfs,
      PowerSeries.subst_substInvOfIsUnit_right A' hA0 hA1, PowerSeries.subst_X hfs]
  have hu' : ∀ m, PowerSeries.constantCoeff (PowerSeries.map i (u m)) = 0 := fun m => by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, (hu m).1]
  have hus : HasSubst fun m => PowerSeries.map i (u m) := hasSubst_of_constantCoeff_zero hu'
  have hau : a = fun m => PowerSeries.subst θ (PowerSeries.map i (u m)) := by
    refine hW Q i m' a _ (fun m => (ha m).1)
      (fun m => PowerSeries.constantCoeff_subst_eq_zero hθ0 _ (hu' m)) fun m => ?_
    have h₁ : MvPowerSeries.map i (subst u (W m)) =
        subst (fun m => PowerSeries.map i (u m)) (MvPowerSeries.map i (W m)) :=
      map_subst (hasSubst_of_constantCoeff_zero fun m => (hu m).1) _
    have h₂ := subst_comp_subst_apply hus hθs.const (MvPowerSeries.map i (W m))
    have h₃ : PowerSeries.subst A' (PowerSeries.map i (U m)) =
        MvPowerSeries.map i (subst u (W m)) := by
      rw [hsub m]
      exact (PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hA.1) (U m)).symm
    rw [hWU m, ← hθA, ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' hA0) hθs, h₃, h₁]
    exact h₂
  refine ⟨θ, hθ0, hθ Q w' i hi m' a f θ ha hf0 hfi hWU hθ0 hθA (fun m => congrFun hau m), hθA,
    fun m => congrFun hau m⟩

/-- **Artin-Schreier leaves from integrality.** With `π ≠ 0` and `p ≥ 2`, an integral solution
`(e, y)` of `y^p - π^(p-1) y = H(e)` without constant terms, with a coefficient of `e` of absolute
value `1` and a nonzero linear coefficient, is an Artin-Schreier leaf as soon as every `θ` with
`e(θ) = f` and `y(θ) = g`, for an integral solution `(f, g)`, is integral. -/
theorem IsArtinSchreierLeaf.of_integral {p : ℕ} (hp : 2 ≤ p) {π : P} (hπ : π ≠ 0)
    {H e y : PowerSeries P} (he : PowerSeries.constantCoeff e = 0 ∧ HasIntegralCoeffs w e)
    (hy : PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y)
    (hunit : ∃ n, w (PowerSeries.coeff n e) = 1) (h1 : PowerSeries.coeff 1 e ≠ 0)
    (hsol : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = PowerSeries.subst e H)
    (hθ : ∀ (Q : Type u) [Field Q] (w' : Valuation Q ℝ≥0) (i : P →+* Q), (∀ x, w' (i x) = w x) →
      ∀ (m' : ℕ) (f g θ : MvPowerSeries (Fin m') Q), constantCoeff f = 0 →
      HasIntegralCoeffs w' f → constantCoeff g = 0 → HasIntegralCoeffs w' g →
      g ^ p - C (i π ^ (p - 1)) * g = PowerSeries.subst f (PowerSeries.map i H) →
      constantCoeff θ = 0 → PowerSeries.subst θ (PowerSeries.map i e) = f →
      g = PowerSeries.subst θ (PowerSeries.map i y) → HasIntegralCoeffs w' θ) :
    IsArtinSchreierLeaf w p π H e y := by
  have hs : HasSubst ![e, y] := hasSubst_of_constantCoeff_zero fun m => by
    fin_cases m
    exacts [he.1, hy.1]
  refine IsLeafDisc.of_integral (isFormallyInjective_artinSchreierSubst hp hπ 1)
    (fun m => by fin_cases m; exacts [he, hy]) he hunit h1 (fun m => ?_) ?_
  · have h := subst_map_artinSchreierSubst (RingHom.id P) p 1 π hs m
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at h
    rw [h]
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact (PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' he.1)).symm
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
      exact hsol
  · intro Q _ w' i hi m' a f θ ha hf0 hfi hWU hθ0 hθA hau
    have h₀ := hWU 1
    rw [subst_map_artinSchreierSubst i p 1 π (hasSubst_of_constantCoeff_zero fun m => (ha m).1)]
      at h₀
    simp only [↓reduceIte] at h₀
    exact hθ Q w' i hi m' f (a 1) θ hf0 hfi (ha 1).1 (ha 1).2 h₀ hθ0 hθA (hau 1)

end Factor

end Model

end Singularity
