/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Subring
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Singularity.Charts.Letter.Additive.KPoints

/-!
# Specializing algebraically independent elements to points over an infinite field

Block B3.3 of round R1 of Statement C (issue #1435), step (8) of the proof of the existence of
additive covers. Let `k` be an infinite field, `K` a field over `k` and `κ` a perfect field of
characteristic `p` over `K`, and let `y` be a family of elements of `κ` algebraically independent
over `K`. Given finitely many elements `x a` of `κ`, each with a `p`-power in `K(y)`, there is a
subring `R` of `κ` and a ring homomorphism `φ : R → κ` that fixes `K`, sends `y` to a point `y'`
with coordinates in `k`, is defined at every `x a`, and every element of `R` has a `p`-power in
`K(y)`.

Write each `x a ^ p ^ j` as `A a (y) / B a (y)` with `B a (y) ≠ 0`, and let `S` be the product of
the `B a`. A point `y'` over `k` with `S (y') ≠ 0` exists since `k` is infinite. Evaluation at `y`
embeds the localization of `K[σ]` away from `S` into `κ`, since `y` is algebraically independent;
call its image `D`. Evaluation at `y'` is a ring homomorphism `ψ` on `D`. The elements of `κ` with
a `p`-power in `D` form a subring `R`, the inclusion of `D` into `R` is `p`-radical, and `ψ`
extends to `R` since `κ` is perfect.

## Main results

* `Letter.pRadicalSubring`: the elements with a `p`-power in a given subring.
* `Letter.exists_subring_specialization`: the specialization.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open MvPolynomial

section PRadical

variable {κ : Type*} [CommRing κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- The elements of `κ` some `p ^ n`-th power of which lies in the subring `D`. -/
def pRadicalSubring (D : Subring κ) : Subring κ where
  carrier := {z | ∃ n : ℕ, z ^ p ^ n ∈ D}
  mul_mem' := by
    rintro z w ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [mul_pow, pow_add, pow_mul, mul_comm (p ^ n), pow_mul]
    exact D.mul_mem (D.pow_mem hn _) (D.pow_mem hm _)
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro z w ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [add_pow_char_pow, pow_add, pow_mul, mul_comm (p ^ n), pow_mul]
    exact D.add_mem (D.pow_mem hn _) (D.pow_mem hm _)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro z ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [neg_pow]
    exact D.mul_mem (D.pow_mem (D.neg_mem D.one_mem) _) hn

theorem mem_pRadicalSubring {D : Subring κ} {z : κ} :
    z ∈ pRadicalSubring p D ↔ ∃ n : ℕ, z ^ p ^ n ∈ D :=
  Iff.rfl

theorem le_pRadicalSubring (D : Subring κ) : D ≤ pRadicalSubring p D :=
  fun z hz => ⟨0, by simpa using hz⟩

instance isPRadical_inclusion_pRadicalSubring (D : Subring κ) :
    IsPRadical (Subring.inclusion (le_pRadicalSubring p D)) p where
  pow_mem' z := by
    obtain ⟨n, hn⟩ := z.2
    exact ⟨n, ⟨_, hn⟩, Subtype.ext rfl⟩
  ker_le' := by
    rw [(RingHom.injective_iff_ker_eq_bot (Subring.inclusion (le_pRadicalSubring p D))).1
      (Subring.inclusion_injective (le_pRadicalSubring p D))]
    exact bot_le

end PRadical

/-- An element of `K(y)` is a quotient of two values at `y` with nonzero denominator. -/
theorem exists_aeval_div_of_mem_adjoin {K κ σ : Type*} [Field K] [Field κ] [Algebra K κ]
    {y : σ → κ} {z : κ} (hz : z ∈ IntermediateField.adjoin K (Set.range y)) :
    ∃ A B : MvPolynomial σ K, aeval y B ≠ 0 ∧ z = aeval y A / aeval y B := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff K y z).1 hz
  by_cases hs : aeval y s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

/-- **Specialization to a point over an infinite field.** Let `y` be a family of elements of a
perfect field `κ` of characteristic `p`, algebraically independent over `K`, and let each `x a`
have a `p`-power in `K(y)`. Some ring homomorphism `φ` on a subring `R` of `κ` fixes `K`, sends `y`
to a point `y'` with coordinates in `k`, is defined at each `x a`, every element of `R` has a
`p`-power in `K(y)`, and every value of `φ` has a `p`-power in `K`, since the values of `ψ` on `D`
lie in the image of `K` and `φ (r) ^ p ^ j = ψ (r ^ p ^ j)`. -/
theorem exists_subring_specialization {k K κ σ I : Type*} [Field k] [Infinite k] [Field K]
    [Field κ] [Algebra k K] [Algebra K κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    [Finite I] (y : σ → κ) (hy : AlgebraicIndependent K y) (x : I → κ)
    (hx : ∀ a, ∃ j, x a ^ p ^ j ∈ IntermediateField.adjoin K (Set.range y)) :
    ∃ (R : Subring κ) (φ : R →+* κ) (y' : σ → k),
      (∀ c : K, ∃ hc : algebraMap K κ c ∈ R, φ ⟨_, hc⟩ = algebraMap K κ c) ∧
      (∀ i, ∃ hi : y i ∈ R, φ ⟨_, hi⟩ = algebraMap K κ (algebraMap k K (y' i))) ∧
      (∀ a, x a ∈ R) ∧
      (∀ r : R, ∃ j, (r : κ) ^ p ^ j ∈ IntermediateField.adjoin K (Set.range y)) ∧
      ∀ r : R, ∃ j, φ r ^ p ^ j ∈ Set.range (algebraMap K κ) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  choose j hj using hx
  choose A B hB hAB using fun a => exists_aeval_div_of_mem_adjoin (hj a)
  set S : MvPolynomial σ K := ∏ a, B a
  have hSy : aeval y S ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hB a
  have hS0 : S ≠ 0 := fun h => hSy (by rw [h, map_zero])
  obtain ⟨y', hy'⟩ := exists_eval_algebraMap_ne_zero (k := k) {()} (fun _ => S)
    (fun _ _ => hS0)
  replace hy' := hy' () (Finset.mem_singleton_self _)
  set z : σ → K := fun i => algebraMap k K (y' i)
  -- evaluation at `y` and at `y'` on the localization away from `S`
  set e : MvPolynomial σ K →+* κ := (aeval y).toRingHom
  set f : MvPolynomial σ K →+* κ := (algebraMap K κ).comp (eval z)
  have he : IsUnit (e S) := hSy.isUnit
  have hf : IsUnit (f S) := ((algebraMap K κ).injective.ne_iff' (map_zero _)).2 hy' |>.isUnit
  set ι := IsLocalization.Away.lift (S := Localization.Away S) S he
  set ψ₀ := IsLocalization.Away.lift (S := Localization.Away S) S hf
  have hι : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ?_
    have hinj : Function.Injective (algebraMap (MvPolynomial σ K) (Localization.Away S)) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hS0)
    exact hinj.eq_iff.trans hy.eq_iff.symm
  set D : Subring κ := ι.range
  let ιD : Localization.Away S ≃+* D :=
    RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b h => hι (congrArg Subtype.val h),
      ι.rangeRestrict_surjective⟩
  let ψ : D →+* κ := ψ₀.comp ιD.symm.toRingHom
  have hψ : ∀ P : MvPolynomial σ K, ∀ h : e P ∈ D, ψ ⟨_, h⟩ = f P := by
    intro P h
    have : (⟨e P, h⟩ : D) = ιD (algebraMap _ _ P) :=
      Subtype.ext (IsLocalization.lift_eq _ P).symm
    simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this,
      RingEquiv.symm_apply_apply]
    exact IsLocalization.lift_eq _ P
  have heD : ∀ P, e P ∈ D := fun P => ⟨algebraMap _ _ P, IsLocalization.lift_eq _ P⟩
  have hinvD : (e S)⁻¹ ∈ D := by
    refine ⟨IsLocalization.Away.invSelf S, ?_⟩
    refine (eq_inv_of_mul_eq_one_left ?_)
    have h1 : ι (algebraMap _ (Localization.Away S) S) = e S := IsLocalization.lift_eq _ S
    rw [← h1, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  set R := pRadicalSubring p D
  let φ : R →+* κ := PerfectRing.lift (Subring.inclusion (le_pRadicalSubring p D)) ψ p
  have hφ : ∀ P, ∃ h : e P ∈ R, φ ⟨_, h⟩ = f P := by
    intro P
    refine ⟨le_pRadicalSubring p D (heD P), ?_⟩
    rw [← hψ P (heD P)]
    exact PerfectRing.lift_comp_apply _ ψ p ⟨_, heD P⟩
  refine ⟨R, φ, y', fun c => ?_, fun i => ?_, fun a => ?_, fun r => ?_, fun r => ?_⟩
  · obtain ⟨h, h'⟩ := hφ (C c)
    have hc : e (C c) = algebraMap K κ c := aeval_C y c
    refine ⟨hc ▸ h, ?_⟩
    convert h' using 2
    · exact Subtype.ext hc.symm
    · simp [f]
  · obtain ⟨h, h'⟩ := hφ (X i)
    have hi : e (X i) = y i := aeval_X y i
    refine ⟨hi ▸ h, ?_⟩
    convert h' using 2
    · exact Subtype.ext hi.symm
    · simp [f, z]
  · refine ⟨j a, ?_⟩
    have hsplit : e S = e (B a) * e (∏ b ∈ Finset.univ.erase a, B b) := by
      rw [← map_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have hBinv : (e (B a))⁻¹ = (e S)⁻¹ * e (∏ b ∈ Finset.univ.erase a, B b) := by
      have hr : e (∏ b ∈ Finset.univ.erase a, B b) ≠ 0 := by
        intro h0
        exact hSy (by rw [show aeval y S = e S from rfl, hsplit, h0, mul_zero])
      rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ hr, mul_one]
    rw [hAB a, div_eq_mul_inv]
    change e (A a) * (e (B a))⁻¹ ∈ D
    rw [hBinv]
    exact D.mul_mem (heD _) (D.mul_mem hinvD (heD _))
  · obtain ⟨n, w, hw⟩ := r.2
    refine ⟨n, ?_⟩
    rw [← hw]
    obtain ⟨⟨P, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers S) w
    have hs0 : e s ≠ 0 := by
      obtain ⟨m, hm⟩ := s.2
      rw [← hm, map_pow]
      exact pow_ne_zero _ hSy
    refine (IntermediateField.mem_adjoin_range_iff K y _).2 ⟨P, s, ?_⟩
    change _ = e P / e s
    rw [eq_div_iff hs0, mul_comm]
    exact ((IsLocalization.lift_mk'_spec _ _ _ _).1 rfl).symm
  · obtain ⟨n, w, hw⟩ := r.2
    refine ⟨n, ?_⟩
    have hrD : (r : κ) ^ p ^ n ∈ D := ⟨w, hw⟩
    have h1 : φ r ^ p ^ n = ψ ⟨_, hrD⟩ := by
      rw [← map_pow]
      have hr : r ^ p ^ n = Subring.inclusion (le_pRadicalSubring p D) ⟨_, hrD⟩ :=
        Subtype.ext (by simp)
      rw [hr]
      exact PerfectRing.lift_comp_apply _ ψ p _
    have h2 : ψ ⟨_, hrD⟩ = ψ₀ w := by
      have hw' : ιD.symm ⟨_, hrD⟩ = w := ιD.symm_apply_eq.2 (Subtype.ext hw.symm)
      simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hw']
    rw [h1, h2]
    obtain ⟨⟨P, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers S) w
    have hs0 : eval z (s : MvPolynomial σ K) ≠ 0 := by
      obtain ⟨m, hm⟩ := s.2
      rw [← hm, map_pow]
      exact pow_ne_zero _ hy'
    refine ⟨eval z P / eval z s, ((IsLocalization.lift_mk'_spec _ _ _ _).2 ?_).symm⟩
    simp only [f, RingHom.comp_apply]
    rw [← map_mul, mul_div_assoc', mul_div_cancel_left₀ _ hs0]

end Singularity.Charts.Letter
