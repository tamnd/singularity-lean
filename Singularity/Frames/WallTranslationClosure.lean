/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallHomChart

/-!
# The translation slope at a centre that is not homogeneous

This file proves the branch of part (A) of item PC.4s.3c of issue #1432 (comment 7648852071) where
the centre `y` is not a homogeneous prime. As in `Singularity.Frames.WallQuotient`, `D` is a graded
subring of `F[t, t⁻¹]`, `y` is a prime of `D`, and `IsFrac D y κ d` says that `κ t^d` is a fraction
of `D` with a homogeneous denominator outside `y`.

The translation `t ↦ t + X` of the wall descent is rescaled by a slope `c t⁻¹`. The main result
says that this slope is a fraction, so that it lies in the local ring `D_y`, as soon as `c t⁻¹` lies
in the fraction field of `D` and `c^n κ` is a degree `0` fraction for each fraction `κ t^n` with
`n ≥ 0`. The first hypothesis cannot be dropped: in characteristic `2`, with `D = k[t², t⁻²]` and
`y = (t² - 1)`, the slope `c = 1` satisfies the second one but `t⁻¹` is not in `D_y`.

**A homogeneous unit** (`exists_isFrac_pos_of_not_isHomogeneousPrime`). If `y` is not homogeneous,
some `x ∈ y` has a component outside `y`. Its components of nonzero weight cannot all lie in `y`,
since the component of weight `0` is `x` minus the others. So some `κ t^m ∉ y` with `m ≠ 0` lies in
`D`, and `κ t^m` or its inverse is a homogeneous unit of `D_y` of positive degree `j`.

**The slope** (`isFrac_of_not_isHomogeneousPrime`). The second hypothesis for the unit `κ t^j`
gives `c^j κ t^0`, and dividing by `κ t^j` shows that `c^j t^{-j}` is a fraction. Then `x = c t⁻¹`
lies in the fraction field of `D_y` and `x^j ∈ D_y`, so `x ∈ D_y` since `D_y` is integrally closed.
Writing `x = a' / s'` with `s' ∉ y` gives `a' = c t⁻¹ s'` in `D`, and a component of `s'` outside
`y` gives a homogeneous denominator (`isFrac_of_eq_mul`).

## Main results

* `Singularity.WallQuotient.isFrac_of_eq_mul`: `κ t^d s ∈ D` with `s ∈ D` outside `y` makes
  `κ t^d` a fraction.
* `Singularity.WallQuotient.exists_isFrac_pos_of_not_isHomogeneousPrime`: a homogeneous unit of
  positive degree at a prime that is not homogeneous.
* `Singularity.WallQuotient.isFrac_of_not_isHomogeneousPrime`: the slope is a fraction.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial

namespace Singularity.WallQuotient

variable {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime]

omit [y.IsPrime] in
/-- If `D` is graded, `s ∈ D` lies outside `y` and `κ t^d s` lies in `D`, then `κ t^d` is a
fraction with a homogeneous denominator outside `y`. -/
theorem isFrac_of_eq_mul (hD : IsGraded D) {a s : D} (hs : s ∉ y) {κ : F} {d : ℤ}
    (ha : (a : F[T;T⁻¹]) = C κ * T d * (s : F[T;T⁻¹])) : IsFrac D y κ d := by
  obtain ⟨n, hn, hny⟩ := exists_component_notMem hD hs
  refine ⟨⟨_, hn⟩, hny, _, n, rfl, ?_⟩
  have h := hD a a.2 (d + n)
  rw [ha, coeff_C_mul_T_mul, add_sub_cancel_left, mul_comm κ] at h
  rwa [add_comm n d]

/-- **A homogeneous unit.** If `D` is graded and `y` is not homogeneous, then some `κ t^j` with
`j > 0` is a unit of `D_y` whose inverse `κ⁻¹ t^{-j}` is a fraction. -/
theorem exists_isFrac_pos_of_not_isHomogeneousPrime (hD : IsGraded D)
    (hy : ¬ IsHomogeneousPrime D y) :
    ∃ κ : F, ∃ j : ℕ, 0 < j ∧ κ ≠ 0 ∧ IsFrac D y κ j ∧ IsFrac D y κ⁻¹ (-j) := by
  simp only [IsHomogeneousPrime, not_forall] at hy
  obtain ⟨x, hx, n, hn', hn⟩ := hy
  have hn : hD.component x n ∉ y := hn
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℤ, m ≠ 0 ∧ hD.component x m ∉ y := by
    by_contra! hall
    have h0 : hD.component x 0 ∈ y := by
      by_cases h0 : (0 : ℤ) ∈ (x : F[T;T⁻¹]).coeff.support
      · have hx' := hD.eq_sum_component x
        rw [← Finset.add_sum_erase _ _ h0] at hx'
        rw [eq_sub_of_add_eq hx'.symm]
        exact y.sub_mem hx (y.sum_mem fun m hm ↦ hall m (Finset.ne_of_mem_erase hm))
      · rw [hD.component_eq_zero h0]
        exact y.zero_mem
    rcases eq_or_ne n 0 with rfl | h
    · exact hn h0
    · exact hn (hall n h)
  have hκ : (x : F[T;T⁻¹]).coeff m ≠ 0 := fun h0 ↦ hm (by
    rw [show hD.component x m = 0 from Subtype.ext (by simp [hD.coe_component, h0])]
    exact y.zero_mem)
  have h1 : IsFrac D y ((x : F[T;T⁻¹]).coeff m) m := isFrac_of_mem (hD x x.2 m)
  have h2 : IsFrac D y ((x : F[T;T⁻¹]).coeff m)⁻¹ (-m) :=
    ⟨_, hm, _, m, hD.coe_component x m, by
      rw [mul_inv_cancel₀ hκ, add_neg_cancel, map_one, T_zero, one_mul]
      exact D.one_mem⟩
  rcases lt_or_gt_of_ne hm0 with hneg | hpos
  · exact ⟨_, (-m).toNat, by omega, inv_ne_zero hκ, h2.of_eq rfl (by omega),
      h1.of_eq (inv_inv _).symm (by omega)⟩
  · exact ⟨_, m.toNat, by omega, hκ, h1.of_eq rfl (by omega), h2.of_eq rfl (by omega)⟩

/-- **The slope is a fraction.** Let `D` be graded with `D_y` integrally closed and `y` not
homogeneous. Let `c t⁻¹` lie in the fraction field of `D`, and suppose that `c^n κ` is a degree `0`
fraction for every fraction `κ t^n` with `n ≥ 0`. Then `c t⁻¹` is a fraction with a homogeneous
denominator outside `y`. -/
theorem isFrac_of_not_isHomogeneousPrime (hD : IsGraded D) (hy : ¬ IsHomogeneousPrime D y)
    [IsIntegrallyClosed (Localization.AtPrime y)] {c : F}
    (hcK : ∃ a b : D, b ≠ 0 ∧ (a : F[T;T⁻¹]) = C c * T (-1) * (b : F[T;T⁻¹]))
    (hc : ∀ (κ : F) (n : ℕ), IsFrac D y κ n → IsFrac D y (c ^ n * κ) 0) :
    IsFrac D y c (-1) := by
  obtain ⟨κ, j, hj, hκ, h1, h2⟩ := exists_isFrac_pos_of_not_isHomogeneousPrime hD hy
  obtain ⟨a, b, hb, hab⟩ := hcK
  have hr : IsFrac D y (c ^ j) (-j) :=
    ((hc κ j h1).mul h2).of_eq (by rw [mul_assoc, mul_inv_cancel₀ hκ, mul_one]) (zero_add _)
  obtain ⟨⟨n, s⟩, σ, e, hsσ, hnσ⟩ := isFrac_iff_exists_fracRep.mp hr
  dsimp only at hsσ hnσ
  have hans : a ^ j * (s : D) = b ^ j * n := Subtype.ext (by
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hab, hsσ, hnσ]
    rw [mul_pow, mul_pow, ← map_pow, T_pow, mul_comm σ, show e + -(j : ℤ) = j * -1 + e by ring,
      ← C_mul_T_mul_C_mul_T]
    ring)
  let R := Localization.AtPrime y
  let K := FractionRing D
  have hinj := IsFractionRing.injective D K
  have hb' : algebraMap D K b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  have hden : ∀ (u : D) (v : y.primeCompl),
      algebraMap R K (IsLocalization.mk' R u v) * algebraMap D K v = algebraMap D K u := by
    intro u v
    rw [IsScalarTower.algebraMap_apply D R K v, IsScalarTower.algebraMap_apply D R K u, ← map_mul,
      IsLocalization.mk'_spec]
  have hs' : algebraMap D K s ≠ 0 := (map_ne_zero_iff _ hinj).mpr fun h ↦
    Ideal.mem_primeCompl_iff.mp s.2 (by rw [h]; exact y.zero_mem)
  have hx : (algebraMap D K a / algebraMap D K b) ^ j =
      algebraMap R K (IsLocalization.mk' R n s) := by
    have h := congrArg (algebraMap D K) hans
    simp only [map_mul, map_pow] at h
    rw [eq_div_of_mul_eq hs' (hden n s), div_pow, div_eq_div_iff (pow_ne_zero _ hb') hs']
    linear_combination h
  obtain ⟨r', hr'⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := R) (K := K)
    hj (hx ▸ isIntegral_algebraMap)
  obtain ⟨⟨a', s'⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl r'
  have hm' := hden a' s'
  rw [hr'] at hm'
  have he : a * s' = a' * b := hinj (by
    rw [map_mul, map_mul, ← hm', div_mul_eq_mul_div, div_mul_cancel₀ _ hb'])
  have he' := congrArg (fun z : D ↦ (z : F[T;T⁻¹])) he
  simp only [MulMemClass.coe_mul, hab] at he'
  have hb'' : (b : F[T;T⁻¹]) ≠ 0 := by simpa using hb
  refine isFrac_of_eq_mul hD (Ideal.mem_primeCompl_iff.mp s'.2) (a := a')
    (mul_right_cancel₀ hb'' ?_)
  rw [← he']
  ring

end Singularity.WallQuotient
