/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealLocal
import Singularity.Scheme.WeilDivisorSnc

/-!
# The generic points of `Ẽ` and `F_i` on the blowup `W` of Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(c),(d).

Let `A = k[x, y, z]/(z^2 + x^3 + y^3)`, let `ω ∈ k` satisfy `ω^2 + ω + 1 = 0` with `3 ≠ 0` in
`k`, and let `w : W ⟶ X = Spec A` be the blowup along `𝔪 J`. The boundary of `W` has the
components `Ẽ`, `F_0`, `F_1` and `F_2`, and `𝔪 𝒪_W = 2Ẽ + F_0 + F_1 + F_2`. This file constructs
their generic points. On the chart `s = Spec k[Y, R]` of `W` with `x ↦ -(1 + Y^3) R^2`
(`exists_isOpenChart_s`), the point `η_Ẽ` is the prime `(R)` and `η_{F_i}` is the prime
`(1 + ω^i Y)`.

## Main results

* `Singularity.DFourOneIdeal.primeE`, `Singularity.DFourOneIdeal.primeF`: the primes `(R)` and
  `(1 + ω^i Y)` of `k[Y, R]`.
* `Singularity.DFourOneIdeal.etaE`, `Singularity.DFourOneIdeal.etaF`: the points `η_Ẽ` and
  `η_{F_i}` of `W`, the images of `primeE` and `primeF` under the chart `sChart`.
* `Singularity.DFourOneIdeal.isPrimeDivisorPoint_etaE`,
  `Singularity.DFourOneIdeal.isPrimeDivisorPoint_etaF`: they are generic points of prime divisors.
* `Singularity.DFourOneIdeal.not_etaE_specializes_etaF`,
  `Singularity.DFourOneIdeal.not_etaF_specializes_etaE`,
  `Singularity.DFourOneIdeal.not_etaF_specializes_etaF`: none of the four points specializes to
  another, so they are distinct (`etaE_ne_etaF`, `etaF_injective`).
* `Singularity.DFourOneIdeal.IsSChart.apply_eq_etaE_iff`,
  `Singularity.DFourOneIdeal.IsSChart.apply_eq_etaF_iff`: on every chart `s` in the orientation
  `(x, y)` the two points are `(R)` and `(1 + ω^i Y)`. On a chart `s` in the orientation `(y, x)`
  they are `(R)` and `(1 + ω^{2i} Y)` (`IsSChart.swap_apply_primeE_eq`,
  `IsSChart.swap_apply_primeF_eq`).
* `Singularity.DFourOneIdeal.IsXChart.apply_eq_etaF_iff`,
  `Singularity.DFourOneIdeal.IsXChart.apply_ne_etaE`: on the chart
  `Spec k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`, the point `η_{F_i}` is `(X_0, 1 + ω^i X_1)` and
  `η_Ẽ` does not lie on it.
* `Singularity.DFourOneIdeal.eq_etaE_of_specializes`,
  `Singularity.DFourOneIdeal.eq_etaF_of_specializes`: a generization of `η_Ẽ` or `η_{F_i}` lying
  over a prime that contains `x` is that point.
* `Singularity.DFourOneIdeal.support_comap_maxIdeal`: the support of `𝔪 𝒪_W` is
  `closure {η_Ẽ} ∪ ⋃ i, closure {η_{F_i}}`.
* `Singularity.DFourOneIdeal.closure_etaE_inter_closure_etaF_nonempty`,
  `Singularity.DFourOneIdeal.closure_etaF_inter_closure_etaF`: `Ẽ` meets each `F_i`, and
  `F_i ∩ F_j = ∅` for `i ≠ j`.

## Implementation notes

The charts of `W` are given by existence statements, so the points of two charts are compared
through the universal property of the blowup: two morphisms `Spec (C₁)_r ⟶ W` that agree over `X`
are equal (`apply_comap_eq_of_isBlowup`, `exists_apply_eq_of_comp_eq`). The primes `(R)` and
`(1 + ω^i Y)` are minimal over the image of `x`, so a point of another chart that lies over a
prime containing `x` and generizes one of them is that point. The support and the intersections
are computed over the cover of `W` by the charts of `exists_isOpenChartAt_of_isBlowup_mul_idealJ`.
The chart on which `z` is a unit does not meet the support.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### Comparing two charts of a blowup -/

section Compare

variable {X W : Scheme.{u}} {w : W ⟶ X} {D : X.IdealSheafData}

/-- **Two charts of a blowup agree on points.** Let `w : W ⟶ X` be the blowup along `D`, let
`f₁ : Spec C₁ ⟶ W` be an open immersion with `C₁` Noetherian and let `f₂ : Spec C₂ ⟶ W` be a
morphism. If a ring map `θ : C₂ → (C₁)_r` makes the two composites `Spec (C₁)_r ⟶ X` equal, then
`f₁` and `f₂` agree on the points of `Spec (C₁)_r`: both morphisms `Spec (C₁)_r ⟶ W` lift the same
morphism to `X`, and the lift is unique since `Spec (C₁)_r ⟶ W` is flat. -/
theorem apply_comap_eq_of_isBlowup (hw : IsBlowup w D) {C₁ C₂ : Type u} [CommRing C₁]
    [IsNoetherianRing C₁] [CommRing C₂] (f₁ : Spec (CommRingCat.of C₁) ⟶ W) [IsOpenImmersion f₁]
    (f₂ : Spec (CommRingCat.of C₂) ⟶ W) (r : C₁) (θ : C₂ →+* Localization.Away r)
    (h : Spec.map (CommRingCat.ofHom (algebraMap C₁ (Localization.Away r))) ≫ f₁ ≫ w =
      Spec.map (CommRingCat.ofHom θ) ≫ f₂ ≫ w)
    (P : PrimeSpectrum (Localization.Away r)) :
    f₁ (PrimeSpectrum.comap (algebraMap C₁ (Localization.Away r)) P) =
      f₂ (PrimeSpectrum.comap θ P) := by
  have : IsNoetherianRing (Localization.Away r) :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) _ inferInstance
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap C₁ (Localization.Away r)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    infer_instance
  have e := hw.hom_ext
    (h₁ := Spec.map (CommRingCat.ofHom (algebraMap C₁ (Localization.Away r))) ≫ f₁)
    (h₂ := Spec.map (CommRingCat.ofHom θ) ≫ f₂)
    (hw.invertible.comp_of_flat _) (by simpa only [Category.assoc] using h)
  exact congrArg (fun g : Spec (CommRingCat.of (Localization.Away r)) ⟶ W => g P) e

/-- The image of a point of `Spec C` under a morphism `j` with `j ≫ w = Spec ψ`. -/
theorem apply_of_comp_eq {A C : Type u} [CommRing A] [CommRing C]
    {w : W ⟶ Spec (CommRingCat.of A)} {j : Spec (CommRingCat.of C) ⟶ W} {ψ : A →+* C}
    (hj : j ≫ w = Spec.map (CommRingCat.ofHom ψ)) (p : PrimeSpectrum C) :
    w (j p) = PrimeSpectrum.comap ψ p :=
  congrArg (fun g : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of A) => g p) hj

end Compare

/-! ### The ring `k[Y, R]` of the chart `s` -/

section ChartS

variable {k : Type u} [Field k] {ω : k}

/-- The image `-(1 + Y^3) R^2` of `x` on the chart `s`, in `k[Y, R]` with `Y = X 0`, `R = X 1`. -/
noncomputable abbrev sX (k : Type u) [Field k] : MvPolynomial (Fin 2) k :=
  -((1 + X 0 ^ 3) * X 1 ^ 2)

/-- The linear factor `1 + ω^i Y` of `1 + Y^3`. -/
noncomputable abbrev linY (ω : k) (i : Fin 3) : MvPolynomial (Fin 2) k :=
  1 + C (ω ^ (i : ℕ)) * X 0

theorem omega_pow_three (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

theorem omega_ne_one (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) : ω ≠ 1 := by
  rintro rfl
  exact h3 (by linear_combination hω)

theorem omega_sq_ne_one (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) : ω ^ 2 ≠ 1 := by
  intro h
  have h1 : ω = -2 := by linear_combination hω - h
  subst h1
  exact h3 (by linear_combination hω)

theorem omega_ne_zero (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 :=
  (isUnit_omega hω).ne_zero

/-- `1 + Y^3 = (1 + Y)(1 + ω Y)(1 + ω^2 Y)`. -/
theorem one_add_X_pow_three_eq (hω : ω ^ 2 + ω + 1 = 0) :
    (1 + X 0 ^ 3 : MvPolynomial (Fin 2) k) = linY ω 0 * linY ω 1 * linY ω 2 := by
  have h : (C ω : MvPolynomial (Fin 2) k) ^ 2 + C ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one C, ← map_add, hω, map_zero]
  simp only [linY, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, map_one, one_mul, pow_one,
    map_pow]
  linear_combination (-(1 + X 0) * (X 0 + (C ω - 1) * X 0 ^ 2)) * h

/-- `x = -(1 + Y)(1 + ω Y)(1 + ω^2 Y) R^2` on the chart `s`. -/
theorem sX_eq (hω : ω ^ 2 + ω + 1 = 0) :
    sX k = -(linY ω 0 * linY ω 1 * linY ω 2 * X 1 ^ 2) := by
  rw [sX, one_add_X_pow_three_eq hω]

/-- A kernel criterion: if `I ⊆ ker e` and `j ∘ e` is the identity modulo `I`, then `ker e = I`. -/
theorem ker_eq_of_comp {R B : Type*} [CommRing R] [CommRing B] {I : Ideal R} (e : R →+* B)
    (j : B →+* R) (hI : I ≤ RingHom.ker e)
    (h : (Ideal.Quotient.mk I).comp (j.comp e) = Ideal.Quotient.mk I) : RingHom.ker e = I := by
  refine le_antisymm (fun r hr => ?_) hI
  have := RingHom.congr_fun h r
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.1 hr, map_zero, map_zero, eq_comm,
    Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

/-- For `u ≠ 0`, the ideal `(1 + u Y)` of `k[Y, R]` is prime: it is the kernel of `Y ↦ -u⁻¹`. -/
theorem isPrime_span_one_add_C_mul {u : k} (hu : u ≠ 0) :
    (span {1 + C u * X 0} : Ideal (MvPolynomial (Fin 2) k)).IsPrime := by
  let e : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k := aeval ![C (-u⁻¹), X 1]
  rw [← ker_eq_of_comp (I := span {1 + C u * X 0}) e.toRingHom (RingHom.id _) ?_ ?_]
  · exact RingHom.ker_isPrime _
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    simp only [e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_one, map_mul, aeval_C,
      aeval_X, Matrix.cons_val_zero, algebraMap_eq]
    rw [← C_mul, mul_neg, mul_inv_cancel₀ hu, C_neg, C_1]
    ring
  · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [e]
    · fin_cases i
      · simp only [e, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
          RingHom.id_apply]
        rw [Ideal.Quotient.eq, mem_span_singleton']
        refine ⟨C (-u⁻¹), ?_⟩
        change C (-u⁻¹) * (1 + C u * X 0) = C (-u⁻¹) - X 0
        rw [mul_add, mul_one, ← mul_assoc, ← C_mul, neg_mul, inv_mul_cancel₀ hu]
        simp only [map_neg, map_one]
        ring
      · simp [e]

theorem isPrime_span_linY (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    (span {linY ω i}).IsPrime :=
  isPrime_span_one_add_C_mul (pow_ne_zero _ (omega_ne_zero hω))

theorem isPrime_span_X_one : (span {X 1} : Ideal (MvPolynomial (Fin 2) k)).IsPrime :=
  (span_singleton_prime (X_ne_zero 1)).2 X_prime

variable (k) in
/-- The point `(R)` of `Spec k[Y, R]`, the generic point of `Ẽ` on the chart `s`. -/
noncomputable def primeE : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨span {X 1}, isPrime_span_X_one⟩

/-- The point `(1 + ω^i Y)` of `Spec k[Y, R]`, the generic point of `F_i` on the chart `s`. -/
noncomputable def primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨span {linY ω i}, isPrime_span_linY hω i⟩

theorem not_dvd_of_eval {π f : MvPolynomial (Fin 2) k} (v : Fin 2 → k) (hπ : eval v π = 0)
    (hf : eval v f ≠ 0) : ¬ π ∣ f := by
  rintro ⟨g, rfl⟩
  rw [map_mul, hπ, zero_mul] at hf
  exact hf rfl

theorem eval_linY (v : Fin 2 → k) (i : Fin 3) : eval v (linY ω i) = 1 + ω ^ (i : ℕ) * v 0 := by
  simp [linY]

/-- The root `Y = -ω^{2i}` of `1 + ω^i Y`, with `R = 1`. -/
theorem eval_linY_root (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    eval ![-ω ^ (2 * (i : ℕ)), 1] (linY ω i) = 0 := by
  rw [eval_linY]
  simp only [Matrix.cons_val_zero]
  have h3 := omega_pow_three hω
  calc 1 + ω ^ (i : ℕ) * -ω ^ (2 * (i : ℕ)) = 1 - (ω ^ 3) ^ (i : ℕ) := by ring
    _ = 0 := by rw [h3, one_pow, sub_self]

theorem eval_linY_root_ne (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    eval ![-ω ^ (2 * (i : ℕ)), 1] (linY ω j) ≠ 0 := by
  rw [eval_linY]
  simp only [Matrix.cons_val_zero]
  have h1 := omega_ne_one hω h3
  have h2 := omega_sq_ne_one hω h3
  have h3' := omega_pow_three hω
  intro h
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
    (try simp only at h) <;>
    first
    | exact h1 (by linear_combination -h)
    | exact h2 (by linear_combination -h)
    | exact h1 (by linear_combination -h - ω * h3')
    | exact h2 (by linear_combination -h - ω ^ 2 * h3')

theorem not_X_one_dvd_linY (i : Fin 3) : ¬ (X 1 : MvPolynomial (Fin 2) k) ∣ linY ω i :=
  not_dvd_of_eval ![0, 0] (by simp) (by simp [eval_linY])

theorem not_linY_dvd_X_one (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ linY ω i ∣ (X 1 : MvPolynomial (Fin 2) k) :=
  not_dvd_of_eval _ (eval_linY_root hω i) (by simp)

theorem not_linY_dvd_linY (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : ¬ linY ω i ∣ linY ω j :=
  not_dvd_of_eval _ (eval_linY_root hω i) (eval_linY_root_ne hω h3 hij)

/-- A prime of `k[Y, R]` that contains `x = -(1 + Y^3) R^2` contains `R` or some `1 + ω^i Y`. -/
theorem X_one_mem_or_exists_linY_mem (hω : ω ^ 2 + ω + 1 = 0) {Q : Ideal (MvPolynomial (Fin 2) k)}
    [hQ : Q.IsPrime] (hx : sX k ∈ Q) : X 1 ∈ Q ∨ ∃ i, linY ω i ∈ Q := by
  rw [sX_eq hω, neg_mem_iff] at hx
  rcases hQ.mem_or_mem hx with h | h
  · rcases hQ.mem_or_mem h with h | h
    · rcases hQ.mem_or_mem h with h | h
      · exact Or.inr ⟨0, h⟩
      · exact Or.inr ⟨1, h⟩
    · exact Or.inr ⟨2, h⟩
  · exact Or.inl (hQ.mem_of_pow_mem 2 h)

/-- A prime of `k[Y, R]` that contains `x` and lies in `(R)` is `(R)`. -/
theorem eq_primeE_of_le (hω : ω ^ 2 + ω + 1 = 0) {Q : PrimeSpectrum (MvPolynomial (Fin 2) k)}
    (hx : sX k ∈ Q.asIdeal) (hQ : Q ≤ primeE k) : Q = primeE k := by
  refine le_antisymm hQ ?_
  rcases X_one_mem_or_exists_linY_mem hω hx with h | ⟨i, h⟩
  · change span {X 1} ≤ Q.asIdeal
    rwa [span_le, Set.singleton_subset_iff]
  · exact absurd (mem_span_singleton.1 (hQ h)) (not_X_one_dvd_linY (ω := ω) i)

/-- A prime of `k[Y, R]` that contains `x` and lies in `(1 + ω^i Y)` is `(1 + ω^i Y)`. -/
theorem eq_primeF_of_le (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i : Fin 3}
    {Q : PrimeSpectrum (MvPolynomial (Fin 2) k)} (hx : sX k ∈ Q.asIdeal)
    (hQ : Q ≤ primeF hω i) : Q = primeF hω i := by
  refine le_antisymm hQ ?_
  rcases X_one_mem_or_exists_linY_mem hω hx with h | ⟨j, h⟩
  · exact absurd (mem_span_singleton.1 (hQ h)) (not_linY_dvd_X_one hω i)
  · obtain rfl : i = j := by
      by_contra hij
      exact not_linY_dvd_linY hω h3 hij (mem_span_singleton.1 (hQ h))
    change span {linY ω i} ≤ Q.asIdeal
    rwa [span_le, Set.singleton_subset_iff]

theorem not_primeE_le_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ primeE k ≤ primeF hω i := fun h =>
  not_linY_dvd_X_one hω i (mem_span_singleton.1 (h (mem_span_singleton_self _)))

theorem not_primeF_le_primeE (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ primeF hω i ≤ primeE k := fun h =>
  not_X_one_dvd_linY (ω := ω) i (mem_span_singleton.1 (h (mem_span_singleton_self _)))

theorem not_primeF_le_primeF (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : ¬ primeF hω i ≤ primeF hω j := fun h =>
  not_linY_dvd_linY hω h3 hij.symm (mem_span_singleton.1 (h (mem_span_singleton_self _)))

theorem sX_mem_primeE : sX k ∈ (primeE k).asIdeal :=
  mem_span_singleton.2 ⟨-((1 + X 0 ^ 3) * X 1), by ring⟩

theorem sX_mem_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : sX k ∈ (primeF hω i).asIdeal := by
  rw [sX_eq hω]
  refine neg_mem (mul_mem_right _ _ ?_)
  change _ ∈ span {linY ω i}
  fin_cases i
  · exact mul_mem_right _ _ (mul_mem_right _ _ (mem_span_singleton_self _))
  · exact mul_mem_right _ _ (mul_mem_left _ _ (mem_span_singleton_self _))
  · exact mul_mem_left _ _ (mem_span_singleton_self _)

/-- The height of a principal prime `(π)` of `k[Y, R]` is one. -/
theorem height_span_singleton {π : MvPolynomial (Fin 2) k} (hπ : π ≠ 0) (hu : ¬ IsUnit π) :
    (span {π}).height = 1 :=
  height_span_singleton_eq_one_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ) hu

end ChartS

/-! ### Points of an open chart -/

section OpenChart

variable {W : Scheme.{u}} {R : Type u} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ W)

/-- The image of a prime of height one under an open immersion `Spec R ⟶ W` is the generic point
of a prime divisor: its local ring is the localization of `R` at the prime. -/
theorem isPrimeDivisorPoint_apply [IsOpenImmersion j] {p : PrimeSpectrum R}
    (hp : p.asIdeal.height = 1) : IsPrimeDivisorPoint (j p) := by
  have : IsIso (j.stalkMap p) :=
    (inferInstance : ∀ y : Spec (CommRingCat.of R), IsIso (j.stalkMap y)) p
  rw [IsPrimeDivisorPoint,
    ringKrullDim_eq_of_ringEquiv (asIso (j.stalkMap p)).commRingCatIsoToRingEquiv,
    ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (CommRingCat.of R) p).commRingCatIsoToRingEquiv,
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, hp]
  rfl

/-- A morphism `Spec R ⟶ W` maps a prime to a generization of the image of a larger prime. -/
theorem apply_specializes_apply {p q : PrimeSpectrum R} (h : p ≤ q) : j p ⤳ j q :=
  ((PrimeSpectrum.le_iff_specializes p q).1 h).map j.continuous

/-- Specialization of points of an open chart `Spec R ⟶ W` is inclusion of primes. -/
theorem apply_specializes_apply_iff [IsOpenImmersion j] {p q : PrimeSpectrum R} :
    j p ⤳ j q ↔ p ≤ q :=
  j.isOpenEmbedding.isInducing.specializes_iff.trans (PrimeSpectrum.le_iff_specializes p q).symm

/-- A generization of a point of an open chart lies on the chart. -/
theorem exists_eq_of_specializes [IsOpenImmersion j] {y : W} {q : PrimeSpectrum R}
    (h : y ⤳ j q) : ∃ p : PrimeSpectrum R, p ≤ q ∧ j p = y := by
  obtain ⟨p, rfl⟩ := h.mem_open j.isOpenEmbedding.isOpen_range ⟨q, rfl⟩
  exact ⟨p, (apply_specializes_apply_iff j).1 h, rfl⟩

end OpenChart

/-! ### Comparing a chart with a localization of another chart -/

section CompareCharts

variable {A : Type u} [CommRing A] {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}

/-- Let `j₁ : Spec C₁ ⟶ W` be an open chart of the blowup `w` with `j₁ ≫ w = Spec ψ₁` and
`j₂ : Spec C₂ ⟶ W` a chart with `j₂ ≫ w = Spec ψ₂`. If `θ : C₂ → (C₁)_r` satisfies
`θ ∘ ψ₂ = ψ₁`, then every point `j₁ Q` with `r ∉ Q` is `j₂ p` for a prime `p` that contains each
`a` with `θ a ∈ Q (C₁)_r`. -/
theorem exists_apply_eq_of_comp_eq (hw : IsBlowup w D) {C₁ C₂ : Type u} [CommRing C₁]
    [IsNoetherianRing C₁] [CommRing C₂] {j₁ : Spec (CommRingCat.of C₁) ⟶ W} [IsOpenImmersion j₁]
    {j₂ : Spec (CommRingCat.of C₂) ⟶ W} {ψ₁ : A →+* C₁} {ψ₂ : A →+* C₂}
    (hj₁ : j₁ ≫ w = Spec.map (CommRingCat.ofHom ψ₁)) (hj₂ : j₂ ≫ w = Spec.map (CommRingCat.ofHom ψ₂))
    (r : C₁) (θ : C₂ →+* Localization.Away r)
    (hθ : (algebraMap C₁ (Localization.Away r)).comp ψ₁ = θ.comp ψ₂) (Q : PrimeSpectrum C₁)
    (hr : r ∉ Q.asIdeal) :
    ∃ p : PrimeSpectrum C₂, j₂ p = j₁ Q ∧
      ∀ a, θ a ∈ Q.asIdeal.map (algebraMap C₁ (Localization.Away r)) → a ∈ p.asIdeal := by
  have hdisj : Disjoint (Submonoid.powers r : Set C₁) Q.asIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (Q.isPrime.mem_of_pow_mem n h)
  let P : PrimeSpectrum (Localization.Away r) :=
    ⟨_, IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) _ _ Q.isPrime hdisj⟩
  have hPQ : PrimeSpectrum.comap (algebraMap C₁ (Localization.Away r)) P = Q :=
    PrimeSpectrum.ext
      (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers r) _ Q.isPrime hdisj)
  refine ⟨PrimeSpectrum.comap θ P, ?_, fun a ha => ha⟩
  rw [← apply_comap_eq_of_isBlowup hw j₁ j₂ r θ ?_ P, hPQ]
  rw [hj₁, hj₂, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hθ]

end CompareCharts

/-! ### The generic points of `Ẽ` and `F_i` on the chart `s` -/

section ChartSPoints

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] {x : A} {W : Scheme.{u}}
  {w : W ⟶ Spec (CommRingCat.of A)} {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  [IsOpenImmersion js] {ψ : A →+* MvPolynomial (Fin 2) k}

theorem not_isUnit_of_isPrime_span {R : Type*} [CommRing R] {π : R} (h : (span {π}).IsPrime) :
    ¬ IsUnit π :=
  fun hu => h.ne_top (span_singleton_eq_top.2 hu)

theorem height_primeE : (primeE k).asIdeal.height = 1 :=
  height_span_singleton (X_ne_zero 1) (not_isUnit_of_isPrime_span isPrime_span_X_one)

theorem height_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : (primeF hω i).asIdeal.height = 1 :=
  height_span_singleton (fun h => not_X_one_dvd_linY (ω := ω) i (h ▸ dvd_zero _))
    (not_isUnit_of_isPrime_span (isPrime_span_linY hω i))

/-- The point `(R)` of the chart `s` is the generic point of a prime divisor. -/
theorem isPrimeDivisorPoint_primeE : IsPrimeDivisorPoint (js (primeE k)) :=
  isPrimeDivisorPoint_apply js height_primeE

/-- The point `(1 + ω^i Y)` of the chart `s` is the generic point of a prime divisor. -/
theorem isPrimeDivisorPoint_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    IsPrimeDivisorPoint (js (primeF hω i)) :=
  isPrimeDivisorPoint_apply js (height_primeF hω i)

theorem not_primeE_specializes_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ js (primeE k) ⤳ js (primeF hω i) := by
  rw [apply_specializes_apply_iff]
  exact not_primeE_le_primeF hω i

theorem not_primeF_specializes_primeE (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ js (primeF hω i) ⤳ js (primeE k) := by
  rw [apply_specializes_apply_iff]
  exact not_primeF_le_primeE hω i

theorem not_primeF_specializes_primeF (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : ¬ js (primeF hω i) ⤳ js (primeF hω j) := by
  rw [apply_specializes_apply_iff]
  exact not_primeF_le_primeF hω h3 hij

omit [IsOpenImmersion js] in
/-- On the chart `s`, the point `Q` lies over a prime containing `x` exactly when `x ∈ Q`. -/
theorem mem_apply_iff (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ)) (hψ : ψ x = sX k)
    (Q : PrimeSpectrum (MvPolynomial (Fin 2) k)) :
    x ∈ PrimeSpectrum.asIdeal (w (js Q)) ↔ sX k ∈ Q.asIdeal := by
  rw [apply_of_comp_eq hjs, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hψ]

omit [IsOpenImmersion js] in
theorem mem_apply_primeE (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ)) (hψ : ψ x = sX k) :
    x ∈ PrimeSpectrum.asIdeal (w (js (primeE k))) :=
  (mem_apply_iff hjs hψ _).2 sX_mem_primeE

omit [IsOpenImmersion js] in
theorem mem_apply_primeF (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ)) (hψ : ψ x = sX k)
    (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : x ∈ PrimeSpectrum.asIdeal (w (js (primeF hω i))) :=
  (mem_apply_iff hjs hψ _).2 (sX_mem_primeF hω i)

/-- A generization of `η_Ẽ` lying over a prime that contains `x` is `η_Ẽ`. -/
theorem eq_primeE_of_specializes (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ))
    (hψ : ψ x = sX k) (hω : ω ^ 2 + ω + 1 = 0) {y : W} (hy : y ⤳ js (primeE k))
    (hx : x ∈ PrimeSpectrum.asIdeal (w y)) : y = js (primeE k) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_of_specializes js hy
  rw [mem_apply_iff hjs hψ] at hx
  rw [eq_primeE_of_le hω hx hQ]

/-- A generization of `η_{F_i}` lying over a prime that contains `x` is `η_{F_i}`. -/
theorem eq_primeF_of_specializes (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ))
    (hψ : ψ x = sX k) (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i : Fin 3} {y : W}
    (hy : y ⤳ js (primeF hω i)) (hx : x ∈ PrimeSpectrum.asIdeal (w y)) :
    y = js (primeF hω i) := by
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_of_specializes js hy
  rw [mem_apply_iff hjs hψ] at hx
  rw [eq_primeF_of_le hω h3 hx hQ]

variable {C₂ : Type u} [CommRing C₂] {j₂ : Spec (CommRingCat.of C₂) ⟶ W} {ψ₂ : A →+* C₂}

/-- Let `j₂` be a chart over `Spec A`, and `p ≤ p'` primes of its ring with `j₂ p' = η_Ẽ` and
`x ∈ p`. Then `j₂ p = η_Ẽ`. -/
theorem apply_eq_primeE_of_le (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ)) (hψ : ψ x = sX k)
    (hω : ω ^ 2 + ω + 1 = 0) (hj₂ : j₂ ≫ w = Spec.map (CommRingCat.ofHom ψ₂))
    {p p' : PrimeSpectrum C₂} (hp' : j₂ p' = js (primeE k)) (hle : p ≤ p')
    (hx : ψ₂ x ∈ p.asIdeal) : j₂ p = js (primeE k) :=
  eq_primeE_of_specializes hjs hψ hω (hp' ▸ apply_specializes_apply j₂ hle)
    (by rwa [apply_of_comp_eq hj₂])

/-- Let `j₂` be a chart over `Spec A`, and `p ≤ p'` primes of its ring with `j₂ p' = η_{F_i}` and
`x ∈ p`. Then `j₂ p = η_{F_i}`. -/
theorem apply_eq_primeF_of_le (hjs : js ≫ w = Spec.map (CommRingCat.ofHom ψ)) (hψ : ψ x = sX k)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (hj₂ : j₂ ≫ w = Spec.map (CommRingCat.ofHom ψ₂))
    {i : Fin 3} {p p' : PrimeSpectrum C₂} (hp' : j₂ p' = js (primeF hω i)) (hle : p ≤ p')
    (hx : ψ₂ x ∈ p.asIdeal) : j₂ p = js (primeF hω i) :=
  eq_primeF_of_specializes hjs hψ hω h3 (hp' ▸ apply_specializes_apply j₂ hle)
    (by rwa [apply_of_comp_eq hj₂])

end ChartSPoints

/-! ### The two charts `s` -/

section SChart

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}

theorem omega_sq (hω : ω ^ 2 + ω + 1 = 0) : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
  linear_combination (ω ^ 2 - ω + 1) * hω

theorem X_zero_notMem_primeE : (X 0 : MvPolynomial (Fin 2) k) ∉ (primeE k).asIdeal := fun h =>
  not_dvd_of_eval ![1, 0] (by simp) (by simp) (mem_span_singleton.1 h)

theorem X_zero_notMem_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    (X 0 : MvPolynomial (Fin 2) k) ∉ (primeF hω i).asIdeal := fun h =>
  not_dvd_of_eval _ (eval_linY_root hω i) (by simp [omega_ne_zero hω]) (mem_span_singleton.1 h)

theorem X_one_notMem_primeF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    (X 1 : MvPolynomial (Fin 2) k) ∉ (primeF hω i).asIdeal := fun h =>
  not_linY_dvd_X_one hω i (mem_span_singleton.1 h)

variable (w) in
/-- The chart `s` of `W` in the orientation `(x, y)`: an open immersion `j : Spec k[Y, R] ⟶ W`
over `ψ : A → k[Y, R]` with `x ↦ -(1 + Y^3) R^2`, `y ↦ -(1 + Y^3) R^2 Y` and
`z ↦ -(1 + Y^3)^2 R^3`. -/
structure IsSChart (x y z : A) (j : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W)
    (ψ : A →+* MvPolynomial (Fin 2) k) : Prop where
  isOpenImmersion : IsOpenImmersion j
  comp_eq : j ≫ w = Spec.map (CommRingCat.ofHom ψ)
  map_algebraMap (c : k) : ψ (algebraMap k A c) = C c
  map_x : ψ x = sX k
  map_y : ψ y = sX k * X 0
  map_z : ψ z = sX k * ((1 + X 0 ^ 3) * X 1)

variable (k) in
/-- The ring `k[Y, R]_Y`. -/
abbrev LocY : Type u := Localization.Away (X 0 : MvPolynomial (Fin 2) k)

variable (k) in
/-- The map `k[Y', R'] → k[Y, R]_Y` with `Y' ↦ 1/Y` and `R' ↦ Y^2 R`, which compares the charts `s`
of the two orientations. -/
noncomputable def swapHom : MvPolynomial (Fin 2) k →+* LocY k :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) (LocY k)).comp C)
    ![IsLocalization.Away.invSelf (X 0 : MvPolynomial (Fin 2) k),
      algebraMap (MvPolynomial (Fin 2) k) (LocY k) (X 0 ^ 2 * X 1)]

theorem IsSChart.comp_swapHom (hP : IsCubicPresentation k x y z)
    {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ ψ' : A →+* MvPolynomial (Fin 2) k}
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    (algebraMap _ (LocY k)).comp ψ =
      (swapHom k).comp ψ' := by
  have hu := IsLocalization.Away.mul_invSelf (S := LocY k)
    (X 0 : MvPolynomial (Fin 2) k)
  set u := IsLocalization.Away.invSelf (S := LocY k)
    (X 0 : MvPolynomial (Fin 2) k)
  set Y := algebraMap _ (LocY k)
    (X 0 : MvPolynomial (Fin 2) k)
  set R := algebraMap _ (LocY k)
    (X 1 : MvPolynomial (Fin 2) k)
  refine hP.ext (RingHom.ext fun c => ?_) ?_ ?_ ?_
  · simp [h.map_algebraMap, h'.map_algebraMap, swapHom]
  · simp only [RingHom.comp_apply, h.map_x, h'.map_y, sX, swapHom, map_neg, map_mul, map_add,
      map_one, map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (R ^ 2 * (Y ^ 3 + (Y * u) ^ 3 + (Y * u) ^ 2 + Y * u + 1)) * hu
  · simp only [RingHom.comp_apply, h.map_y, h'.map_x, sX, swapHom, map_neg, map_mul, map_add,
      map_one, map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (R ^ 2 * Y * ((Y * u) ^ 2 + Y * u + 1)) * hu
  · simp only [RingHom.comp_apply, h.map_z, h'.map_z, sX, swapHom, map_neg, map_mul, map_add,
      map_one, map_pow, eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (R ^ 3 * ((Y * u) ^ 2 + Y * u + 1) * ((Y * u) ^ 3 + 1 + 2 * Y ^ 3)) * hu

/-- The two charts `s` have the same point `η_Ẽ`. -/
theorem IsSChart.swap_apply_primeE (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0)
    {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ ψ' : A →+* MvPolynomial (Fin 2) k}
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    js' (primeE k) = js (primeE k) := by
  have := h.isOpenImmersion
  obtain ⟨p', hp', hmem⟩ := exists_apply_eq_of_comp_eq hw h.comp_eq h'.comp_eq (X 0) (swapHom k)
    (h.comp_swapHom hP h') (primeE k) X_zero_notMem_primeE
  refine apply_eq_primeE_of_le h.comp_eq h.map_x hω h'.comp_eq hp' ?_ ?_
  · change span {X 1} ≤ p'.asIdeal
    rw [span_le, Set.singleton_subset_iff]
    refine hmem _ ?_
    have e : swapHom k (X 1) = algebraMap _ (LocY k) (X 1 : MvPolynomial (Fin 2) k) *
        algebraMap _ (LocY k) (X 0 ^ 2 : MvPolynomial (Fin 2) k) := by
      simp [swapHom, mul_comm]
    rw [e]
    exact mul_mem_right _ _ (mem_map_of_mem _ (mem_span_singleton_self _))
  · rw [h'.map_y]
    exact mul_mem_right _ _ sX_mem_primeE

/-- The point `(1 + ω^{2i} Y')` of the chart `s` of the orientation `(y, x)` is the point
`(1 + ω^i Y)` of the chart `s` of the orientation `(x, y)`. -/
theorem IsSChart.swap_apply_primeF (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0)
    {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ ψ' : A →+* MvPolynomial (Fin 2) k}
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') (i : Fin 3) :
    js' (primeF (omega_sq hω) i) = js (primeF hω i) := by
  have := h.isOpenImmersion
  obtain ⟨p', hp', hmem⟩ := exists_apply_eq_of_comp_eq hw h.comp_eq h'.comp_eq (X 0) (swapHom k)
    (h.comp_swapHom hP h') (primeF hω i) (X_zero_notMem_primeF hω i)
  refine apply_eq_primeF_of_le h.comp_eq h.map_x hω h3 h'.comp_eq hp' ?_ ?_
  · change span {linY (ω ^ 2) i} ≤ p'.asIdeal
    rw [span_le, Set.singleton_subset_iff]
    refine hmem _ ?_
    have hu := IsLocalization.Away.mul_invSelf
      (S := LocY k) (X 0 : MvPolynomial (Fin 2) k)
    set u := IsLocalization.Away.invSelf (S := LocY k)
      (X 0 : MvPolynomial (Fin 2) k)
    set a := algebraMap _ (LocY k)
      (C (ω ^ (i : ℕ)) : MvPolynomial (Fin 2) k)
    set b := algebraMap _ (LocY k)
      (C ((ω ^ 2) ^ (i : ℕ)) : MvPolynomial (Fin 2) k)
    have ha : a ^ 3 = 1 := by
      rw [← map_pow, ← map_pow, ← pow_mul, mul_comm, pow_mul, omega_pow_three hω, one_pow, map_one,
        map_one]
    have hb : b = a ^ 2 := by
      simp only [a, b, ← map_pow]
      rw [show (ω ^ 2) ^ (i : ℕ) = (ω ^ (i : ℕ)) ^ 2 by ring]
    have e : swapHom k (linY (ω ^ 2) i) = algebraMap _ _ (linY ω i) * (u * b) := by
      simp only [linY, swapHom, map_add, map_one, map_mul, eval₂Hom_C, eval₂Hom_X',
        RingHom.comp_apply, Matrix.cons_val_zero]
      linear_combination (-a ^ 3) * hu - ha - (a * algebraMap _ _ (X 0 : MvPolynomial (Fin 2) k) * u) * hb
    rw [e]
    exact mul_mem_right _ _ (mem_map_of_mem _ (mem_span_singleton_self _))
  · rw [h'.map_y]
    exact mul_mem_right _ _ (sX_mem_primeF (omega_sq hω) i)

end SChart

/-! ### The chart `x` -/

section XChart

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}

local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})

/-- `1 + b^3 = (1 + b)(1 + a b)(1 + a^2 b)` when `a^2 + a + 1 = 0`. -/
theorem one_add_pow_three_eq {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 + a + 1 = 0) (b : R) :
    1 + b ^ 3 = (1 + b) * (1 + a * b) * (1 + a ^ 2 * b) := by
  linear_combination (-(b + a * b ^ 2 + (a - 1) * b ^ 3)) * ha

/-- The linear factor `1 + ω^i X_1` of `1 + X_1^3` in `k[X_0, X_1, X_2]`. -/
noncomputable abbrev linX (ω : k) (i : Fin 3) : MvPolynomial (Fin 3) k :=
  1 + C (ω ^ (i : ℕ)) * X 1

theorem one_add_X_one_pow_three_eq (hω : ω ^ 2 + ω + 1 = 0) :
    (1 + X 1 ^ 3 : MvPolynomial (Fin 3) k) = linX ω 0 * linX ω 1 * linX ω 2 := by
  have h : (C ω : MvPolynomial (Fin 3) k) ^ 2 + C ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one C, ← map_add, hω, map_zero]
  rw [one_add_pow_three_eq h (X 1)]
  simp [linX, map_pow]

variable (w) in
/-- The chart `x` of `W` in the orientation `(x, y)`: an open immersion
`j : Spec k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3) ⟶ W` over `ψ` with `x ↦ X_0`,
`y ↦ X_0 X_1` and `z ↦ X_0^2 X_2`. -/
structure IsXChart (x y z : A) (j : Spec (CommRingCat.of (ChartOne k)) ⟶ W)
    (ψ : A →+* ChartOne k) : Prop where
  isOpenImmersion : IsOpenImmersion j
  comp_eq : j ≫ w = Spec.map (CommRingCat.ofHom ψ)
  map_algebraMap (c : k) : ψ (algebraMap k A c) = mk₁ (C c)
  map_x : ψ x = mk₁ (X 0)
  map_y : ψ y = mk₁ (X 0) * mk₁ (X 1)
  map_z : ψ z = mk₁ (X 0) * (mk₁ (X 0) * mk₁ (X 2))

variable (k) in
/-- The ring `k[Y, R]_R`. -/
abbrev LocR : Type u := Localization.Away (X 1 : MvPolynomial (Fin 2) k)

variable (k) in
/-- The map `k[X_0, X_1, X_2] → k[Y, R]_R` with `X_0 ↦ -(1 + Y^3) R^2`, `X_1 ↦ Y` and
`X_2 ↦ -1/R`. -/
noncomputable def chartOneEval : MvPolynomial (Fin 3) k →+* LocR k :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) (LocR k)).comp C)
    ![algebraMap (MvPolynomial (Fin 2) k) (LocR k) (sX k),
      algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 0),
      -IsLocalization.Away.invSelf (X 1 : MvPolynomial (Fin 2) k)]

theorem chartOneEval_chartOnePoly : chartOneEval k (chartOnePoly k) = 0 := by
  have hu := IsLocalization.Away.mul_invSelf (S := LocR k) (X 1 : MvPolynomial (Fin 2) k)
  simp only [chartOneEval, chartOnePoly, sX, map_add, map_mul, map_pow, map_one, map_neg,
    eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (-(1 + algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 0) ^ 3) *
    (algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 1) *
      IsLocalization.Away.invSelf (S := LocR k) (X 1 : MvPolynomial (Fin 2) k) + 1)) * hu

variable (k) in
/-- The map `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3) → k[Y, R]_R`, which compares the chart `x`
with the chart `s`. -/
noncomputable def chartOneHom : ChartOne k →+* LocR k :=
  Ideal.Quotient.lift _ (chartOneEval k) fun a ha => by
    obtain ⟨b, rfl⟩ := mem_span_singleton'.1 ha
    rw [map_mul, chartOneEval_chartOnePoly, mul_zero]

theorem chartOneHom_X_zero :
    chartOneHom k (mk₁ (X 0)) = algebraMap (MvPolynomial (Fin 2) k) (LocR k) (sX k) := by
  simp [chartOneHom, chartOneEval]

theorem chartOneHom_linX (i : Fin 3) :
    chartOneHom k (mk₁ (linX ω i)) = algebraMap (MvPolynomial (Fin 2) k) (LocR k) (linY ω i) := by
  simp [chartOneHom, chartOneEval, linX, linY]

theorem IsXChart.comp_chartOneHom (hP : IsCubicPresentation k x y z)
    {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ : A →+* MvPolynomial (Fin 2) k}
    {j' : Spec (CommRingCat.of (ChartOne k)) ⟶ W} {ψ' : A →+* ChartOne k}
    (h' : IsXChart w x y z j' ψ') (h : IsSChart w x y z js ψ) :
    (algebraMap _ (LocR k)).comp ψ = (chartOneHom k).comp ψ' := by
  have hu := IsLocalization.Away.mul_invSelf (S := LocR k) (X 1 : MvPolynomial (Fin 2) k)
  refine hP.ext (RingHom.ext fun c => ?_) ?_ ?_ ?_
  · simp [h.map_algebraMap, h'.map_algebraMap, chartOneHom, chartOneEval]
  · rw [RingHom.comp_apply, RingHom.comp_apply, h.map_x, h'.map_x, chartOneHom_X_zero]
  · rw [RingHom.comp_apply, RingHom.comp_apply, h.map_y, h'.map_y, map_mul, map_mul,
      chartOneHom_X_zero]
    simp [chartOneHom, chartOneEval]
  · simp only [RingHom.comp_apply, h.map_z, h'.map_z, chartOneHom, Ideal.Quotient.lift_mk,
      chartOneEval, sX, map_neg, map_mul, map_add, map_one, map_pow, eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linear_combination ((1 + algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 0) ^ 3) ^ 2 *
      algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 1) ^ 3) * hu

variable (k) in
/-- The map `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3) → k[T]` with `X_0 ↦ 0`, `X_1 ↦ c` and
`X_2 ↦ T`, for `c^3 = -1`. -/
noncomputable def chartOneRoot (c : k) (hc : c ^ 3 = -1) : ChartOne k →+* Polynomial k :=
  Ideal.Quotient.lift _ (eval₂Hom Polynomial.C ![0, Polynomial.C c, Polynomial.X]) fun a ha => by
    obtain ⟨b, rfl⟩ := mem_span_singleton'.1 ha
    have h0 : eval₂Hom Polynomial.C ![0, Polynomial.C c, Polynomial.X] (chartOnePoly k) = 0 := by
      simp only [chartOnePoly, map_add, map_mul, map_pow, map_one, eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [← Polynomial.C_pow, hc, Polynomial.C_neg, Polynomial.C_1]
      ring
    rw [map_mul, h0, mul_zero]

/-- The ideal `(X_0, 1 + ω^i X_1)` of `k[X_0, X_1, X_2]/(X_0 X_2^2 + 1 + X_1^3)`. -/
noncomputable abbrev xIdeal (ω : k) (i : Fin 3) : Ideal (ChartOne k) :=
  span {mk₁ (X 0), mk₁ (linX ω i)}

theorem neg_omega_pow_cube (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    (-ω ^ (2 * (i : ℕ))) ^ 3 = -1 := by
  have h := omega_pow_three hω
  calc (-ω ^ (2 * (i : ℕ))) ^ 3 = -(ω ^ 3) ^ (2 * (i : ℕ)) := by ring
    _ = -1 := by rw [h, one_pow]

theorem ker_chartOneRoot (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    RingHom.ker (chartOneRoot k _ (neg_omega_pow_cube hω i)) = xIdeal ω i := by
  have hc : ω ^ (i : ℕ) * -ω ^ (2 * (i : ℕ)) = -1 := by
    have h := omega_pow_three hω
    calc ω ^ (i : ℕ) * -ω ^ (2 * (i : ℕ)) = -(ω ^ 3) ^ (i : ℕ) := by ring
      _ = -1 := by rw [h, one_pow]
  refine ker_eq_of_comp _ (Polynomial.eval₂RingHom ((mk₁).comp C) (mk₁ (X 2))) ?_ ?_
  · rw [span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨by simp [chartOneRoot], ?_⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have : chartOneRoot k _ (neg_omega_pow_cube hω i) (mk₁ (linX ω i)) =
        Polynomial.C (1 + ω ^ (i : ℕ) * -ω ^ (2 * (i : ℕ))) := by
      simp [chartOneRoot, linX]
    rw [this, hc, add_neg_cancel, Polynomial.C_0]
  · refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_))
    · simp [chartOneRoot]
    · fin_cases j
      · simp only [RingHom.comp_apply, chartOneRoot, Ideal.Quotient.lift_mk]
        simp only [Fin.zero_eta, Fin.isValue, eval₂Hom_X', Matrix.cons_val_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 (subset_span (Set.mem_insert _ _))).symm
      · simp only [RingHom.comp_apply, chartOneRoot, Ideal.Quotient.lift_mk]
        rw [Ideal.Quotient.eq, eval₂Hom_X']
        change Polynomial.eval₂RingHom ((mk₁).comp C) (mk₁ (X 2))
          (Polynomial.C (-ω ^ (2 * (i : ℕ)))) - mk₁ (X 1) ∈ xIdeal ω i
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, ← map_sub]
        have hC : (C (-ω ^ (2 * (i : ℕ))) * C (ω ^ (i : ℕ)) : MvPolynomial (Fin 3) k) = -1 := by
          rw [← map_mul, mul_comm, hc, map_neg, map_one]
        have e : (C (-ω ^ (2 * (i : ℕ))) - X 1 : MvPolynomial (Fin 3) k) =
            C (-ω ^ (2 * (i : ℕ))) * linX ω i := by
          linear_combination (-X 1 : MvPolynomial (Fin 3) k) * hC
        rw [e, map_mul]
        exact mul_mem_left _ _ (subset_span (Set.mem_insert_of_mem _ rfl))
      · simp [chartOneRoot]

theorem isPrime_xIdeal (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : (xIdeal ω i).IsPrime := by
  rw [← ker_chartOneRoot hω i]
  exact RingHom.ker_isPrime _

/-- The point `(X_0, 1 + ω^i X_1)` of the chart `x`, the generic point of `F_i` there. -/
noncomputable def xPrime (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : PrimeSpectrum (ChartOne k) :=
  ⟨xIdeal ω i, isPrime_xIdeal hω i⟩

theorem X_zero_mem_xPrime (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    mk₁ (X 0) ∈ (xPrime hω i).asIdeal :=
  subset_span (Set.mem_insert _ _)

/-- A prime of the chart `x` that contains `X_0` contains one of the points `(X_0, 1 + ω^i X_1)`. -/
theorem exists_xPrime_le (hω : ω ^ 2 + ω + 1 = 0) {p : PrimeSpectrum (ChartOne k)}
    (hp : mk₁ (X 0) ∈ p.asIdeal) : ∃ i, xPrime hω i ≤ p := by
  have h0 : mk₁ (chartOnePoly k) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)
  have h1 : mk₁ (1 + X 1 ^ 3) ∈ p.asIdeal := by
    have e : mk₁ (1 + X 1 ^ 3) = -(mk₁ (X 0) * mk₁ (X 2) ^ 2) := by
      simp only [chartOnePoly, map_add, map_mul, map_pow, map_one] at h0
      rw [map_add, map_one, map_pow]
      linear_combination h0
    rw [e]
    exact neg_mem (mul_mem_right _ _ hp)
  have key : ∀ i, mk₁ (linX ω i) ∈ p.asIdeal → ∃ i, xPrime hω i ≤ p := fun i hi => ⟨i, by
    change span _ ≤ p.asIdeal
    rw [span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hp, hi⟩⟩
  rw [one_add_X_one_pow_three_eq hω, map_mul, map_mul] at h1
  rcases p.isPrime.mem_or_mem h1 with h | h
  · rcases p.isPrime.mem_or_mem h with h | h
    · exact key 0 h
    · exact key 1 h
  · exact key 2 h

variable {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  {ψ : A →+* MvPolynomial (Fin 2) k} {j' : Spec (CommRingCat.of (ChartOne k)) ⟶ W}
  {ψ' : A →+* ChartOne k}

/-- On the chart `x`, the point `(X_0, 1 + ω^i X_1)` is `η_{F_i}`. -/
theorem IsXChart.apply_xPrime (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsXChart w x y z j' ψ')
    (h : IsSChart w x y z js ψ) (i : Fin 3) : j' (xPrime hω i) = js (primeF hω i) := by
  have := h.isOpenImmersion
  obtain ⟨p', hp', hmem⟩ := exists_apply_eq_of_comp_eq hw h.comp_eq h'.comp_eq (X 1)
    (chartOneHom k) (h'.comp_chartOneHom hP h) (primeF hω i) (X_one_notMem_primeF hω i)
  refine apply_eq_primeF_of_le h.comp_eq h.map_x hω h3 h'.comp_eq hp' ?_ ?_
  · change span _ ≤ p'.asIdeal
    rw [span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hmem _ ?_, hmem _ ?_⟩
    · rw [chartOneHom_X_zero]
      exact mem_map_of_mem _ (sX_mem_primeF hω i)
    · rw [chartOneHom_linX]
      exact mem_map_of_mem _ (mem_span_singleton_self _)
  · rw [h'.map_x]
    exact X_zero_mem_xPrime hω i

/-- On the chart `x`, a point is `η_{F_i}` exactly when it is `(X_0, 1 + ω^i X_1)`. -/
theorem IsXChart.apply_eq_primeF_iff (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsXChart w x y z j' ψ')
    (h : IsSChart w x y z js ψ) (i : Fin 3) {p : PrimeSpectrum (ChartOne k)} :
    j' p = js (primeF hω i) ↔ p = xPrime hω i := by
  have := h'.isOpenImmersion
  rw [← h'.apply_xPrime hw hP hω h3 h i]
  exact j'.isOpenEmbedding.injective.eq_iff

/-- A point of the chart `x` lying over a prime that contains `x` is a specialization of some
`η_{F_i}`. -/
theorem IsXChart.exists_specializes (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsXChart w x y z j' ψ')
    (h : IsSChart w x y z js ψ) {p : PrimeSpectrum (ChartOne k)} (hp : ψ' x ∈ p.asIdeal) :
    ∃ i, js (primeF hω i) ⤳ j' p := by
  rw [h'.map_x] at hp
  obtain ⟨i, hi⟩ := exists_xPrime_le hω hp
  exact ⟨i, h'.apply_xPrime hw hP hω h3 h i ▸ apply_specializes_apply j' hi⟩

/-- The chart `x` does not contain `η_Ẽ`. -/
theorem IsXChart.apply_ne_primeE (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsXChart w x y z j' ψ')
    (h : IsSChart w x y z js ψ) (p : PrimeSpectrum (ChartOne k)) : j' p ≠ js (primeE k) := by
  have := h.isOpenImmersion
  intro hp
  have hx := mem_apply_primeE h.comp_eq h.map_x
  rw [← hp, apply_of_comp_eq h'.comp_eq, PrimeSpectrum.comap_asIdeal, mem_comap] at hx
  obtain ⟨i, hi⟩ := h'.exists_specializes hw hP hω h3 h hx
  exact not_primeF_specializes_primeE hω i (hp ▸ hi)

end XChart

/-! ### The generic points `η_Ẽ` and `η_{F_i}` of `W` -/

section Points

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {x y z : A} {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}

/-- `W` has a chart `s` in the orientation `(x, y)`. -/
theorem exists_isSChart (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    ∃ (js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W)
      (ψ : A →+* MvPolynomial (Fin 2) k), IsSChart w x y z js ψ := by
  obtain ⟨⟨ψ, ⟨j, hj, hjw⟩, hk, hx, hy, hz⟩, -⟩ := exists_isOpenChart_s hP hf hw
  exact ⟨j, ψ, ⟨hj, hjw, hk, hx, hy, hz⟩⟩

/-- `W` has a chart `s` in the orientation `(y, x)`. -/
theorem exists_isSChart_swap (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    ∃ (js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W)
      (ψ : A →+* MvPolynomial (Fin 2) k), IsSChart w y x z js ψ := by
  obtain ⟨-, ⟨ψ, ⟨j, hj, hjw⟩, hk, hy, hx, hz⟩⟩ := exists_isOpenChart_s hP hf hw
  exact ⟨j, ψ, ⟨hj, hjw, hk, hy, hx, hz⟩⟩

/-- The chart `s` of `W` in the orientation `(x, y)` used to define `η_Ẽ` and `η_{F_i}`. -/
noncomputable def sChart (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W :=
  (exists_isSChart hP hf hw).choose

theorem exists_isSChart_sChart (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    ∃ ψ : A →+* MvPolynomial (Fin 2) k, IsSChart w x y z (sChart hP hf hw) ψ :=
  (exists_isSChart hP hf hw).choose_spec

instance (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) :
    IsOpenImmersion (sChart hP hf hw) :=
  (exists_isSChart_sChart hP hf hw).choose_spec.isOpenImmersion

/-- **The generic point `η_Ẽ` of `Ẽ`**: the point `(R)` of the chart `s`. -/
noncomputable def etaE (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) : W :=
  sChart hP hf hw (primeE k)

/-- **The generic point `η_{F_i}` of `F_i`**: the point `(1 + ω^i Y)` of the chart `s`. -/
noncomputable def etaF (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : W :=
  sChart hP hf hw (primeF hω i)

variable (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
  (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
include hP hf hw

/-- Every chart `s` in the orientation `(x, y)` sends `(R)` to `η_Ẽ`. -/
theorem IsSChart.apply_primeE_eq {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w x y z js ψ) (hω : ω ^ 2 + ω + 1 = 0) :
    js (primeE k) = etaE hP hf hw := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  obtain ⟨js', ψ', h'⟩ := exists_isSChart_swap hP hf hw
  exact (IsSChart.swap_apply_primeE hw hP hω h h').symm.trans
    (IsSChart.swap_apply_primeE hw hP hω h₀ h')

/-- Every chart `s` in the orientation `(x, y)` sends `(1 + ω^i Y)` to `η_{F_i}`. -/
theorem IsSChart.apply_primeF_eq {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w x y z js ψ) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (i : Fin 3) : js (primeF hω i) = etaF hP hf hw hω i := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  obtain ⟨js', ψ', h'⟩ := exists_isSChart_swap hP hf hw
  exact (IsSChart.swap_apply_primeF hw hP hω h3 h h' i).symm.trans
    (IsSChart.swap_apply_primeF hw hP hω h3 h₀ h' i)

/-- Every chart `s` in the orientation `(y, x)` sends `(R)` to `η_Ẽ`. -/
theorem IsSChart.swap_apply_primeE_eq {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w y x z js ψ) (hω : ω ^ 2 + ω + 1 = 0) :
    js (primeE k) = etaE hP hf hw := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact IsSChart.swap_apply_primeE hw hP hω h₀ h

/-- Every chart `s` in the orientation `(y, x)` sends `(1 + ω^{2i} Y)` to `η_{F_i}`. -/
theorem IsSChart.swap_apply_primeF_eq {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w y x z js ψ) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (i : Fin 3) : js (primeF (omega_sq hω) i) = etaF hP hf hw hω i := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact IsSChart.swap_apply_primeF hw hP hω h3 h₀ h i

/-- On a chart `s` in the orientation `(x, y)`, a point is `η_Ẽ` exactly when it is `(R)`. -/
theorem IsSChart.apply_eq_etaE_iff {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w x y z js ψ) (hω : ω ^ 2 + ω + 1 = 0)
    {p : PrimeSpectrum (MvPolynomial (Fin 2) k)} : js p = etaE hP hf hw ↔ p = primeE k := by
  have := h.isOpenImmersion
  rw [← h.apply_primeE_eq hP hf hw hω]
  exact js.isOpenEmbedding.injective.eq_iff

/-- On a chart `s` in the orientation `(x, y)`, a point is `η_{F_i}` exactly when it is
`(1 + ω^i Y)`. -/
theorem IsSChart.apply_eq_etaF_iff {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w x y z js ψ) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (i : Fin 3) {p : PrimeSpectrum (MvPolynomial (Fin 2) k)} :
    js p = etaF hP hf hw hω i ↔ p = primeF hω i := by
  have := h.isOpenImmersion
  rw [← h.apply_primeF_eq hP hf hw hω h3 i]
  exact js.isOpenEmbedding.injective.eq_iff

/-- On a chart `x` in the orientation `(x, y)`, the point `(X_0, 1 + ω^i X_1)` is `η_{F_i}`. -/
theorem IsXChart.apply_xPrime_eq {j : Spec (CommRingCat.of (ChartOne k)) ⟶ W}
    {ψ : A →+* ChartOne k} (h : IsXChart w x y z j ψ) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (i : Fin 3) : j (xPrime hω i) = etaF hP hf hw hω i := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact h.apply_xPrime hw hP hω h3 h₀ i

/-- On a chart `x` in the orientation `(x, y)`, a point is `η_{F_i}` exactly when it is
`(X_0, 1 + ω^i X_1)`. -/
theorem IsXChart.apply_eq_etaF_iff {j : Spec (CommRingCat.of (ChartOne k)) ⟶ W}
    {ψ : A →+* ChartOne k} (h : IsXChart w x y z j ψ) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (i : Fin 3) {p : PrimeSpectrum (ChartOne k)} :
    j p = etaF hP hf hw hω i ↔ p = xPrime hω i := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact h.apply_eq_primeF_iff hw hP hω h3 h₀ i

/-- A chart `x` in the orientation `(x, y)` does not contain `η_Ẽ`. -/
theorem IsXChart.apply_ne_etaE {j : Spec (CommRingCat.of (ChartOne k)) ⟶ W}
    {ψ : A →+* ChartOne k} (h : IsXChart w x y z j ψ) (hω : ω ^ 2 + ω + 1 = 0)
    (h3 : (3 : k) ≠ 0) (p : PrimeSpectrum (ChartOne k)) : j p ≠ etaE hP hf hw := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact h.apply_ne_primeE hw hP hω h3 h₀ p

/-- **`η_Ẽ` is the generic point of a prime divisor of `W`.** -/
theorem isPrimeDivisorPoint_etaE : IsPrimeDivisorPoint (etaE hP hf hw) :=
  isPrimeDivisorPoint_primeE

/-- **`η_{F_i}` is the generic point of a prime divisor of `W`.** -/
theorem isPrimeDivisorPoint_etaF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    IsPrimeDivisorPoint (etaF hP hf hw hω i) :=
  isPrimeDivisorPoint_primeF hω i

theorem not_etaE_specializes_etaF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ etaE hP hf hw ⤳ etaF hP hf hw hω i :=
  not_primeE_specializes_primeF hω i

theorem not_etaF_specializes_etaE (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    ¬ etaF hP hf hw hω i ⤳ etaE hP hf hw :=
  not_primeF_specializes_primeE hω i

theorem not_etaF_specializes_etaF (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) : ¬ etaF hP hf hw hω i ⤳ etaF hP hf hw hω j :=
  not_primeF_specializes_primeF hω h3 hij

theorem etaE_ne_etaF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    etaE hP hf hw ≠ etaF hP hf hw hω i := fun h =>
  not_etaE_specializes_etaF hP hf hw hω i (specializes_of_eq h)

theorem etaF_injective (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) :
    Function.Injective (etaF hP hf hw hω) := fun i j h => by
  by_contra hij
  exact not_etaF_specializes_etaF hP hf hw hω h3 hij (specializes_of_eq h)

/-- A point of `W` lying over a prime containing `x` that generizes `η_Ẽ` is `η_Ẽ`. -/
theorem eq_etaE_of_specializes (hω : ω ^ 2 + ω + 1 = 0) {P : W} (hP' : P ⤳ etaE hP hf hw)
    (hx : x ∈ PrimeSpectrum.asIdeal (w P)) : P = etaE hP hf hw := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact eq_primeE_of_specializes h₀.comp_eq h₀.map_x hω hP' hx

/-- A point of `W` lying over a prime containing `x` that generizes `η_{F_i}` is `η_{F_i}`. -/
theorem eq_etaF_of_specializes (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i : Fin 3} {P : W}
    (hP' : P ⤳ etaF hP hf hw hω i) (hx : x ∈ PrimeSpectrum.asIdeal (w P)) :
    P = etaF hP hf hw hω i := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact eq_primeF_of_specializes h₀.comp_eq h₀.map_x hω h3 hP' hx

end Points

/-! ### Two lines `1 + ω^i Y` and `1 + ω^j Y` do not meet -/

section Lines

variable {k : Type u} [Field k] {ω : k}

theorem omega_pow_ne (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ω ^ (i : ℕ) ≠ ω ^ (j : ℕ) := fun h => by
  have e := eval_linY_root hω i
  rw [eval_linY] at e
  refine eval_linY_root_ne hω h3 hij ?_
  rwa [eval_linY, ← h]

/-- If `1 + g(a) t` and `1 + g(b) t` lie in a proper ideal, then `a = b`. -/
theorem eq_of_one_add_mul_mem {R : Type*} [CommRing R] (g : k →+* R) {p : Ideal R} (hp : p ≠ ⊤)
    {a b : k} (t : R) (ha : 1 + g a * t ∈ p) (hb : 1 + g b * t ∈ p) : a = b := by
  by_contra hab
  have e : g (b - a) = g b * (1 + g a * t) - g a * (1 + g b * t) := by rw [map_sub]; ring
  have hmem : g (b - a) ∈ p := e ▸ sub_mem (mul_mem_left _ _ ha) (mul_mem_left _ _ hb)
  exact hp (eq_top_of_isUnit_mem _ hmem ((sub_ne_zero.2 (Ne.symm hab)).isUnit.map g))

/-- The images of `1 + ω^i Y` and `1 + ω^j Y`, for `i ≠ j`, do not lie in a common proper
ideal. -/
theorem not_linY_mem_and_mem {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) k →+* R)
    {p : Ideal R} (hp : p ≠ ⊤) (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) (hi : f (linY ω i) ∈ p) (hj : f (linY ω j) ∈ p) : False := by
  simp only [linY, map_add, map_one, map_mul] at hi hj
  exact omega_pow_ne hω h3 hij (eq_of_one_add_mul_mem (f.comp C) hp (f (X 0)) hi hj)

theorem not_primeF_le_and_le (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) (p : PrimeSpectrum (MvPolynomial (Fin 2) k)) (hi : primeF hω i ≤ p)
    (hj : primeF hω j ≤ p) : False :=
  not_linY_mem_and_mem (RingHom.id _) p.isPrime.ne_top hω h3 hij
    (hi (mem_span_singleton_self _)) (hj (mem_span_singleton_self _))

local notation "mk₁" => Ideal.Quotient.mk (span {chartOnePoly k})

theorem not_xPrime_le_and_le (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) (p : PrimeSpectrum (ChartOne k)) (hi : xPrime hω i ≤ p)
    (hj : xPrime hω j ≤ p) : False := by
  have hi' : mk₁ (linX ω i) ∈ p.asIdeal := hi (subset_span (Set.mem_insert_of_mem _ rfl))
  have hj' : mk₁ (linX ω j) ∈ p.asIdeal := hj (subset_span (Set.mem_insert_of_mem _ rfl))
  simp only [linX, map_add, map_one, map_mul] at hi' hj'
  exact omega_pow_ne hω h3 hij (eq_of_one_add_mul_mem ((Ideal.Quotient.mk (span {chartOnePoly k})).comp C)
    p.isPrime.ne_top (mk₁ (X 1)) hi' hj')

end Lines

/-! ### The charts `z_1` -/

section ZOneChart

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}

local notation "u₂" => algebraMap (MvPolynomial (Fin 2) k) (ChartTwo k)

variable (w) in
/-- The chart `z_1` of `W` in the orientation `(x, y)`: an open immersion
`j : Spec k[Y, W, W⁻¹] ⟶ W` over `ψ` with `x ↦ -(1 + Y^3) W^2`, `y ↦ -(1 + Y^3) W^2 Y` and
`z ↦ (1 + Y^3)^2 W^3`. -/
structure IsZOneChart (x y z : A) (j : Spec (CommRingCat.of (ChartTwo k)) ⟶ W)
    (ψ : A →+* ChartTwo k) : Prop where
  isOpenImmersion : IsOpenImmersion j
  comp_eq : j ≫ w = Spec.map (CommRingCat.ofHom ψ)
  map_algebraMap (c : k) : ψ (algebraMap k A c) = u₂ (C c)
  map_x : ψ x = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2)
  map_y : ψ y = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) * u₂ (X 0)
  map_z : ψ z = -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) * -((1 + u₂ (X 0) ^ 3) * u₂ (X 1))

variable (k) in
/-- The map `k[Y, W] → k[Y, R]_R` with `Y ↦ Y` and `W ↦ -R`. -/
noncomputable def chartTwoEval : MvPolynomial (Fin 2) k →+* LocR k :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin 2) k) (LocR k)).comp C)
    ![algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 0),
      -algebraMap (MvPolynomial (Fin 2) k) (LocR k) (X 1)]

theorem isUnit_chartTwoEval_X_one : IsUnit (chartTwoEval k (X 1)) := by
  simp only [chartTwoEval, eval₂Hom_X', Matrix.cons_val_one]
  exact (IsLocalization.Away.algebraMap_isUnit (X 1 : MvPolynomial (Fin 2) k)).neg

variable (k) in
/-- The map `k[Y, W, W⁻¹] → k[Y, R]_R` with `Y ↦ Y` and `W ↦ -R`, which compares the chart `z_1`
with the chart `s`. -/
noncomputable def chartTwoHom : ChartTwo k →+* LocR k :=
  IsLocalization.Away.lift (X 1 : MvPolynomial (Fin 2) k) isUnit_chartTwoEval_X_one

theorem chartTwoHom_algebraMap (a : MvPolynomial (Fin 2) k) :
    chartTwoHom k (u₂ a) = chartTwoEval k a :=
  IsLocalization.Away.lift_eq _ _ a

theorem chartTwoEval_linY (i : Fin 3) :
    chartTwoEval k (linY ω i) = algebraMap (MvPolynomial (Fin 2) k) (LocR k) (linY ω i) := by
  simp [chartTwoEval, linY]

theorem IsZOneChart.comp_chartTwoHom (hP : IsCubicPresentation k x y z)
    {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W} {ψ : A →+* MvPolynomial (Fin 2) k}
    {j : Spec (CommRingCat.of (ChartTwo k)) ⟶ W} {ψ' : A →+* ChartTwo k}
    (h' : IsZOneChart w x y z j ψ') (h : IsSChart w x y z js ψ) :
    (algebraMap _ (LocR k)).comp ψ = (chartTwoHom k).comp ψ' := by
  refine hP.ext (RingHom.ext fun c => ?_) ?_ ?_ ?_
  · simp [h.map_algebraMap, h'.map_algebraMap, chartTwoHom_algebraMap, chartTwoEval]
  all_goals
    simp only [RingHom.comp_apply, h.map_x, h'.map_x, h.map_y, h'.map_y, h.map_z, h'.map_z, sX,
      map_neg, map_mul, map_add, map_one, map_pow, chartTwoHom_algebraMap, chartTwoEval,
      eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem disjoint_powers_of_notMem {R : Type*} [CommRing R] {r : R} {Q : Ideal R} [hQ : Q.IsPrime]
    (hr : r ∉ Q) : Disjoint (Submonoid.powers r : Set R) Q := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ h
  exact hr (hQ.mem_of_pow_mem n h)

/-- The point `(1 + ω^i Y)` of the chart `z_1`, the generic point of `F_i` there. -/
noncomputable def zOnePrime (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : PrimeSpectrum (ChartTwo k) :=
  ⟨(primeF hω i).asIdeal.map u₂, IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers (X 1)) _ _ (primeF hω i).isPrime
    (disjoint_powers_of_notMem (X_one_notMem_primeF hω i))⟩

theorem zOnePrime_le_iff (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) {p : PrimeSpectrum (ChartTwo k)} :
    zOnePrime hω i ≤ p ↔ u₂ (linY ω i) ∈ p.asIdeal := by
  change Ideal.map u₂ (span {linY ω i}) ≤ p.asIdeal ↔ _
  rw [Ideal.map_span, Set.image_singleton, span_le, Set.singleton_subset_iff, SetLike.mem_coe]

theorem not_zOnePrime_le_and_le (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i j : Fin 3}
    (hij : i ≠ j) (p : PrimeSpectrum (ChartTwo k)) (hi : zOnePrime hω i ≤ p)
    (hj : zOnePrime hω j ≤ p) : False :=
  not_linY_mem_and_mem u₂ p.isPrime.ne_top hω h3 hij ((zOnePrime_le_iff hω i).1 hi)
    ((zOnePrime_le_iff hω j).1 hj)

/-- A prime of the chart `z_1` that contains the image of `x` contains one of the points
`(1 + ω^i Y)`. -/
theorem exists_zOnePrime_le (hω : ω ^ 2 + ω + 1 = 0) {p : PrimeSpectrum (ChartTwo k)}
    (hp : -((1 + u₂ (X 0) ^ 3) * u₂ (X 1) ^ 2) ∈ p.asIdeal) : ∃ i, zOnePrime hω i ≤ p := by
  have hu : IsUnit (u₂ (X 1) ^ 2) :=
    (IsLocalization.Away.algebraMap_isUnit (X 1 : MvPolynomial (Fin 2) k)).pow 2
  rw [neg_mem_iff] at hp
  have h1 : u₂ (1 + X 0 ^ 3) ∈ p.asIdeal := by
    rw [map_add, map_one, map_pow]
    exact (p.isPrime.mem_or_mem hp).resolve_right fun h =>
      p.isPrime.ne_top (eq_top_of_isUnit_mem _ h hu)
  rw [one_add_X_pow_three_eq hω, map_mul, map_mul] at h1
  simp only [zOnePrime_le_iff]
  rcases p.isPrime.mem_or_mem h1 with h | h
  · rcases p.isPrime.mem_or_mem h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · exact ⟨2, h⟩

variable {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  {ψ : A →+* MvPolynomial (Fin 2) k} {j : Spec (CommRingCat.of (ChartTwo k)) ⟶ W}
  {ψ' : A →+* ChartTwo k}

/-- On the chart `z_1`, the point `(1 + ω^i Y)` is `η_{F_i}`. -/
theorem IsZOneChart.apply_zOnePrime (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsZOneChart w x y z j ψ')
    (h : IsSChart w x y z js ψ) (i : Fin 3) : j (zOnePrime hω i) = js (primeF hω i) := by
  have := h.isOpenImmersion
  obtain ⟨p', hp', hmem⟩ := exists_apply_eq_of_comp_eq hw h.comp_eq h'.comp_eq (X 1)
    (chartTwoHom k) (h'.comp_chartTwoHom hP h) (primeF hω i) (X_one_notMem_primeF hω i)
  refine apply_eq_primeF_of_le h.comp_eq h.map_x hω h3 h'.comp_eq hp' ?_ ?_
  · rw [zOnePrime_le_iff]
    refine hmem _ ?_
    rw [chartTwoHom_algebraMap, chartTwoEval_linY]
    exact mem_map_of_mem _ (mem_span_singleton_self _)
  · have e : ψ' x = u₂ (sX k) := by
      rw [h'.map_x]
      simp only [sX, map_neg, map_mul, map_add, map_one, map_pow]
    change ψ' x ∈ Ideal.map u₂ (primeF hω i).asIdeal
    rw [e]
    exact mem_map_of_mem _ (sX_mem_primeF hω i)

/-- On the chart `z_1`, a point is `η_{F_i}` exactly when it is `(1 + ω^i Y)`. -/
theorem IsZOneChart.apply_eq_primeF_iff (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsZOneChart w x y z j ψ')
    (h : IsSChart w x y z js ψ) (i : Fin 3) {p : PrimeSpectrum (ChartTwo k)} :
    j p = js (primeF hω i) ↔ p = zOnePrime hω i := by
  have := h'.isOpenImmersion
  rw [← h'.apply_zOnePrime hw hP hω h3 h i]
  exact j.isOpenEmbedding.injective.eq_iff

/-- A point of the chart `z_1` lying over a prime that contains `x` is a specialization of some
`η_{F_i}`. -/
theorem IsZOneChart.exists_specializes (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (h' : IsZOneChart w x y z j ψ')
    (h : IsSChart w x y z js ψ) {p : PrimeSpectrum (ChartTwo k)} (hp : ψ' x ∈ p.asIdeal) :
    ∃ i, js (primeF hω i) ⤳ j p := by
  rw [h'.map_x] at hp
  obtain ⟨i, hi⟩ := exists_zOnePrime_le hω hp
  exact ⟨i, h'.apply_zOnePrime hw hP hω h3 h i ▸ apply_specializes_apply j hi⟩

end ZOneChart

/-! ### The support of `𝔪 O_W` and the intersections of the components -/

section Support

open Scheme.IdealSheafData in
/-- A point `P` of `W` lies in the support of `J O_W` exactly when `J` lies in the prime `f(P)`. -/
theorem mem_support_comap_specIdealSheaf {R : Type u} [CommRing R] {W : Scheme.{u}}
    (f : W ⟶ Spec (CommRingCat.of R)) (J : Ideal R) (P : W) :
    P ∈ ((specIdealSheaf J).comap f).support ↔ J ≤ PrimeSpectrum.asIdeal (f P) := by
  rw [support_comap]
  change f P ∈ ((specIdealSheaf J).support : Set (Spec (CommRingCat.of R))) ↔ _
  rw [specIdealSheaf, coe_support_ofIdealTop]
  simp only [Ideal.map, Scheme.zeroLocus_span]
  rw [Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of R) (J : Set R)]
  exact PrimeSpectrum.mem_zeroLocus _ _

theorem maxIdeal_le_iff {R : Type*} [CommRing R] {x y z : R} {I : Ideal R} :
    maxIdeal x y z ≤ I ↔ x ∈ I ∧ y ∈ I ∧ z ∈ I := by
  rw [maxIdeal, span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  rfl

variable {k : Type u} [Field k] {ω : k}

/-- A prime of `k[Y, R]` that contains `s = -(1 + Y^3) R^2` contains `(R)` or some
`(1 + ω^i Y)`. -/
theorem primeE_le_or_exists_primeF_le (hω : ω ^ 2 + ω + 1 = 0)
    {p : PrimeSpectrum (MvPolynomial (Fin 2) k)} (hp : sX k ∈ p.asIdeal) :
    primeE k ≤ p ∨ ∃ i, primeF hω i ≤ p := by
  rcases X_one_mem_or_exists_linY_mem hω hp with h | ⟨i, h⟩
  · exact Or.inl (show span {X 1} ≤ p.asIdeal from (span_singleton_le_iff_mem _).2 h)
  · exact Or.inr ⟨i, show span {linY ω i} ≤ p.asIdeal from (span_singleton_le_iff_mem _).2 h⟩

variable (ω) in
/-- The point `(Y + ω^{2i}, R)` of the chart `s`, where `Ẽ` meets `F_i`. -/
noncomputable def meetPrime (i : Fin 3) : PrimeSpectrum (MvPolynomial (Fin 2) k) :=
  ⟨RingHom.ker (eval ![-ω ^ (2 * (i : ℕ)), 0]), RingHom.ker_isPrime _⟩

theorem primeE_le_meetPrime (i : Fin 3) : primeE k ≤ meetPrime ω i := by
  change span {X 1} ≤ RingHom.ker _
  rw [span_singleton_le_iff_mem, RingHom.mem_ker, eval_X]
  rfl

theorem primeF_le_meetPrime (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) : primeF hω i ≤ meetPrime ω i := by
  change span {linY ω i} ≤ RingHom.ker _
  have e := eval_linY_root hω i
  rw [eval_linY] at e
  rw [span_singleton_le_iff_mem, RingHom.mem_ker, eval_linY]
  exact e

/-- If an open chart `j` sends `p₁` and `p₂` to `η₁` and `η₂`, and no prime contains both `p₁`
and `p₂`, then no point of the chart is a common specialization of `η₁` and `η₂`. -/
theorem not_specializes_and_specializes {R : Type u} [CommRing R] {W : Scheme.{u}}
    (j : Spec (CommRingCat.of R) ⟶ W) [IsOpenImmersion j] {η₁ η₂ : W} {p₁ p₂ : PrimeSpectrum R}
    (h₁ : j p₁ = η₁) (h₂ : j p₂ = η₂) (h : ∀ q : PrimeSpectrum R, p₁ ≤ q → p₂ ≤ q → False)
    (q : PrimeSpectrum R) (hq₁ : η₁ ⤳ j q) (hq₂ : η₂ ⤳ j q) : False := by
  rw [← h₁, apply_specializes_apply_iff] at hq₁
  rw [← h₂, apply_specializes_apply_iff] at hq₂
  exact h q hq₁ hq₂

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}

omit [IsNoetherianRing A] in
theorem IsSChart.maxIdeal_le {js : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
    {ψ : A →+* MvPolynomial (Fin 2) k} (h : IsSChart w x y z js ψ)
    {p : PrimeSpectrum (MvPolynomial (Fin 2) k)} (hp : sX k ∈ p.asIdeal) :
    maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w (js p)) := by
  rw [apply_of_comp_eq h.comp_eq, maxIdeal_le_iff]
  simp only [PrimeSpectrum.comap_asIdeal, mem_comap, h.map_x, h.map_y, h.map_z]
  exact ⟨hp, mul_mem_right _ _ hp, mul_mem_right _ _ hp⟩

omit [IsNoetherianRing A] in
theorem mem_of_comp_eq {C : Type u} [CommRing C] {j : Spec (CommRingCat.of C) ⟶ W}
    {ψ : A →+* C} (hj : j ≫ w = Spec.map (CommRingCat.ofHom ψ)) {p : PrimeSpectrum C} {a : A}
    (h : a ∈ PrimeSpectrum.asIdeal (w (j p))) : ψ a ∈ p.asIdeal := by
  rwa [apply_of_comp_eq hj, PrimeSpectrum.comap_asIdeal, mem_comap] at h

omit [IsNoetherianRing A] in
theorem maxIdeal_le_of_specializes {P Q : W} (h : P ⤳ Q)
    (hP' : maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w P)) :
    maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w Q) :=
  hP'.trans ((PrimeSpectrum.le_iff_specializes _ _).2 (h.map w.continuous))

variable (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
  (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
include hP hf hw

theorem maxIdeal_le_etaE : maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w (etaE hP hf hw)) := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact h₀.maxIdeal_le sX_mem_primeE

theorem maxIdeal_le_etaF (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w (etaF hP hf hw hω i)) := by
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  exact h₀.maxIdeal_le (sX_mem_primeF hω i)

/-- A point of `W` whose image lies on the closed point `𝔪` is a specialization of `η_Ẽ` or of
some `η_{F_i}`. -/
theorem specializes_of_maxIdeal_le (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {P : W}
    (hm : maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w P)) :
    etaE hP hf hw ⤳ P ∨ ∃ i, etaF hP hf hw hω i ⤳ P := by
  obtain ⟨hx, hy, hz⟩ := maxIdeal_le_iff.1 hm
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  obtain ⟨js₁, ψ₁, h₁⟩ := exists_isSChart_swap hP hf hw
  have hω' := omega_sq hω
  rcases exists_isOpenChartAt_of_isBlowup_mul_idealJ hP hf hw P with
    ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, hk, ha, hb, hc⟩ |
      ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, hk, ha, hb, hc⟩ | ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, hk, ha, hb, hc⟩⟩ |
    ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, -, hu, -, -⟩
  · have h : IsXChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    replace hx := mem_of_comp_eq hjw hx
    exact Or.inr (h.exists_specializes hw hP hω h3 h₀ hx)
  · have h : IsZOneChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    replace hx := mem_of_comp_eq hjw hx
    exact Or.inr (h.exists_specializes hw hP hω h3 h₀ hx)
  · have h : IsSChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    replace hx := mem_of_comp_eq hjw hx
    rw [ha] at hx
    rcases primeE_le_or_exists_primeF_le hω hx with hle | ⟨i, hle⟩
    · exact Or.inl (h.apply_primeE_eq hP hf hw hω ▸ apply_specializes_apply j hle)
    · exact Or.inr ⟨i, h.apply_primeF_eq hP hf hw hω h3 i ▸ apply_specializes_apply j hle⟩
  · have h : IsXChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    replace hy := mem_of_comp_eq hjw hy
    obtain ⟨i, hi⟩ := h.exists_specializes hw hP.swap hω' h3 h₁ hy
    exact Or.inr ⟨i, h₁.swap_apply_primeF_eq hP hf hw hω h3 i ▸ hi⟩
  · have h : IsZOneChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    replace hy := mem_of_comp_eq hjw hy
    obtain ⟨i, hi⟩ := h.exists_specializes hw hP.swap hω' h3 h₁ hy
    exact Or.inr ⟨i, h₁.swap_apply_primeF_eq hP hf hw hω h3 i ▸ hi⟩
  · have h : IsSChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    replace hy := mem_of_comp_eq hjw hy
    rw [ha] at hy
    rcases primeE_le_or_exists_primeF_le hω' hy with hle | ⟨i, hle⟩
    · exact Or.inl (h.swap_apply_primeE_eq hP hf hw hω ▸ apply_specializes_apply j hle)
    · exact Or.inr ⟨i, h.swap_apply_primeF_eq hP hf hw hω h3 i ▸ apply_specializes_apply j hle⟩
  · replace hz := mem_of_comp_eq hjw hz
    exact (q.isPrime.ne_top (eq_top_of_isUnit_mem _ hz hu)).elim

/-- **The support of `𝔪 O_W`** is the union of the closures `Ẽ` of `η_Ẽ` and `F_i` of
`η_{F_i}`. -/
theorem support_comap_maxIdeal (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) :
    (((specIdealSheaf (maxIdeal x y z)).comap w).support : Set W) =
      closure {etaE hP hf hw} ∪ ⋃ i, closure {etaF hP hf hw hω i} := by
  ext P
  simp only [SetLike.mem_coe, mem_support_comap_specIdealSheaf, Set.mem_union, Set.mem_iUnion,
    ← specializes_iff_mem_closure]
  refine ⟨specializes_of_maxIdeal_le hP hf hw hω h3, ?_⟩
  rintro (h | ⟨i, h⟩)
  · exact maxIdeal_le_of_specializes h (maxIdeal_le_etaE hP hf hw)
  · exact maxIdeal_le_of_specializes h (maxIdeal_le_etaF hP hf hw hω i)

/-- **`Ẽ` meets each `F_i`**, at the point `(Y + ω^{2i}, R)` of the chart `s`. -/
theorem closure_etaE_inter_closure_etaF_nonempty (hω : ω ^ 2 + ω + 1 = 0) (i : Fin 3) :
    (closure {etaE hP hf hw} ∩ closure {etaF hP hf hw hω i}).Nonempty :=
  ⟨sChart hP hf hw (meetPrime ω i),
    specializes_iff_mem_closure.1 (apply_specializes_apply _ (primeE_le_meetPrime i)),
    specializes_iff_mem_closure.1 (apply_specializes_apply _ (primeF_le_meetPrime hω i))⟩

/-- **The curves `F_i` and `F_j` are disjoint** for `i ≠ j`. -/
theorem closure_etaF_inter_closure_etaF (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) {i i' : Fin 3}
    (hii' : i ≠ i') : closure {etaF hP hf hw hω i} ∩ closure {etaF hP hf hw hω i'} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun P ⟨hPi, hPi'⟩ => ?_
  rw [← specializes_iff_mem_closure] at hPi hPi'
  have hm := maxIdeal_le_of_specializes hPi (maxIdeal_le_etaF hP hf hw hω i)
  obtain ⟨-, -, hz⟩ := maxIdeal_le_iff.1 hm
  obtain ⟨ψ₀, h₀⟩ := exists_isSChart_sChart hP hf hw
  obtain ⟨js₁, ψ₁, h₁⟩ := exists_isSChart_swap hP hf hw
  have hω' := omega_sq hω
  rcases exists_isOpenChartAt_of_isBlowup_mul_idealJ hP hf hw P with
    ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, hk, ha, hb, hc⟩ |
      ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, hk, ha, hb, hc⟩ | ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, hk, ha, hb, hc⟩⟩ |
    ⟨ψ, ⟨j, hj, ⟨q, rfl⟩, hjw⟩, -, hu, -, -⟩
  · have h : IsXChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    exact not_specializes_and_specializes j (h.apply_xPrime_eq hP hf hw hω h3 i)
      (h.apply_xPrime_eq hP hf hw hω h3 i') (not_xPrime_le_and_le hω h3 hii') q hPi hPi'
  · have h : IsZOneChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    exact not_specializes_and_specializes j (h.apply_zOnePrime hw hP hω h3 h₀ i)
      (h.apply_zOnePrime hw hP hω h3 h₀ i') (not_zOnePrime_le_and_le hω h3 hii') q hPi hPi'
  · have h : IsSChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    exact not_specializes_and_specializes j (h.apply_primeF_eq hP hf hw hω h3 i)
      (h.apply_primeF_eq hP hf hw hω h3 i') (not_primeF_le_and_le hω h3 hii') q hPi hPi'
  · have h : IsXChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    exact not_specializes_and_specializes j
      ((h.apply_xPrime hw hP.swap hω' h3 h₁ i).trans (h₁.swap_apply_primeF_eq hP hf hw hω h3 i))
      ((h.apply_xPrime hw hP.swap hω' h3 h₁ i').trans (h₁.swap_apply_primeF_eq hP hf hw hω h3 i'))
      (not_xPrime_le_and_le hω' h3 hii') q hPi hPi'
  · have h : IsZOneChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    exact not_specializes_and_specializes j
      ((h.apply_zOnePrime hw hP.swap hω' h3 h₁ i).trans
        (h₁.swap_apply_primeF_eq hP hf hw hω h3 i))
      ((h.apply_zOnePrime hw hP.swap hω' h3 h₁ i').trans
        (h₁.swap_apply_primeF_eq hP hf hw hω h3 i'))
      (not_zOnePrime_le_and_le hω' h3 hii') q hPi hPi'
  · have h : IsSChart w _ _ z j ψ := ⟨hj, hjw, hk, ha, hb, hc⟩
    exact not_specializes_and_specializes j (h.swap_apply_primeF_eq hP hf hw hω h3 i)
      (h.swap_apply_primeF_eq hP hf hw hω h3 i') (not_primeF_le_and_le hω' h3 hii') q hPi hPi'
  · replace hz := mem_of_comp_eq hjw hz
    exact q.isPrime.ne_top (eq_top_of_isUnit_mem _ hz hu)

end Support

end Singularity.DFourOneIdeal
