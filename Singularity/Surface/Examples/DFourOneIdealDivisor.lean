/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Examples.DFourOneIdealOrder

/-!
# `𝔪 𝒪_W` is the ideal of `2 Ẽ + F_0 + F_1 + F_2` in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(d).

Let `A = k[x, y, z]/(z^2 + x^3 + y^3)`, let `ω ∈ k` satisfy `ω^2 + ω + 1 = 0` with `3 ≠ 0` in
`k`, and let `w : W ⟶ X = Spec A` be the blowup along `𝔪 J`. Claim (d) of Proposition 2.5.2 says
that `𝔪 𝒪_W` is the invertible ideal of the divisor `2 Ẽ + F_0 + F_1 + F_2`. The ideal sheaf is
invertible (`Singularity.DFourOneIdeal.isInvertibleIdealSheaf_comap_maxIdeal`), its orders along
`Ẽ` and `F_i` are `2` and `1` (`Singularity.DFourOneIdeal.ordAt_etaE`,
`Singularity.DFourOneIdeal.ordAt_etaF`), and its support is `Ẽ ∪ F_0 ∪ F_1 ∪ F_2`
(`Singularity.DFourOneIdeal.support_comap_maxIdeal`). A generic point of a prime divisor in the
support specializes from `η_Ẽ` or from some `η_{F_i}`, and two generic points of prime divisors
related by specialization are equal, so it is one of these four points. Off the support the order
is `0`.

## Main definitions

* `Singularity.DFourOneIdeal.divisorD`: the divisor `2 Ẽ + F_0 + F_1 + F_2` of `W`.

## Main results

* `Singularity.eq_of_specializes_of_isPrimeDivisorPoint`: two generic points of prime divisors
  related by specialization are equal.
* `Singularity.DFourOneIdeal.isIdealOfDivisor_comap_maxIdeal`: Proposition 2.5.2(d), `𝔪 𝒪_W` is
  the invertible ideal of `2 Ẽ + F_0 + F_1 + F_2`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing Singularity.Algebra

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- Two generic points of prime divisors related by specialization are equal. If `η ⤳ y`, the
local ring at `η` is the localization of the local ring at `y` at a prime `𝔭`, so `𝔭` has height
`1`, the height of the maximal ideal of `𝒪_{X,y}`. Hence `𝔭` is the maximal ideal and `η = y`. -/
theorem eq_of_specializes_of_isPrimeDivisorPoint {η y : X} (h : η ⤳ y)
    (hη : IsPrimeDivisorPoint η) (hy : IsPrimeDivisorPoint y) : η = y := by
  let _ : Algebra (X.presheaf.stalk y) (X.presheaf.stalk η) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let p := (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes h).hom
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : IsLocalization.AtPrime (X.presheaf.stalk η) p :=
    isLocalization_atPrime_of_specializes h p rfl
  have hp : p.height = 1 := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height p (X.presheaf.stalk η)
    rw [show ringKrullDim (X.presheaf.stalk η) = 1 from hη] at h1
    exact_mod_cast h1.symm
  have hm : (maximalIdeal (X.presheaf.stalk y)).height = 1 := by
    have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := X.presheaf.stalk y)
    rw [show ringKrullDim (X.presheaf.stalk y) = 1 from hy] at h1
    exact_mod_cast h1
  have : p.FiniteHeight := p.finiteHeight_iff.2 (Or.inr (by simp [hp]))
  have he : p = maximalIdeal (X.presheaf.stalk y) :=
    Ideal.eq_of_le_of_height_le p (le_maximalIdeal Ideal.IsPrime.ne_top') (hm.trans hp.symm).le
  refine eq_of_comap_maximalIdeal_eq h (specializes_refl y) ?_
  change p = _
  rw [he, TopCat.Presheaf.stalkSpecializes_refl]
  simp

end Singularity

namespace Singularity.DFourOneIdeal

section Divisor

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {x y z : A} {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}

/-- The divisor `2 Ẽ + F_0 + F_1 + F_2` of `W`, as a finitely supported function on the generic
points of prime divisors. -/
noncomputable def divisorD (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hω : ω ^ 2 + ω + 1 = 0) : W →₀ ℕ :=
  Finsupp.single (etaE hP hf hw) 2 + ∑ i, Finsupp.single (etaF hP hf hw hω i) 1

variable (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
  (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
include hP hf hw

open Classical in
theorem divisorD_apply (hω : ω ^ 2 + ω + 1 = 0) (η : W) :
    divisorD hP hf hw hω η = (if etaE hP hf hw = η then 2 else 0) +
      ∑ i, if etaF hP hf hw hω i = η then 1 else 0 := by
  simp [divisorD, Finsupp.single_apply]

theorem divisorD_etaE (hω : ω ^ 2 + ω + 1 = 0) : divisorD hP hf hw hω (etaE hP hf hw) = 2 := by
  rw [divisorD_apply]
  simp [fun i => (etaE_ne_etaF hP hf hw hω i).symm]

theorem divisorD_etaF (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) (i : Fin 3) :
    divisorD hP hf hw hω (etaF hP hf hw hω i) = 1 := by
  rw [divisorD_apply]
  simp [etaE_ne_etaF hP hf hw hω i, (etaF_injective hP hf hw hω h3).eq_iff]

theorem divisorD_eq_zero (hω : ω ^ 2 + ω + 1 = 0) {η : W} (hE : etaE hP hf hw ≠ η)
    (hF : ∀ i, etaF hP hf hw hω i ≠ η) : divisorD hP hf hw hω η = 0 := by
  rw [divisorD_apply]
  simp [hE, hF]

/-- **`𝔪 𝒪_W` is the invertible ideal of `2 Ẽ + F_0 + F_1 + F_2`** (Proposition 2.5.2(d)). -/
theorem isIdealOfDivisor_comap_maxIdeal (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : k) ≠ 0) :
    IsIdealOfDivisor ((specIdealSheaf (maxIdeal x y z)).comap w) (divisorD hP hf hw hω) := by
  refine ⟨fun η hη => ?_, isInvertibleIdealSheaf_comap_maxIdeal hP hf hw, fun η hη => ?_⟩
  · by_cases hE : etaE hP hf hw = η
    · rw [← hE]
      exact isPrimeDivisorPoint_etaE hP hf hw
    by_cases hF : ∃ i, etaF hP hf hw hω i = η
    · obtain ⟨i, rfl⟩ := hF
      exact isPrimeDivisorPoint_etaF hP hf hw hω i
    · exact absurd (divisorD_eq_zero hP hf hw hω hE (not_exists.1 hF))
        (Finsupp.mem_support_iff.1 hη)
  · by_cases hs : η ∈ ((specIdealSheaf (maxIdeal x y z)).comap w).support
    · rw [mem_support_comap_specIdealSheaf] at hs
      rcases specializes_of_maxIdeal_le hP hf hw hω h3 hs with h | ⟨i, h⟩
      · obtain rfl := eq_of_specializes_of_isPrimeDivisorPoint h
          (isPrimeDivisorPoint_etaE hP hf hw) hη
        rw [ordAt_etaE, divisorD_etaE, Nat.cast_ofNat]
      · obtain rfl := eq_of_specializes_of_isPrimeDivisorPoint h
          (isPrimeDivisorPoint_etaF hP hf hw hω i) hη
        rw [ordAt_etaF hP hf hw hω h3, divisorD_etaF hP hf hw hω h3, Nat.cast_one]
    · have hmem : ∀ P, P ∈ ((specIdealSheaf (maxIdeal x y z)).comap w).support ↔
          maxIdeal x y z ≤ PrimeSpectrum.asIdeal (w P) :=
        mem_support_comap_specIdealSheaf w _
      rw [ordAt, stalkIdeal_eq_top_of_notMem hs, ordIdeal_top,
        divisorD_eq_zero hP hf hw hω (η := η)
          (fun he => hs ((hmem η).2 (he ▸ maxIdeal_le_etaE hP hf hw)))
          (fun i he => hs ((hmem η).2 (he ▸ maxIdeal_le_etaF hP hf hw hω i))), Nat.cast_zero]

end Divisor

end Singularity.DFourOneIdeal
