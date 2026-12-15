/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitnessIntegral
import Singularity.Frames.FlowSaturation
import Singularity.Frames.MvFlowDivisibility

/-!
# Integrality of the normalized expansion of a boundary monomial

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `A` satisfy the chain conditions, let `τ` be a torus expansion, and let `a` generate the boundary `π` at a point `z`. For a boundary monomial `n` at `z` and a germ `u`, every coefficient of the normalized expansion `n⁻¹ Θ♮(n u)` is a germ at `z` (`Singularity.LinkFrame.ChainConditions.coeffsIn_normalizedExpansion`).

## The proof

* The generator `a` lies in the radical of `n 𝒪_{X,z}` (`Singularity.LinkFrame.IsBoundaryMonomialAt.mem_radical`). Let `p` be a prime that contains `n` but not `a`. Then `p` does not contain the boundary, so `n` is a unit of the localization of `𝒪_{X,z}` at `p`, and `n ∉ p`.
* Each scaled flow, read at `z`, maps `a` to a series with coefficients in `a 𝒪_{X,z}` (`Singularity.LinkFrame.ChainConditions.coeffsIn_span_scaledFlow`), and so does `τ`. Since `a ∈ √(n)` and `𝒪_{X,z}` is a Noetherian normal local domain, the scaled flows and `τ` map `n` to series with coefficients in `n 𝒪_{X,z}` (`Singularity.coeffsIn_span_of_forall_mem_radical`, `Singularity.mvCoeffsIn_span_of_mem_radical`).
* So the coefficients of `Θ♮(n u)` lie in `n 𝒪_{X,z}` (`Singularity.LinkFrame.ChainConditions.exists_coeff_scaledExpansion_mem`), and dividing by `n` gives germs.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **The boundary lies in the radical of a boundary monomial.** If `a` generates the boundary at `z` and `n` is a boundary monomial at `z`, then `a ∈ √(n 𝒪_{X,z})`. A prime `p` that contains `n` but not `a` does not contain the boundary, so `n` is a unit of the localization at `p`, a contradiction. -/
theorem IsBoundaryMonomialAt.mem_radical {z : A.X} {a n : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) (hn : A.IsBoundaryMonomialAt z n) :
    a ∈ (Ideal.span {n}).radical := by
  obtain ⟨u, hu, hun⟩ := hn
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro J ⟨hnJ, hJ⟩
  by_contra haJ
  let p : PrimeSpectrum (A.X.presheaf.stalk z) := ⟨J, hJ⟩
  have hp : ¬stalkIdeal A.boundary z ≤ p.asIdeal := by
    rw [ha, Ideal.span_singleton_le_iff_mem]
    exact haJ
  obtain ⟨v, hv⟩ := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu p) hp
  have hvn : (v : Localization.subalgebra A.X.functionField p.asIdeal.primeCompl
      p.asIdeal.primeCompl_le_nonZeroDivisors) = algebraMap _ _ n :=
    Subtype.ext ((congrArg Units.val hv).trans hun)
  have hnu : IsUnit (algebraMap _ (Localization.subalgebra A.X.functionField
      p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors) n) := hvn ▸ v.isUnit
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ p.asIdeal n).1 hnu
    ((Ideal.span_singleton_le_iff_mem _).1 hnJ)

variable {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- **Integrality of the normalized expansion** (item PC.9, step 3). Under the chain conditions, let `τ` be a torus expansion, `a` a generator of the boundary at `z` and `n` a boundary monomial at `z`. Then every coefficient of the normalized expansion `n⁻¹ Θ♮(n u)` of a germ `u` is a germ at `z`. Since `a ∈ √(n)` (`IsBoundaryMonomialAt.mem_radical`), the scaled flows and `τ` map elements of `n 𝒪_{X,z}` to series with coefficients in `n 𝒪_{X,z}`, so `ChainConditions.exists_coeff_scaledExpansion_mem` applies to the ideal `n 𝒪_{X,z}`. -/
theorem ChainConditions.coeffsIn_normalizedExpansion (hA : A.ChainConditions)
    (hτ : A.IsTorusExpansion τ) {z : A.X} {a n : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) (hn : A.IsBoundaryMonomialAt z n)
    (u : A.X.presheaf.stalk z) (d : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ) :
    ∃ g : A.X.presheaf.stalk z, algebraMap _ _ g =
      MvPowerSeries.coeff d (A.normalizedExpansion τ a n u) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have := A.isIntegrallyClosed z
  have ha0 := ne_zero_of_stalkIdeal_boundary_eq ha
  have hrad := hn.mem_radical ha
  have hn0 : algebraMap _ A.X.functionField n ≠ 0 := by
    obtain ⟨u', -, hu'⟩ := hn
    rw [← hu']
    exact u'.ne_zero
  have hI : ∀ i, ∀ g ∈ Ideal.span {n}, CoeffsIn (Ideal.span {n})
      (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
        (A.chainAt z i (algebraMap _ _ g))) := fun i g hg => by
    obtain ⟨N, hN⟩ := hA.integral i
    refine coeffsIn_span_of_forall_mem_radical
      ((PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)).comp (A.chainAt z i))
      (fun q => ?_) (fun r m => ?_) ha0 (hA.coeffsIn_span_scaledFlow ha i)
      (fun μ hμ => by rw [Set.mem_singleton_iff.1 hμ]; exact hrad) hg
    · rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_chainAt]
    · obtain ⟨y, hy⟩ := hN.chainAt z a ha r m
      refine ⟨y, Submodule.mem_top, ?_⟩
      rw [hy, RingHom.comp_apply, PowerSeries.coeff_rescale, level_eq_of_isIntegralFlow hN,
        ← pow_mul]
  have hτa : MvCoeffsIn (Ideal.span {a}) (τ (algebraMap _ A.X.functionField a)) := by
    have hc := fun d =>
      hτ.exists_coeff_stalkIdeal_boundary (ha ▸ Ideal.mem_span_singleton_self a) d
    rw [ha] at hc
    exact hc
  have hτr : ∀ r : A.X.presheaf.stalk z, MvCoeffsIn (⊤ : Ideal _) (τ (algebraMap _ _ r)) :=
    fun r d => by
      obtain ⟨y, hy⟩ := hτ.exists_coeff_stalk r d
      exact ⟨y, Submodule.mem_top, hy⟩
  have hτn := mvCoeffsIn_span_of_mem_radical τ hτ.constantCoeff_eq hτr ha0 hτa hrad
  have hIτ : ∀ g ∈ Ideal.span {n}, ∀ d, ∃ y ∈ Ideal.span {n},
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff d (τ (algebraMap _ _ g)) := by
    intro g hg
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hg
    have h := (hτr r).mul hτn
    rw [Ideal.top_mul, ← map_mul, ← map_mul] at h
    exact h
  obtain ⟨g, hg, e⟩ := hA.exists_coeff_scaledExpansion_mem hτ ha hI hIτ
    (Ideal.mul_mem_right u _ (Ideal.mem_span_singleton_self n)) d
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hg
  refine ⟨r, ?_⟩
  rw [normalizedExpansion, MvPowerSeries.coeff_C_mul, ← e, map_mul,
    mul_comm (algebraMap _ A.X.functionField r), inv_mul_cancel_left₀ hn0]

/-- A check of `IsBoundaryMonomialAt.mem_radical`: the generator of the boundary is in the radical of the ideal it generates. -/
example {z : A.X} {a : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    (hn : A.IsBoundaryMonomialAt z a) : a ∈ (Ideal.span {a}).radical :=
  hn.mem_radical ha

/-- A check of `coeffsIn_normalizedExpansion`: the constant term of the normalized expansion of a boundary monomial is a germ. -/
example (hA : A.ChainConditions) (hτ : A.IsTorusExpansion τ) {z : A.X}
    {a n : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    (hn : A.IsBoundaryMonomialAt z n) :
    ∃ g : A.X.presheaf.stalk z, algebraMap _ _ g =
      MvPowerSeries.coeff 0 (A.normalizedExpansion τ a n 1) :=
  hA.coeffsIn_normalizedExpansion hτ ha hn 1 0

end LinkFrame

end Singularity
