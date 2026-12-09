/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.Reduction
import Singularity.Surface.Examples.DFourOneIdealResolution

/-!
# The regular locus of the first blowup in Example 2.5.1

Handbook: Volume 10, Example 2.5.1, Step 2.

Let `A = k[x, y, z]/(z^2 + x^3 + y^3)` with `k` a field of characteristic 2, and let
`X_1 = Bl_𝔪 X` be the blowup of `X = Spec A` along `𝔪 = (x, y, z)`. Step 2 of Example 2.5.1 says
that `X_1` is regular except at the points `q_0, q_1, q_2`, the zero set of the ideal sheaf `I_Q`
(`Singularity.DFourOneIdeal.idealQ`). This file proves it: the regular locus of `X_1` is the
complement of the support of `I_Q`.

Away from `V(I_Q)` the blowup `Bl_{I_Q} X_1` is an isomorphism, and it is regular
(`Singularity.DFourOneIdeal.isRegularScheme_blowup_idealQ`), so `X_1` is regular there. On the chart
`B = A[𝔪/x]` of `X_1` the ring is `k[x, y_1, z_1]/(z_1^2 + x (1 + y_1^3))`
(`Singularity.DFourOneIdeal.IsChartX.exists_ringEquiv`), and `I_Q` is `(x, z_1, 1 + y_1^3)`. The
equation lies in the square of every prime containing `I_Q`, so `B` is not regular at such a prime.
The chart of `y` is the same with `x` and `y` exchanged, and `I_Q` is the unit ideal on the chart
of `z`.

## Main results

* `Singularity.DFourOneIdeal.IsChartX.exists_ringEquiv`: the chart `A[𝔪/x]` is
  `k[X_0, X_1, X_2]/(X_2^2 + X_0 (1 + X_1^3))`.
* `Singularity.DFourOneIdeal.IsChartX.not_isRegularLocalRing`: the chart `A[𝔪/x]` is not regular
  at a prime containing `(x, z_1, 1 + y_1^3)`.
* `Singularity.DFourOneIdeal.regularLocus_blowupScheme_maxIdeal`: **Step 2 of Example 2.5.1**, the
  regular locus of `X_1` is the complement of `V(I_Q)`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Ideal Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### The ring `k[X_0, X_1, X_2]/(X_2^2 + X_0 (1 + X_1^3))` -/

section ChartB

variable (k : Type u) [Field k]

/-- The polynomial `X_2^2 + X_0 (1 + X_1^3)`, the equation of the chart `A[𝔪/x]` of `X_1` in the
variables `x, y_1, z_1`. -/
noncomputable abbrev chartBPoly : MvPolynomial (Fin 3) k :=
  X 2 ^ 2 + X 0 * (1 + X 1 ^ 3)

/-- The ring `k[X_0, X_1, X_2]/(X_2^2 + X_0 (1 + X_1^3))` of the chart `A[𝔪/x]` of `X_1`. -/
abbrev ChartB : Type u :=
  MvPolynomial (Fin 3) k ⧸ span {chartBPoly k}

local notation "mkB" => Ideal.Quotient.mk (span {chartBPoly k})

theorem chartBPoly_ne_zero : chartBPoly k ≠ 0 := fun h => by
  have h1 := congrArg (MvPolynomial.eval ![(0 : k), 0, 1]) h
  simp [chartBPoly] at h1

theorem not_X_zero_dvd_chartBPoly : ¬ X 0 ∣ chartBPoly k := fun ⟨d, hd⟩ => by
  have h1 := congrArg (MvPolynomial.eval ![(0 : k), 0, 1]) hd
  simp [chartBPoly] at h1

/-- `X_0` is a nonzerodivisor of `k[X_0, X_1, X_2]/(X_2^2 + X_0 (1 + X_1^3))`: `X_0` is prime and
does not divide the equation. -/
theorem mk_X_zero_mem_nonZeroDivisors_chartB : mkB (X 0) ∈ nonZeroDivisors (ChartB k) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at ha
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', rfl⟩ := ((MvPolynomial.X_prime : Prime (X 0 : MvPolynomial (Fin 3) k)).dvd_or_dvd
    ⟨a, by rw [← hc, mul_comm]⟩).resolve_left (not_X_zero_dvd_chartBPoly k)
  have ha : a = chartBPoly k * c' :=
    mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) (by rw [mul_comm, hc]; ring)
  rw [Ideal.Quotient.eq_zero_iff_mem, ha]
  exact Ideal.mul_mem_right _ _ (mem_span_singleton_self _)

end ChartB

section QIdeal

variable {k : Type u} [Field k] {B : Type u} [CommRing B] {ιB : k →+* B} {X₁ y₁ z₁ : B}

local notation "mkB" => Ideal.Quotient.mk (span {chartBPoly k})

/-- **The chart `A[𝔪/x]` of `X_1`** is `k[X_0, X_1, X_2]/(X_2^2 + X_0 (1 + X_1^3))`, with
`x, y_1, z_1` going to `X_0, X_1, X_2`. -/
theorem IsChartX.exists_ringEquiv (hB : IsChartX ιB X₁ y₁ z₁) :
    ∃ e : B ≃+* ChartB k, (∀ c, e (ιB c) = mkB (C c)) ∧ e X₁ = mkB (X 0) ∧
      e y₁ = mkB (X 1) ∧ e z₁ = mkB (X 2) := by
  obtain ⟨β, hβk, hβX, hβy, hβz⟩ := hB.lift ((mkB).comp C) (mk_X_zero_mem_nonZeroDivisors_chartB k)
    (b := mkB (X 1)) (c := mkB (X 2)) (by
      rw [show (mkB (X 0) * mkB (X 2)) ^ 2 + mkB (X 0) ^ 3 + (mkB (X 0) * mkB (X 1)) ^ 3 =
          mkB (X 0 ^ 2 * chartBPoly k) by
        simp only [chartBPoly, map_mul, map_pow, map_add, map_one]
        ring]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (mem_span_singleton_self _)))
  have hφ : ∀ a ∈ span {chartBPoly k}, eval₂Hom ιB ![X₁, y₁, z₁] a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := mem_span_singleton'.1 ha
    rw [map_mul, show eval₂Hom ιB ![X₁, y₁, z₁] (chartBPoly k) = 0 by
      simpa [chartBPoly] using hB.rel, mul_zero]
  let φ : ChartB k →+* B := Ideal.Quotient.lift _ (eval₂Hom ιB ![X₁, y₁, z₁]) hφ
  have hβφ : β.comp φ = RingHom.id (ChartB k) := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_))
    · simpa [φ] using RingHom.congr_fun hβk c
    · fin_cases i
      · simp [φ, hβX]
      · simp [φ, hβy]
      · simp [φ, hβz]
  have hφβ : φ.comp β = RingHom.id B := by
    have hX : φ (β X₁) = X₁ := by simp [φ, hβX]
    refine hB.ext (RingHom.ext fun c => ?_) hX (by rw [RingHom.comp_apply, hX]; exact hB.nzd) ?_ ?_
    · have hc := RingHom.congr_fun hβk c
      simp only [RingHom.comp_apply] at hc
      simp only [RingHom.comp_apply, RingHom.id_apply, hc]
      simp [φ]
    · simp [φ, hβy]
    · simp [φ, hβz]
  exact ⟨RingEquiv.ofRingHom β φ hβφ hφβ, fun c => RingHom.congr_fun hβk c, hβX, hβy, hβz⟩

/-- **The chart `A[𝔪/x]` is singular along `V(I_Q)`.** Let `P` be a prime of the chart containing
`Q = (x, z_1, 1 + y_1^3)`. Then the equation `z_1^2 + x (1 + y_1^3)` lies in the square of the
prime of `k[x, y_1, z_1]` below `P`, so the local ring at `P` is not regular. -/
theorem IsChartX.not_isRegularLocalRing (hB : IsChartX ιB X₁ y₁ z₁) (P : Ideal B) [P.IsPrime]
    (hP : chartIdeal X₁ y₁ z₁ ≤ P) : ¬ IsRegularLocalRing (Localization.AtPrime P) := by
  obtain ⟨e, -, hX, hy, hz⟩ := hB.exists_ringEquiv
  intro hreg
  let P' : PrimeSpectrum (ChartB k) := ⟨P.comap e.symm, inferInstance⟩
  have hPe : (⟨P'.asIdeal.comap e, inferInstance⟩ : PrimeSpectrum B) = ⟨P, inferInstance⟩ :=
    PrimeSpectrum.ext (Ideal.ext fun a => by simp [P'])
  have hPreg : P' ∈ Algebra.regularLocus (ChartB k) :=
    mem_regularLocus_of_ringEquiv e P' (by rw [hPe]; exact hreg)
  rw [mem_regularLocus] at hPreg
  let q : Ideal (MvPolynomial (Fin 3) k) :=
    P'.asIdeal.comap (Ideal.Quotient.mk (span {chartBPoly k}))
  have hmem : ∀ {b : B} {r : MvPolynomial (Fin 3) k}, e b = mkB r → b ∈ P → r ∈ q := by
    intro b r he hb
    change e.symm (mkB r) ∈ P
    rwa [← he, RingEquiv.symm_apply_apply]
  have h0 : X 0 ∈ q := hmem hX (hP (X₁_mem_chartIdeal X₁ y₁ z₁))
  have h2 : X 2 ∈ q := hmem hz (hP (z₁_mem_chartIdeal X₁ y₁ z₁))
  have hs : 1 + X 1 ^ 3 ∈ q := hmem (b := 1 + y₁ ^ 3) (by rw [map_add, map_one, map_pow, hy]; simp)
    (hP (s_mem_chartIdeal X₁ y₁ z₁))
  have hF2 : chartBPoly k ∈ q ^ 2 := by
    rw [pow_two]
    exact add_mem (pow_two (X 2 : MvPolynomial (Fin 3) k) ▸ Ideal.mul_mem_mul h2 h2)
      (Ideal.mul_mem_mul h0 hs)
  exact not_isRegularLocalRing_atPrime_of_mem_pow_two q hF2 (chartBPoly_ne_zero k) P'.asIdeal
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm hPreg

end QIdeal

/-- A point of an open chart `ι : Spec R ⟶ X` in the support of an ideal sheaf `D` with
`D|_{Spec R} = Q~` is not a regular point of `X` if `R` is regular at no prime containing `Q`. -/
theorem notMem_regularLocus_of_comap_eq {X : Scheme.{u}} {R : Type u} [CommRing R]
    (ι : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion ι] {D : X.IdealSheafData} {Q : Ideal R}
    (hD : D.comap ι = specIdealSheaf Q)
    (hQ : ∀ (P : Ideal R) (_ : P.IsPrime), Q ≤ P → ¬ IsRegularLocalRing (Localization.AtPrime P))
    (p : Spec (CommRingCat.of R)) (hp : ι p ∈ D.support) : ι p ∉ regularLocus X := fun hreg => by
  have h1 := (mem_regularLocus_Spec_iff _ p).1
    (Reduction.mem_regularLocus_of_isIso_stalkMap ι p hreg)
  have hp' : p ∈ (D.comap ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hp
  rw [hD, mem_support_specIdealSheaf] at hp'
  exact hQ (PrimeSpectrum.asIdeal (p : PrimeSpectrum R)) (PrimeSpectrum.isPrime _) hp' h1

section Blowup

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {x y z : A}

omit [IsNoetherianRing A] in
theorem mem_range_blowupSchemeChartι {I : Ideal A} {a : A} (ha : a ∈ I) {P : blowupScheme I}
    (h : P ∈ blowupSchemeChartOpen ha) : P ∈ Set.range (blowupSchemeChartι ha) := by
  have h' : P ∈ (blowupSchemeChartι ha).opensRange := by
    rw [opensRange_blowupSchemeChartι]
    exact h
  obtain ⟨p, hp⟩ := Scheme.Hom.mem_opensRange.mp h'
  exact ⟨p, hp⟩

/-- **Step 2 of Example 2.5.1.** Let `k` be a field of characteristic 2 and let
`A = k[x, y, z]/(z^2 + x^3 + y^3)`. The blowup `X_1` of `Spec A` along `𝔪` is regular exactly away
from the support of `I_Q`: on the chart of `x` this support is the zero set of
`(x, z_1, 1 + y_1^3)`, the points `q_0, q_1, q_2`. -/
theorem regularLocus_blowupScheme_maxIdeal (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0) (h2 : (2 : k) = 0) :
    regularLocus (blowupScheme (maxIdeal x y z)) = (supportCompl (idealQ hf) : Set _) := by
  refine Set.Subset.antisymm (fun P hreg hPQ => ?_) ?_
  · rcases mem_chartOpen P with h | h | h
    · obtain ⟨p, rfl⟩ := mem_range_blowupSchemeChartι _ h
      exact notMem_regularLocus_of_comap_eq _ (comap_idealQ_chartX hf)
        (fun Q _ hQ => (isChartX hP rfl mem_maxIdeal_y mem_maxIdeal_z hf).not_isRegularLocalRing
          Q hQ) p hPQ hreg
    · obtain ⟨p, rfl⟩ := mem_range_blowupSchemeChartι _ h
      exact notMem_regularLocus_of_comap_eq _ (comap_idealQ_chartY hf)
        (fun Q _ hQ => (isChartX hP.swap (maxIdeal_swap x y z) mem_maxIdeal_x mem_maxIdeal_z
          (by linear_combination hf)).not_isRegularLocalRing Q hQ) p hPQ hreg
    · obtain ⟨p, rfl⟩ := mem_range_blowupSchemeChartι _ h
      exact notMem_regularLocus_of_comap_eq _ (comap_idealQ_chartZ hf)
        (fun Q hQp hQ => absurd (top_le_iff.1 hQ) hQp.ne_top) p hPQ hreg
  · obtain ⟨Z, q, hq, -⟩ := exists_isBlowup_idealQ hf
    have := isLocallyNoetherian_blowupScheme (maxIdeal x y z)
    exact hq.supportCompl_subset_regularLocus (isRegularScheme_blowup_idealQ hP hf h2 hq)

end Blowup

end Singularity.DFourOneIdeal
