/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.ConjIsometric

/-!
# A separating polynomial over a subfield

Let `Ω` be an algebraically closed field with a valuation `v` with values in `ℝ≥0`, let `F` be an
intermediate field of `Ω / k`, and let `ρ` be a finite family in `Ω` with `ρ j₀` separable over `F`.
This file finds a polynomial `q` over `F` and a bound `δ` such that `q (ρ j₀)` has value below `δ`,
and each `ρ j` at which `q` has value at most `δ` gives every polynomial over `F` the same value as
`ρ j₀` does. The restriction of a tensor spectrum to a complete subfield uses it to separate the
points of a fibre by one element.

The field `F` need not be complete or henselian. The proof passes to the henselization `H` of `F`
in `Ω`. Conjugates over `H` give every polynomial over `H` the same value
(`Singularity.valuation_aeval_eq_of_isConjRoot`), so the roots of the minimal polynomial `P` of
`ρ j₀` over `H` behave as `ρ j₀`. At the other `ρ j` the value of `P` is bounded below. The
coefficients of `P` are limits of elements of `F` (`Singularity.Hensel.sepLimits_eq_henselization`),
so a polynomial over `F` close to `P` at every `ρ j` does the job.

## Main results

* `Singularity.Hensel.exists_aeval_sub_lt_of_isLimit`: a polynomial whose coefficients are limits
  of elements of `F` is close to a polynomial over `F` at finitely many points.
* `Singularity.Hensel.exists_small_polynomial_of_isSeparable`: the separating polynomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IntermediateField Polynomial
open scoped NNReal

namespace Singularity.Hensel

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Approximation by a polynomial over `F`.** Let each element of the intermediate field `E` be a
limit of elements of `F`. A polynomial over `E` is then within `ε` of a polynomial over `F` at each
point of a finite family. -/
theorem exists_aeval_sub_lt_of_isLimit {w : Valuation Ω ℝ≥0} {F E : IntermediateField k Ω}
    (hE : ∀ a ∈ E, IsLimit w F a) (P : E[X]) {ι : Type*} [Fintype ι] (x : ι → Ω)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ q : F[X], ∀ i, w (aeval (x i) q - aeval (x i) P) < ε := by
  classical
  set d := P.natDegree
  set M : ℝ≥0 := max 1 (Finset.univ.sup fun i => w (x i))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMd : 0 < M ^ d := pow_pos (one_pos.trans_le hM1) d
  have hc : ∀ n, ∃ c ∈ F, w ((P.coeff n : Ω) - c) < ε / M ^ d := fun n =>
    hE _ (P.coeff n).2 _ (div_pos hε hMd)
  choose c hcF hc using hc
  refine ⟨∑ n ∈ Finset.range (d + 1), C (⟨c n, hcF n⟩ : F) * X ^ n, fun i => ?_⟩
  have hq : aeval (x i) (∑ n ∈ Finset.range (d + 1), C (⟨c n, hcF n⟩ : F) * X ^ n) =
      ∑ n ∈ Finset.range (d + 1), c n * x i ^ n := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]
    rfl
  rw [hq, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w hε.ne' fun n hn => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ← sub_mul, map_mul, map_pow,
    Valuation.map_sub_swap]
  have hx : w (x i) ^ n ≤ M ^ d :=
    (pow_le_pow_left₀ zero_le
      (le_max_of_le_right (Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ i))) n).trans
      (pow_le_pow_right₀ hM1 (Finset.mem_range_succ_iff.1 hn))
  calc w ((P.coeff n : Ω) - c n) * w (x i) ^ n ≤ w ((P.coeff n : Ω) - c n) * M ^ d :=
        mul_le_mul_of_nonneg_left hx zero_le
    _ < ε / M ^ d * M ^ d := mul_lt_mul_of_pos_right (hc n) hMd
    _ = ε := div_mul_cancel₀ ε hMd.ne'

variable [IsAlgClosed Ω]

/-- **A separating polynomial.** Let `Ω` be algebraically closed with a valuation `v`, let `F` be an
intermediate field and `ρ` a finite family with `ρ j₀` separable over `F`. Some polynomial over `F`
is small at `ρ j₀`, and any `ρ j` at which it is as small gives every polynomial over `F` the same
value as `ρ j₀`. -/
theorem exists_small_polynomial_of_isSeparable (v : Valuation Ω ℝ≥0)
    (F : IntermediateField k Ω) {ι : Type*} [Fintype ι] (ρ : ι → Ω) (j₀ : ι)
    (hsep : IsSeparable F (ρ j₀)) :
    ∃ (q : F[X]) (δ : ℝ≥0), v (aeval (ρ j₀) q) < δ ∧
      ∀ j, v (aeval (ρ j) q) ≤ δ → ∀ p : F[X], v (aeval (ρ j) p) = v (aeval (ρ j₀) p) := by
  classical
  have hHF := isHenselizationIn_henselization v F
  have hlim : ∀ a ∈ henselization v F, IsLimit v F a := fun a ha =>
    isLimit_of_mem_sepLimits (by rwa [sepLimits_eq_henselization])
  generalize henselization v F = H at hHF hlim
  let _ : Algebra F H := (IntermediateField.inclusion hHF.le).toAlgebra
  have _ : IsScalarTower F H Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : HenselianLocalRing (v.valuationSubring.comap (algebraMap H Ω)) := hHF.isHenselianIn
  have hsH : IsSeparable H (ρ j₀) := hsep.tower_top H
  -- the roots of the minimal polynomial over `H` among the `ρ j` are conjugates of `ρ j₀`
  have hconj : ∀ j, aeval (ρ j) (minpoly H (ρ j₀)) = 0 →
      ∀ p : F[X], v (aeval (ρ j) p) = v (aeval (ρ j₀) p) := by
    intro j hj p
    have h := valuation_aeval_eq_of_isConjRoot v hsH (IsAlgClosed.splits _)
      (isConjRoot_of_aeval_eq_zero hsH.isIntegral hj) (p.map (algebraMap F H))
    rwa [aeval_map_algebraMap, aeval_map_algebraMap] at h
  have h₀ : aeval (ρ j₀) (minpoly H (ρ j₀)) = 0 := minpoly.aeval H (ρ j₀)
  generalize minpoly H (ρ j₀) = P at hconj h₀
  -- a positive lower bound `m` for the value of `P` at the other `ρ j`
  obtain ⟨m, hm0, hmP⟩ : ∃ m : ℝ≥0, 0 < m ∧ ∀ j, aeval (ρ j) P ≠ 0 → m ≤ v (aeval (ρ j) P) := by
    let s : Finset ℝ≥0 := insert 1
      ((Finset.univ.filter fun j : ι => aeval (ρ j) P ≠ 0).image fun j => v (aeval (ρ j) P))
    refine ⟨s.min' (Finset.insert_nonempty _ _), ?_, fun j hj => Finset.min'_le _ _ ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
        exact (v.pos_iff).2 (Finset.mem_filter.1 hj).2
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
  obtain ⟨q, hq⟩ := exists_aeval_sub_lt_of_isLimit hlim P ρ (half_pos hm0)
  refine ⟨q, m / 2, ?_, fun j hj p => hconj j ?_ p⟩
  · have h := hq j₀
    rwa [h₀, sub_zero] at h
  · by_contra hne
    have h1 := hmP j hne
    have h2 : v (aeval (ρ j) q - aeval (ρ j) P) < v (aeval (ρ j) P) :=
      (hq j).trans_le ((NNReal.half_le_self m).trans h1)
    have h3 := Valuation.map_add_eq_of_lt_right v h2
    rw [sub_add_cancel] at h3
    exact absurd (h3 ▸ hj) (not_le.2 ((NNReal.half_lt_self hm0.ne').trans_le h1))

end Singularity.Hensel
