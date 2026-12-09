/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.InsideDefectCount

/-!
# The irreducibility, the root degree sum and the measure of the dependent defect example

Example 16.6.5 of Volume 10 of the handbook, the state `D^∞`, the rest of step 3. In the setting of `OneVariable/InsideDefectState.lean`, `ψ = Y^p - u^p Y - u^{p-1}` over `l = E_0` and `σ = us`. By Example 16.1.5, step 3, `ψ_s = X^p - uX - u^{-1}` is irreducible over `E_0^h`, that is, `s` has degree `p` over `l^h`.

* `ψ(uX) = u^p ψ_s(X)`, so `ψ` is irreducible over `l^h`. Here: the minimal polynomial `f` of `σ` over `l^h` divides `ψ`, and `f(uX)` has `s` as a zero, so `p ≤ deg f ≤ p` and `f = ψ` (`minpoly_sigma_defectExample`, `irreducible_defectExamplePoly`).
* Every zero `τ` of `ψ` has minimal polynomial `ψ` over `l^h`, so degree `p` over `l^h` (`minpoly_root_defectExample`, `natDegree_minpoly_root_defectExample`), and `rds(l, ψ) = p^2` (`rootDegreeSum_defectExample`).
* With `pot(l, U, ψ) = p` and `|U| < 1`, `μ(l, U, ψ) = (2p, p^2)` (`measure_defectExample`).

## Main results

* `minpoly_sigma_defectExample` and `irreducible_defectExamplePoly`: `ψ` is the minimal polynomial of `σ` over `l^h`, so it is irreducible over `l^h`.
* `minpoly_root_defectExample` and `natDegree_minpoly_root_defectExample`: every zero of `ψ` has degree `p` over `l^h`.
* `rootDegreeSum_defectExample` and `measure_defectExample`: `rds(l, ψ) = p^2` and `μ(l, U, ψ) = (2p, p^2)`.

## Choices

Example 16.1.5, step 3, the irreducibility of `ψ_s` over `E_0^h`, is the hypothesis that the minimal polynomial of `s` over `l^h` has degree `p`. It is proved in `OneVariable/DependentDefectExample.lean` (`natDegree_minpoly_of_absVal_sub`), which imports this file, for `Ω` algebraically closed. The other facts about `s` are hypotheses as in `OneVariable/InsideDefectState.lean`. The polynomial `ψ` over `l^h` is the image of `defectExamplePoly` under `l ⊆ l^h`.

## What is not proved

Here the irreducibility of `ψ_s` over `E_0^h`, Example 16.1.5, step 3, is a hypothesis; it is proved in `OneVariable/DependentDefectExample.lean`, where `measure_defectExample_kuhlmannS` drops it. The other steps of the example are in `OneVariable/InsideDefectState.lean`, `OneVariable/InsideDefectCount.lean`, `OneVariable/InsideDefectRoots.lean` and `OneVariable/InsideDefect.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

/-- `X^p - (aX + b)` has degree `p` for `1 < p`. -/
theorem natDegree_X_pow_sub_linear {R : Type*} [Field R] {p : ℕ} (hp : 1 < p) (a b : R) :
    (X ^ p - (Polynomial.C a * X + Polynomial.C b)).natDegree = p := by
  have h : (Polynomial.C a * X + Polynomial.C b).natDegree < (X ^ p : R[X]).natDegree := by
    rw [natDegree_X_pow]
    exact natDegree_linear_le.trans_lt hp
  rw [natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]

/-- `X^p - (aX + b)` is monic for `1 < p`. -/
theorem monic_X_pow_sub_linear {R : Type*} [Field R] {p : ℕ} (hp : 1 < p) (a b : R) :
    (X ^ p - (Polynomial.C a * X + Polynomial.C b)).Monic :=
  monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp))

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP κ p] {u s χ U : HahnSeries ℝ κ}

omit [CharP κ p] in
/-- Example 16.6.5 of Volume 10, step 3: `ψ` over `l^h` is `Y^p - (u^p Y + u^{p-1})`. -/
theorem map_inclusion_defectExamplePoly :
    (defectExamplePoly k κ p).map
        (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
          kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p)) =
      X ^ p - (Polynomial.C ⟨single (1 : ℝ) (1 : κ) ^ p, le_henselizationIn _
          (pow_mem single_one_mem_kuhlmannBase p)⟩ * X +
        Polynomial.C ⟨single (1 : ℝ) (1 : κ) ^ (p - 1), le_henselizationIn _
          (pow_mem single_one_mem_kuhlmannBase _)⟩) := by
  rw [defectExamplePoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.map_C]
  rfl

omit [CharP κ p] in
/-- Example 16.6.5 of Volume 10, step 3: `ψ` over `l^h`, mapped to `Ω`, is `Y^p - (u^p Y + u^{p-1})`. -/
theorem map_map_inclusion_defectExamplePoly :
    ((defectExamplePoly k κ p).map
        (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
          kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))).map
        (algebraMap (henselizationIn (kuhlmannBase k κ p)) (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (single (1 : ℝ) (1 : κ) ^ p) * X +
        Polynomial.C (single (1 : ℝ) (1 : κ) ^ (p - 1))) := by
  rw [Polynomial.map_map]
  exact map_defectExamplePoly

omit [CharP κ p] in
/-- Example 16.6.5 of Volume 10, step 3: `ψ` over `l^h` is monic of degree `p`. -/
theorem monic_inclusion_defectExamplePoly :
    ((defectExamplePoly k κ p).map
        (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
          kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))).Monic ∧
      ((defectExamplePoly k κ p).map
        (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
          kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))).natDegree = p := by
  rw [map_inclusion_defectExamplePoly]
  exact ⟨monic_X_pow_sub_linear hp.out.one_lt _ _, natDegree_X_pow_sub_linear hp.out.one_lt _ _⟩

/-- **Example 16.6.5 of Volume 10, step 3, the minimal polynomial.** If `s` has degree `p` over `l^h` (Example 16.1.5, step 3), then `ψ` is the minimal polynomial of `σ = us` over `l^h`: the minimal polynomial `f` of `σ` divides `ψ`, and `f(uX)` has the zero `s`, so `p ≤ deg f`. -/
theorem minpoly_sigma_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p) :
    minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s) =
      (defectExamplePoly k κ p).map
        (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
          kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p)) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hu0 : u ≠ 0 := hu ▸ single_ne_zero one_ne_zero
  have huL : u ∈ henselizationIn (kuhlmannBase k κ p) :=
    le_henselizationIn _ (hu ▸ single_one_mem_kuhlmannBase)
  obtain ⟨hmon, hdeg⟩ := monic_inclusion_defectExamplePoly (k := k) (κ := κ) (p := p)
  have hsint : IsIntegral (henselizationIn (kuhlmannBase k κ p)) s :=
    minpoly.ne_zero_iff.1 fun h => by
      rw [h, natDegree_zero] at hsdeg
      exact hp.out.ne_zero hsdeg.symm
  have hσint : IsIntegral (henselizationIn (kuhlmannBase k κ p)) (u * s) :=
    (isIntegral_algebraMap (x := (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)))).mul hsint
  have hroot : aeval (u * s) ((defectExamplePoly k κ p).map
      (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
        kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_map_inclusion_defectExamplePoly, ← hu, eval_sub,
      eval_pow, eval_X, eval_add, eval_mul, eval_C, eval_X, eval_C, ← sub_sub]
    exact eval_sigma_defectExample hu0 hs rfl
  have hc0 : (⟨u, huL⟩ : henselizationIn (kuhlmannBase k κ p)) ≠ 0 := fun h =>
    hu0 (congrArg Subtype.val h)
  have hcomp : aeval s ((minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).comp
      (Polynomial.C ⟨u, huL⟩ * X)) = 0 := by
    rw [aeval_comp, map_mul, aeval_C, aeval_X]
    exact minpoly.aeval _ _
  have hcdeg : ((minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).comp
      (Polynomial.C ⟨u, huL⟩ * X)).natDegree =
        (minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ hc0, mul_one]
  have hle : p ≤ (minpoly (henselizationIn (kuhlmannBase k κ p)) (u * s)).natDegree := by
    refine hsdeg.symm.le.trans ?_
    rw [← hcdeg]
    refine natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ (fun h => ?_) hcomp)
    rw [h, natDegree_zero] at hcdeg
    exact (minpoly.natDegree_pos hσint).ne hcdeg
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hσint) hmon
    (minpoly.dvd _ _ hroot) ?_).symm
  rw [hdeg]
  exact hle

/-- **Example 16.6.5 of Volume 10, step 3, the irreducibility.** If `s` has degree `p` over `l^h` (Example 16.1.5, step 3), then `ψ` is irreducible over `l^h`. -/
theorem irreducible_defectExamplePoly (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p) :
    Irreducible ((defectExamplePoly k κ p).map
      (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
        kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p))) := by
  rw [← minpoly_sigma_defectExample hu hs hsdeg]
  refine minpoly.irreducible (minpoly.ne_zero_iff.1 fun h => ?_)
  rw [minpoly_sigma_defectExample hu hs hsdeg] at h
  exact (monic_inclusion_defectExamplePoly (k := k) (κ := κ) (p := p)).1.ne_zero h

/-- Example 16.6.5 of Volume 10, step 3: if `s` has degree `p` over `l^h`, every zero `τ` of `ψ` in `Ω` has minimal polynomial `ψ` over `l^h`. -/
theorem minpoly_root_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ ((defectExamplePoly k κ p).map
      (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))).roots) :
    minpoly (henselizationIn (kuhlmannBase k κ p)) τ =
      (defectExamplePoly k κ p).map
        (IntermediateField.inclusion (le_henselizationIn (kuhlmannBase k κ p)) :
          kuhlmannBase k κ p →+* henselizationIn (kuhlmannBase k κ p)) := by
  have hne := ne_zero_of_mem_roots hτ
  refine (minpoly.eq_of_irreducible_of_monic (irreducible_defectExamplePoly hu hs hsdeg) ?_
    (monic_inclusion_defectExamplePoly (k := k) (κ := κ) (p := p)).1).symm
  rw [aeval_def, eval₂_eq_eval_map, map_map_inclusion_defectExamplePoly,
    ← map_defectExamplePoly (k := k)]
  exact (mem_roots hne).1 hτ

/-- Example 16.6.5 of Volume 10, step 3: if `s` has degree `p` over `l^h`, every zero of `ψ` in `Ω` has degree `p` over `l^h`. -/
theorem natDegree_minpoly_root_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ ((defectExamplePoly k κ p).map
      (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))).roots) :
    (minpoly (henselizationIn (kuhlmannBase k κ p)) τ).natDegree = p := by
  rw [minpoly_root_defectExample hu hs hsdeg hτ]
  exact (monic_inclusion_defectExamplePoly (k := k) (κ := κ) (p := p)).2

/-- **Example 16.6.5 of Volume 10, step 3, the root degree sum.** If `s` has degree `p` over `l^h` (Example 16.1.5, step 3), then `rds(l, ψ) = p^2`: `ψ` has `p` zeros, each of degree `p` over `l^h`. -/
theorem rootDegreeSum_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p) :
    rootDegreeSum (kuhlmannBase k κ p) (defectExamplePoly k κ p) = p ^ 2 := by
  have hcard : Multiset.card ((defectExamplePoly k κ p).map
      (algebraMap (kuhlmannBase k κ p) (HahnSeries ℝ κ))).roots = p := by
    rw [map_defectExamplePoly, ← hu, roots_defectExample hu hs rfl, Multiset.card_map,
      Multiset.card_range]
  rw [rootDegreeSum, Multiset.map_congr rfl fun τ hτ =>
    natDegree_minpoly_root_defectExample hu hs hsdeg hτ, Multiset.map_const',
    Multiset.sum_replicate, hcard, smul_eq_mul, sq]

/-- **Example 16.6.5 of Volume 10, step 3, the measure.** If `s` has degree `p` over `l^h` (Example 16.1.5, step 3), then `μ(l, U, ψ) = (2p, p^2)`. -/
theorem measure_defectExample (hu : u = single 1 1) (hs : s ^ p = u⁻¹ + u * s)
    (hso : s.order = -(p : ℝ)⁻¹)
    (hsc : ∀ c ∈ henselizationIn (kuhlmannBase k κ p), 1 < absVal (s - c))
    (hsdeg : (minpoly (henselizationIn (kuhlmannBase k κ p)) s).natDegree = p)
    (hU : U = u * (s + χ)) (hχ : 0 < χ.order) :
    measure (kuhlmannBase k κ p) U (defectExamplePoly k κ p) = toLex (2 * p, p ^ 2) := by
  rw [measure, pot_defectExample hu hs hsc hU hχ, rootDegreeSum_defectExample hu hs hsdeg]
  simp only [(absVal_lt_one_defectExample hu hso hU hχ).ne, ↓reduceIte, add_zero]

end Singularity.Monomialization
