/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.IntegralClosurePow
import Singularity.Scheme.IdealIntegralClosure

/-!
# The two forms of the integral closure of an ideal

Handbook: Volume 10, Section 6.2 (Definition 6.2.1 and Theorem 6.2.6).

The library has two forms of Definition 6.2.1. The predicate `Singularity.IsIntegralOverIdeal I f` asks for an equation of integral dependence `f ^ N + a_1 f ^ (N-1) + ... + a_N = 0` with `a_i ∈ I ^ i`, and Theorem 6.2.6 is proved for it. The ideal `Singularity.Algebra.integralClosurePow I n` is defined through the Rees algebra, and the properties (a), (b), (d), (e) and (g) of Definition 6.2.1 are proved for it. This file shows that `f` is integral over `I` exactly when `f ∈ integralClosurePow I 1`, so the two forms are one notion, and restates Theorem 6.2.6 for `integralClosurePow I 1`.

## Main results

* `Singularity.Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow`: the two forms agree.
* `Singularity.Algebra.mem_integralClosurePow_one_iff_forall_valuation`: Theorem 6.2.6 for `integralClosurePow I 1`.
-/

open IsLocalRing

open scoped WithZero

universe u

namespace Singularity.Algebra

variable {A : Type*} [CommRing A] {I : Ideal A} {f : A}

/-- The two forms of Volume 10, Definition 6.2.1 of the handbook agree: `f` satisfies an equation of integral dependence over `I` exactly when `f ∈ integralClosurePow I 1`. -/
theorem isIntegralOverIdeal_iff_mem_integralClosurePow :
    IsIntegralOverIdeal I f ↔ f ∈ integralClosurePow I 1 := by
  constructor
  · rintro ⟨N, -, a, ha, h⟩
    refine mem_integralClosurePow_of_eq_zero N (fun j => a (N - j)) (fun j _ => ?_) ?_
    · rw [one_mul]
      exact pow_le_integralClosurePow I _ (ha _)
    · have hs : ∑ j ∈ Finset.range N, a (N - j) * f ^ j =
          ∑ i ∈ Finset.range N, a (i + 1) * f ^ (N - (i + 1)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.mp hj
        rw [show N - (N - 1 - j) = j + 1 by omega, show N - 1 - j = N - (j + 1) by omega]
      rw [hs]
      exact h
  · intro hf
    obtain ⟨N, c, hc, h⟩ := exists_eq_zero_of_mem_integralClosurePow hf
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using h.symm)
      exact ⟨1, one_pos, 0, fun _ => Submodule.zero_mem _, Subsingleton.elim _ _⟩
    classical
    refine ⟨N, hN, fun i => if i ≤ N then c (N - i) else 0, fun i => ?_, ?_⟩
    · beta_reduce
      split_ifs with hi
      · simpa [Nat.sub_sub_self hi] using hc (N - i)
      · exact Submodule.zero_mem _
    · have hs : ∑ i ∈ Finset.range N,
          (if i + 1 ≤ N then c (N - (i + 1)) else 0) * f ^ (N - (i + 1)) =
            ∑ j ∈ Finset.range N, c j * f ^ j := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.mp hj
        simp only [show N - 1 - j + 1 ≤ N by omega, ↓reduceIte,
          show N - (N - 1 - j + 1) = j by omega]
      beta_reduce
      rw [hs]
      exact h

/-- **Theorem 6.2.6** of Volume 10 for `integralClosurePow I 1`. Let `R` be a Noetherian local domain with fraction field `K` and `I ≠ 0` an ideal. Then `f ∈ Ī` if and only if every discrete valuation of `K` dominating `R` has `v(f) ≤ v(g)` for some `g ∈ I`. This is `isIntegralOverIdeal_iff_forall_valuation` read through `isIntegralOverIdeal_iff_mem_integralClosurePow`. -/
theorem mem_integralClosurePow_one_iff_forall_valuation (hD : DominatingDVR.{u}) {R K : Type u}
    [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {I : Ideal R} (hI : I ≠ ⊥) (f : R) :
    f ∈ integralClosurePow I 1 ↔ ∀ v : Valuation K ℤᵐ⁰, (∀ r, v (algebraMap R K r) ≤ 1) →
      (∀ r ∈ maximalIdeal R, v (algebraMap R K r) < 1) →
      ∃ g ∈ I, v (algebraMap R K f) ≤ v (algebraMap R K g) := by
  rw [← isIntegralOverIdeal_iff_mem_integralClosurePow]
  exact isIntegralOverIdeal_iff_forall_valuation hD hI f

end Singularity.Algebra
