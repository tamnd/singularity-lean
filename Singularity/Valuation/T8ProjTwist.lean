/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataExtend
import Singularity.Valuation.T8BlowupModelScale

/-!
# An ideal sheaf on a projective model is a constant ideal up to a factor

This file is a part of the Lean work on Target T8. It is a step of B7 of the plan for the projective bridge (milestone S16, issue #686). Let `T ⊆ K` be a finite set with `1 ∈ T`, and let `J` be an ideal sheaf on the projective model `projModel k T`. Then there is a finite set `T₂ ⊆ K` with `1 ∈ T₂` such that, at the center of each valuation on each chart, the ideal that `J` generates is the ideal that `T₂` generates up to a nonzero factor. So the blowup of `J` has the local rings of the blowup of the constant ideal `T₂`, and this blowup is the projective model `projModel k (T * T₂)`.

This is the twist by a power of the hyperplane bundle, [Har77, Theorem II.5.17 and Lemma II.7.9]. On the chart `k[x/s : x ∈ T]`, an element `g` of the ideal on the chart `k[x/t : x ∈ T]` becomes an element of the ideal after the multiplication by a power of `t/s`. The proof uses the prime ideals of the chart and the valuations that have these primes as centers, as in `T8Nagata.exists_pow_mul_mem_spanAt`.

## Main results

* `forall_mem_projectiveChart_of_div_mem`: if `V` contains the chart of `s` and `s/t`, then `V` contains the chart of `t`.
* `exists_pow_mul_mem_span`: an element `g` of the ideal on the chart of `t` times a power of `t/s` is in the ideal on the chart of `s`.
* `exists_isScaledAtCenters_const`: the statement above.

## References

* The handbook, Volume 9, Section 12.7, Lemmas 12.7.6 and 12.7.7.
* [Har77] R. Hartshorne, *Algebraic Geometry*, Section II.5 and Section II.7.
-/

open scoped Pointwise

universe u

namespace Singularity.T8ProjTwist

open T8Statements T8Models T8Join T8Compactness T8CompactnessIdeal T8Completion T8Nagata
  T8BlowupModelScale

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Let `s ≠ 0`. If a valuation ring `V` contains the chart `k[x/s : x ∈ T]` and the element `s/t`, then `V` contains the chart `k[x/t : x ∈ T]`. Each generator `x/t` is the product `(x/s)(s/t)`. -/
theorem forall_mem_projectiveChart_of_div_mem {V : ValuationSubring K} {T : Finset K} {s t : K}
    (hs0 : s ≠ 0) (hs : ∀ c : projectiveChart k T s, (c : K) ∈ V) (hst : s / t ∈ V) :
    ∀ c : projectiveChart k T t, (c : K) ∈ V := by
  have hk : ∀ c : k, algebraMap k K c ∈ V := fun c =>
    hs ⟨algebraMap k K c, Subalgebra.algebraMap_mem _ c⟩
  refine forall_mem_adjoin hk ?_
  rintro _ ⟨x, hx, rfl⟩
  have h : x / t = x / s * (s / t) := by
    rw [div_mul_div_comm, mul_comm x s, mul_div_mul_left _ _ hs0]
  show x / t ∈ V
  rw [h]
  exact mul_mem (hs ⟨x / s, div_mem_projectiveChart hx s⟩) hst

/-- **The twist on one chart.** Let `J` be an ideal sheaf on `projModel k T`, let `s, t ∈ T` be nonzero, and let `g` be in the ideal of `J` on the chart of `t`. Then for some `m`, the element `(t/s)^m g` is in the submodule of `K` that the ideal of `J` on the chart `R` of `s` generates over `R`.

Let `b` be the ideal of the elements `r ∈ R` such that `r g` is in this submodule. Let `Q` be a prime of `R` with `t/s ∉ Q`. A valuation `V` has the center `Q` on `R`. Then `s/t ∈ V`, so `V` contains the chart of `t`, and `g` is in the ideal of `J` at the center of `V` on `R`. A denominator of `g` is in `b` and not in `Q`. So `t/s` is in each prime that contains `b`: it is in the radical of `b`. -/
theorem exists_pow_mul_mem_span {T : Finset K} {J : Subalgebra k K → Finset K}
    (hJ : IsIdealSheaf (projModel k T) J) {s t g : K} (hs : s ∈ T) (hs0 : s ≠ 0) (ht : t ∈ T)
    (ht0 : t ≠ 0) (hg : g ∈ J (projectiveChart k T t)) :
    ∃ m : ℕ, (t / s) ^ m * g ∈
      Submodule.span (projectiveChart k T s) (J (projectiveChart k T s) : Set K) := by
  classical
  set R : Subalgebra k K := projectiveChart k T s with hR
  let M : Submodule R K := Submodule.span R (J R : Set K)
  let b : Ideal R := M.comap (LinearMap.toSpanSingleton R K g)
  have hmemb : ∀ r : R, r ∈ b ↔ (r : K) * g ∈ M := by
    intro r
    show (LinearMap.toSpanSingleton R K g) r ∈ M ↔ _
    rw [LinearMap.toSpanSingleton_apply]
    rfl
  have htsR : t / s ∈ R := div_mem_projectiveChart ht s
  have hrad : (⟨t / s, htsR⟩ : R) ∈ b.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨hbQ, hQ⟩
    by_contra htsQ
    have := hQ
    obtain ⟨V, -, hRV, hQV⟩ := exists_valuationSubring_of_isPrime R.toSubring Q
    have hRV' : ∀ r : R, (r : K) ∈ V := fun r => hRV r.2
    have hlt : ¬ V.valuation (t / s) < 1 := fun hlt => htsQ ((hQV ⟨t / s, htsR⟩).mpr hlt)
    have hst : s / t ∈ V := by
      have h := (ne_zero_and_inv_mem_of_not_lt (hRV' ⟨t / s, htsR⟩) hlt).2
      rwa [inv_div] at h
    have hPt := forall_mem_projectiveChart_of_div_mem hs0 hRV' hst
    have hgs := hJ.2 V _ ⟨t, ht, ht0, rfl⟩ _ ⟨s, hs, hs0, rfl⟩ hPt hRV' g hg
    obtain ⟨w, hw, hw0, hwV, hwM⟩ := exists_mul_mem_span_of_mem_spanAt hgs
    have hwb : (⟨w, hw⟩ : R) ∈ b := (hmemb _).mpr hwM
    exact not_lt_of_inv_mem hw0 hwV ((hQV _).mp (hbQ hwb))
  obtain ⟨m, hm⟩ := hrad
  refine ⟨m, ?_⟩
  have h' := (hmemb _).mp hm
  rwa [SubmonoidClass.coe_pow] at h'

/-- **An ideal sheaf on a projective model is constant up to a factor.** Let `1 ∈ T`, and let `J` be an ideal sheaf on `projModel k T`. Then there is a finite set `T₂` with `1 ∈ T₂` such that on each chart, at the center of each valuation, the ideal that `J` generates is the ideal that `T₂` generates up to a nonzero factor.

Let `N` be large, and let `T₂` be the set of the elements `t^N g / g₁` for `t ∈ T` nonzero and `g` in the ideal of `J` on the chart of `t`, where `g₁ ≠ 0` is in the ideal on the chart of `1`. On the chart of `s`, the factor is `s^N / g₁`: the element `(t/s)^N g` is in the ideal on the chart of `s` (`exists_pow_mul_mem_span`), and `s^N g / g₁` is in `T₂` for each `g` in the ideal on the chart of `s`. -/
theorem exists_isScaledAtCenters_const {T : Finset K} (h1 : (1 : K) ∈ T)
    {J : Subalgebra k K → Finset K} (hJ : IsIdealSheaf (projModel k T) J) :
    ∃ T₂ : Finset K, (1 : K) ∈ T₂ ∧ IsScaledAtCenters (projModel k T) J fun _ => T₂ := by
  classical
  have hm : ∀ s t g : K, ∃ m : ℕ, s ∈ T → s ≠ 0 → t ∈ T → t ≠ 0 →
      g ∈ J (projectiveChart k T t) → (t / s) ^ m * g ∈
        Submodule.span (projectiveChart k T s) (J (projectiveChart k T s) : Set K) := by
    intro s t g
    by_cases h : s ∈ T ∧ s ≠ 0 ∧ t ∈ T ∧ t ≠ 0 ∧ g ∈ J (projectiveChart k T t)
    · obtain ⟨m, hm⟩ := exists_pow_mul_mem_span hJ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      exact ⟨m, fun _ _ _ _ _ => hm⟩
    · exact ⟨0, fun hs hs0 ht ht0 hg => absurd ⟨hs, hs0, ht, ht0, hg⟩ h⟩
  choose m hm using hm
  set N : ℕ := ∑ s ∈ T, ∑ t ∈ T, ∑ g ∈ J (projectiveChart k T t), m s t g with hN
  have hmN : ∀ s ∈ T, ∀ t ∈ T, ∀ g ∈ J (projectiveChart k T t), m s t g ≤ N := by
    intro s hs t ht g hg
    calc m s t g ≤ ∑ g ∈ J (projectiveChart k T t), m s t g :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
      _ ≤ ∑ t ∈ T, ∑ g ∈ J (projectiveChart k T t), m s t g :=
          Finset.single_le_sum (f := fun t => ∑ g ∈ J (projectiveChart k T t), m s t g)
            (fun _ _ => Nat.zero_le _) ht
      _ ≤ N := Finset.single_le_sum
          (f := fun s => ∑ t ∈ T, ∑ g ∈ J (projectiveChart k T t), m s t g)
          (fun _ _ => Nat.zero_le _) hs
  obtain ⟨g₁, hg₁, hg₁0⟩ := hJ.1 _ ⟨1, h1, one_ne_zero, rfl⟩
  set T₂' : Finset K := (T.filter fun t => t ≠ 0).biUnion fun t =>
    (J (projectiveChart k T t)).image fun g => t ^ N * g with hT₂'
  have hmemT₂' : ∀ t ∈ T, t ≠ 0 → ∀ g ∈ J (projectiveChart k T t), t ^ N * g ∈ T₂' :=
    fun t ht ht0 g hg => Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, ht0⟩, Finset.mem_image_of_mem _ hg⟩
  refine ⟨T₂'.image fun y => g₁⁻¹ * y, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨1 ^ N * g₁, hmemT₂' 1 h1 one_ne_zero g₁ hg₁, ?_⟩
    rw [one_pow, one_mul, inv_mul_cancel₀ hg₁0]
  · rintro V _ ⟨s, hs, hs0, rfl⟩ hsV
    have hu : g₁⁻¹ * s ^ N ≠ 0 := mul_ne_zero (inv_ne_zero hg₁0) (pow_ne_zero _ hs0)
    refine ⟨g₁⁻¹ * s ^ N, hu, (spanAt_eq_smul_iff hu).mpr ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨t, htf, hz'⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨ht, ht0⟩ := Finset.mem_filter.mp htf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz'
      have hle := hmN s hs t ht g hg
      have heq : (g₁⁻¹ * s ^ N)⁻¹ * (g₁⁻¹ * (t ^ N * g)) =
          (t / s) ^ (N - m s t g) * ((t / s) ^ m s t g * g) := by
        rw [← mul_assoc ((t / s) ^ (N - m s t g)), ← pow_add, Nat.sub_add_cancel hle, div_pow]
        field_simp
      rw [heq]
      exact mul_mem_spanAt_of_mem_submoduleSpan (hm s t g hs hs0 ht ht0 hg)
        (Monomialization.subset_centerLocalRing V _ (pow_mem (div_mem_projectiveChart ht s) _))
    · refine mem_spanAt_of_mem (Finset.mem_image.mpr ⟨s ^ N * y, hmemT₂' s hs hs0 y hy, ?_⟩)
      rw [mul_assoc]

end Singularity.T8ProjTwist
