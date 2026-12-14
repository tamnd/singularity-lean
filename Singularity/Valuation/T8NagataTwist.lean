/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8NagataIdealOps
import Singularity.Valuation.T8NagataClosed
import Singularity.Valuation.T8BridgeGlue

/-!
# The pole lemma and the twisted ideal

This file is part of the work on Target T8, box E9n of milestone S16 (#686): the proof of the theorem of Nagata for models of Zariski, after P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907. It gives the pole lemma and the twisted ideal of the proof of Theorem 2.4 of Vojta (the theorem of Deligne). File L6 of the plan of box E9n.

Let `X₀` be a model of `K/k` and let `J` be an ideal sheaf on `X₀` with `J C ⊆ C` for each chart `C`. Let `S` be a finite set of elements of `K` that are regular at each center off the zero locus of `J`. The pole lemma says that the poles of the elements of `S` are in the zero locus of `J`, so a power of `J` removes them: there is `N` with `g s ∈ C` for each chart `C`, each `s ∈ S` and each product `g` of `N` elements of `J C`.

The twisted ideal is `C ↦ insert 1 (J C ^ N * S)` (`twistIdeal`). In the proof of Theorem 2.4 of Vojta, `S` generates a chart `B = k[S]` of the target. The twisted ideal is an ideal sheaf, it is principal with the generator `1` where `J C ^ N * S` is regular, and off the zero locus of `J` it generates the same ideal as `insert 1 S`. So its blowup does not change the open submodel, and off the zero locus of `J` it is the blowup that extends the map to `Spec B` (Vojta, Lemma 2.3).

## Main results

* `exists_pow_mul_mem`: the pole lemma. The ideal of the denominators of `s` in `C` has its zero set in the zero set of `J C`. This is a check with valuations, through `Singularity.exists_valuationSubring_of_isPrime`. So `J C` is in the radical of the ideal of the denominators, and a power of `J C` is in this ideal. Take the largest power for the finitely many charts and elements.
* `isIdealSheaf_twistIdeal`: the twisted ideal is an ideal sheaf.
* `isPrincipalAtCenter_twistIdeal_of_mem`, `exists_isPrincipalAtCenter_twistIdeal`: the twisted ideal is principal with the generator `1` on `X₀`.
* `spanAt_twistIdeal_of_exists_unit`, `spanAt_twistIdeal_of_not_isInZeroLocus`: off the zero locus of `J`, the twisted ideal and `insert 1 S` generate the same ideal at the center.

The zero locus of `J` is `IsInZeroLocus` of file L4. The pole lemma uses that it does not depend on the chart (`isInZeroLocus_iff`).

## References

* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, proof of Theorem 2.4.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
-/

open IsLocalRing
open scoped Pointwise

universe u

namespace Singularity.T8Nagata

open T8Statements T8Models T8Join T8Reductions T8Compactness T8CompactnessIdeal T8Completion

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Powers of ideals -/

section Power

/-- Let each element of `I` be in the ideal that `I'` generates at the center of `V` on `D`. Then each element of `I ^ n` is in the ideal that `I' ^ n` generates. -/
theorem pow_mem_spanAt_pow [DecidableEq K] {V : ValuationSubring K} {D : Subalgebra k K}
    {I I' : Finset K} (h : ∀ g ∈ I, g ∈ spanAt V D I') (n : ℕ) :
    ∀ g ∈ I ^ n, g ∈ spanAt V D (I' ^ n) := by
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero] at hg ⊢
    exact mem_spanAt_of_mem hg
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hg
    exact mul_mem_spanAt_mul (ih a ha) (h b hb)

/-- Let `I ⊆ C`. Each element `g` of `I ^ n` is in `C`, and it is in the `n`-th power of the ideal of `C` that `I` generates. -/
theorem exists_mem_pow_span [DecidableEq K] {C : Subalgebra k K} {I : Finset K}
    (hIC : (I : Set K) ⊆ C) (n : ℕ) {g : K} (hg : g ∈ I ^ n) :
    ∃ hgC : g ∈ C, (⟨g, hgC⟩ : C) ∈ Ideal.span (((↑) : C → K) ⁻¹' (I : Set K)) ^ n := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hg
    subst hg
    refine ⟨C.one_mem, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨haC, haI⟩ := ih ha
    have hbC : b ∈ C := hIC hb
    refine ⟨C.mul_mem haC hbC, ?_⟩
    rw [pow_succ]
    have hbI : (⟨b, hbC⟩ : C) ∈ ((↑) : C → K) ⁻¹' (I : Set K) := Finset.mem_coe.mpr hb
    exact Ideal.mul_mem_mul haI (Ideal.subset_span hbI)

end Power

/-! ### The pole lemma -/

section Pole

/-- The pole lemma on one chart. Let `I` be a finite set and let `s ∈ K`. Assume that at each center on `C` where `s` is not regular, all the elements of `I` vanish. Then a power of the ideal of `C` that `I` generates is in the ideal of the denominators of `s`. Each prime `P` of `C` that contains the ideal of the denominators is the center of a valuation `V`. Then `s` is not regular at the center of `V`, so `I ⊆ P`. Thus the ideal that `I` generates is in the radical of the ideal of the denominators. It is finitely generated, so a power of it is in the ideal of the denominators. -/
theorem exists_pow_le_denIdeal {C : Subalgebra k K} {I : Finset K} {s : K}
    (hs : ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → s ∉ centerLocalRing V C →
      ∀ g ∈ I, V.valuation g < 1) :
    ∃ N : ℕ, Ideal.span (((↑) : C → K) ⁻¹' (I : Set K)) ^ N ≤ T8BridgeGlue.denIdeal C s := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_
    (Submodule.fg_span (I.finite_toSet.preimage Subtype.val_injective.injOn))
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro P ⟨hDP, hP⟩
  rw [Ideal.span_le]
  intro c hc
  obtain ⟨V, -, hCV, hmem⟩ := @exists_valuationSubring_of_isPrime K _ C.toSubring P hP
  have hCV' : ∀ c : C, (c : K) ∈ V := fun c => hCV c.2
  have hsV : s ∉ centerLocalRing V C := fun h =>
    (T8BridgeGlue.mem_centerLocalRing_iff_not_le hCV').mp h
      (fun a ha => mem_valuationCenter_iff'.mpr ((hmem a).mp (hDP ha)))
  exact (hmem c).mpr (hs V hCV' hsV c hc)

/-- **The pole lemma.** Let `J` be an ideal sheaf on the model `X₀` with `J C ⊆ C` for each chart `C`. Let `S` be a finite set of elements of `K` that are regular at each center off the zero locus of `J`. Then there is `N` such that `g s ∈ C` for each chart `C`, each `s ∈ S` and each `g ∈ J C ^ N`. The hypothesis on `S` is: if `V` contains the chart `C` and the center of `V` is not in the zero locus of `J` (`IsInZeroLocus`), then `S` is in the local ring of `C` at the center of `V`. The zero locus does not depend on the chart (`isInZeroLocus_iff`), so the condition holds on each chart of `X₀` in `V`. -/
theorem exists_pow_mul_mem [DecidableEq K] {X₀ : Set (Subalgebra k K)} (hX₀ : IsModel k X₀)
    {J : Subalgebra k K → Finset K} (hJ : IsIdealSheaf X₀ J)
    (hJC : ∀ C ∈ X₀, (J C : Set K) ⊆ C) {S : Finset K}
    (hS : ∀ V : ValuationSubring K, ∀ C ∈ X₀, (∀ c : C, (c : K) ∈ V) →
      ¬ IsInZeroLocus V X₀ J →
      (S : Set K) ⊆ centerLocalRing V C) :
    ∃ N : ℕ, ∀ C ∈ X₀, ∀ s ∈ S, ∀ g ∈ J C ^ N, g * s ∈ C := by
  have hchart : ∀ C ∈ X₀, ∀ s ∈ S, ∀ᶠ n in Filter.atTop,
      Ideal.span (((↑) : C → K) ⁻¹' (J C : Set K)) ^ n ≤ T8BridgeGlue.denIdeal C s := by
    intro C hC s hs
    obtain ⟨N, hN⟩ := exists_pow_le_denIdeal (I := J C) (s := s) fun V hCV hsV g hg => by
      have hZ : IsInZeroLocus V X₀ J := by_contra fun hZ => hsV (hS V C hC hCV hZ hs)
      exact (isInZeroLocus_iff hJ hC hCV).mp hZ g hg
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => (Ideal.pow_le_pow_right hn).trans hN⟩
  have hall : ∀ᶠ n in Filter.atTop, ∀ C ∈ X₀, ∀ s ∈ S,
      Ideal.span (((↑) : C → K) ⁻¹' (J C : Set K)) ^ n ≤ T8BridgeGlue.denIdeal C s :=
    (Filter.eventually_all_finite hX₀.2.1).mpr fun C hC =>
      (Filter.eventually_all_finset S).mpr (hchart C hC)
  obtain ⟨N, hN⟩ := hall.exists
  refine ⟨N, fun C hC s hs g hg => ?_⟩
  obtain ⟨hgC, hgI⟩ := exists_mem_pow_span (hJC C hC) N hg
  exact hN C hC s hs hgI

end Pole

/-! ### The twisted ideal -/

section Twist

/-- The twisted ideal on the chart `C`: the set `insert 1 (J C ^ N * S)`. -/
def twistIdeal [DecidableEq K] (J : Subalgebra k K → Finset K) (N : ℕ) (S : Finset K)
    (C : Subalgebra k K) : Finset K :=
  insert 1 (J C ^ N * S)

/-- The twisted ideal of an ideal sheaf is an ideal sheaf. It contains `1`. Let `V` contain the charts `C` and `C'`. Each element of `J C ^ N` is in the ideal that `J C' ^ N` generates at the center of `V` on `C'`, so each element of `J C ^ N * S` is in the ideal that `J C' ^ N * S` generates. -/
theorem isIdealSheaf_twistIdeal [DecidableEq K] {X : Set (Subalgebra k K)}
    {J : Subalgebra k K → Finset K} (hJ : IsIdealSheaf X J) (N : ℕ) (S : Finset K) :
    IsIdealSheaf X (twistIdeal J N S) := by
  refine ⟨fun C _ => ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩,
    fun V C hC C' hC' hCV hC'V x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact mem_spanAt_of_mem (Finset.mem_insert_self _ _)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    exact spanAt_mono_right (Finset.subset_insert _ _)
      (mul_mem_spanAt_mul (pow_mem_spanAt_pow (hJ.2 V C hC C' hC' hCV hC'V) N a ha)
        (mem_spanAt_of_mem hb))

/-- Let each element of `I` be in the ideal that `I'` generates at the center of `V` on `D`. If `g s` is in the local ring of `D` at the center of `V` for each `g ∈ I' ^ N`, then `g s` is in this local ring for each `g ∈ I ^ N`. With the separatedness of a model, this moves the conclusion of the pole lemma from one chart to another chart with the same local ring. -/
theorem mul_mem_centerLocalRing_of_pow_mul_mem [DecidableEq K] {V : ValuationSubring K}
    {D : Subalgebra k K} {I I' : Finset K} (h : ∀ g ∈ I, g ∈ spanAt V D I') {N : ℕ} {s : K}
    (hs : ∀ g ∈ I' ^ N, g * s ∈ centerLocalRing V D) :
    ∀ g ∈ I ^ N, g * s ∈ centerLocalRing V D := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := pow_mem_spanAt_pow h N g hg
  rw [Finset.sum_mul]
  have hsum : ∑ x ∈ I' ^ N, c x * x * s ∈ centerLocalSubalgebra V D :=
    Subalgebra.sum_mem _ fun x hx => by
      rw [mul_assoc]
      exact Subalgebra.mul_mem _ (hc x hx) (hs x hx)
  exact hsum

/-- The twisted ideal is principal with the generator `1` at the center of `V` on `C`, if `g s` is in the local ring of `C` at the center of `V` for each `s ∈ S` and each `g ∈ J C ^ N`. -/
theorem isPrincipalAtCenter_twistIdeal_of_mem [DecidableEq K] {J : Subalgebra k K → Finset K}
    {N : ℕ} {S : Finset K} {V : ValuationSubring K} {C : Subalgebra k K}
    (h : ∀ s ∈ S, ∀ g ∈ J C ^ N, g * s ∈ centerLocalRing V C) :
    IsPrincipalAtCenter V C (twistIdeal J N S C) := by
  refine ⟨1, Finset.mem_insert_self _ _, one_ne_zero, fun x hx => ?_⟩
  rw [div_one]
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Monomialization.subset_centerLocalRing V C C.one_mem
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    exact h b hb a ha

/-- Under the hypotheses of the pole lemma `exists_pow_mul_mem`, there is `N` such that the twisted ideal is principal with the generator `1` at the center of each valuation on each chart of `X₀`. So the blowup of a larger model along the twisted ideal does not change `X₀`. -/
theorem exists_isPrincipalAtCenter_twistIdeal [DecidableEq K] {X₀ : Set (Subalgebra k K)}
    (hX₀ : IsModel k X₀) {J : Subalgebra k K → Finset K} (hJ : IsIdealSheaf X₀ J)
    (hJC : ∀ C ∈ X₀, (J C : Set K) ⊆ C) {S : Finset K}
    (hS : ∀ V : ValuationSubring K, ∀ C ∈ X₀, (∀ c : C, (c : K) ∈ V) →
      ¬ IsInZeroLocus V X₀ J →
      (S : Set K) ⊆ centerLocalRing V C) :
    ∃ N : ℕ, (∀ C ∈ X₀, ∀ s ∈ S, ∀ g ∈ J C ^ N, g * s ∈ C) ∧
      ∀ V : ValuationSubring K, ∀ C ∈ X₀, IsPrincipalAtCenter V C (twistIdeal J N S C) := by
  obtain ⟨N, hN⟩ := exists_pow_mul_mem hX₀ hJ hJC hS
  exact ⟨N, hN, fun V C hC => isPrincipalAtCenter_twistIdeal_of_mem fun s hs g hg =>
    Monomialization.subset_centerLocalRing V C (hN C hC s hs g hg)⟩

/-- Off the zero locus of `J`, the twisted ideal and `insert 1 S` generate the same ideal at the center. Let `V` contain `C`, let `J C ⊆ C`, and let `g₀ ∈ J C` be a unit of `V`. Then `u = g₀ ^ N` is a unit of the local ring of `C` at the center of `V`. Each `s ∈ S` is `u⁻¹ (u s)` with `u s` in the twisted ideal, and each element of `J C ^ N` is in `C`. -/
theorem spanAt_twistIdeal_of_exists_unit [DecidableEq K] {J : Subalgebra k K → Finset K}
    (N : ℕ) (S : Finset K) {V : ValuationSubring K} {C : Subalgebra k K}
    (hCV : ∀ c : C, (c : K) ∈ V) (hJC : (J C : Set K) ⊆ C)
    (hV : ∃ g ∈ J C, ¬ V.valuation g < 1) :
    spanAt V C (twistIdeal J N S C) = spanAt V C (insert 1 S) := by
  obtain ⟨g₀, hg₀, hlt⟩ := hV
  have hg₀C : g₀ ∈ C := hJC hg₀
  have hv : V.valuation g₀ = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).mpr (hCV ⟨g₀, hg₀C⟩)) (not_lt.mp hlt)
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hv
    exact zero_ne_one hv
  have hg₀inv : g₀⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hv, inv_one]
  have hu : g₀ ^ N ∈ J C ^ N := Finset.pow_mem_pow hg₀
  have hu0 : g₀ ^ N ≠ 0 := pow_ne_zero N hg₀0
  have huinv : (g₀ ^ N)⁻¹ ∈ centerLocalRing V C :=
    ⟨1, C.one_mem, g₀ ^ N, C.pow_mem hg₀C N, hu0, by rw [← inv_pow]; exact pow_mem hg₀inv N,
      (one_div _).symm⟩
  refine Set.Subset.antisymm (spanAt_subset subset_rfl fun x hx => ?_)
    (spanAt_subset subset_rfl fun x hx => ?_)
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_spanAt_of_mem (Finset.mem_insert_self _ _)
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
      exact mul_mem_spanAt (Monomialization.subset_centerLocalRing V C (exists_mem_pow_span hJC N ha).1)
        (mem_spanAt_of_mem (Finset.mem_insert_of_mem hb))
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_spanAt_of_mem (Finset.mem_insert_self _ _)
    · rw [← inv_mul_cancel_left₀ hu0 x]
      exact mul_mem_spanAt huinv
        (mem_spanAt_of_mem (Finset.mem_insert_of_mem (Finset.mul_mem_mul hu hx)))

/-- Off the zero locus of `J`, the twisted ideal and `insert 1 S` generate the same ideal at the center. Let `V` contain the chart `C` of `X`, and let the center of `V` not be in the zero locus of `J`. Then `J C` has an element that is a unit of `V`, so the twisted ideal and `insert 1 S` generate the same ideal at the center of `V` on `C`. -/
theorem spanAt_twistIdeal_of_not_isInZeroLocus [DecidableEq K] {X : Set (Subalgebra k K)}
    {J : Subalgebra k K → Finset K} (hJC : ∀ C ∈ X, (J C : Set K) ⊆ C) (N : ℕ) (S : Finset K)
    {V : ValuationSubring K} (hV : ¬ IsInZeroLocus V X J)
    {C : Subalgebra k K} (hC : C ∈ X) (hCV : ∀ c : C, (c : K) ∈ V) :
    spanAt V C (twistIdeal J N S C) = spanAt V C (insert 1 S) :=
  spanAt_twistIdeal_of_exists_unit N S hCV (hJC C hC) (by_contra fun h =>
    hV ⟨C, hC, hCV, fun g hg => by_contra fun hlt => h ⟨g, hg, hlt⟩⟩)

end Twist

end Singularity.T8Nagata
