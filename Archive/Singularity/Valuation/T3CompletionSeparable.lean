/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionPBasis
import Mathlib.FieldTheory.TranscendentalSeparable
import Singularity.Algebra.MacLaneCriterion

/-!
# The completion and the separability criterion of MacLane

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves item 5 of Corollary 7.2.18 of Volume 9 of the handbook (Corollary 6.8.14). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`, and let `[F̂ : F̂^p] = p ^ d`. Item 5 says that `d ≤ m` if and only if `F̂ | F` is not separable.

The condition of MacLane for `F̂ | F` is this: if a finite subset `s` of `F̂` is linearly independent over `F`, then the set of the `p`-th powers of the elements of `s` is linearly independent over `F`. This is the condition that `F̂` and `F^{1/p}` are linearly disjoint over `F`, and it is the hypothesis `H` of the Mathlib file `Mathlib/FieldTheory/SeparablyGenerated.lean`.

## Main results

* `Singularity.T3CompletionSeparable.linearIndependent_pow_of_linearIndependent`: if a basis of `F` over `F^p` stays linearly independent over `F̂^p`, then the condition of MacLane holds for `F̂ | F`.
* `Singularity.T3CompletionSeparable.linearIndependent_of_forall_linearIndepOn_pow`: the converse.
* `Singularity.T3CompletionSeparable.isAnalyticRegime_completion_iff_linearIndepOn_pow`: `d = m + 1` if and only if the condition of MacLane holds for `F̂ | F`.
* `Singularity.T3CompletionSeparable.le_iff_not_linearIndepOn_pow`: items 1 and 5 of Corollary 7.2.18, with the condition of MacLane as the meaning of "separable". `d ≤ m` if and only if the condition of MacLane does not hold.
* `Singularity.T3CompletionSeparable.isTranscendentalSeparable_of_isAnalyticRegime`: if `d = m + 1`, then `F̂ | F` is separable in the sense of Mathlib (`Algebra.IsTranscendentalSeparable`): each finitely generated subextension has a separating transcendence basis.
* `Singularity.T3CompletionSeparable.le_of_not_isTranscendentalSeparable`: item 5 gives item 1 in the sense of Mathlib. If `F̂ | F` is not separable, then `d ≤ m`.
* `Singularity.T3CompletionSeparable.not_isTranscendentalSeparable_of_le`: item 1 gives item 5 in the sense of Mathlib. If `d ≤ m`, then `F̂ | F` is not separable.
* `Singularity.T3CompletionSeparable.le_iff_not_isTranscendentalSeparable`: items 1 and 5 of Corollary 7.2.18 in the sense of Mathlib. `d ≤ m` if and only if `F̂ | F` is not separable.

## The proof

Let `b` be a basis of `F` over `F^p`. By `T3CompletionDegree.isAnalyticRegime_completion_iff`, `d = m + 1` if and only if `b` is linearly independent over `F̂^p`.

Let `b` be linearly independent over `F̂^p`, let `y_1, ..., y_n ∈ F̂` be linearly independent over `F`, and let `∑ c_i y_i^p = 0` with `c_i ∈ F`. Write `c_i = ∑ a_{ij}^p b_j` with `a_{ij} ∈ F`. Then `∑_j (∑_i a_{ij} y_i)^p b_j = 0`, so `∑_i a_{ij} y_i = 0` for each `j`, so each `a_{ij}` is `0`, and each `c_i` is `0`.

Conversely, let the condition of MacLane hold, and let `∑ y_j^p b_j = 0` with `y_j ∈ F̂`. Choose a subset `e` of the `y_j` that is a basis of their span over `F`, and write `y_j = ∑ a_{jt} e_t`. Then `∑_t (∑_j a_{jt}^p b_j) e_t^p = 0`. The `e_t^p` are linearly independent over `F`, so `∑_j a_{jt}^p b_j = 0` for each `t`. The `b_j` are linearly independent over `F^p`, so each `a_{jt}` is `0`, and each `y_j` is `0`.

If the condition of MacLane holds for `F̂ | F`, then it holds for each subextension. Mathlib proves that a finitely generated extension with this condition has a separating transcendence basis (`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType`, Stacks Tag 030W, (2) ⇒ (1)). The file `Singularity/Algebra/MacLaneCriterion.lean` proves the direction (1) ⇒ (2): if `F̂ | F` is separable in the sense of Mathlib, then the condition of MacLane holds.

## The scope

* The handbook calls `F̂ | F` separable when `F̂` and `F^{1/p}` are linearly disjoint over `F`. This is the condition of MacLane, so `le_iff_not_linearIndepOn_pow` is items 1 and 5 in this sense.
* Mathlib calls `F̂ | F` separable when each finitely generated subextension has a separating transcendence basis. The two meanings agree by the criterion of MacLane (Stacks Tag 030W), so `le_iff_not_isTranscendentalSeparable` is items 1 and 5 in the sense of Mathlib.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.3 (Lemma 6.1.3) and Corollary 7.2.18 (Corollary 6.8.14).
* The Stacks project, Tag 030W (the criterion of MacLane).
-/

open scoped NNReal

open Module Singularity.T3CompletionDegree

namespace Singularity

namespace T3CompletionSeparable

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p]

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] hp [CharP F p] in
/-- The map `F → F̂` is the inclusion of `F` in its completion. -/
theorem algebraMap_completion_apply (x : F) :
    algebraMap F (UniformSpace.Completion F) x = (x : UniformSpace.Completion F) :=
  rfl

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] in
/-- **A basis of `F` over `F^p` that stays free gives the condition of MacLane.** Volume 9, Corollary 7.2.18 of the handbook, items 1 and 5 (Corollary 6.8.14). Let `b` be a finite basis of `F` over `F^p` whose image in `F̂` is linearly independent over `F̂^p`. If a finite family `y` of elements of `F̂` is linearly independent over `F`, then the family of the `p`-th powers `y_i ^ p` is linearly independent over `F`. -/
theorem linearIndependent_pow_of_linearIndependent {ι : Type*} [Fintype ι]
    (b : Basis ι (pthPowers F p) F)
    (hb : LinearIndependent (pthPowers (UniformSpace.Completion F) p)
      (fun i => ((b i : F) : UniformSpace.Completion F)))
    {κ : Type*} [Finite κ] {y : κ → UniformSpace.Completion F} (hy : LinearIndependent F y) :
    LinearIndependent F (fun i => y i ^ p) := by
  classical
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff] at hy hb ⊢
  intro g hg i
  have hc : ∀ i j, ∃ a : F, a ^ p = (b.repr (g i) j : F) := fun i j =>
    T3StepCriterion.exists_pow_eq_of_mem_pthPowers (b.repr (g i) j).2
  choose a ha using hc
  have hg' : ∀ i, g i = ∑ j, a i j ^ p * (b j : F) := fun i => by
    conv_lhs => rw [← b.sum_repr (g i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha, Subfield.smul_def, smul_eq_mul]
  have hsum : ∑ j, (⟨(∑ i, a i j • y i) ^ p, pow_mem_pthPowers p _⟩ :
      pthPowers (UniformSpace.Completion F) p) • ((b j : F) : UniformSpace.Completion F) = 0 := by
    rw [← hg]
    simp only [Subfield.smul_def, smul_eq_mul]
    simp only [Algebra.smul_def, sum_pow_char, mul_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg' i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, algebraMap_completion_apply (b j : F)]
    ring
  have ha0 : ∀ i j, a i j = 0 := fun i j => by
    have h1 : ((∑ i, a i j • y i) ^ p : UniformSpace.Completion F) = 0 :=
      congrArg Subtype.val (hb _ hsum j)
    exact hy (fun i => a i j) ((pow_eq_zero_iff hp.out.ne_zero).1 h1) i
  rw [hg' i]
  simp [ha0, hp.out.ne_zero]

omit [(Valued.v : Valuation F ℝ≥0).IsNontrivial] in
/-- **The condition of MacLane gives a basis of `F` over `F^p` that stays free.** Volume 9, Corollary 7.2.18 of the handbook, items 1 and 5 (Corollary 6.8.14). Let the condition of MacLane hold for `F̂ | F`: the `p`-th powers of a finite set that is linearly independent over `F` are linearly independent over `F`. Then the image in `F̂` of a finite basis `b` of `F` over `F^p` is linearly independent over `F̂^p`. -/
theorem linearIndependent_of_forall_linearIndepOn_pow {ι : Type*} [Fintype ι]
    (b : Basis ι (pthPowers F p) F)
    (H : ∀ s : Finset (UniformSpace.Completion F),
      LinearIndepOn F id (s : Set (UniformSpace.Completion F)) →
        LinearIndepOn F (· ^ p) (s : Set (UniformSpace.Completion F))) :
    LinearIndependent (pthPowers (UniformSpace.Completion F) p)
      (fun i => ((b i : F) : UniformSpace.Completion F)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro w hw j
  have hc : ∀ j, ∃ y : UniformSpace.Completion F, y ^ p = (w j : UniformSpace.Completion F) :=
    fun j => T3StepCriterion.exists_pow_eq_of_mem_pthPowers (w j).2
  choose y hy using hc
  obtain ⟨c, hct, hspan, hc⟩ := exists_linearIndependent F (Set.range y)
  have hcfin : c.Finite := (Set.finite_range y).subset hct
  have := hcfin.fintype
  have hcp : LinearIndependent F (fun t : c => (t : UniformSpace.Completion F) ^ p) := by
    have h := H hcfin.toFinset (by rw [Set.Finite.coe_toFinset]; exact hc)
    rw [Set.Finite.coe_toFinset] at h
    exact h
  have hmem : ∀ j, ∃ a : c → F, ∑ t, a t • (t : UniformSpace.Completion F) = y j := fun j => by
    have h : y j ∈ Submodule.span F c := hspan ▸ Submodule.subset_span (Set.mem_range_self j)
    rw [← Subtype.range_coe (s := c), Submodule.mem_span_range_iff_exists_fun] at h
    exact h
  choose a ha using hmem
  have hsum : ∑ t : c, (∑ j, a j t ^ p * (b j : F)) •
      ((t : UniformSpace.Completion F) ^ p) = 0 := by
    rw [← hw]
    simp only [Subfield.smul_def]
    simp_rw [← hy, ← ha]
    simp only [Algebra.smul_def, sum_pow_char, mul_pow, Finset.sum_mul, map_sum, map_mul,
      map_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [algebraMap_completion_apply (b j : F)]
    ring
  have ha0 : ∀ j t, a j t = 0 := fun j t => by
    have h := Fintype.linearIndependent_iff.1 b.linearIndependent
      (fun j => (⟨a j t ^ p, pow_mem_pthPowers p _⟩ : pthPowers F p)) ?_ j
    · exact (pow_eq_zero_iff hp.out.ne_zero).1 (congrArg Subtype.val h)
    · simpa only [Subfield.smul_def, smul_eq_mul] using Fintype.linearIndependent_iff.1 hcp _ hsum t
  apply Subtype.ext
  rw [← hy, ← ha]
  simp [ha0, hp.out.ne_zero]

/-- **The `p`-degree of the completion and the condition of MacLane.** Volume 9, Corollary 7.2.18 of the handbook, items 1 and 5 (Corollary 6.8.14). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`. Then `[F̂ : F̂^p] = p ^ (m + 1)` if and only if the condition of MacLane holds for `F̂ | F`: the `p`-th powers of a finite subset of `F̂` that is linearly independent over `F` are linearly independent over `F`. -/
theorem isAnalyticRegime_completion_iff_linearIndepOn_pow {m : ℕ} (h : IsAnalyticRegime F p m) :
    IsAnalyticRegime (UniformSpace.Completion F) p m ↔
      ∀ s : Finset (UniformSpace.Completion F),
        LinearIndepOn F id (s : Set (UniformSpace.Completion F)) →
          LinearIndepOn F (· ^ p) (s : Set (UniformSpace.Completion F)) := by
  classical
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (h.symm ▸ pow_pos hp.out.pos _)
  rw [isAnalyticRegime_completion_iff h (Module.finBasis (pthPowers F p) F)]
  refine ⟨fun hb s hs => ?_, linearIndependent_of_forall_linearIndepOn_pow _⟩
  have : Finite (s : Set (UniformSpace.Completion F)) := s.finite_toSet.to_subtype
  exact linearIndependent_pow_of_linearIndependent _ hb hs

/-- **Items 1 and 5 of Corollary 7.2.18 with the condition of MacLane** (Volume 9 of the handbook, which is Corollary 6.8.14). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`, and let `[F̂ : F̂^p] = p ^ d`. Then `d ≤ m` if and only if the condition of MacLane does not hold for `F̂ | F`, that is, if and only if `F̂ | F` is not separable in the sense of MacLane. -/
theorem le_iff_not_linearIndepOn_pow {m d : ℕ} (h : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) :
    d ≤ m ↔ ¬ ∀ s : Finset (UniformSpace.Completion F),
      LinearIndepOn F id (s : Set (UniformSpace.Completion F)) →
        LinearIndepOn F (· ^ p) (s : Set (UniformSpace.Completion F)) := by
  rw [← isAnalyticRegime_completion_iff_linearIndepOn_pow h, isAnalyticRegime_iff, hd]
  obtain ⟨d', hd'm, hd', -⟩ := exists_pDegree_completion_eq_pow h
  have hdd : d = d' := Nat.pow_right_injective hp.out.two_le (hd.symm.trans hd')
  constructor
  · intro hdm heq
    have := Nat.pow_right_injective hp.out.two_le heq
    omega
  · intro hne
    by_contra hdm
    exact hne (congrArg (p ^ ·) (by omega))

/-- **The completion is separable when `d = m + 1`.** Volume 9, Corollary 7.2.18 of the handbook, items 1 and 5 (Corollary 6.8.14), one direction. Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)` and `[F̂ : F̂^p] = p ^ (m + 1)`. Then `F̂ | F` is separable in the sense of Mathlib: each finitely generated subextension has a separating transcendence basis. -/
theorem isTranscendentalSeparable_of_isAnalyticRegime {m : ℕ} (h : IsAnalyticRegime F p m)
    (hc : IsAnalyticRegime (UniformSpace.Completion F) p m) :
    Algebra.IsTranscendentalSeparable F (UniformSpace.Completion F) := by
  classical
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (h.symm ▸ pow_pos hp.out.pos _)
  have hb := (isAnalyticRegime_completion_iff h (Module.finBasis (pthPowers F p) F)).1 hc
  refine ⟨fun L hL => ?_⟩
  have HL : ∀ s : Finset L, LinearIndepOn F id (s : Set L) → LinearIndepOn F (· ^ p) (s : Set L) := by
    intro s hs
    have : Finite (s : Set L) := s.finite_toSet.to_subtype
    have h1 := linearIndependent_pow_of_linearIndependent _ hb
      (hs.map' L.val.toLinearMap (LinearMap.ker_eq_bot.2 L.val.toRingHom.injective))
    refine LinearIndependent.of_comp L.val.toLinearMap ?_
    convert h1 using 1
    ext x
    simp
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp.out HL
  exact ⟨⟨s, hs, hsep⟩⟩

/-- **Item 5 gives item 1 of Corollary 7.2.18** (Volume 9 of the handbook, which is Corollary 6.8.14), with separability in the sense of Mathlib. Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`, and let `[F̂ : F̂^p] = p ^ d`. If `F̂ | F` is not separable, then `d ≤ m`. -/
theorem le_of_not_isTranscendentalSeparable {m d : ℕ} (h : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d)
    (hns : ¬ Algebra.IsTranscendentalSeparable F (UniformSpace.Completion F)) : d ≤ m := by
  obtain ⟨d', hd'm, hd', -⟩ := exists_pDegree_completion_eq_pow h
  have hdd : d = d' := Nat.pow_right_injective hp.out.two_le (hd.symm.trans hd')
  by_contra hdm
  refine hns (isTranscendentalSeparable_of_isAnalyticRegime h ?_)
  rw [isAnalyticRegime_iff, hd]
  congr 1
  omega

/-- **Item 1 gives item 5 of Corollary 7.2.18** (Volume 9 of the handbook, which is Corollary 6.8.14), with separability in the sense of Mathlib. Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`, and let `[F̂ : F̂^p] = p ^ d`. If `d ≤ m`, then `F̂ | F` is not separable: some finitely generated subextension has no separating transcendence basis. -/
theorem not_isTranscendentalSeparable_of_le {m d : ℕ} (h : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (hdm : d ≤ m) :
    ¬ Algebra.IsTranscendentalSeparable F (UniformSpace.Completion F) := by
  intro hs
  exact (le_iff_not_linearIndepOn_pow h hd).1 hdm fun s =>
    Algebra.MacLaneCriterion.linearIndepOn_pow_of_isTranscendentalSeparable s

/-- **Items 1 and 5 of Corollary 7.2.18 in the sense of Mathlib** (Volume 9 of the handbook, which is Corollary 6.8.14). Let `F` be a valued field of rank one and characteristic `p` with `[F : F^p] = p ^ (m + 1)`, and let `[F̂ : F̂^p] = p ^ d`. Then `d ≤ m` if and only if `F̂ | F` is not separable in the sense of Mathlib. -/
theorem le_iff_not_isTranscendentalSeparable {m d : ℕ} (h : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) :
    d ≤ m ↔ ¬ Algebra.IsTranscendentalSeparable F (UniformSpace.Completion F) :=
  ⟨not_isTranscendentalSeparable_of_le h hd, le_of_not_isTranscendentalSeparable h hd⟩

end T3CompletionSeparable

end Singularity
