/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.KaplanskyExtension
import Singularity.Monomialization.Valuation.KaplanskyImprove

/-!
# Kaplansky's uniqueness theorem: a root in a maximal field

Lemma 5 of the proof of A.4.15 of Volume 10 of the handbook, Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A. The setting is that of `Singularity/Monomialization/Valuation/KaplanskyStep.lean`: `(a_ρ)` is a pseudo-Cauchy sequence of algebraic type in `(K, v)` of characteristic `p` with minimal polynomial `q`, and `(L, w)` extends `(K, v)` with the same value group. Valuations are multiplicative.

## Main results

* `Singularity.Monomialization.ValueRecord`: the records of a function `f` on a set `C`, for a well-ordering of the ambient type. They are well ordered by `f`, in decreasing order, and the values of `f` on them are coinitial in those on `C`.
* `Singularity.Monomialization.exists_aeval_eq_zero_of_isMaximallyComplete`: Lemma 5. If `(L, w)` is maximal, satisfies hypothesis A, and `(a_ρ)` has a limit in `L`, then `q` has a root in `L` that is a limit of `(a_ρ)`.

## The proof

Suppose that no limit is a root of `q`. For a limit `b` write `δ(b) = w(q(b))` and let `ε(b)` be the radius of `δ(b)` (`Singularity.Monomialization.IsRadius`). A set `C` of limits is good if `δ` is injective on `C` and `w(b' - b) = ε(b)` whenever `b, b' ∈ C` and `δ(b') < δ(b)`. The union of a chain of good sets is good, so Zorn's lemma gives a maximal good set `C` containing a given limit. We add to `C` a limit `z` with `δ(z) < δ(c)` and `w(z - c) = ε(c)` for all `c ∈ C`, a contradiction. If `C` has an element `b` with the least `δ`, then `z = b + y` with `y` from Lemma 4(iv) (`Singularity.Monomialization.IsRadius.exists_step`). Otherwise the records of `δ` on `C` (`Singularity.Monomialization.ValueRecord`) form a pseudo-Cauchy sequence in `L` indexed by a well-ordered type without a largest element, and `z` is a limit of it, which exists since `L` is maximal (Corollary 4.6.5(a), `Singularity.Monomialization.isMaximallyComplete_iff`). Lemma 4(iii) (`Singularity.Monomialization.IsRadius.valuation_aeval_add_sub_le`) shows that `z` is a limit of `(a_ρ)` and that `δ(z)` is below every `δ(c)`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemma 13 and Theorem 5.
-/

open Polynomial

open Singularity.Kaplansky (gap IsMinimalPoly Extends)

namespace Singularity.Monomialization

section Record

variable {α β : Type*} [LinearOrder β] (C : Set α) (f : α → β)

/-- The records of `f : α → β` on a set `C ⊆ α`, for a fixed well-ordering `≺` of `α` (`WellOrderingRel`): the elements `b ∈ C` with `f(b) < f(c)` for all `c ∈ C` with `c ≺ b`. -/
@[ext]
structure ValueRecord where
  /-- The element of `C`. -/
  val : α
  /-- It lies in `C`. -/
  mem : val ∈ C
  /-- Its value is strictly smaller than the values of the earlier elements of `C`. -/
  lt : ∀ c ∈ C, WellOrderingRel c val → f val < f c

variable {C f}

/-- Two records with the same value are equal. -/
theorem ValueRecord.eq_of_eq {t t' : ValueRecord C f} (h : f t.val = f t'.val) : t = t' := by
  rcases trichotomous_of WellOrderingRel t.val t'.val with h' | h' | h'
  · exact absurd h (t'.lt _ t.mem h').ne'
  · exact ValueRecord.ext h'
  · exact absurd h (t.lt _ t'.mem h').ne

/-- The records are ordered by their values, in decreasing order. -/
noncomputable instance : LinearOrder (ValueRecord C f) :=
  LinearOrder.lift' (fun t => OrderDual.toDual (f t.val)) fun _ _ h => ValueRecord.eq_of_eq h

/-- A record `t'` is later than `t` if its value is strictly smaller. -/
theorem ValueRecord.lt_iff {t t' : ValueRecord C f} : t < t' ↔ f t'.val < f t.val :=
  Iff.rfl

/-- A later record comes later for the well-ordering of `α`. -/
theorem ValueRecord.wellOrderingRel_of_lt {t t' : ValueRecord C f} (h : t < t') :
    WellOrderingRel t.val t'.val := by
  rcases trichotomous_of WellOrderingRel t.val t'.val with h' | h' | h'
  · exact h'
  · exact absurd (ValueRecord.ext h') h.ne
  · exact absurd (t.lt _ t'.mem h') (lt_asymm (ValueRecord.lt_iff.mp h))

/-- The records are well ordered. -/
instance : WellFoundedLT (ValueRecord C f) :=
  Subrelation.wf (q := fun t t' : ValueRecord C f => t < t')
    (fun h => ValueRecord.wellOrderingRel_of_lt h)
    (InvImage.wf ValueRecord.val WellOrderingRel.isWellOrder.wf)

/-- The successor of a record. -/
noncomputable instance : SuccOrder (ValueRecord C f) :=
  SuccOrder.ofLinearWellFoundedLT _

/-- Every element of `C` is beaten or matched by a record. -/
theorem ValueRecord.exists_le {c : α} (hc : c ∈ C) : ∃ t : ValueRecord C f, f t.val ≤ f c := by
  induction c using WellOrderingRel.isWellOrder.wf.induction with
  | _ c ih =>
  by_cases h : ∀ c' ∈ C, WellOrderingRel c' c → f c < f c'
  · exact ⟨⟨c, hc, h⟩, le_rfl⟩
  push Not at h
  obtain ⟨c', hc', hcc', hle⟩ := h
  obtain ⟨t, ht⟩ := ih c' hcc' hc'
  exact ⟨t, ht.trans hle⟩

/-- If no element of `C` has the least value, there is no last record. -/
theorem ValueRecord.noMaxOrder (h : ∀ b ∈ C, ∃ c ∈ C, f c < f b) :
    NoMaxOrder (ValueRecord C f) :=
  ⟨fun t => by
    obtain ⟨c, hc, hlt⟩ := h t.val t.mem
    obtain ⟨t', ht'⟩ := ValueRecord.exists_le (f := f) hc
    exact ⟨t', ValueRecord.lt_iff.mpr (ht'.trans_lt hlt)⟩⟩

end Record

section Root

variable {ι K L : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [Field L] [Algebra K L] {W : ValuationSubring L} {v : Valuation K W.ValueGroup} {a : ι → K}
  {q : K[X]} {p : ℕ} [hp : Fact p.Prime] [CharP K p] {x : L}

/-- **Lemma 5 of the proof of A.4.15, a root in a maximal field.** Let `(L, w)` be maximal and satisfy hypothesis A, and let `x ∈ L` be a limit of `(a_ρ)`. Then the minimal polynomial `q` of `(a_ρ)` has a root in `L` that is a limit of `(a_ρ)`. -/
theorem exists_aeval_eq_zero_of_isMaximallyComplete (hmax : IsMaximallyComplete W)
    (hA : SatisfiesHypothesisA W p) (hu : Extends v W.valuation)
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x) :
    ∃ y, Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) y ∧
      aeval y q = 0 := by
  classical
  have hinf := infinite_residueField hA
  have hcomb : ∀ {z y c : L}, W.valuation (z - y) < W.valuation (y - c) →
      W.valuation (z - c) = W.valuation (y - c) := fun {z y c} h => by
    rw [← sub_add_sub_cancel z y c]
    exact W.valuation.map_add_eq_of_lt_right h
  by_contra hno
  push Not at hno
  obtain ⟨Z, hZ⟩ : ∃ Z : Set L,
      Z = {y | Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) y} :=
    ⟨_, rfl⟩
  have hmemZ : ∀ y, y ∈ Z ↔
      Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) y := fun y => by
    rw [hZ]; exact Iff.rfl
  obtain ⟨δ, hδ⟩ : ∃ δ : L → W.ValueGroup, δ = fun y => W.valuation (aeval y q) := ⟨_, rfl⟩
  have hδy : ∀ y, δ y = W.valuation (aeval y q) := fun y => by rw [hδ]
  have hrad : ∀ y ∈ Z, ∃ ε, IsRadius v a q p (δ y) ε := fun y hy =>
    exists_isRadius_of_satisfiesHypothesisA hA ha hq (by
      rw [hδy, Ne, map_eq_zero]; exact hno y ((hmemZ y).1 hy))
  choose! ε hε using hrad
  have hε' : ∀ y ∈ Z, IsRadius v a q p (W.valuation (aeval y q)) (ε y) := fun y hy =>
    hδy y ▸ hε y hy
  have hεlt : ∀ y ∈ Z, ∀ y' ∈ Z, δ y < δ y' → ε y < ε y' := fun y hy y' hy' h =>
    (hε y hy).lt_of_lt (hε y' hy') h
  -- Lemma 4(iii): the closed ball of radius `ε(y)` around `y` consists of better limits.
  have hball : ∀ y ∈ Z, ∀ z, W.valuation (z - y) ≤ ε y → z ∈ Z ∧ δ z ≤ δ y := by
    intro y hy z hz
    obtain ⟨hlim, hle⟩ := (hε' y hy).valuation_aeval_add_sub_le hinf hu ha hq
      ((hmemZ y).1 hy) hz
    rw [add_sub_cancel] at hlim hle
    refine ⟨(hmemZ z).2 hlim, ?_⟩
    rw [hδy, hδy, ← sub_add_cancel (aeval z q) (aeval y q)]
    exact (W.valuation.map_add _ _).trans (max_le hle le_rfl)
  -- Lemma 4(iv): every limit has a strictly better one at distance `ε(y)`.
  have hstep : ∀ y ∈ Z, ∃ z ∈ Z, W.valuation (z - y) = ε y ∧ δ z < δ y := by
    intro y hy
    obtain ⟨t, ht, hlt⟩ := (hε' y hy).exists_step hA hu ha hq ((hmemZ y).1 hy)
      (hno y ((hmemZ y).1 hy))
    refine ⟨y + t, ?_, by rw [add_sub_cancel_left, ht], by rw [hδy, hδy]; exact hlt⟩
    have := (hball y hy (y + t) (by rw [add_sub_cancel_left, ht])).1
    exact this
  -- Good sets.
  obtain ⟨G, hG⟩ : ∃ G : Set (Set L), G = {C | C ⊆ Z ∧ Set.InjOn δ C ∧
      ∀ y ∈ C, ∀ y' ∈ C, δ y' < δ y → W.valuation (y' - y) = ε y} := ⟨_, rfl⟩
  have hmemG : ∀ C, C ∈ G ↔ C ⊆ Z ∧ Set.InjOn δ C ∧
      ∀ y ∈ C, ∀ y' ∈ C, δ y' < δ y → W.valuation (y' - y) = ε y := fun C => by
    rw [hG]; exact Iff.rfl
  have hxG : {x} ∈ G := by
    refine (hmemG _).2 ⟨Set.singleton_subset_iff.2 ((hmemZ x).2 hx), Set.injOn_singleton _ _,
      fun y hy y' hy' h => ?_⟩
    rw [Set.mem_singleton_iff] at hy hy'
    rw [hy, hy'] at h
    exact absurd h (lt_irrefl _)
  obtain ⟨C, hxC, hCmax⟩ := zorn_subset_nonempty G (fun c hcG hc _ => by
    refine ⟨⋃₀ c, (hmemG _).2 ⟨Set.sUnion_subset fun s hs => ((hmemG s).1 (hcG hs)).1,
      fun y hy y' hy' h => ?_, fun y hy y' hy' h => ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hys⟩ := hy
      obtain ⟨s', hs', hys'⟩ := hy'
      rcases hc.total hs hs' with hss | hss
      · exact ((hmemG s').1 (hcG hs')).2.1 (hss hys) hys' h
      · exact ((hmemG s).1 (hcG hs)).2.1 hys (hss hys') h
    · obtain ⟨s, hs, hys⟩ := hy
      obtain ⟨s', hs', hys'⟩ := hy'
      rcases hc.total hs hs' with hss | hss
      · exact ((hmemG s').1 (hcG hs')).2.2 y (hss hys) y' hys' h
      · exact ((hmemG s).1 (hcG hs)).2.2 y hys y' (hss hys') h) {x} hxG
  obtain ⟨hCZ, hCinj, hCgood⟩ := (hmemG C).1 hCmax.1
  replace hxC : x ∈ C := hxC (Set.mem_singleton x)
  -- It suffices to find a limit `z` that can be added to `C`.
  suffices h : ∃ z ∈ Z, ∀ c ∈ C, δ z < δ c ∧ W.valuation (z - c) = ε c by
    obtain ⟨z, hz, hzC⟩ := h
    have hzG : insert z C ∈ G := by
      refine (hmemG _).2 ⟨Set.insert_subset hz hCZ, ?_, fun y hy y' hy' h => ?_⟩
      · refine (Set.injOn_insert fun hzC' => (lt_irrefl _ (hzC z hzC').1)).2 ⟨hCinj, ?_⟩
        rintro ⟨c, hc, hcz⟩
        exact (hzC c hc).1.ne' hcz
      rcases Set.mem_insert_iff.1 hy with hyz | hyC <;>
        rcases Set.mem_insert_iff.1 hy' with hy'z | hy'C
      · rw [hyz, hy'z] at h
        exact absurd h (lt_irrefl _)
      · rw [hyz] at h
        exact absurd h (lt_asymm (hzC y' hy'C).1)
      · rw [hy'z]
        exact (hzC y hyC).2
      · exact hCgood y hyC y' hy'C h
    have hzC' := hCmax.2 hzG (Set.subset_insert z C) (Set.mem_insert z C)
    exact lt_irrefl _ (hzC z hzC').1
  by_cases hbest : ∃ b ∈ C, ∀ c ∈ C, δ b ≤ δ c
  · -- The set `C` has an element with the least `δ`: take one more step.
    obtain ⟨b, hbC, hb⟩ := hbest
    obtain ⟨z, hz, hzb, hδz⟩ := hstep b (hCZ hbC)
    refine ⟨z, hz, fun c hc => ⟨hδz.trans_le (hb c hc), ?_⟩⟩
    by_cases hcb : c = b
    · rw [hcb, hzb]
    have hbc : δ b < δ c := (hb c hc).lt_of_ne fun h => hcb (hCinj hc hbC h.symm)
    rw [hcomb (y := b), hCgood c hc b hbC hbc]
    rw [hzb, hCgood c hc b hbC hbc]
    exact hεlt b (hCZ hbC) c (hCZ hc) hbc
  -- Otherwise the records of `δ` on `C` form a pseudo-Cauchy sequence in `L`.
  push Not at hbest
  have hR : NoMaxOrder (ValueRecord C δ) := ValueRecord.noMaxOrder hbest
  have hRne : Nonempty (ValueRecord C δ) :=
    (ValueRecord.exists_le (f := δ) hxC).elim fun t _ => ⟨t⟩
  have hsub : ∀ t t' : ValueRecord C δ, t < t' → W.valuation (t'.val - t.val) = ε t.val :=
    fun t t' h => hCgood t.val t.mem t'.val t'.mem (ValueRecord.lt_iff.1 h)
  have hεR : ∀ t t' : ValueRecord C δ, t < t' → ε t'.val < ε t.val := fun t t' h =>
    hεlt t'.val (hCZ t'.mem) t.val (hCZ t.mem) (ValueRecord.lt_iff.1 h)
  have hpc : IsPseudoCauchy W.valuation fun t : ValueRecord C δ => t.val :=
    fun ρ σ τ h₁ h₂ => by rw [hsub σ τ h₂, hsub ρ σ h₁]; exact hεR ρ σ h₁
  have hmax' : IsMaximallyComplete W.valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  obtain ⟨z, hz⟩ := (isMaximallyComplete_iff W.valuation).1 hmax' (ValueRecord C δ) _ hpc
  have hz' := hz.kaplansky (by
    intro ρ σ τ h₁ h₂
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact hpc h₁ h₂)
  have hzt : ∀ t : ValueRecord C δ, W.valuation (z - t.val) = ε t.val := by
    intro t
    obtain ⟨t', ht'⟩ := exists_gt t
    have := hz' t t' ht'
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
    rw [this, hsub t t' ht']
  have hzZ : z ∈ Z := by
    obtain ⟨t⟩ := hRne
    exact (hball t.val (hCZ t.mem) z (hzt t).le).1
  refine ⟨z, hzZ, fun c hc => ?_⟩
  obtain ⟨t, ht⟩ := ValueRecord.exists_le (f := δ) hc
  obtain ⟨t', htt'⟩ := exists_gt t
  have hδt' : δ t'.val < δ c := (ValueRecord.lt_iff.1 htt').trans_le ht
  refine ⟨(hball t'.val (hCZ t'.mem) z (hzt t').le).2.trans_lt hδt', ?_⟩
  rw [hcomb (y := t'.val), hCgood c hc t'.val t'.mem hδt']
  rw [hzt t', hCgood c hc t'.val t'.mem hδt']
  exact hεlt t'.val (hCZ t'.mem) c (hCZ hc) hδt'

end Root

end Singularity.Monomialization
