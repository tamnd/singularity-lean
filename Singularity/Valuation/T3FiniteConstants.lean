/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3Krasner
import Singularity.Valuation.T3PBasisClosure
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# A field of constants that is finite over `K_n`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Step 1 of the proof of Proposition 7.4.18 of Volume 9 of the handbook (Proposition 6.9.8, Step 1). Let `K₀ = K_n` be dense in the closed field `K̂ = K̂_n`, and let `l = K̂(b)` with `b` separable over `K̂`. Then there is `β ∈ l`, separable over `K₀`, such that `l = K̂(β)` and `l` is the closure of `l₀ = K₀(β)`.

## Main results

* `Singularity.T3FiniteConstants.exists_root_near`: let `K₀` be dense in `K̂`, let `b` be algebraic over `K̂`, and let `κ > 0`. Then there is a monic polynomial `g₀` over `K₀` of the degree of `b` over `K̂`, with a root `β` such that `v (b - β) < κ`.
* `Singularity.T3FiniteConstants.exists_finite_constants`: Step 1 of Proposition 7.4.18. Let `Ω` be algebraically closed and complete, let `K̂` be a closed subfield of `Ω` with a valuation that is not trivial, let `K₀ ≤ K̂` be dense in `K̂`, and let `b` be separable over `K̂`. Then there is `β`, separable over `K₀`, with `K̂(β) = K̂(b)`, such that the closure of `K₀(β)` is `K̂(b)`.

## The proof

Let `g` be the minimal polynomial of `b` over `K̂`, of degree `r`, and let `κ` be at most the distance from `b` to each other root of `g`. Approximate each coefficient `a_j` of `g` by `a'_j ∈ K₀` with `v (a'_j - a_j) < κ ^ r / max(1, v b) ^ r` (fact (F5)), and put `g₀ = X ^ r + Σ a'_j X ^ j`. Then `v (g₀ (b)) < κ ^ r`. Over `Ω` we have `g₀ (b) = Π (b - β_i)`, so some root `β` of `g₀` has `v (b - β) < κ`. Krasner's lemma (`T3Krasner.adjoin_eq_adjoin_of_isClosed`) gives `K̂(b) = K̂(β)`, so `g₀` is the minimal polynomial of `β` over `K̂`, which is separable. So `g₀` is separable, and `β` is separable over `K₀`. The field `K̂(β)` is closed by fact (F1) (`T3PBasisClosure.isClosed_closure_union`), and the closure of `K₀(β)` contains `K̂` and `β`. So the closure of `K₀(β)` is `K̂(β)`.

## The scope

* The field `Ω` is algebraically closed and complete. In the handbook `Ω` is the completion of an algebraic closure of `F̂`, which is algebraically closed by fact (F6).
* Steps 2 to 7 of the proof of Proposition 7.4.18 are not in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Proposition 7.4.18, Step 1.
* The handbook, Volume 9, Section 7.2: facts (F1), (F2) and (F5).
* The handbook, Volume 9, Section 3.45: fact (c).
* The handbook, Volume 9, Section 6.9: Proposition 6.9.8, Step 1.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField

namespace Singularity

namespace T3FiniteConstants

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **A root of an approximate polynomial near `b`.** Let `K₀ ≤ K̂` be subfields of an algebraically closed valued field `Ω` such that `K̂` lies in the closure of `K₀`, let `b` be algebraic over `K̂`, and let `κ > 0`. Then there is a monic polynomial `g₀` over `K₀`, of the degree of `b` over `K̂`, with a root `β` such that `v (b - β) < κ`. -/
theorem exists_root_near {K₀ Kc : Subfield Ω} (hdense : (Kc : Set Ω) ⊆ closure (K₀ : Set Ω))
    {b : Ω} (hb : IsIntegral Kc b) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ g₀ : K₀[X], g₀.Monic ∧ g₀.natDegree = (minpoly Kc b).natDegree ∧
      ∃ β : Ω, aeval β g₀ = 0 ∧ Valued.v (b - β) < κ := by
  set g := minpoly Kc b with hgdef
  set r := g.natDegree with hrdef
  set M : ℝ≥0 := max 1 (Valued.v b) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMr : 0 < M ^ r := pow_pos (lt_of_lt_of_le one_pos hM1) r
  set δ : ℝ≥0 := κ ^ r / M ^ r with hδ
  have hδ0 : 0 < δ := div_pos (pow_pos hκ r) hMr
  -- Step 1: the coefficients `a'_j ∈ K₀`.
  have happrox : ∀ j : ℕ, ∃ y : K₀,
      Valued.v (algebraMap Kc Ω (g.coeff j) - algebraMap K₀ Ω y) < δ := fun j => by
    obtain ⟨y, hy, hv⟩ :=
      T3PDegreeAtMostM.mem_closure_iff_valuation.1 (hdense (g.coeff j).2) δ hδ0
    exact ⟨⟨y, hy⟩, hv⟩
  choose a' ha' using happrox
  set q : K₀[X] := ∑ j ∈ Finset.range r, C (a' j) * X ^ j with hq
  have hqdeg : q.degree < r := by
    rw [hq, ← Fin.sum_univ_eq_sum_range (fun j => C (a' j) * X ^ j) r]
    exact degree_sum_fin_lt _
  set g₀ : K₀[X] := X ^ r + q with hg₀
  have hmon : g₀.Monic := monic_X_pow_add hqdeg
  have hdeg : g₀.natDegree = r := by
    rw [hg₀, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨g₀, hmon, hdeg, ?_⟩
  -- Step 2: `v (g₀ (b)) < κ ^ r`.
  have hgsum := (minpoly.monic hb).as_sum
  have hgb : aeval b g = 0 := minpoly.aeval Kc b
  rw [← hgdef, ← hrdef] at hgsum
  rw [hgsum] at hgb
  have hval : Valued.v (aeval b g₀) < κ ^ r := by
    have e : aeval b g₀ = ∑ j ∈ Finset.range r,
        (algebraMap K₀ Ω (a' j) - algebraMap Kc Ω (g.coeff j)) * b ^ j := by
      have e1 : aeval b g₀ = b ^ r + ∑ j ∈ Finset.range r, algebraMap K₀ Ω (a' j) * b ^ j := by
        simp [hg₀, hq, map_sum]
      have e2 : aeval b (X ^ r + ∑ j ∈ Finset.range r, C (g.coeff j) * X ^ j) =
          b ^ r + ∑ j ∈ Finset.range r, algebraMap Kc Ω (g.coeff j) * b ^ j := by
        simp [map_sum]
      rw [e2] at hgb
      rw [e1, ← sub_zero (b ^ r + _), ← hgb]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_lt _ (pow_pos hκ r).ne' fun j hj => ?_
    have hjr : j ≤ r := (Finset.mem_range.1 hj).le
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    have hbj : Valued.v b ^ j ≤ M ^ r :=
      (pow_le_pow_left₀ zero_le (le_max_right _ _) j).trans (pow_le_pow_right₀ hM1 hjr)
    calc Valued.v (algebraMap Kc Ω (g.coeff j) - algebraMap K₀ Ω (a' j)) * Valued.v b ^ j
        ≤ Valued.v (algebraMap Kc Ω (g.coeff j) - algebraMap K₀ Ω (a' j)) * M ^ r :=
          mul_le_mul_of_nonneg_left hbj zero_le
      _ < δ * M ^ r := mul_lt_mul_of_pos_right (ha' j) hMr
      _ = κ ^ r := div_mul_cancel₀ _ hMr.ne'
  -- Step 3: a root `β` of `g₀` with `v (b - β) < κ`.
  set p : Polynomial Ω := g₀.map (algebraMap K₀ Ω) with hp
  have hpmon : p.Monic := hmon.map _
  have hpdeg : p.natDegree = r := by rw [hp, natDegree_map, hdeg]
  have hcard : p.roots.card = r := by rw [IsAlgClosed.card_roots_eq_natDegree, hpdeg]
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpmon
    (by rw [hcard, hpdeg])
  have hpb : eval b p = aeval b g₀ := eval_map_algebraMap g₀ b
  by_contra hne
  push Not at hne
  have hall : ∀ β ∈ p.roots, κ ≤ Valued.v (b - β) := fun β hβ =>
    hne β (by rw [← eval_map_algebraMap, ← hp]; exact (mem_roots hpmon.ne_zero).1 hβ)
  have hle : κ ^ r ≤ Valued.v (aeval b g₀) := by
    rw [← hpb, ← hprod, eval_multiset_prod, Multiset.map_map, map_multiset_prod,
      Multiset.map_map]
    have := Multiset.pow_card_le_prod (s := p.roots.map
      ((Valued.v : Valuation Ω ℝ≥0) ∘ eval b ∘ fun a => X - C a)) (a := κ) (by
        intro x hx
        obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hx
        simpa using hall β hβ)
    rwa [Multiset.card_map, hcard] at this
  exact absurd hval (not_lt.2 hle)

variable [CompleteSpace Ω]

/-- **Step 1 of Proposition 7.4.18.** Volume 9 of the handbook, Proposition 7.4.18, Step 1 (Proposition 6.9.8, Step 1). Let `Ω` be algebraically closed and complete, let `K̂` be a closed subfield of `Ω` with a valuation that is not trivial, let `K₀ ≤ K̂` be a subfield that is dense in `K̂`, and let `b` be separable over `K̂`. Then there is `β`, separable over `K₀`, such that `K̂(β) = K̂(b)` and the closure of `K₀(β)` is `K̂(b)`. -/
theorem exists_finite_constants {K₀ Kc : Subfield Ω} (hle : K₀ ≤ Kc)
    (hKc : IsClosed (Kc : Set Ω)) (hKv : ∃ x ∈ Kc, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hdense : (Kc : Set Ω) ⊆ closure (K₀ : Set Ω)) {b : Ω} (hb : IsSeparable Kc b) :
    ∃ β : Ω, IsSeparable K₀ β ∧ Kc⟮β⟯ = Kc⟮b⟯ ∧
      closure (K₀⟮β⟯ : Set Ω) = (Kc⟮b⟯ : Set Ω) := by
  classical
  have hbint := hb.isIntegral
  -- The number `κ`: at most the distance from `b` to each other conjugate.
  set R : Finset Ω := ((minpoly Kc b).aroots Ω).toFinset.erase b with hR
  set S : Finset ℝ≥0 := insert 1 (R.image fun a => Valued.v (b - a)) with hS
  set κ : ℝ≥0 := S.min' (Finset.insert_nonempty _ _) with hκ
  have hκ0 : 0 < κ := by
    rcases Finset.mem_insert.1 (Finset.min'_mem S (Finset.insert_nonempty _ _)) with h | h
    · rw [← hκ] at h; rw [h]; exact one_pos
    · obtain ⟨a, ha, hav⟩ := Finset.mem_image.1 h
      rw [← hκ] at hav
      rw [← hav]
      refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 ?_))
      exact fun h => (Finset.mem_erase.1 ha).1 h.symm
  obtain ⟨g₀, hmon, hdeg, β, hβ0, hβκ⟩ := exists_root_near hdense hbint hκ0
  -- `β` is integral over `K̂`.
  set i := Subfield.inclusion hle
  have hcomp : (algebraMap Kc Ω).comp i = algebraMap K₀ Ω := RingHom.ext fun _ => rfl
  have hβc : aeval β (g₀.map i) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← aeval_def, hβ0]
  have hβint : IsIntegral Kc β := ⟨g₀.map i, hmon.map i, hβc⟩
  -- Krasner's lemma.
  have hK : ∀ α' : Ω, IsConjRoot Kc b α' → b ≠ α' →
      Valued.v (b - β) < Valued.v (b - α') := fun α' hc hne => by
    have hmem : α' ∈ R := by
      refine Finset.mem_erase.2 ⟨fun h => hne h.symm, Multiset.mem_toFinset.2 ?_⟩
      refine mem_aroots.2 ⟨minpoly.ne_zero hbint, ?_⟩
      rw [show minpoly Kc b = minpoly Kc α' from hc]
      exact minpoly.aeval Kc α'
    exact lt_of_lt_of_le hβκ
      (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)))
  have hβdeg : (minpoly Kc β).natDegree ≤ (minpoly Kc b).natDegree := by
    rw [← hdeg, ← natDegree_map i]
    exact natDegree_le_of_dvd (minpoly.dvd Kc β hβc) ((hmon.map i).ne_zero)
  have hKb : Kc⟮b⟯ = Kc⟮β⟯ :=
    T3Krasner.adjoin_eq_adjoin_of_isClosed hKc hKv hb hβint hK hβdeg
  -- `β` is separable over `K₀`.
  have hβsep : IsSeparable Kc β := by
    have : Algebra.IsSeparable Kc Kc⟮b⟯ := (isSeparable_adjoin_simple_iff_isSeparable Kc Ω).2 hb
    exact isSeparable_of_mem_isSeparable Kc Ω (L := Kc⟮b⟯)
      (by rw [hKb]; exact mem_adjoin_simple_self Kc β)
  have hmin : g₀.map i = minpoly Kc β := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβint) (hmon.map i)
      (minpoly.dvd Kc β hβc) ?_
    rw [natDegree_map, hdeg, ← adjoin.finrank hβint, ← hKb, adjoin.finrank hbint]
  have hsep0 : g₀.Separable := (separable_map i).1 (hmin ▸ hβsep)
  have hβsep0 : IsSeparable K₀ β := hsep0.of_dvd (minpoly.dvd K₀ β hβ0)
  refine ⟨β, hβsep0, hKb.symm, ?_⟩
  rw [hKb]
  -- The closure of `K₀(β)` is `K̂(β)`.
  have hclosed : IsClosed (Kc⟮β⟯ : Set Ω) := by
    have h := T3PBasisClosure.isClosed_closure_union hKc hKv {β} (by simpa using hβint)
    have e : (Kc⟮β⟯ : Set Ω) = (Subfield.closure ((Kc : Set Ω) ∪ ({β} : Finset Ω)) : Set Ω) := by
      have hrange : Set.range (algebraMap Kc Ω) = (Kc : Set Ω) := by
        ext x
        exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
      rw [Finset.coe_singleton]
      change ((Kc⟮β⟯).toSubfield : Set Ω) = _
      rw [adjoin_toSubfield, hrange]
    rw [e]
    exact h
  have hKcK0 : ∀ x : K₀, algebraMap K₀ Ω x ∈ (Kc⟮β⟯).toSubfield := fun x =>
    (Kc⟮β⟯).algebraMap_mem (i x)
  have hle0 : K₀⟮β⟯ ≤ (Kc⟮β⟯).toSubfield.toIntermediateField hKcK0 :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self Kc β)
  have hsub : (K₀⟮β⟯ : Set Ω) ⊆ (Kc⟮β⟯ : Set Ω) := fun x hx => hle0 hx
  refine subset_antisymm (closure_minimal hsub hclosed) ?_
  set C : Subfield Ω := ((K₀⟮β⟯).toSubfield).topologicalClosure with hC
  have hCset : (C : Set Ω) = closure (K₀⟮β⟯ : Set Ω) := rfl
  have hKcC : ∀ x : Kc, algebraMap Kc Ω x ∈ C := fun x => by
    change (x : Ω) ∈ (C : Set Ω)
    rw [hCset]
    refine closure_mono (fun y hy => ?_) (hdense x.2)
    exact (K₀⟮β⟯).algebraMap_mem ⟨y, hy⟩
  have hle' : Kc⟮β⟯ ≤ C.toIntermediateField hKcC :=
    adjoin_simple_le_iff.2 (Subfield.le_topologicalClosure _ (mem_adjoin_simple_self K₀ β))
  intro x hx
  have := hle' hx
  change x ∈ (C : Set Ω) at this
  rwa [hCset] at this

end T3FiniteConstants

end Singularity
