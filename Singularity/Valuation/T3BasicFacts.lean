/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3IndexChain
import Singularity.Valuation.T3CompletionEmbedding

/-!
# The basic facts H5 for the step down when the value group is not finitely generated

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. The note A11 (Theorem A11.1) uses three basic facts, which it calls H5: Lemma 3.45.5, part 2, Lemma 3.55.6, part 4, and Lemma 6.2.1 of Volume 9 of the handbook. This file gives the two facts that are not yet on the main branch in the form that A11 uses.

## Main results

* `Singularity.T3BasicFacts.pDegree_eq_of_finiteDimensional`: Volume 9, Lemma 6.2.1, of the handbook, for an abstract finite extension. If `L` is finite over `C`, then `[L : L^p] = [C : C^p]`.
* `Singularity.T3BasicFacts.isAnalyticRegime_iff_of_finiteDimensional`: Lemma 6.2.1 in the form of the analytic regime. If `L` is finite over `C`, then `L` is of the analytic regime for `m` if and only if `C` is.
* `Singularity.T3BasicFacts.nonempty_basis_of_fg`: Volume 9, Lemma 3.55.6, part 4, of the handbook. Let `G` be a commutative group with no torsion. Each finitely generated subgroup `H` of `G` of rational rank `m` is free of rank `m`.

Lemma 3.45.5, part 2, of the handbook is already on the main branch, so this file does not prove it again. Let `E` be a dense subfield of a valued field `L`. Then `E` and `L` have the same value group (`Singularity.DenseSubfield.image_eq_range`) and the same residue field (`Singularity.DenseSubfield.exists_valuation_sub_lt_one`).

## The proof

Lemma 6.2.1 for subfields of one field is `Singularity.T3ClosurePDegree.pDegree_eq_of_relfinrank_ne_zero`. Let `L` be finite over `C`. Apply it in `L` to the image `⊥` of `C` and to `⊤`. The index `[⊤ : ⊥]` is `[L : C]`, which is not `0`. The field `⊥` is isomorphic to `C`, and an isomorphism keeps the `p`-degree (`Singularity.T3CompletionEmbedding.pDegree_eq_of_ringEquiv`).

For Lemma 3.55.6, part 4, the group `H` has no torsion, since `G` has no torsion. A finitely generated module over `ℤ` with no torsion is free (`Module.free_of_finite_type_torsion_free'`). Its rank is the rational rank `m`, so it has a basis indexed by `Fin m`.

## The scope

* The rational rank of `H` is given as `Module.rank ℤ H`. It is equal to the dimension of `ℚ ⊗ H` over `ℚ`.
* Lemma 3.55.6, part 4, does not use the rational rank of `G`. A finitely generated group with no torsion is free of rank equal to its rational rank.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Chapter 6, Lemma 6.2.1 (Chapter 7 cites it with the same number, for example in Section 7.2).
* The handbook, Volume 9, Chapter 3, Lemma 3.45.5 (the completion principle) and Lemma 3.55.6 (the complete case and the reduction).
* The research notes on Target T3, A11 (Theorem A11.1, the basic facts H5).
-/

open Module Singularity.T3CompletionDegree

namespace Singularity

namespace T3BasicFacts

section PDegree

variable {p : ℕ} [Fact p.Prime]

/-- **A finite extension has the same `p`-degree.** Volume 9, Lemma 6.2.1, of the handbook, for an abstract finite extension. Let `L` be finite over `C`, of characteristic `p`. Then `[L : L^p] = [C : C^p]`. -/
theorem pDegree_eq_of_finiteDimensional (C L : Type*) [Field C] [Field L] [Algebra C L]
    [FiniteDimensional C L] [CharP L p] : pDegree L p = pDegree C p := by
  have h0 : (⊥ : IntermediateField C L).relfinrank ⊤ ≠ 0 := by
    rw [IntermediateField.relfinrank_bot_left, IntermediateField.finrank_top']
    exact Module.finrank_pos.ne'
  have h := T3ClosurePDegree.pDegree_eq_of_relfinrank_ne_zero (p := p)
    (K := (⊥ : IntermediateField C L).toSubfield) (L := (⊤ : IntermediateField C L).toSubfield)
    (fun x _ => IntermediateField.mem_top (F := C) (E := L) (x := x)) h0
  rw [IntermediateField.top_toSubfield, T3IndexChain.pDegree_top] at h
  rw [h]
  have e : (⊥ : IntermediateField C L).toSubfield ≃+* C :=
    (IntermediateField.botEquiv C L).toRingEquiv
  exact T3CompletionEmbedding.pDegree_eq_of_ringEquiv (p := p) e

/-- **A finite extension keeps the analytic regime.** Volume 9, Lemma 6.2.1, of the handbook, in the form of the analytic regime. Let `L` be finite over `C`, of characteristic `p`. Then `[L : L^p] = p ^ (m + 1)` if and only if `[C : C^p] = p ^ (m + 1)`. -/
theorem isAnalyticRegime_iff_of_finiteDimensional (C L : Type*) [Field C] [Field L]
    [Algebra C L] [FiniteDimensional C L] [CharP L p] {m : ℕ} :
    IsAnalyticRegime L p m ↔ IsAnalyticRegime C p m := by
  rw [isAnalyticRegime_iff, isAnalyticRegime_iff]
  rw [pDegree_eq_of_finiteDimensional C L]

end PDegree

section RationalRank

/-- **A finitely generated subgroup of rational rank `m` is free of rank `m`.** Volume 9, Lemma 3.55.6, part 4, of the handbook. Let `G` be a commutative group with no torsion, and let `H` be a finitely generated subgroup of `G` of rational rank `m`. Then `H` has a basis over `ℤ` with `m` elements. -/
theorem nonempty_basis_of_fg {G : Type*} [AddCommGroup G] [HasUniqueDiv G] {m : ℕ}
    (H : AddSubgroup G) (hH : H.FG) (hm : Module.rank ℤ H = m) :
    Nonempty (Basis (Fin m) ℤ H) := by
  have : HasUniqueDiv H :=
    ⟨fun _ hn a b hab => Subtype.ext (nsmul_right_injective hn (congrArg Subtype.val hab))⟩
  have : Module.Finite ℤ H :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg H).mpr hH)
  have hfin : finrank ℤ H = m := Module.finrank_eq_of_rank_eq hm
  exact ⟨Module.finBasisOfFinrankEq ℤ H hfin⟩

/-- **A finitely generated subgroup of rational rank `m` is free.** Volume 9, Lemma 3.55.6, part 4, of the handbook. The subgroup `H` is a free module over `ℤ` with `finrank ℤ H = m`. -/
theorem free_and_finrank_eq_of_fg {G : Type*} [AddCommGroup G] [HasUniqueDiv G] {m : ℕ}
    (H : AddSubgroup G) (hH : H.FG) (hm : Module.rank ℤ H = m) :
    Module.Free ℤ H ∧ finrank ℤ H = m := by
  obtain ⟨b⟩ := nonempty_basis_of_fg H hH hm
  exact ⟨Module.Free.of_basis b, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]⟩

end RationalRank

end T3BasicFacts

end Singularity
