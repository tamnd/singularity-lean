/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Chevalley

/-!
# Chevalley's extension theorem

Theorem 4.1.5 of Volume 10 of the handbook. Let `K` be a field. Each local subring of `K` is dominated by a valuation ring of `K`, and a local subring of `K` is a valuation ring if and only if it is maximal for domination.

Local subrings of `K` are `LocalSubring K` of Mathlib, and `A ≤ B` there means that `B` dominates `A`. The book says that `B` dominates `A` if `A ⊆ B` and `m_B ∩ A = m_A` (`localSubring_le_iff`). Mathlib proves the two parts of the theorem (`LocalSubring.exists_le_valuationSubring`, `LocalSubring.isMax_iff`) with the same steps as the book: Zorn's lemma for a maximal element, and the maximal elements are valuation rings.

## Main results

* `Singularity.Monomialization.localSubring_le_iff`: domination in the form of the book.
* `Singularity.Monomialization.chevalley_extension`: **Theorem 4.1.5.**
* `Singularity.Monomialization.ValuationSubring.eq_of_toLocalSubring_le`: Step 3 of the proof. A local subring of `K` that dominates a valuation ring is equal to it.

The two consequences after the theorem are in Volume 3. A prime `q` of a subring `A ⊆ K` is `m_O ∩ A` for a valuation ring `O ⊇ A` (`Singularity.exists_valuationSubring_of_isPrime`), and a valuation ring of `K` is `O' ∩ K` for a valuation ring `O'` of each extension field `L` (`Singularity.ValuationSubring.exists_comap_eq`).
-/

open IsLocalRing

namespace Singularity.Monomialization

variable {K : Type*} [Field K]

/-- **Domination.** A local subring `B` of `K` dominates a local subring `A` if and only if `A ⊆ B` and `m_B ∩ A = m_A`. In Mathlib this is `A ≤ B`, defined by asking the inclusion `A → B` to be a local homomorphism. -/
theorem localSubring_le_iff {A B : LocalSubring K} :
    A ≤ B ↔ ∃ h : A.toSubring ≤ B.toSubring, ∀ a : A.toSubring,
      Subring.inclusion h a ∈ maximalIdeal B.toSubring ↔ a ∈ maximalIdeal A.toSubring := by
  refine LocalSubring.le_def.trans
    (exists_congr fun h => ⟨fun hl a => ?_, fun H => ⟨fun a hu => ?_⟩⟩)
  · simp only [mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h' hu => h' (hu.map _), fun h' hu => h' (hl.map_nonunit a hu)⟩
  · by_contra ha
    exact mem_nonunits_iff.1 ((mem_maximalIdeal _).1
      ((H a).2 ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 ha)))) hu

/-- **Theorem 4.1.5 (Chevalley's extension theorem).** Let `K` be a field. Each local subring `R` of `K` is dominated by a valuation ring of `K`. A local subring of `K` is a valuation ring of `K` if and only if it is maximal for domination among the local subrings of `K`. -/
theorem chevalley_extension :
    (∀ R : LocalSubring K, ∃ V : ValuationSubring K, R ≤ V.toLocalSubring) ∧
      ∀ A : LocalSubring K, IsMax A ↔ ∃ V : ValuationSubring K, V.toLocalSubring = A :=
  ⟨LocalSubring.exists_le_valuationSubring, fun _ => LocalSubring.isMax_iff⟩

/-- **Step 3 of the proof of Theorem 4.1.5.** A local subring of `K` that dominates a valuation ring `V` of `K` is `V`. -/
theorem ValuationSubring.eq_of_toLocalSubring_le (V : ValuationSubring K) {A : LocalSubring K}
    (h : V.toLocalSubring ≤ A) : A = V.toLocalSubring :=
  le_antisymm (V.isMax_toLocalSubring h) h

end Singularity.Monomialization
