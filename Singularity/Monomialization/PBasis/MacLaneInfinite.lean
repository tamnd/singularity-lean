/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Infinite
import Singularity.Monomialization.PBasis.MacLane
import Singularity.Algebra.PBasisSeparable

/-!
# The criterion of Mac Lane for any field

This file proves Theorem 3.2.7 of Volume 10 of the handbook, conditions (i), (iii) and (iv) and the
last claim, and Lemma 3.2.6, for a field `k` of characteristic `p` with any `p`-basis, finite or
not. Let `K / k` be
an extension of fields. A `p`-basis of `k` is a set `B` with `Singularity.IsPBasisSet ⊥ p B`, and it
is `p`-independent in `K` when its image is `p`-independent over the prime field of `K`.

## Main results

* `Singularity.IsPIndependentSet.image_of_preservesPIndep`: if `K / k` is separable, every
  `p`-independent subset of `k` stays `p`-independent in `K` (Theorem 3.2.7, (i) ⇒ (iv)).
* `Singularity.preservesPIndep_of_isPBasisSet`: if one `p`-basis of `k` is `p`-independent in `K`,
  then `K / k` is separable (Theorem 3.2.7, (iii) ⇒ (i)).
* `Singularity.macLane_tfae_set`: Theorem 3.2.7, conditions (i), (iii) and (iv) are equivalent.
* `Singularity.exists_isPBasisSet_superset_image`: Theorem 3.2.7, last claim: if `K / k` is
  separable, every `p`-basis of `k` extends to a `p`-basis of `K`.
* `Singularity.IsPBasisSet.image_of_isSeparable`: Lemma 3.2.6 for any `p`-basis: if `L / M` is
  separable algebraic, every `p`-basis of `M` is a `p`-basis of `L`.

## The proof

For (iii) ⇒ (i), let `S ⊆ k` be finite and linearly independent over `k^p`. Since `k = k^p(B)`,
each element of `S` lies in `k^p(T)` for a finite `T ⊆ B`, so `S` lies in the span of the
`p`-monomials of a finite `U ⊆ B`. The argument for a finite `p`-basis
(`Singularity.preservesPIndep_of_mem_span`) applies to `U`. The last claim is Theorem 3.2.3(a) in
`K` (`Singularity.IsPIndependentSet.exists_isPBasisSet_superset`).

For Lemma 3.2.6, the image of `B` is `p`-independent by (i) ⇒ (iv). It generates `L` over `L^p`,
because `M = M^p(B)` and `L = L^p(M)` (`Singularity.Algebra.pSubring_eq_top_of_isSeparable`).
-/

open Singularity.Algebra Singularity.Algebra.MacLaneCriterion

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime]

/-- **Separable extensions keep `p`-independence** (Theorem 3.2.7, (i) ⇒ (iv)). If `K / k` is
separable in the sense of Definition 3.2.2, every `p`-independent subset of `k` stays
`p`-independent in `K`. -/
theorem IsPIndependentSet.image_of_preservesPIndep [CharP k p] [CharP K p]
    (h : PreservesPIndep p k K) {B : Set k} (hB : IsPIndependentSet (⊥ : Subfield k) p B) :
    IsPIndependentSet (⊥ : Subfield K) p (algebraMap k K '' B) := by
  classical
  intro F hF
  obtain ⟨G, hGB, rfl⟩ := Finset.subset_set_image_iff.mp hF
  exact IsPIndependent.image_of_preservesPIndep h (hB G hGB)

/-- **The criterion of Mac Lane, (iii) ⇒ (i)** (Theorem 3.2.7). If one `p`-basis of `k` is
`p`-independent in `K`, then `K / k` is separable in the sense of Definition 3.2.2. -/
theorem preservesPIndep_of_isPBasisSet [CharP k p] [CharP K p] {B : Set k}
    (hB : IsPBasisSet (⊥ : Subfield k) p B)
    (hK : IsPIndependentSet (⊥ : Subfield K) p (algebraMap k K '' B)) :
    PreservesPIndep p k K := by
  classical
  intro S hS y hy
  have hmem : ∀ s : k, ∃ T : Finset k, (T : Set k) ⊆ B ∧
      s ∈ IntermediateField.adjoin (pSubring (K := k) (⊥ : Subfield k) p) (T : Set k) := fun s =>
    IntermediateField.exists_finset_of_mem_adjoin (by rw [hB.2]; exact IntermediateField.mem_top)
  choose T hTB hT using hmem
  have hUB : ((S.biUnion T : Finset k) : Set k) ⊆ B := fun x hx => by
    obtain ⟨s, -, hx⟩ := Finset.mem_biUnion.mp hx
    exact hTB s hx
  refine preservesPIndep_of_mem_span (hB.1 _ hUB) (hK _ ?_) (fun s hs => ?_) hS y hy
  · rw [Finset.coe_image]
    exact Set.image_mono hUB
  · rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring]
    exact IntermediateField.adjoin.mono _ _ _
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem T hs)) (hT s)

/-- **The criterion of Mac Lane** (Theorem 3.2.7, conditions (i), (iii) and (iv)), for any field
`k`. The following are equivalent: `K / k` is separable; some `p`-basis of `k` is
`p`-independent in `K`; every `p`-basis of `k` is `p`-independent in `K`. -/
theorem macLane_tfae_set [CharP k p] :
    List.TFAE [Algebra.IsTranscendentalSeparable k K,
      ∃ B : Set k, IsPBasisSet (⊥ : Subfield k) p B ∧
        IsPIndependentSet (⊥ : Subfield K) p (algebraMap k K '' B),
      ∀ B : Set k, IsPBasisSet (⊥ : Subfield k) p B →
        IsPIndependentSet (⊥ : Subfield K) p (algebraMap k K '' B)] := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  tfae_have 1 → 3 := fun h B hB => IsPIndependentSet.image_of_preservesPIndep
    (preservesPIndep_iff_isTranscendentalSeparable.mpr h) hB.1
  tfae_have 3 → 2 := fun h =>
    (exists_isPBasisSet (⊥ : Subfield k) k p).imp fun B hB => ⟨hB, h B hB⟩
  tfae_have 2 → 1 := fun ⟨_, hB, hBK⟩ =>
    preservesPIndep_iff_isTranscendentalSeparable.mp (preservesPIndep_of_isPBasisSet hB hBK)
  tfae_finish

/-- **`p`-bases extend along separable extensions** (Theorem 3.2.7, last claim). If `K / k` is
separable, every `p`-basis of `k`, indeed every `p`-independent subset of `k`, extends to a
`p`-basis of `K`. -/
theorem exists_isPBasisSet_superset_image [CharP k p] [Algebra.IsTranscendentalSeparable k K]
    {B : Set k} (hB : IsPIndependentSet (⊥ : Subfield k) p B) :
    ∃ B' : Set K, algebraMap k K '' B ⊆ B' ∧ IsPBasisSet (⊥ : Subfield K) p B' := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact (IsPIndependentSet.image_of_preservesPIndep
    (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance)
    hB).exists_isPBasisSet_superset

section Separable

variable {M L : Type*} [Field M] [Field L] [Algebra M L]

/-- **Lemma 3.2.6** for any `p`-basis. Let `L / M` be separable algebraic. Then every `p`-basis
of `M`, finite or not, is a `p`-basis of `L`. -/
theorem IsPBasisSet.image_of_isSeparable [CharP L p] [Algebra.IsSeparable M L] {B : Set M}
    (hB : IsPBasisSet (⊥ : Subfield M) p B) :
    IsPBasisSet (⊥ : Subfield L) p (algebraMap M L '' B) := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  refine ⟨IsPIndependentSet.image_of_preservesPIndep
    (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance) hB.1, ?_⟩
  set F := IntermediateField.adjoin (pSubring (K := L) (⊥ : Subfield L) p) (algebraMap M L '' B)
  have hp : pSubring (K := M) (⊥ : Subfield M) p ≤
      (F.toSubfield.comap (algebraMap M L)).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact (bot_le : ⊥ ≤ F.toSubfield.comap (algebraMap M L)) c.2
    · change algebraMap M L (a ^ p) ∈ F
      rw [map_pow]
      exact F.algebraMap_mem ⟨_, pow_mem_pSubring _⟩
  have hM : ∀ m : M, algebraMap M L m ∈ F := by
    intro m
    have hm : m ∈ IntermediateField.adjoin (pSubring (K := M) (⊥ : Subfield M) p) B := by
      rw [hB.2]
      exact IntermediateField.mem_top
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hm
    refine (Subfield.closure_le (t := F.toSubfield.comap (algebraMap M L))).mpr
      (Set.union_subset ?_ fun b hb => ?_) hm
    · rintro _ ⟨c, rfl⟩
      exact hp c.2
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem _ hb)
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x ∈ pSubring (K := L) M p := by
    rw [pSubring_eq_top_of_isSeparable M L]
    exact Subring.mem_top x
  refine (Subring.closure_le (t := F.toSubalgebra.toSubring)).mpr ?_ hx
  rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
  · exact hM m
  · exact F.algebraMap_mem ⟨a ^ p, pow_mem_pSubring a⟩

end Separable

end Singularity
