/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.Cardinal
import Singularity.Monomialization.PBasis.Basic

/-!
# Infinite `p`-bases

Theorem 3.2.3(a) and (b) of Volume 10 of the handbook for `p`-bases that need not be finite. Let `p` be a prime, `K` a field of characteristic `p` and `L = k K^p` (`pSubring k p`). The absolute case of the book is `k = ⊥`, where `L = K^p` (`pSubring_bot`).

* `Singularity.IsPIndependentSet k p B`: a subset `B ⊆ K` is `p`-independent, that is, each finite subset is `p`-independent (Definition 3.2.1, since a linear relation involves finitely many `p`-monomials).
* `Singularity.IsPBasisSet k p B`: `B` is `p`-independent and `K = L(B)` (Definition 3.2.1).
* `Singularity.isPIndependentSet_iff`: `B` is `p`-independent if and only if `b ∉ L(B ∖ {b})` for each `b ∈ B` (Theorem 3.2.3, proof, Step 2).
* `Singularity.pIndepMatroid k K p`: the `p`-independent sets are the independent sets of a finitary matroid on `K`, and its bases are the `p`-bases (`pIndepMatroid_isBase_iff`). This is Steps 2 to 4 of the proof: augmentation comes from the degree count `[L(S) : L] = p^|S|`.
* `Singularity.IsPIndependentSet.exists_isPBasisSet_superset`: each `p`-independent set is contained in a `p`-basis (Theorem 3.2.3(a)), and `Singularity.exists_isPBasisSet`.
* `Singularity.IsPBasisSet.cardinalMk_eq`: any two `p`-bases have the same cardinality (Theorem 3.2.3(b)).
* `Singularity.isPBasisSet_coe_iff`: a finite set is a `p`-basis in this sense if and only if it is a `p`-basis in the sense of `Singularity.Algebra.IsPBasis`.
* `Singularity.IsPBasisSet.pDegree_eq`: `pdeg K` is the cardinality of any absolute `p`-basis, read in `ℕ∞`.
-/

open Module Singularity.Algebra Cardinal

namespace Singularity

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ)

/-- Definition 3.2.1 of Volume 10 of the handbook for an arbitrary subset `B ⊆ K`: the `p`-monomials in `B` are linearly independent over `L = k K^p`. A linear relation involves finitely many monomials, so this says that each finite subset of `B` is `p`-independent. -/
def IsPIndependentSet (B : Set K) : Prop :=
  ∀ F : Finset K, (F : Set K) ⊆ B → IsPIndependent k p F

/-- Definition 3.2.1 of Volume 10 of the handbook for an arbitrary subset `B ⊆ K`: `B` is a `p`-basis if it is `p`-independent and `K = L(B)` for `L = k K^p`. -/
def IsPBasisSet [Fact p.Prime] (B : Set K) : Prop :=
  IsPIndependentSet k p B ∧ IntermediateField.adjoin (pSubring (K := K) k p) B = ⊤

variable {k p}

section Finite

variable [Fact p.Prime] [CharP K p]

omit [CharP K p] in
/-- The empty set is `p`-independent. -/
theorem isPIndependent_empty : IsPIndependent k p (∅ : Finset K) := by
  rw [isPIndependent_iff_finrank]
  simp [IntermediateField.adjoin_empty]

/-- A subset of a finite `p`-independent set is `p`-independent. -/
theorem isPIndependent_of_subset {I J : Finset K} (hJ : IsPIndependent k p J) (h : I ⊆ J) :
    IsPIndependent k p I := by
  classical
  rw [isPIndependent_iff] at hJ ⊢
  intro b hb hmem
  exact hJ b (h hb) (IntermediateField.adjoin.mono _ _ _
    (Finset.coe_subset.mpr (Finset.erase_subset_erase b h)) hmem)

/-- If `I` is `p`-independent and `e ∉ L(I)`, then `I ∪ {e}` is `p`-independent (Theorem 3.2.3, proof, Steps 1 and 2). -/
theorem isPIndependent_insert [DecidableEq K] {I : Finset K} {e : K} (hI : IsPIndependent k p I)
    (he : e ∉ IntermediateField.adjoin (pSubring (K := K) k p) (I : Set K)) :
    IsPIndependent k p (insert e I) := by
  have heI : e ∉ I := fun h => he (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
  rw [isPIndependent_iff_finrank] at hI ⊢
  rw [finrank_adjoin_insert he, hI, Finset.card_insert_of_notMem heI, pow_succ']

/-- The augmentation property of `p`-independent sets: if `I` and `J` are finite and `p`-independent with `|I| < |J|`, then `I ∪ {e}` is `p`-independent for some `e ∈ J ∖ I`. Otherwise `J ⊆ L(I)` and `p^|J| = [L(J) : L] ≤ [L(I) : L] = p^|I|`. -/
theorem exists_insert_isPIndependent [DecidableEq K] {I J : Finset K} (hI : IsPIndependent k p I)
    (hJ : IsPIndependent k p J) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ IsPIndependent k p (insert e I) := by
  have hp : p.Prime := Fact.out
  by_contra! h
  have hsub : IntermediateField.adjoin (pSubring (K := K) k p) (J : Set K) ≤
      IntermediateField.adjoin (pSubring (K := K) k p) (I : Set K) := by
    refine IntermediateField.adjoin_le_iff.mpr fun e he => ?_
    by_contra hmem
    have heI : e ∉ I := fun h' => hmem (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h'))
    exact h e he heI (isPIndependent_insert hI hmem)
  have hI' := (isPIndependent_iff_finrank I).mp hI
  have hJ' := (isPIndependent_iff_finrank J).mp hJ
  have : FiniteDimensional (pSubring (K := K) k p)
      (IntermediateField.adjoin (pSubring (K := K) k p) (I : Set K)) :=
    Module.finite_of_finrank_pos (by rw [hI']; exact pow_pos hp.pos _)
  have hle := IntermediateField.finrank_le_of_le_right hsub
  rw [hI', hJ'] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hp.one_lt hlt))

end Finite

section Infinite

variable [Fact p.Prime] [CharP K p]

/-- A finite set is `p`-independent as a set if and only if it is `p`-independent as a finite set. -/
theorem isPIndependentSet_coe_iff (B : Finset K) :
    IsPIndependentSet k p (B : Set K) ↔ IsPIndependent k p B :=
  ⟨fun h => h B subset_rfl, fun h _ hF => isPIndependent_of_subset h (Finset.coe_subset.mp hF)⟩

omit [CharP K p] in
/-- The empty set is `p`-independent. -/
theorem isPIndependentSet_empty : IsPIndependentSet k p (∅ : Set K) := by
  intro F hF
  rw [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF)]
  exact isPIndependent_empty

/-- Theorem 3.2.3 of Volume 10 of the handbook, proof, Step 2, last claim: a set `B` is `p`-independent if and only if `b ∉ L(B ∖ {b})` for each `b ∈ B`. -/
theorem isPIndependentSet_iff {B : Set K} :
    IsPIndependentSet k p B ↔
      ∀ b ∈ B, b ∉ IntermediateField.adjoin (pSubring (K := K) k p) (B \ {b}) := by
  classical
  constructor
  · intro hB b hb hmem
    obtain ⟨T, hTB, hbT⟩ := IntermediateField.exists_finset_of_mem_adjoin hmem
    have hbT' : b ∉ T := fun h => (hTB h).2 rfl
    have hF : ((insert b T : Finset K) : Set K) ⊆ B := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hb (hTB.trans Set.sdiff_subset)
    have := (isPIndependent_iff _).mp (hB _ hF) b (Finset.mem_insert_self b T)
    rw [Finset.erase_insert hbT'] at this
    exact this hbT
  · intro h F hF
    rw [isPIndependent_iff]
    intro b hb hmem
    refine h b (hF hb) (IntermediateField.adjoin.mono _ _ _ ?_ hmem)
    intro c hc
    rw [Finset.coe_erase] at hc
    exact ⟨hF hc.1, hc.2⟩

/-- If `B` is `p`-independent and `x ∉ L(B)`, then `B ∪ {x}` is `p`-independent. -/
theorem isPIndependentSet_insert {B : Set K} {x : K} (hB : IsPIndependentSet k p B)
    (hx : x ∉ IntermediateField.adjoin (pSubring (K := K) k p) B) :
    IsPIndependentSet k p (insert x B) := by
  classical
  intro F hF
  have hF' : ((F.erase x : Finset K) : Set K) ⊆ B := by
    intro y hy
    rw [Finset.coe_erase] at hy
    exact (Set.mem_insert_iff.mp (hF hy.1)).resolve_left hy.2
  have hx' : x ∉ IntermediateField.adjoin (pSubring (K := K) k p) ((F.erase x : Finset K) : Set K) :=
    fun h => hx (IntermediateField.adjoin.mono _ _ _ hF' h)
  exact isPIndependent_of_subset (isPIndependent_insert (hB _ hF') hx')
    (Finset.insert_erase_subset x F)

variable (k K p) in
/-- The matroid on `K` whose independent sets are the `p`-independent sets over `k`. It is the structure behind Theorem 3.2.3 of Volume 10 of the handbook: the operator `S ↦ L(S)` behaves like a linear span. -/
noncomputable def pIndepMatroid : Matroid K :=
  letI := Classical.decEq K
  (IndepMatroid.ofFinset Set.univ (IsPIndependent k p) isPIndependent_empty
    (fun _ _ hJ h => isPIndependent_of_subset hJ h)
    (fun _ _ hI hJ hlt => exists_insert_isPIndependent hI hJ hlt)
    (fun _ _ => Set.subset_univ _)).matroid

/-- The independent sets of `pIndepMatroid k K p` are the `p`-independent sets. -/
theorem pIndepMatroid_indep_iff {B : Set K} :
    (pIndepMatroid k K p).Indep B ↔ IsPIndependentSet k p B :=
  Iff.rfl

instance : (pIndepMatroid k K p).Finitary :=
  ⟨fun _ hI => pIndepMatroid_indep_iff.mpr fun F hF =>
    pIndepMatroid_indep_iff.mp (hI F hF F.finite_toSet) F subset_rfl⟩

/-- The bases of `pIndepMatroid k K p` are the `p`-bases. A maximal `p`-independent set `B` has `K = L(B)` by `isPIndependentSet_insert` (Theorem 3.2.3, proof, Step 4), and a `p`-basis is maximal by `isPIndependentSet_iff`. -/
theorem pIndepMatroid_isBase_iff {B : Set K} :
    (pIndepMatroid k K p).IsBase B ↔ IsPBasisSet k p B := by
  rw [Matroid.isBase_iff_maximal_indep]
  constructor
  · rintro ⟨hB, hmax⟩
    refine ⟨hB, eq_top_iff.mpr fun x _ => ?_⟩
    by_contra hx
    exact hx (IntermediateField.subset_adjoin _ _
      (hmax (isPIndependentSet_insert hB hx) (Set.subset_insert x B) (Set.mem_insert x B)))
  · rintro ⟨hB, htop⟩
    refine ⟨hB, fun C hC hBC c hc => ?_⟩
    by_contra hcB
    have hcC := isPIndependentSet_iff.mp (pIndepMatroid_indep_iff.mp hC) c hc
    have hsub : B ⊆ C \ {c} := fun b hb =>
      ⟨hBC hb, fun hbc => hcB (Set.mem_singleton_iff.mp hbc ▸ hb)⟩
    exact hcC (IntermediateField.adjoin.mono _ _ _ hsub
      (by rw [htop]; exact IntermediateField.mem_top))

/-- Theorem 3.2.3(a) of Volume 10 of the handbook: every `p`-independent subset of `K` is contained in a `p`-basis. -/
theorem IsPIndependentSet.exists_isPBasisSet_superset {I : Set K} (hI : IsPIndependentSet k p I) :
    ∃ B : Set K, I ⊆ B ∧ IsPBasisSet k p B := by
  obtain ⟨B, hB, hIB⟩ := (pIndepMatroid_indep_iff (k := k) (p := p)).mpr hI |>.exists_isBase_superset
  exact ⟨B, hIB, pIndepMatroid_isBase_iff.mp hB⟩

variable (k K p) in
/-- Theorem 3.2.3(a) of Volume 10 of the handbook, last claim: `K` has a `p`-basis. -/
theorem exists_isPBasisSet : ∃ B : Set K, IsPBasisSet k p B := by
  obtain ⟨B, -, hB⟩ := (isPIndependentSet_empty (k := k) (K := K) (p := p)).exists_isPBasisSet_superset
  exact ⟨B, hB⟩

/-- Theorem 3.2.3(b) of Volume 10 of the handbook: any two `p`-bases of `K` have the same cardinality. -/
theorem IsPBasisSet.cardinalMk_eq {B B' : Set K} (hB : IsPBasisSet k p B)
    (hB' : IsPBasisSet k p B') : #B = #B' :=
  (pIndepMatroid_isBase_iff.mpr hB).cardinalMk_eq (pIndepMatroid_isBase_iff.mpr hB')

/-- A finite set is a `p`-basis in the sense of `IsPBasisSet` if and only if it is a `p`-basis in the sense of `Singularity.Algebra.IsPBasis`. -/
theorem isPBasisSet_coe_iff (B : Finset K) : IsPBasisSet k p (B : Set K) ↔ IsPBasis k p B := by
  rw [IsPBasisSet, isPIndependentSet_coe_iff, IsPBasis, span_pMonomial_eq,
    ← adjoin_toSubalgebra_pSubring]
  refine and_congr Iff.rfl ⟨fun h x _ => ?_, fun h => eq_top_iff.mpr fun x _ => h Submodule.mem_top⟩
  show x ∈ IntermediateField.adjoin _ _
  rw [h]
  exact IntermediateField.mem_top

/-- Theorem 3.2.3(b) of Volume 10 of the handbook, read through Definition 3.2.1: the `p`-degree `pdeg K` is the cardinality of any `p`-basis `B` of `K`, in `ℕ∞`. It is `⊤` exactly when `B` is infinite. -/
theorem IsPBasisSet.pDegree_eq {B : Set K} (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    pDegree K p = Cardinal.toENat #B := by
  rcases B.finite_or_infinite with hfin | hinf
  · lift B to Finset K using hfin
    rw [isPBasisSet_coe_iff] at hB
    rw [IsPBasis.pDegree_eq hB, Finset.coe_sort_coe, mk_coe_finset, toENat_nat]
  · have hinf' : ℵ₀ ≤ #B := Cardinal.infinite_iff.mp hinf.to_subtype
    have hnot : ¬ HasPBasis K p := by
      rintro ⟨F, hF⟩
      have h := hB.cardinalMk_eq ((isPBasisSet_coe_iff F).mpr hF)
      rw [Finset.coe_sort_coe, mk_coe_finset] at h
      exact absurd (h ▸ hinf') (not_le.mpr (natCast_lt_aleph0))
    simp only [pDegree, hnot, ↓reduceDIte]
    exact (toENat_eq_top.mpr hinf').symm

end Infinite

end Singularity
