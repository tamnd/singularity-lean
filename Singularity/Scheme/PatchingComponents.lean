/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.PatchingChains
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The connected components of the fundamental locus and Claim A

Volume 9, Section 12.20 of the handbook ("K2 through factorization"), Items 12.20.2 to 12.20.5 and one step of Theorem 12.20.18, in topological form. The numbers of the research note on K2 through factorization are also given. This file is for Target T8 (milestone S16, issue #686).

The setting is the setting of `Singularity/Scheme/PatchingChains.lean`. The space `X` is the model `V_2`, `U` is its regular locus, `L` is the set of the centres of the valuations over the singular locus of `V_1`, `A` is the inverse image of the regular locus of `V_1`, and the fundamental locus `Φ` is the union of finitely many closed sets `Γ i` with generic points `η i`. Claim A of the proof of Theorem 3.24.13 says that no component `Γ i` meets both `L` and `A` (`NoComponentMeets`).

## Main results

* `mem_of_closure_singleton_inter_nonempty` and `closure_diff_inter_eq_empty`: Proposition 12.20.2, parts 2 and 3 (note, Proposition 2.2, parts 2 and 3). A point whose closure meets `L` is in `U`, and the closure of `A \ U` does not meet `L`.
* `weakPatching_iff_not_exists_component`: Theorem 12.20.3 (note, Theorem 2.4), the chain criterion as a statement on the connected components of `Φ ∩ A`. The condition (A^w) holds if and only if no point of `Φ ∩ (A \ U)` has a connected component in `Φ ∩ A` whose closure meets `L`.
* `noComponentMeets_iff_inter_eq_empty`, `noComponentMeets_iff_exists_isOpen` and `weakPatching_of_noComponentMeets`: Corollary 12.20.4 (note, Corollary 2.6, parts 1, 3 and 5, and the consequence (A^w)).
* `noComponentMeets_iff_forall_weakPatching`: Proposition 12.20.5 (note, Proposition 2.7), the minimality of Claim A. Claim A holds if and only if (A^w) holds for each open set `U'` with `L ⊆ U' ⊆ U`.
* `Singularity.Algebra.LocalSubring.eq_of_le_of_isDiscreteValuationRing`: a discrete valuation ring with fraction field `K` is equal to each local subring of `K` that dominates it. This is Step 4 of the proof of Theorem 12.20.18 for `t = 2` (note, Theorem 4.5, Step 4).

## The proof

For Theorem 12.20.3, a bad chain of `Singularity.HasBadChain` stays in one connected component of `Φ ∩ A`, because each `Γ k ∩ A` is the closure of `{η k}` in `A`, so it is preconnected. For the converse, the components linked to `Γ j` by a sequence of links and the other components give two closed sets that cover `Φ ∩ A` and that do not meet on `Φ ∩ A`. So the connected component of a point of `Γ j ∩ A` lies in the first set, and so does its closure.

## The choices

The statements are topological. No scheme, valuation or blowup appears, as in `Singularity/Scheme/PatchingChains.lean`. In Proposition 12.20.5 the hypothesis `hq` gives a point `q` of `Γ i ∩ A` whose closure does not meet `L`. In the algebraic setting a closed point of `Γ i ∩ A` gives it, because a variety is a Jacobson scheme and `L ∩ A` is empty. Theorem 3.3, part 1, of the note is not in this file, because the project has no Lean form of a strong pair.
-/

namespace Singularity

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-! ### Proposition 12.20.2, parts 2 and 3 -/

/-- Proposition 12.20.2, part 2, of the handbook (note, Proposition 2.2, part 2). If the closure of `{x}` meets `L` and `L` is in the open set `U`, then `x` is in `U`. -/
theorem mem_of_closure_singleton_inter_nonempty {U L : Set X} (hU : IsOpen U) (hLU : L ⊆ U)
    {x : X} (hx : (closure ({x} : Set X) ∩ L).Nonempty) : x ∈ U := by
  obtain ⟨q, hq, hqL⟩ := hx
  exact mem_of_mem_closure_singleton hU hq (hLU hqL)

/-- Proposition 12.20.2, part 3, of the handbook (note, Proposition 2.2, part 3). If `L` is in the open set `U`, then the closure of `A \ U` does not meet `L`. -/
theorem closure_diff_inter_eq_empty {A U L : Set X} (hU : IsOpen U) (hLU : L ⊆ U) :
    closure (A \ U) ∩ L = ∅ := by
  have h : closure (A \ U) ⊆ Uᶜ := closure_minimal (fun _ hx => hx.2) hU.isClosed_compl
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hx, hxL⟩
  exact h hx (hLU hxL)

/-! ### Facts on the components -/

omit [TopologicalSpace X] in
/-- Two components that are linked are linked in the other order. -/
theorem ChainLink.symm {A : Set X} {Γ : ι → Set X} {i j : ι} (h : ChainLink A Γ i j) :
    ChainLink A Γ j i := by
  obtain ⟨x, ⟨hi, hj⟩, hA⟩ := h
  exact ⟨x, ⟨hj, hi⟩, hA⟩

omit [TopologicalSpace X] in
/-- A sequence of links can be read in the other order. -/
theorem reflTransGen_chainLink_symm {A : Set X} {Γ : ι → Set X} {i j : ι}
    (h : Relation.ReflTransGen (ChainLink A Γ) i j) :
    Relation.ReflTransGen (ChainLink A Γ) j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- If the component `Γ i` meets the open set `A`, then its generic point `η i` is in `A`. -/
theorem mem_of_inter_nonempty {A : Set X} (hA : IsOpen A) {Γ : ι → Set X} (η : ι → X)
    (hΓ : ∀ i, Γ i = closure {η i}) {i : ι} (h : (Γ i ∩ A).Nonempty) : η i ∈ A := by
  obtain ⟨y, hy, hyA⟩ := h
  rw [hΓ i] at hy
  exact mem_of_mem_closure_singleton hA hy hyA

/-- The intersection of a component `Γ i` with the open set `A` is preconnected. -/
theorem isPreconnected_inter {A : Set X} (hA : IsOpen A) {Γ : ι → Set X} (η : ι → X)
    (hΓ : ∀ i, Γ i = closure {η i}) (i : ι) : IsPreconnected (Γ i ∩ A) := by
  rcases (Γ i ∩ A).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isPreconnected_empty
  · have hη := mem_of_inter_nonempty hA η hΓ h
    refine isPreconnected_singleton.subset_closure (Set.singleton_subset_iff.mpr ⟨?_, hη⟩) ?_
    · rw [hΓ i]
      exact subset_closure rfl
    · rw [hΓ i]
      exact Set.inter_subset_left

/-- If `y` is in `Γ i ∩ A`, then `Γ i ∩ A` is in the connected component of `y` in `Φ ∩ A`. -/
theorem inter_subset_connectedComponentIn {A : Set X} (hA : IsOpen A) {Γ : ι → Set X}
    (η : ι → X) (hΓ : ∀ i, Γ i = closure {η i}) {i : ι} {y : X} (hy : y ∈ Γ i ∩ A) :
    Γ i ∩ A ⊆ connectedComponentIn ((⋃ j, Γ j) ∩ A) y :=
  (isPreconnected_inter hA η hΓ i).subset_connectedComponentIn hy
    fun _ hz => ⟨Set.mem_iUnion.mpr ⟨i, hz.1⟩, hz.2⟩

/-! ### Theorem 12.20.3 -/

/-- Theorem 12.20.3 of the handbook (note, Theorem 2.4), the form with bad chains. There is a bad chain if and only if a point `x` of `Φ ∩ (A \ U)` has a connected component in `Φ ∩ A` whose closure meets `L`. -/
theorem hasBadChain_iff_exists_component [Finite ι] {A U L : Set X} {Γ : ι → Set X}
    (η : ι → X) (hΓ : ∀ i, Γ i = closure {η i}) (hA : IsOpen A) :
    HasBadChain A U L Γ ↔
      ∃ x ∈ (⋃ i, Γ i) ∩ (A \ U),
        (closure (connectedComponentIn ((⋃ i, Γ i) ∩ A) x) ∩ L).Nonempty := by
  constructor
  · rintro ⟨i, j, ⟨p, hpi, hpL⟩, hij, ⟨b, hbj, hbA, hbU⟩⟩
    have key : ∀ k, Relation.ReflTransGen (ChainLink A Γ) k j →
        (Γ k ∩ A).Nonempty ∧ Γ k ∩ A ⊆ connectedComponentIn ((⋃ i, Γ i) ∩ A) b := by
      intro k hk
      induction hk using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨⟨b, hbj, hbA⟩, inter_subset_connectedComponentIn hA η hΓ ⟨hbj, hbA⟩⟩
      | head hkm _ ih =>
        obtain ⟨z, ⟨hzk, hzm⟩, hzA⟩ := hkm
        refine ⟨⟨z, hzk, hzA⟩, ?_⟩
        rw [connectedComponentIn_eq (ih.2 ⟨hzm, hzA⟩)]
        exact inter_subset_connectedComponentIn hA η hΓ ⟨hzk, hzA⟩
    obtain ⟨hne, hsub⟩ := key i hij
    have hηi : η i ∈ connectedComponentIn ((⋃ i, Γ i) ∩ A) b := by
      refine hsub ⟨?_, mem_of_inter_nonempty hA η hΓ hne⟩
      rw [hΓ i]
      exact subset_closure rfl
    have hcl : Γ i ⊆ closure (connectedComponentIn ((⋃ i, Γ i) ∩ A) b) := by
      rw [hΓ i]
      exact closure_mono (Set.singleton_subset_iff.mpr hηi)
    exact ⟨b, ⟨Set.mem_iUnion.mpr ⟨j, hbj⟩, hbA, hbU⟩, p, hcl hpi, hpL⟩
  · rintro ⟨x, ⟨hxΦ, hxA, hxU⟩, p, hpcl, hpL⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxΦ
    have hclosed : ∀ k, IsClosed (Γ k) := fun k => (hΓ k).symm ▸ isClosed_closure
    let F₁ : Set X := ⋃ k, ⋃ (_ : Relation.ReflTransGen (ChainLink A Γ) j k), Γ k
    let F₂ : Set X := ⋃ k, ⋃ (_ : ¬ Relation.ReflTransGen (ChainLink A Γ) j k), Γ k
    have hF₁ : IsClosed F₁ :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hclosed k
    have hF₂ : IsClosed F₂ :=
      isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hclosed k
    have mem₁ : ∀ y, y ∈ F₁ ↔ ∃ k, Relation.ReflTransGen (ChainLink A Γ) j k ∧ y ∈ Γ k := by
      intro y
      simp only [F₁, Set.mem_iUnion, exists_prop]
    have mem₂ : ∀ y, y ∈ F₂ ↔ ∃ k, ¬ Relation.ReflTransGen (ChainLink A Γ) j k ∧ y ∈ Γ k := by
      intro y
      simp only [F₂, Set.mem_iUnion, exists_prop]
    set C := connectedComponentIn ((⋃ i, Γ i) ∩ A) x
    have hCS : C ⊆ (⋃ i, Γ i) ∩ A := connectedComponentIn_subset _ _
    have hxC : x ∈ C := mem_connectedComponentIn ⟨hxΦ, hxA⟩
    have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
    have hcover : C ⊆ F₁ ∪ F₂ := by
      intro y hy
      obtain ⟨k, hyk⟩ := Set.mem_iUnion.mp (hCS hy).1
      by_cases hk : Relation.ReflTransGen (ChainLink A Γ) j k
      · exact Or.inl ((mem₁ y).mpr ⟨k, hk, hyk⟩)
      · exact Or.inr ((mem₂ y).mpr ⟨k, hk, hyk⟩)
    have hdisj : C ∩ (F₁ ∩ F₂) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro y ⟨hyC, hy₁, hy₂⟩
      obtain ⟨k, hk, hyk⟩ := (mem₁ y).mp hy₁
      obtain ⟨m, hm, hym⟩ := (mem₂ y).mp hy₂
      exact hm (Relation.ReflTransGen.tail hk ⟨y, ⟨hyk, hym⟩, (hCS hyC).2⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre F₁ F₂ hF₁ hF₂ hcover hdisj with
      h₁ | h₂
    · obtain ⟨k, hk, hpk⟩ := (mem₁ p).mp (closure_minimal h₁ hF₁ hpcl)
      exact ⟨k, j, ⟨p, hpk, hpL⟩, reflTransGen_chainLink_symm hk, ⟨x, hxj, hxA, hxU⟩⟩
    · obtain ⟨m, hm, hxm⟩ := (mem₂ x).mp (h₂ hxC)
      exact absurd (Relation.ReflTransGen.single ⟨x, ⟨hxj, hxm⟩, hxA⟩) hm

/-- Theorem 12.20.3 of the handbook (note, Theorem 2.4), the chain criterion on connected components. Let `A` be open. Then (A^w) holds if and only if no point `x` of `Φ ∩ (A \ U)` has a connected component in `Φ ∩ A` whose closure meets `L`. -/
theorem weakPatching_iff_not_exists_component [Finite ι] {A U L : Set X} {Γ : ι → Set X}
    (η : ι → X) (hΓ : ∀ i, Γ i = closure {η i}) (hA : IsOpen A) (hU : IsOpen U)
    (hLU : L ⊆ U) :
    WeakPatching A U L Γ ↔
      ¬ ∃ x ∈ (⋃ i, Γ i) ∩ (A \ U),
        (closure (connectedComponentIn ((⋃ i, Γ i) ∩ A) x) ∩ L).Nonempty :=
  (weakPatching_iff_not_hasBadChain η hΓ hU hLU).trans
    (not_congr (hasBadChain_iff_exists_component η hΓ hA))

/-! ### Corollary 12.20.4 -/

/-- Claim A in topological form (Corollary 12.20.4, part 2, of the handbook; note, Corollary 2.6, part 2): no component `Γ i` meets both `L` and `A`. -/
def NoComponentMeets (A L : Set X) (Γ : ι → Set X) : Prop :=
  ∀ i, (Γ i ∩ L).Nonempty → Γ i ∩ A = ∅

/-- Corollary 12.20.4 of the handbook (note, Corollary 2.6, parts 2 and 3). Let `A` be open. Claim A holds if and only if no point `x` of `Φ ∩ A` has a closure that meets `L`. -/
theorem noComponentMeets_iff_inter_eq_empty {A L : Set X} {Γ : ι → Set X} (η : ι → X)
    (hΓ : ∀ i, Γ i = closure {η i}) (hA : IsOpen A) :
    NoComponentMeets A L Γ ↔
      (⋃ i, Γ i) ∩ {x | x ∈ A ∧ (closure ({x} : Set X) ∩ L).Nonempty} = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨hxΦ, hxA, q, hqx, hqL⟩
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxΦ
    have hsub : closure ({x} : Set X) ⊆ Γ i :=
      closure_minimal (Set.singleton_subset_iff.mpr hxi) ((hΓ i).symm ▸ isClosed_closure)
    exact (Set.eq_empty_iff_forall_notMem.mp (h i ⟨q, hsub hqx, hqL⟩)) x ⟨hxi, hxA⟩
  · intro h i hiL
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have hη : η i ∈ A := mem_of_inter_nonempty hA η hΓ ⟨y, hy⟩
    have hηi : η i ∈ Γ i := by
      rw [hΓ i]
      exact subset_closure rfl
    have hηL : (closure ({η i} : Set X) ∩ L).Nonempty := by
      rw [← hΓ i]
      exact hiL
    exact (Set.eq_empty_iff_forall_notMem.mp h) (η i) ⟨Set.mem_iUnion.mpr ⟨i, hηi⟩, hη, hηL⟩

/-- Corollary 12.20.4 of the handbook (note, Corollary 2.6, parts 2 and 5). Let `A` be open and let there be finitely many components. Claim A holds if and only if there is an open set `N` that contains `L` and does not meet `Φ ∩ A`. -/
theorem noComponentMeets_iff_exists_isOpen [Finite ι] {A L : Set X} {Γ : ι → Set X}
    (η : ι → X) (hΓ : ∀ i, Γ i = closure {η i}) (hA : IsOpen A) :
    NoComponentMeets A L Γ ↔ ∃ N : Set X, IsOpen N ∧ L ⊆ N ∧ N ∩ A ∩ (⋃ i, Γ i) = ∅ := by
  constructor
  · intro h
    let Z : Set X := ⋃ i, ⋃ (_ : (Γ i ∩ A).Nonempty), Γ i
    have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun _ => (hΓ i).symm ▸ isClosed_closure
    have memZ : ∀ x, x ∈ Z ↔ ∃ i, (Γ i ∩ A).Nonempty ∧ x ∈ Γ i := by
      intro x
      simp only [Z, Set.mem_iUnion, exists_prop]
    refine ⟨Zᶜ, hZ.isOpen_compl, fun p hp => Set.mem_compl fun hpZ => ?_, ?_⟩
    · obtain ⟨i, hiA, hpi⟩ := (memZ p).mp hpZ
      exact hiA.ne_empty (h i ⟨p, hpi, hp⟩)
    · refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨⟨hxN, hxA⟩, hxΦ⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxΦ
      exact hxN ((memZ x).mpr ⟨i, ⟨x, hxi, hxA⟩, hxi⟩)
  · rintro ⟨N, hN, hLN, hNA⟩ i ⟨p, hpi, hpL⟩
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have hηA : η i ∈ A := mem_of_inter_nonempty hA η hΓ ⟨y, hy⟩
    have hpcl : p ∈ closure ({η i} : Set X) := by
      rw [← hΓ i]
      exact hpi
    have hηN : η i ∈ N := mem_of_mem_closure_singleton hN hpcl (hLN hpL)
    have hηi : η i ∈ Γ i := by
      rw [hΓ i]
      exact subset_closure rfl
    exact (Set.eq_empty_iff_forall_notMem.mp hNA) (η i) ⟨⟨hηN, hηA⟩, Set.mem_iUnion.mpr ⟨i, hηi⟩⟩

/-- Corollary 12.20.4 of the handbook (note, Corollary 2.6, the consequence (A^w)), also Corollary 3.67.5, part 3, in topological form. Claim A gives (A^w) for finitely many closed components. -/
theorem weakPatching_of_noComponentMeets [Finite ι] {A U L : Set X} {Γ : ι → Set X}
    (hU : IsOpen U) (hLU : L ⊆ U) (hΓ : ∀ i, IsClosed (Γ i))
    (h : NoComponentMeets A L Γ) : WeakPatching A U L Γ := by
  refine weakPatching_of_not_hasBadChain hU hLU hΓ ?_
  rintro ⟨i, j, hiL, hij, ⟨b, hbj, hbA, -⟩⟩
  have hi := Set.eq_empty_iff_forall_notMem.mp (h i hiL)
  rcases hij.cases_head with rfl | ⟨k, ⟨y, ⟨hyi, -⟩, hyA⟩, -⟩
  · exact hi b ⟨hbj, hbA⟩
  · exact hi y ⟨hyi, hyA⟩

/-! ### Proposition 12.20.5 -/

/-- Proposition 12.20.5 of the handbook (note, Proposition 2.7), the minimality of Claim A. Let each component that meets `A` contain a point `q` of `A` whose closure does not meet `L`. Then Claim A holds if and only if (A^w) holds for each open set `U'` with `L ⊆ U' ⊆ U`. -/
theorem noComponentMeets_iff_forall_weakPatching [Finite ι] {A U L : Set X} {Γ : ι → Set X}
    (η : ι → X) (hΓ : ∀ i, Γ i = closure {η i}) (hU : IsOpen U) (hLU : L ⊆ U)
    (hq : ∀ i, (Γ i ∩ A).Nonempty → ∃ q ∈ Γ i ∩ A, closure ({q} : Set X) ∩ L = ∅) :
    NoComponentMeets A L Γ ↔
      ∀ U' : Set X, IsOpen U' → L ⊆ U' → U' ⊆ U → WeakPatching A U' L Γ := by
  constructor
  · intro h U' hU' hLU' _
    exact weakPatching_of_noComponentMeets hU' hLU' (fun i => (hΓ i).symm ▸ isClosed_closure) h
  · intro H i hiL
    by_contra hne
    obtain ⟨q, ⟨hqi, hqA⟩, hqL⟩ := hq i (Set.nonempty_iff_ne_empty.mpr hne)
    have hLU' : L ⊆ U \ closure {q} := fun p hp =>
      ⟨hLU hp, fun hpq => (Set.eq_empty_iff_forall_notMem.mp hqL) p ⟨hpq, hp⟩⟩
    exact not_weakPatching_of_meets η hΓ i hiL
      ⟨q, hqi, hqA, fun hqU => hqU.2 (subset_closure rfl)⟩
      (H _ (hU.sdiff isClosed_closure) hLU' Set.sdiff_subset)

end Singularity

namespace Singularity.Algebra

/-- Step 4 of the proof of Theorem 12.20.18 of the handbook for `t = 2` (note, Theorem 4.5, Step 4). Let `A` be a discrete valuation ring with fraction field `K`, and let the local subring `B` of `K` dominate `A`. Then `A = B`. The reason is that `A` is a valuation subring of `K`, and a valuation subring is maximal for domination (`ValuationSubring.isMax_toLocalSubring`). -/
theorem LocalSubring.eq_of_le_of_isDiscreteValuationRing {K : Type*} [Field K]
    {A B : LocalSubring K} (hAB : A ≤ B) [IsDiscreteValuationRing A.toSubring]
    [IsFractionRing A.toSubring K] : A = B := by
  let V : ValuationSubring K :=
    { A.toSubring with
      mem_or_inv_mem' := fun x => by
        show x ∈ A.toSubring ∨ x⁻¹ ∈ A.toSubring
        rcases ValuationRing.isInteger_or_isInteger A.toSubring x with ⟨a, ha⟩ | ⟨a, ha⟩
        · left
          rw [← ha]
          exact a.2
        · right
          rw [← ha]
          exact a.2 }
  have hV : V.toLocalSubring = A := _root_.LocalSubring.toSubring_injective rfl
  have hmax : IsMax A := by
    rw [← hV]
    exact V.isMax_toLocalSubring
  exact le_antisymm hAB (hmax hAB)

end Singularity.Algebra
