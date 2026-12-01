/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Topology.Closure
import Mathlib.Logic.Relation

/-!
# The chain criterion for the condition (A^w) of the patching

Volume 9, Section 3.67 of the handbook, Theorem 3.67.4, in topological form. In the proof of Theorem 3.24.13 (Zariski's fundamental theorem in dimension 4, after Cutkosky), Steps 5 and 6 need the condition (A^w) of Proposition 3.24.21: there is an open set `V` with `L ⊆ V ⊆ U` such that the closure of `Φ ∩ V` meets `A` only inside `V`. Here `X` is the model `V_2`, `U` is its regular locus, `L` is the set of the centres of the valuations over the singular locus of `V_1`, `A` is the inverse image of the regular locus of `V_1`, and `Φ` is the fundamental locus, the union of finitely many irreducible closed sets `Γ i` with generic points `η i`.

The main results are these.

* `weakPatching_iff_not_hasBadChain`: (A^w) holds if and only if there is no bad chain. A bad chain is a sequence of components that starts at a component that meets `L`, in which two consecutive components meet at a point of `A`, and that ends at a component that meets `A \ U`.
* `weakPatching_of_not_hasBadChain`: the direction that builds the open set. It needs only that the sets `Γ i` are closed and finite in number.
* `not_hasBadChain_of_weakPatching`: the direction that needs the generic points.
* `weakPatching_of_subset`: if `A ⊆ U`, then (A^w) holds with `V = U`.
* `not_weakPatching_of_meets`: if one component meets both `L` and `A \ U`, then (A^w) fails. This is the form of Lemma 3.26.8 and of Theorem 3.24.20, part 2.

## The proof

For the first direction, a point of an open set that lies in the closure of `{η}` forces `η` into the open set. So the generic points of the components of a chain lie in `V` one after the other, and the last component lies in the closure of `Φ ∩ V`. For the converse, remove from `U` the components from which a sequence of links reaches `A \ U`.

## The choices

The statement is topological. No scheme, valuation or blowup appears, and the file does not prove (A^w) for any model. The relation of links is `Relation.ReflTransGen`, so a chain may have length 0.
-/

namespace Singularity

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Two components are linked if they meet at a point of `A`. -/
def ChainLink (A : Set X) (Γ : ι → Set X) (i j : ι) : Prop :=
  (Γ i ∩ Γ j ∩ A).Nonempty

/-- A bad chain: a sequence of links from a component that meets `L` to a component that meets `A \ U`. -/
def HasBadChain (A U L : Set X) (Γ : ι → Set X) : Prop :=
  ∃ i j, (Γ i ∩ L).Nonempty ∧ Relation.ReflTransGen (ChainLink A Γ) i j ∧ (Γ j ∩ (A \ U)).Nonempty

/-- The condition (A^w) of Proposition 3.24.21 of the handbook, for the union of the sets `Γ i`. -/
def WeakPatching (A U L : Set X) (Γ : ι → Set X) : Prop :=
  ∃ V : Set X, IsOpen V ∧ L ⊆ V ∧ V ⊆ U ∧ closure ((⋃ i, Γ i) ∩ V) ∩ A ⊆ V

/-- If a point of an open set lies in the closure of `{η}`, then `η` lies in the open set. -/
lemma mem_of_mem_closure_singleton {V : Set X} (hV : IsOpen V) {η q : X}
    (hq : q ∈ closure ({η} : Set X)) (hqV : q ∈ V) : η ∈ V := by
  obtain ⟨x, hxV, hx⟩ := mem_closure_iff.mp hq V hV hqV
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ hxV

/-- (A^w) excludes bad chains, when each `Γ i` is the closure of a point. -/
theorem not_hasBadChain_of_weakPatching {A U L : Set X} {Γ : ι → Set X} (η : ι → X)
    (hΓ : ∀ i, Γ i = closure {η i}) (h : WeakPatching A U L Γ) : ¬ HasBadChain A U L Γ := by
  obtain ⟨V, hVo, hLV, hVU, hcl⟩ := h
  rintro ⟨i, j, ⟨p, hpΓ, hpL⟩, hij, ⟨b, hbΓ, hbA, hbU⟩⟩
  have gen : ∀ k, ∀ q ∈ Γ k, q ∈ V → η k ∈ V := by
    intro k q hq hqV
    rw [hΓ k] at hq
    exact mem_of_mem_closure_singleton hVo hq hqV
  have sub : ∀ k, η k ∈ V → Γ k ⊆ closure ((⋃ i, Γ i) ∩ V) := by
    intro k hk
    rw [hΓ k]
    apply closure_mono
    rintro x rfl
    refine ⟨Set.mem_iUnion.mpr ⟨k, ?_⟩, hk⟩
    rw [hΓ k]
    exact subset_closure rfl
  have hi : η i ∈ V := gen i p hpΓ (hLV hpL)
  have key : ∀ k, Relation.ReflTransGen (ChainLink A Γ) i k → η k ∈ V := by
    intro k hk
    induction hk with
    | refl => exact hi
    | tail _ hlink ih =>
      obtain ⟨q, ⟨hq1, hq2⟩, hqA⟩ := hlink
      exact gen _ q hq2 (hcl ⟨sub _ ih hq1, hqA⟩)
  exact hbU (hVU (hcl ⟨sub j (key j hij) hbΓ, hbA⟩))

/-- Without bad chains, (A^w) holds. The open set is `U` minus the components from which a sequence of links reaches `A \ U`. -/
theorem weakPatching_of_not_hasBadChain [Finite ι] {A U L : Set X} {Γ : ι → Set X}
    (hU : IsOpen U) (hLU : L ⊆ U) (hΓ : ∀ i, IsClosed (Γ i)) (h : ¬ HasBadChain A U L Γ) :
    WeakPatching A U L Γ := by
  let Bad : ι → Prop := fun j =>
    ∃ k, Relation.ReflTransGen (ChainLink A Γ) j k ∧ (Γ k ∩ (A \ U)).Nonempty
  let Z : Set X := ⋃ j, ⋃ (_ : Bad j), Γ j
  let Y : Set X := ⋃ j, ⋃ (_ : ¬ Bad j), Γ j
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hΓ j
  have hY : IsClosed Y := isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hΓ j
  have memZ : ∀ x, x ∈ Z ↔ ∃ j, Bad j ∧ x ∈ Γ j := by
    intro x
    simp only [Z, Set.mem_iUnion, exists_prop]
  have memY : ∀ x, x ∈ Y ↔ ∃ j, ¬ Bad j ∧ x ∈ Γ j := by
    intro x
    simp only [Y, Set.mem_iUnion, exists_prop]
  refine ⟨U \ Z, hU.sdiff hZ, ?_, Set.sdiff_subset, ?_⟩
  · intro p hp
    refine ⟨hLU hp, fun hpZ => ?_⟩
    obtain ⟨j, ⟨k, hjk, hk⟩, hpΓ⟩ := (memZ p).mp hpZ
    exact h ⟨j, k, ⟨p, hpΓ, hp⟩, hjk, hk⟩
  · have hsub : (⋃ i, Γ i) ∩ (U \ Z) ⊆ Y := by
      rintro x ⟨hxΦ, -, hxZ⟩
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxΦ
      refine (memY x).mpr ⟨i, fun hi => hxZ ((memZ x).mpr ⟨i, hi, hxi⟩), hxi⟩
    rintro x ⟨hxcl, hxA⟩
    obtain ⟨i, hi, hxi⟩ := (memY x).mp (closure_minimal hsub hY hxcl)
    refine ⟨?_, fun hxZ => ?_⟩
    · by_contra hxU
      exact hi ⟨i, Relation.ReflTransGen.refl, ⟨x, hxi, hxA, hxU⟩⟩
    · obtain ⟨j, ⟨k, hjk, hk⟩, hxj⟩ := (memZ x).mp hxZ
      exact hi ⟨k, Relation.ReflTransGen.head ⟨x, ⟨hxi, hxj⟩, hxA⟩ hjk, hk⟩

/-- The chain criterion: (A^w) holds if and only if there is no bad chain. -/
theorem weakPatching_iff_not_hasBadChain [Finite ι] {A U L : Set X} {Γ : ι → Set X} (η : ι → X)
    (hΓ : ∀ i, Γ i = closure {η i}) (hU : IsOpen U) (hLU : L ⊆ U) :
    WeakPatching A U L Γ ↔ ¬ HasBadChain A U L Γ :=
  ⟨not_hasBadChain_of_weakPatching η hΓ, weakPatching_of_not_hasBadChain hU hLU
    (fun i => (hΓ i).symm ▸ isClosed_closure)⟩

/-- If `A ⊆ U`, that is, if `V_2` has no singular point over the regular locus of `V_1`, then (A^w) holds with `V = U`. -/
theorem weakPatching_of_subset {A U L : Set X} {Γ : ι → Set X} (hU : IsOpen U) (hLU : L ⊆ U)
    (hAU : A ⊆ U) : WeakPatching A U L Γ :=
  ⟨U, hU, hLU, subset_rfl, fun _ hx => hAU hx.2⟩

/-- If one component meets both `L` and `A \ U`, then (A^w) fails. -/
theorem not_weakPatching_of_meets {A U L : Set X} {Γ : ι → Set X} (η : ι → X)
    (hΓ : ∀ i, Γ i = closure {η i}) (i : ι) (hL : (Γ i ∩ L).Nonempty)
    (hB : (Γ i ∩ (A \ U)).Nonempty) : ¬ WeakPatching A U L Γ := fun h =>
  not_hasBadChain_of_weakPatching η hΓ h ⟨i, i, hL, Relation.ReflTransGen.refl, hB⟩

end Singularity
