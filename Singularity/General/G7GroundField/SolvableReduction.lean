/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The solvable reduction along steps of prime degree

This file proves the abstract form of note 32, Proposition 3.8: the inert Galois descent `D^{Gal,in}` for instances of prime degree gives it for instances with a solvable Galois group, and over a finite field for all instances.

* `of_isSolvable`: let `P` be a property of finite Galois extensions `L / K`. Assume that `P` holds for each extension of degree `1` and for each extension of prime degree, and that `P` is transitive along towers `K ⊆ M ⊆ L` of Galois extensions. Then `P` holds for each finite Galois extension with a solvable Galois group.
* `of_finite`: the same for each extension of finite fields, because the Galois group of such an extension is cyclic.
* `descent_of_isSolvable`: the descent form that note 32 uses. Fix a finite Galois extension `E / k` with a solvable group, and a property `Q` of the subfields of `E`. Assume that `Q` descends along each Galois step of prime degree inside `E`: for each Galois extension `L / K` of prime degree and each embedding `f : L → E`, `Q (f L)` gives `Q (f K)`. Then `Q E` gives `Q k`. This is the proof of Proposition 3.8: choose a chain of subgroups with factors of prime order, and descend from `E = k₂` to `k` one step at a time. Only the steps inside `E` are used, so in the application each step is again inert when `ν` has exactly one extension to `F[k₂]`.
* `descent_of_finite`: the same over a finite field, with no hypothesis on the group.

The proof of `of_isSolvable` is an induction on the degree. If the Galois group `G` is simple, then it is abelian because it is solvable, so its order is prime. If it is not simple, then it has a normal subgroup `N ≠ 1, G`. The fixed field `M` of `N` is Galois over `K` with group `G / N`, and `L` is Galois over `M` with group `N`. Both groups are solvable, and both degrees are smaller.

The instances of `D^{Gal,in}` themselves (uniformizing models over the fields `K_i`) are not in this file. In the application, `Q K` says that the restriction of `ν₂` to `F[K]` has a uniformizing model over `K` for `Z`.

* Target: G7, sub-target G7.2.1.
* Handbook: not yet in the handbook. It is planned for Volume 9, after Definition 14.13.9 (tamnd/singularity-handbook#1280).
* Status: proved, with no hypothesis beyond the statement.
* Source: note 32 (the ground field step), Proposition 3.8 and item 4 of the Lean list in Section 8; issue #1292; tracking issue #1238.

## Main results

* `of_isSolvable`, `of_finite`: the abstract reduction to steps of prime degree.
* `descent_of_isSolvable`, `descent_of_finite`: the descent form of note 32, Proposition 3.8.
-/

universe u

namespace Singularity.General.G7GroundField.SolvableReduction

open IntermediateField Module

/-- If the Galois group of a finite Galois extension is solvable and simple, then the degree is prime. A solvable simple group is abelian, and an abelian simple group has prime order. -/
theorem finrank_prime_of_isSimpleGroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [Group.IsSolvable Gal(L/K)] [IsSimpleGroup Gal(L/K)] :
    (finrank K L).Prime := by
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := Gal(L/K))).2 inferInstance
  let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hcomm }
  have h := IsSimpleGroup.prime_card (α := Gal(L/K))
  rwa [IsGalois.card_aut_eq_finrank] at h

/-- **The solvable reduction, abstract form** (note 32, Proposition 3.8). Let `P` be a property of field extensions `L / K`. Assume:

* `one`: `P` holds for each extension of degree `1`;
* `prime`: `P` holds for each finite Galois extension of prime degree;
* `trans`: for a tower `K ⊆ M ⊆ L` with `L / K`, `M / K` and `L / M` finite Galois, `P K M` and `P M L` give `P K L`.

Then `P` holds for each finite Galois extension `L / K` with a solvable Galois group. -/
theorem of_isSolvable
    (P : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L], Prop)
    (one : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      finrank K L = 1 → P K L)
    (prime : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L], (finrank K L).Prime → P K L)
    (trans : ∀ (K M L : Type u) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
      [Algebra K L] [IsScalarTower K M L] [FiniteDimensional K L] [IsGalois K L] [IsGalois K M]
      [IsGalois M L], P K M → P M L → P K L)
    (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Group.IsSolvable Gal(L/K)] : P K L := by
  induction hn : finrank K L using Nat.strong_induction_on generalizing K L with
  | _ n ih =>
  have hcard : Nat.card Gal(L/K) = n := by
    rw [IsGalois.card_aut_eq_finrank, hn]
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hpos : 0 < finrank K L := finrank_pos
    exact one K L (by omega)
  have : Nontrivial Gal(L/K) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact hge
  by_cases hN : ∃ N : Subgroup Gal(L/K), N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
  · obtain ⟨N, hNn, hbot, htop⟩ := hN
    let M := fixedField N
    have hML : finrank M L = Nat.card N := finrank_fixedField_eq_card N
    have htower : finrank K M * finrank M L = n := by
      rw [finrank_mul_finrank, hn]
    have hNlt : Nat.card N < n := by
      rw [← hcard]
      exact lt_of_le_of_ne (Subgroup.card_le_card_group N)
        (fun h => htop ((Subgroup.card_eq_iff_eq_top N).1 h))
    have hNgt : 1 < Nat.card N := by
      rw [Subgroup.one_lt_card_iff_ne_bot]
      exact hbot
    have hKM : finrank K M < n := by
      rw [← htower, hML]
      have hpos : 0 < finrank K M := finrank_pos
      nlinarith
    have : IsGalois K M := IsGalois.of_fixedField_normal_subgroup N
    have : Group.IsSolvable Gal(L/M) := by
      have : Group.IsSolvable (fixingSubgroup M) := by
        rw [fixingSubgroup_fixedField]
        infer_instance
      exact Group.isSolvable_of_surjective (f := (fixingSubgroupEquiv M).toMonoidHom)
        (fixingSubgroupEquiv M).surjective
    have : Group.IsSolvable Gal(M/K) := Group.isSolvable_of_surjective (AlgEquiv.restrictNormalHom_surjective L)
    have hPKM : P K M := ih _ hKM K M rfl
    have hPML : P M L := ih _ (by rw [hML]; exact hNlt) M L rfl
    exact trans K M L hPKM hPML
  · have : IsSimpleGroup Gal(L/K) := ⟨fun N hNn => by
      by_contra h
      push Not at h
      exact hN ⟨N, hNn, h.1, h.2⟩⟩
    exact prime K L finrank_prime_of_isSimpleGroup

/-- **The solvable reduction over a finite field** (note 32, Proposition 3.8, last claim). Under the hypotheses of `of_isSolvable`, `P` holds for each extension `L / K` of finite fields. Such an extension is Galois, and its Galois group is cyclic, so solvable. -/
theorem of_finite
    (P : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L], Prop)
    (one : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
      finrank K L = 1 → P K L)
    (prime : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L], (finrank K L).Prime → P K L)
    (trans : ∀ (K M L : Type u) [Field K] [Field M] [Field L] [Algebra K M] [Algebra M L]
      [Algebra K L] [IsScalarTower K M L] [FiniteDimensional K L] [IsGalois K L] [IsGalois K M]
      [IsGalois M L], P K M → P M L → P K L)
    (K L : Type u) [Field K] [Field L] [Algebra K L] [Finite L] : P K L := by
  have : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have : Fintype K := Fintype.ofFinite K
  have : Fintype L := Fintype.ofFinite L
  have : FiniteDimensional K L := Module.Finite.of_finite
  let _ : CommGroup Gal(L/K) := IsCyclic.commGroup
  have : Group.IsSolvable Gal(L/K) := Group.isSolvable_of_comm mul_comm
  exact of_isSolvable P one prime trans K L

/-- The image of `K` in `E` under `f ∘ algebraMap K L` for a tower `K ⊆ M ⊆ L`: the two ways to map `K` agree. -/
theorem fieldRange_comp_algebraMap {K M L E : Type*} [Field K] [Field M] [Field L] [Field E]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L] (f : L →+* E) :
    ((f.comp (algebraMap M L)).comp (algebraMap K M)).fieldRange =
      (f.comp (algebraMap K L)).fieldRange := by
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]

/-- **The solvable reduction, descent form** (note 32, Proposition 3.8). Let `E / k` be a finite Galois extension with a solvable Galois group, and let `Q` be a property of the subfields of `E`. Assume that `Q` descends along each Galois step of prime degree inside `E`: for each finite Galois extension `L / K` of prime degree and each embedding `f : L → E`, `Q (f L)` gives `Q (f K)`. Then `Q E` gives `Q k`, where `k` is seen as the subfield `(algebraMap k E).fieldRange` of `E`.

In note 32, `E = k₂`, `Q K` says that the restriction of `ν₂` to `F[K]` has a uniformizing model over `K` for `Z`, and the descent goes from `k₂` to `k` one step at a time along a chain of fixed fields with factors of prime order. -/
theorem descent_of_isSolvable {k E : Type u} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] [Group.IsSolvable Gal(E/k)] (Q : Subfield E → Prop)
    (step : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L], (finrank K L).Prime → ∀ f : L →+* E, Q f.fieldRange →
        Q (f.comp (algebraMap K L)).fieldRange)
    (htop : Q ⊤) : Q (algebraMap k E).fieldRange := by
  let P : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L], Prop := fun K L _ _ _ =>
    ∀ f : L →+* E, Q f.fieldRange → Q (f.comp (algebraMap K L)).fieldRange
  have hP : P k E := by
    refine of_isSolvable P ?_ step ?_ k E
    · intro K L _ _ _ _ h1 f hf
      have hsurj : Function.Surjective (algebraMap K L) := by
        intro y
        have hbot : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h1
        have hy : y ∈ (⊥ : Subalgebra K L) := by
          rw [hbot]
          exact Algebra.mem_top
        exact Algebra.mem_bot.1 hy
      have heq : (f.comp (algebraMap K L)).fieldRange = f.fieldRange := by
        ext x
        simp only [RingHom.mem_fieldRange, RingHom.coe_comp, Function.comp_apply]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨y, rfl⟩
          obtain ⟨a, rfl⟩ := hsurj y
          exact ⟨a, rfl⟩
      rw [heq]
      exact hf
    · intro K M L _ _ _ _ _ _ _ _ _ _ _ hKM hML f hf
      have h1 := hML f hf
      have h2 := hKM (f.comp (algebraMap M L)) h1
      rwa [fieldRange_comp_algebraMap] at h2
  have hid : (RingHom.id E).fieldRange = ⊤ := RingHom.fieldRange_eq_top_iff.2 Function.surjective_id
  have h := hP (RingHom.id E) (by rw [hid]; exact htop)
  simpa using h

/-- **The solvable reduction over a finite field, descent form** (note 32, Proposition 3.8, last claim). Over a finite field `k`, the descent along each Galois step of prime degree inside a finite extension `E` of `k` gives the descent from `E` to `k`. The Galois group of `E / k` is cyclic, so solvable. -/
theorem descent_of_finite {k E : Type u} [Field k] [Field E] [Algebra k E] [Finite E]
    (Q : Subfield E → Prop)
    (step : ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [IsGalois K L], (finrank K L).Prime → ∀ f : L →+* E, Q f.fieldRange →
        Q (f.comp (algebraMap K L)).fieldRange)
    (htop : Q ⊤) : Q (algebraMap k E).fieldRange := by
  have : Finite k := Finite.of_injective _ (algebraMap k E).injective
  have : Fintype k := Fintype.ofFinite k
  have : Fintype E := Fintype.ofFinite E
  have : FiniteDimensional k E := Module.Finite.of_finite
  let _ : CommGroup Gal(E/k) := IsCyclic.commGroup
  have : Group.IsSolvable Gal(E/k) := Group.isSolvable_of_comm mul_comm
  exact descent_of_isSolvable Q step htop

end Singularity.General.G7GroundField.SolvableReduction
