/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# A separating transcendence basis through a good coordinate

This file proves two algebraic facts used for the flows from a good coordinate in item F41 of the
plan for Statement F (issue #1434), `Singularity.Model.FlowOfGoodCoordinate`.

* `Singularity.Model.transcendental_of_not_mem_algebraicClosure`: if `η : K → P` is a
  `k`-embedding, `M` is an intermediate field of `K / k` and `η y` is not algebraic over `η(M)`,
  then `y` is transcendental over `M`.
* `Singularity.Model.exists_isTranscendenceBasis_insert`: if `k` is perfect, `M` is finitely
  generated over `k`, `y` is transcendental over `M` and `K` is separable over `M(y)`, then there
  is a finite set `S` of elements of `M` such that `{y} ∪ S` is a transcendence basis of `K / k`
  and `K` is separable over `k(y, S)`.

The second result takes a separating transcendence basis `S` of `M / k`. Every element of `M` is
separable over `k(S)`, so `M(y)` lies in the separable closure of `k(y, S)` in `K`, and so does
`K`, since `K` is separable over `M(y)`.
-/

universe u

namespace Singularity

namespace Model

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

/-- If `η y` is not algebraic over the image of `M`, then `y` is transcendental over `M`. -/
theorem transcendental_of_not_mem_algebraicClosure {P : Type u} [Field P] [Algebra k P]
    (η : K →ₐ[k] P) (M : IntermediateField k K) {y : K}
    (hy : η y ∉ (algebraicClosure (M.map η).toSubfield P : Set P)) : Transcendental M y := by
  intro halg
  apply hy
  let f : M →+* (M.map η).toSubfield := (M.equivMap η).toRingEquiv.toRingHom
  exact mem_algebraicClosure_iff.2
    (halg.ringHom_of_comp_eq f η f.injective (RingHom.ext fun _ => rfl))

/-- **A separating transcendence basis through `y`.** If `k` is perfect, `M` is finitely
generated over `k`, `y` is transcendental over `M` and `K` is separable over `M(y)`, then there is
a finite set `S` of elements of `M`, not containing `y`, such that `{y} ∪ S` is a transcendence
basis of `K / k` and `K` is separable over `k(y, S)`. -/
theorem exists_isTranscendenceBasis_insert [PerfectField k] [DecidableEq K]
    (M : IntermediateField k K) (hM : M.FG) {y : K} (hy : Transcendental M y)
    [Algebra.IsSeparable (IntermediateField.adjoin M {y}) K] :
    ∃ S : Finset K, (∀ s ∈ S, s ∈ M) ∧ y ∉ S ∧
      IsTranscendenceBasis k ((↑) : ↥(insert y S : Finset K) → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k ((insert y S : Finset K) : Set K)) K := by
  have : Algebra.EssFiniteType k M := IntermediateField.essFiniteType_iff.2 hM
  obtain ⟨s₀, hs₀, hsep₀⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k M
  set L₀ := IntermediateField.adjoin k (s₀ : Set M) with hL₀
  set S : Finset K := s₀.map (Function.Embedding.subtype _) with hSdef
  have hSM : ∀ s ∈ S, s ∈ M := by
    intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hs
    exact a.2
  have hyM : y ∉ M := fun h => hy (isAlgebraic_algebraMap (⟨y, h⟩ : M))
  have hyS : y ∉ S := fun h => hyM (hSM y h)
  refine ⟨S, hSM, hyS, ?_⟩
  -- Every element of `M` is separable over `k(S)`.
  set F := IntermediateField.adjoin k (S : Set K) with hF
  have hLF : L₀.map M.val = F := by
    rw [hL₀, hF, hSdef, IntermediateField.adjoin_map, Finset.coe_map]
    rfl
  let e₁ : L₀ ≃+* F := ((L₀.equivMap M.val).trans (IntermediateField.equivOfEq hLF)).toRingEquiv
  have hsepF : ∀ m : M, IsSeparable F (m : K) := by
    intro m
    have h₁ : IsSeparable L₀ (m : K) :=
      (isSeparable_map_iff (IsScalarTower.toAlgHom L₀ M K) Subtype.val_injective).2
        (Algebra.IsSeparable.isSeparable L₀ m)
    exact IsSeparable.of_equiv_equiv e₁ (RingEquiv.refl K) (RingHom.ext fun _ => rfl) h₁
  -- The separable closure of `k(y, S)` in `K` contains `M(y)`, hence is `K`.
  set F' := IntermediateField.adjoin k ((insert y S : Finset K) : Set K)
  let cl := separableClosureOperator k K
  have hcl : ∀ (L : IntermediateField k K) (x : K), x ∈ cl L ↔ IsSeparable L x :=
    fun _ _ => mem_separableClosure_iff
  have hMF : M ≤ cl F := fun m hm => (hcl F m).2 (hsepF ⟨m, hm⟩)
  have hFF' : F ≤ F' := IntermediateField.adjoin.mono _ _ _
    (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have hyF' : y ∈ F' := IntermediateField.subset_adjoin _ _
    (Finset.mem_coe.2 (Finset.mem_insert_self y S))
  have hMy : IntermediateField.adjoin k ((M : Set K) ∪ {y}) ≤ cl F' :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (hMF.trans (cl.monotone hFF'))
      (Set.singleton_subset_iff.2 (cl.le_closure F' hyF')))
  have htop : ⊤ ≤ cl (IntermediateField.adjoin k ((M : Set K) ∪ {y})) := by
    intro x _
    rw [← IntermediateField.restrictScalars_adjoin, hcl]
    exact Algebra.IsSeparable.isSeparable (IntermediateField.adjoin M {y}) x
  have htop' : ⊤ ≤ cl F' := htop.trans (cl.le_closure_iff.1 hMy)
  have hsep : Algebra.IsSeparable F' K :=
    ⟨fun x => (hcl F' x).1 (htop' IntermediateField.mem_top)⟩
  refine ⟨?_, hsep⟩
  -- The set `{y} ∪ S` is algebraically independent.
  have hindS : AlgebraicIndepOn k id (S : Set K) := by
    have h := hs₀.1.map' (f := M.val) Subtype.val_injective
    have hS : (S : Set K) = Set.range (M.val ∘ ((↑) : s₀ → M)) := by
      ext x
      simp [hSdef]
    rw [hS]
    exact (algebraicIndependent_subtype_range h.injective).2 h
  have hle : Algebra.adjoin k (id '' (S : Set K)) ≤ M.toSubalgebra := by
    rw [Set.image_id]
    exact Algebra.adjoin_le hSM
  have hind : AlgebraicIndepOn k id ((insert y S : Finset K) : Set K) := by
    rw [Finset.coe_insert]
    exact hindS.insert (Transcendental.of_tower_top_of_subalgebra_le hle hy)
  have hind' : AlgebraicIndependent k ((↑) : ↥(insert y S : Finset K) → K) := hind
  rw [hind'.isTranscendenceBasis_iff_isAlgebraic, Subtype.range_coe_subtype]
  exact IntermediateField.isAlgebraic_adjoin_iff_top.1 (inferInstance : Algebra.IsAlgebraic F' K)

end Model

end Singularity
