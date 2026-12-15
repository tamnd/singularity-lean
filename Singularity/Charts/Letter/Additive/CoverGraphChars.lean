/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.LeadingDet

/-!
# Characters on the identity component of the graph of two additive covers

Statement C, issue #1435 (R1 block B3.3). Let `Θ` and `Θ'` be additive covers that commute with
the automorphisms, and let `S` be the subgroup of the pairs `z` with `Θ' z_left = Θ z_right`. The
automorphisms map `S` and its identity component `C` into themselves. The left block of a point of
`S` lies in the closure of its right block, since `Θ'` has algebraic kernel, so `C` has dimension
at most the number `e` of coordinates of a block.

Hence, for every left index `i`, forgetting the left coordinates other than `i` maps `C` to a group
of dimension at most `e` in a vector group of dimension `e + 1`, and a nonzero character vanishes on
the image. Pulled back, it gives a character vanishing on `C` whose left block has the only nonzero
coordinate `i`, with coefficients that have a `p ^ n`-th power in `L`.

* `smul_mem_identityComponent_coverGraph`: the automorphisms keep the identity component.
* `dim_identityComponent_coverGraph_le`: its dimension is at most `e`.
* `exists_mem_charAnnihilator_coverGraph_single`: characters with one nonzero left coordinate.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

section CoverGraph

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {G : Type w} [Group G]
  [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N e : ℕ} {h : (Fin N → κ) → κ → G}
  {Θ Θ' : (Fin e → κ) → G} {S : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))}
include hinf

/-- The automorphisms map the identity component of the graph of two equivariant maps into
itself. -/
theorem smul_mem_identityComponent_coverGraph
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hΘ' : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun l => σ (s l))
    (hS : ∀ z, z ∈ S ↔
      Θ' (fun l => z.toAdd (Sum.inl l)) = Θ fun l => z.toAdd (Sum.inr l))
    (τ : κ ≃ₐ[L] κ) {x : Multiplicative (Fin e ⊕ Fin e → κ)}
    (hx : x ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S) :
    τ • x ∈ identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S := by
  refine smul_mem_identityComponent (isHomogeneousAction_algebraicMatroid hinf)
    hasBoundedSupport_pi (fun y hy => (hS _).2 ?_) hx
  change Θ' (fun l => τ (y.toAdd (Sum.inl l))) = Θ fun l => τ (y.toAdd (Sum.inr l))
  rw [← hΘ', ← hΘ, (hS y).1 hy]

/-- The identity component of the graph of two equivariant maps, the left one additive with
algebraic kernel, has dimension at most the number of coordinates of a block. -/
theorem dim_identityComponent_coverGraph_le
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hΘ' : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun l => σ (s l))
    (hadd : ∀ s t, Θ' (s + t) = Θ' s * Θ' t)
    (halg : ∀ s, Θ' s = 1 → ∀ l, IsAlgebraic L (s l))
    (hS : ∀ z, z ∈ S ↔
      Θ' (fun l => z.toAdd (Sum.inl l)) = Θ fun l => z.toAdd (Sum.inr l)) :
    dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S) ≤
        Fintype.card (Fin e) := by
  have hA : IsFinFlat (AlgebraicIndependent.matroid L κ)
      ((AlgebraicIndependent.matroid L κ).closure ∅) :=
    isFinFlat_closure ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty)
  refine dim_le_card_of_forall_mem_closure hinf hA fun x hx =>
    ⟨fun l => Multiplicative.toAdd x (Sum.inr l), fun o => ?_⟩
  have hxS := (hS x).1 (identityComponent_le S hx)
  have hsub : (AlgebraicIndependent.matroid L κ).closure ∅ ∪
      range (fun l => Multiplicative.toAdd x (Sum.inr l)) ⊆
      (AlgebraicIndependent.matroid L κ).closure ((AlgebraicIndependent.matroid L κ).closure ∅ ∪
        range fun l => Multiplicative.toAdd x (Sum.inr l)) :=
    (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _)
  cases o with
  | inr l => exact hsub (Or.inr ⟨l, rfl⟩)
  | inl l =>
    refine mem_of_smul_eq hinf Θ' hΘ' hadd halg (z := fun l => Multiplicative.toAdd x (Sum.inl l))
      (isFinFlat_closure (hA.2.union
        ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range _))))
      (fun τ hτ => ?_) l
    rw [hxS, hΘ]
    congr 1
    funext l
    exact (mem_fixingSubgroup_iff _).1 hτ _ (hsub (Or.inr ⟨l, rfl⟩))

variable (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- For every left index `i`, some character vanishing on the identity component of the graph of
two additive covers has the only nonzero left coordinate `i`, and its coefficients have a
`p ^ n`-th power in `L`. -/
theorem exists_mem_charAnnihilator_coverGraph_single
    (hequi : ∀ (σ : κ ≃ₐ[L] κ) α s, Words.IsGenericTupleOver L ∅ α →
      σ • h α s = h (fun i => σ (α i)) (σ s))
    (hhadd : ∀ α, Words.IsGenericTupleOver L ∅ α → ∀ s t, h α (s + t) = h α s * h α t)
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hΘ' : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun l => σ (s l))
    (hc : IsAdditiveCover p L h Θ) (hc' : IsAdditiveCover p L h Θ')
    (hS : ∀ z, z ∈ S ↔
      Θ' (fun l => z.toAdd (Sum.inl l)) = Θ fun l => z.toAdd (Sum.inr l)) (i : Fin e) :
    ∃ χ : Fin e ⊕ Fin e → κ[X], χ ∈ charAnnihilator p (Multiplicative.toAdd ''
        (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S : Set _)) ∧
      (∀ j k, ∃ n : ℕ, (χ j).coeff k ^ p ^ n ∈ IntermediateField.adjoin L (∅ : Set κ)) ∧
        χ (Sum.inl i) ≠ 0 ∧ ∀ j, j ≠ i → χ (Sum.inl j) = 0 := by
  have : ExpChar κ p := .prime Fact.out
  have : ExpChar L p := (algebraMap L κ).expChar (algebraMap L κ).injective p
  let f : Multiplicative (Fin e ⊕ Fin e → κ) →* Multiplicative (Option (Fin e) → κ) :=
    MonoidHom.mk' (fun z => Multiplicative.ofAdd fun o =>
      o.elim (Multiplicative.toAdd z (Sum.inl i)) fun l => Multiplicative.toAdd z (Sum.inr l))
      fun x y => Multiplicative.toAdd.injective (funext fun o => by cases o <;> rfl)
  have hf : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) (∅ : Set κ), ∀ x, f (τ • x) = τ • f x :=
    fun τ _ x => Multiplicative.toAdd.injective (funext fun o => by cases o <;> rfl)
  have hd : dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S) <
        Fintype.card (Option (Fin e)) :=
    (dim_identityComponent_coverGraph_le hinf hΘ hΘ' hc'.map_add hc'.isAlgebraic_of_eq_one
      hS).trans_lt (by rw [Fintype.card_option]; exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨χ', hχ'N, hχ'0, hχ'Q⟩ := exists_ne_zero_pow_mem_adjoin p _
    (map_mem_charAnnihilator_image p f hf fun τ _ x hx =>
      smul_mem_identityComponent_coverGraph hinf hΘ hΘ' hS τ hx)
    (charAnnihilator_image_ne_bot p hinf (isConnectedSubgroup_identityComponent
      (isHomogeneousAction_algebraicMatroid hinf) hasBoundedSupport_pi S)
      ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty) f hf hd)
  let χ : Fin e ⊕ Fin e → κ[X] :=
    Sum.elim (fun j => if j = i then χ' none else 0) fun l => χ' (some l)
  have hval : ∀ z, characterEval p χ z =
      characterEval p χ' fun o => o.elim (z (Sum.inl i)) fun l => z (Sum.inr l) := fun z => by
    simp only [characterEval, Fintype.sum_sum_type, Fintype.sum_option, χ, Sum.elim_inl,
      Sum.elim_inr, Option.elim_none, Option.elim_some]
    rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [ite_eq_right_iff.2 fun h => absurd h hj, additivePolyEval_zero_left])
      (fun hi => absurd (Finset.mem_univ i) hi), ite_eq_left_iff.2 fun h => absurd rfl h]
  have hχ : χ ∈ charAnnihilator p (Multiplicative.toAdd ''
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S : Set _)) := by
    rintro _ ⟨c, hc, rfl⟩
    rw [hval]
    exact hχ'N _ ⟨c, hc, rfl⟩
  refine ⟨χ, hχ, ?_, fun h0 => hχ'0 ?_, fun j hj => by simp [χ, hj]⟩
  · rintro (j | l) k
    · by_cases hj : j = i
      · subst hj
        simpa [χ] using hχ'Q none k
      · exact ⟨0, by simp [χ, hj]⟩
    · exact hχ'Q (some l) k
  · have hL : (fun j => χ (Sum.inl j)) = 0 := funext fun j => by
      by_cases hj : j = i
      · subst hj
        exact h0
      · simp [χ, hj]
    have hR := congrFun ((characterDegree_inl_eq_inr p hinf hequi hhadd hΘ hΘ' hc hc' hS
      hχ).1.1 hL)
    funext o
    cases o with
    | none => simpa [χ] using h0
    | some l => simpa [χ] using hR l

end CoverGraph

end Singularity.Charts.Letter
