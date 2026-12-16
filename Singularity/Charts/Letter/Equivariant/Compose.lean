/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussFlow
import Singularity.Charts.Letter.Equivariant.Points

/-!
# Moves of group-law families compose

Block B3.5b of round R1 of Statement C (issue #1435). Let `S` be a move system on the classes of
points of `K` over `k` attached to the Gauss families of isometric families `FF t`. If `FF t` has
a group law, then two moves `(t, true)` by jointly legal tuples `c`, `c'` are one move `(t, true)`
by the residues `m` of `C c + C c' + σ(γ) C c C c'`, where `γ` is the constant of the group law and
`σ` is an isometric automorphism of `Ω` that extends the point.

## Main results

* `algebraicIndependent_of_affine`: an affine change `y_i = α_i + β_i x_i` with `β_i ≠ 0` keeps
  algebraic independence.
* `moves_trans_of_isIsometric`: moves transport along an isometric automorphism of `Ω`.
* `IsAttachedSystem.movesCompose_of_isGroupLaw`: the moves of a group-law family compose.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n : ℕ}

/-- An affine change `y_i = α_i + β_i x_i` with `β_i ≠ 0` keeps algebraic independence: the
substitution `X_i ↦ α_i + β_i X_i` has the left inverse `X_i ↦ β_i⁻¹ (X_i - α_i)`. -/
theorem algebraicIndependent_of_affine {E L ι : Type*} [Field E] [CommRing L] [Algebra E L]
    {x y : ι → L} (hx : AlgebraicIndependent E x) (α β : ι → E) (hβ : ∀ i, β i ≠ 0)
    (hy : ∀ i, y i = algebraMap E L (α i) + algebraMap E L (β i) * x i) :
    AlgebraicIndependent E y := by
  let φ : MvPolynomial ι E →ₐ[E] MvPolynomial ι E :=
    MvPolynomial.aeval fun i => MvPolynomial.C (α i) + MvPolynomial.C (β i) * MvPolynomial.X i
  let ψ : MvPolynomial ι E →ₐ[E] MvPolynomial ι E :=
    MvPolynomial.aeval fun i => MvPolynomial.C (β i)⁻¹ * (MvPolynomial.X i - MvPolynomial.C (α i))
  have hψφ : ψ.comp φ = AlgHom.id E _ := MvPolynomial.algHom_ext fun i => by
    simp only [φ, ψ, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hβ i), map_one]
    ring
  have hyφ : MvPolynomial.aeval y = (MvPolynomial.aeval x).comp φ :=
    MvPolynomial.algHom_ext fun i => by
      simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, map_mul,
        MvPolynomial.aeval_C, hy i]
  have hl : Function.LeftInverse ψ φ := fun p => AlgHom.congr_fun hψφ p
  rw [algebraicIndependent_iff_injective_aeval, hyφ, AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.1 hx).comp hl.injective

/-- Moves transport along an isometric automorphism `τ` of `Ω`: if `g` moves `Q` by `a'` to
`Q'`, then `g` moves any `Q₀` that agrees with `τ ∘ Q` on `L` by `τ ∘ a'` to `τ ∘ Q'`. -/
theorem moves_trans_of_isIsometric {L : IntermediateField k (HahnSeries ℝ κ)}
    {a a' : Fin N → HahnSeries ℝ κ} {g τ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {Q Q' Q₀ : HahnSeries ℝ κ → HahnSeries ℝ κ} (h : Charts.Moves L a g Q a' Q')
    (hτ : Charts.IsIsometric τ) (hQ₀ : ∀ f ∈ L, τ (Q f) = Q₀ f) :
    Charts.Moves L a g Q₀ (fun i => τ (a' i)) fun x => τ (Q' x) := by
  obtain ⟨j, hj, hjQ, hja, hQ'⟩ := h
  refine ⟨j.trans τ, fun f => (hτ _).trans (hj f), fun f hf => ?_, fun i => ?_, fun f hf => ?_⟩
  · rw [RingEquiv.trans_apply, hjQ f hf, hQ₀ f hf]
  · rw [RingEquiv.trans_apply, hja i]
  · rw [RingEquiv.trans_apply]
    exact congrArg τ (hQ' f hf)

/-- **EQ2.5.** In a move system attached to the Gauss families of isometric families, the moves
of a family `FF t` with a group law compose. Let `c`, `c'` be jointly legal at the class of a
point `P`, and let `σ` be the automorphism of `Ω` of the first move, which extends `P`. With the
constant `γ` of the group law, the two moves are the move by the residues `m` of
`C c + C c' + σ(γ) C c C c'`: after `σ⁻¹`, the three moves start at the inclusion of `K` with the
Gauss tuple `σ⁻¹ (C c, C c')`, and the group law makes the two results near. The tuple `m` is
`c + c' (1 + γ̄ c)` with `γ̄` the residues of `σ(γ)`, so `(c, m)` stays legal. -/
theorem IsAttachedSystem.movesCompose_of_isGroupLaw (hL : IsLarge k κ) (hK : K.FG)
    {a : Fin N → HahnSeries ℝ κ} (ha : IsGaussTuple K a 1) {FF : I → Bridge.IsometricFamily K a}
    {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
    (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S) {t : I}
    (h : (FF t).IsGroupLaw) : S.MovesCompose t := by
  intro y c c' hcc'
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver y
  have hg := Words.isGenericTupleOver_sumElim_iff.1
    ((Words.isGenericTupleOver_intermediateField_iff _).2 hcc')
  have hc : S.IsLegal (mkPointClassOver P) c := S.isLegal_iff_isGenericTupleOver.2 hg.1
  obtain ⟨Q₁, h₁, e₁⟩ := hS.exists_isTransformedEmbedding_C t true P hc
  have hc' : S.IsLegal (mkPointClassOver Q₁) c' := by
    rw [← e₁]
    exact S.isLegal_iff_isGenericTupleOver.2
      (hg.2.of_subset_closure (S.defField_move_subset_closure _ hc))
  obtain ⟨Q₂, h₂, e₂⟩ := hS.exists_isTransformedEmbedding_C t true Q₁ hc'
  -- `σ` extends `P` to an isometric automorphism of `Ω`.
  obtain ⟨σ, hσ, hσP, -, -⟩ :=
    (Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t) ha hL hK).1 h₁
  have hσP' : ∀ f (hf : f ∈ K), σ f = P.1 ⟨f, hf⟩ := fun f hf => by
    simp only [hσP f hf, ofAmbient_of_mem hf]
  have hτ : Charts.IsIsometric σ.symm := fun f => by
    rw [← hσ (σ.symm f), RingEquiv.apply_symm_apply]
  have hτP : ∀ f ∈ K, σ.symm (P.1 (ofAmbient K f)) = id f := fun f hf => by
    rw [ofAmbient_of_mem hf, ← hσP' f hf]
    exact σ.symm_apply_apply f
  obtain ⟨γ, hγK, hγ1, hlaw⟩ := h
  have hσγ : ∀ j, absVal (σ (γ j)) ≤ 1 := fun j => (hσ (γ j)).trans_le (hγ1 j)
  obtain ⟨A, hA⟩ : ∃ A : Fin N → HahnSeries ℝ κ, ∀ j, A j = HahnSeries.C (c j) +
      HahnSeries.C (c' j) + σ (γ j) * HahnSeries.C (c j) * HahnSeries.C (c' j) := ⟨_, fun _ => rfl⟩
  have hA1 : ∀ j, absVal (A j) ≤ 1 := fun j => by
    rw [hA j]
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le (absVal_C_le_one _) (absVal_C_le_one _))) ?_)
    rw [map_mul, map_mul]
    exact mul_le_one' (mul_le_one' (hσγ j) (absVal_C_le_one _)) (absVal_C_le_one _)
  have hm : ∀ j, residue (A j) = c j + c' j + residue (σ (γ j)) * c j * c' j := fun j => by
    have h1 : absVal (σ (γ j) * HahnSeries.C (c j)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (hσγ j) (absVal_C_le_one _)
    rw [hA j, residue_add, residue_add, residue_mul h1 (absVal_C_le_one _),
      residue_mul (hσγ j) (absVal_C_le_one _), residue_C, residue_C]
  have hγr : ∀ j, residue (σ (γ j)) ∈ (S.defField (S.grade (mkPointClassOver P)) : Set κ) :=
    fun j => by
      rw [hS.2.1 P]
      refine ⟨⟨γ j, hγK j⟩, ?_, ?_⟩
      · rw [← hσP' (γ j) (hγK j)]
        exact hσγ j
      · rw [← hσP' (γ j) (hγK j)]
  -- `(c, m)` is legal, since `m = c + c' (1 + γ̄ c)` and `1 + γ̄ c ≠ 0`.
  have hind : AlgebraicIndependent (S.defField (S.grade (mkPointClassOver P)))
      (Sum.elim c fun j => residue (A j)) := by
    refine (Words.isGenericTupleOver_intermediateField_iff _).1
      (Words.isGenericTupleOver_sumElim_iff.2 ⟨hg.1, ?_⟩)
    have hcE : ∀ j, c j ∈ IntermediateField.adjoin k
        ((S.defField (S.grade (mkPointClassOver P)) : Set κ) ∪ range c) :=
      fun j => IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
    have hγE : ∀ j, residue (σ (γ j)) ∈ IntermediateField.adjoin k
        ((S.defField (S.grade (mkPointClassOver P)) : Set κ) ∪ range c) :=
      fun j => IntermediateField.subset_adjoin k _ (Or.inl (hγr j))
    refine algebraicIndependent_of_affine hg.2 (fun j => ⟨c j, hcE j⟩)
      (fun j => 1 + ⟨_, hγE j⟩ * ⟨c j, hcE j⟩) (fun j h0 => ?_) fun j => ?_
    · have h0' : 1 + residue (σ (γ j)) * c j = 0 := congrArg Subtype.val h0
      have hγ0 : residue (σ (γ j)) ≠ 0 := fun h' => by
        rw [h', zero_mul, add_zero] at h0'
        exact one_ne_zero h0'
      have hT : Transcendental (S.defField (S.grade (mkPointClassOver P))) (c j) :=
        (hcc'.comp Sum.inl Sum.inl_injective).transcendental j
      have hcj : c j = algebraMap (S.defField (S.grade (mkPointClassOver P))) κ
          (-(⟨_, hγr j⟩ : S.defField (S.grade (mkPointClassOver P)))⁻¹) := by
        rw [map_neg, map_inv₀]
        change c j = -(residue (σ (γ j)))⁻¹
        calc c j = (residue (σ (γ j)))⁻¹ * (residue (σ (γ j)) * c j) :=
              (inv_mul_cancel_left₀ hγ0 _).symm
          _ = -(residue (σ (γ j)))⁻¹ := by
              rw [show residue (σ (γ j)) * c j = -1 by linear_combination h0', mul_neg_one]
      have halg : IsAlgebraic (S.defField (S.grade (mkPointClassOver P))) (c j) := by
        rw [hcj]
        exact isAlgebraic_algebraMap _
      exact hT halg
    · rw [hm j]
      change _ = c j + (1 + residue (σ (γ j)) * c j) * c' j
      ring
  obtain ⟨Q₃, h₃, e₃⟩ := hS.2.2.2.2 t true P A hA1 (hind.comp Sum.inr Sum.inr_injective)
  refine ⟨fun j => residue (A j), fun j => ?_, hind, ?_⟩
  · show residue (A j) ∈ _
    rw [hm j]
    have hc1 : c j ∈ S.defField (S.grade (mkPointClassOver P)) ⊔
        IntermediateField.adjoin k (range c ∪ range c') :=
      (le_sup_right : _ ≤ S.defField (S.grade (mkPointClassOver P)) ⊔ _)
        (IntermediateField.subset_adjoin k _ (Or.inl ⟨j, rfl⟩))
    have hc2 : c' j ∈ S.defField (S.grade (mkPointClassOver P)) ⊔
        IntermediateField.adjoin k (range c ∪ range c') :=
      (le_sup_right : _ ≤ S.defField (S.grade (mkPointClassOver P)) ⊔ _)
        (IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩))
    have hγ2 : residue (σ (γ j)) ∈ S.defField (S.grade (mkPointClassOver P)) ⊔
        IntermediateField.adjoin k (range c ∪ range c') :=
      (le_sup_left : S.defField (S.grade (mkPointClassOver P)) ≤ _) (hγr j)
    exact add_mem (add_mem hc1 hc2) (mul_mem (mul_mem hγ2 hc1) hc2)
  -- After `σ⁻¹`, the three moves start at the inclusion of `K`.
  have hG : IsGaussTuple K (Sum.elim (fun i => σ.symm (HahnSeries.C (c i)))
      fun i => σ.symm (HahnSeries.C (c' i))) fun _ => 1 := by
    refine IsGaussTuple.of_comp (E := P.1.fieldRange) hσ (fun f hf => ?_) ?_
    · rw [hσP' f hf]
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
    · have hD : IntermediateField.adjoin k (residueFieldImage P.1) =
          S.defField (S.grade (mkPointClassOver P)) := by
        rw [← hS.2.1 P]
        exact IntermediateField.adjoin_self k _
      have hGC := isGaussTuple_C_of_algebraicIndependent P.1 (c := Sum.elim c c')
        (by rw [hD]; exact hcc')
      have e : (σ ∘ Sum.elim (fun i => σ.symm (HahnSeries.C (c i)))
          fun i => σ.symm (HahnSeries.C (c' i))) = fun i => HahnSeries.C (Sum.elim c c' i) := by
        funext i
        rcases i with i | i <;> simp
      rw [e]
      exact hGC
  have M₁ := moves_trans_of_isIsometric
    ((Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t) ha hL hK).1 h₁) hτ hτP
  have M₂ := moves_trans_of_isIsometric
    ((Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t) ha hL hK).1 h₂) hτ
    (Q₀ := fun x => σ.symm (Q₁.1 (ofAmbient K x))) fun _ _ => rfl
  have M₃ := moves_trans_of_isIsometric
    ((Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t) ha hL hK).1 h₃) hτ hτP
  have hτA : (fun i => σ.symm (A i)) = fun i => σ.symm (HahnSeries.C (c i)) +
      σ.symm (HahnSeries.C (c' i)) + γ i * σ.symm (HahnSeries.C (c i)) *
        σ.symm (HahnSeries.C (c' i)) := by
    funext i
    rw [hA i, map_add, map_add, map_mul, map_mul, RingEquiv.symm_apply_apply]
  rw [hτA] at M₃
  obtain ⟨ϑ, hϑ, hnear⟩ := hlaw _ _ hG _ _ _ M₁ M₂ M₃
  rw [e₁, e₂, e₃, eq_comm, mkPointClassOver_eq_iff]
  refine ⟨ϑ, hϑ, fun f => ?_⟩
  have hτ' : ∀ x, absVal (σ.symm x) = absVal x := hτ
  have hf := hnear f f.2
  simp only [ofAmbient_coe, ← map_sub, hτ'] at hf
  exact hf

end Singularity.Charts.Letter
