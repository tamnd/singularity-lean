/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.CoverParam
import Singularity.Charts.Letter.Additive.GenericRange
import Singularity.Charts.Letter.Additive.ParamCompare

/-!
# A parametrization with an invertible top matrix at a generic double frame

Statement C, issue #1435 (R1 block B3.3). Let `(u, h)` be a word family with frame length `e`,
and let `α, β` be families of `e` tuples such that all `2e` tuples together are generic over `L`.
Write `Θ_β z = valueWord h 1 β z`.

For each `i`, the map `h (α i)` is additive with values in the range of `Θ_β`, and both commute
with the automorphisms `σ` fixing `S = range (α i) ∪ range β`, which keep `S` and so the field fixed
by them. The kernel of `Θ_β` lies in the closure of the entries of `β`, so the parametrization of
`CoverParam.lean` gives `h (α i) (P i t) = Θ_β (Q i t)` with `P i ≠ 0` and all coefficients in
that fixed field.

Degree bound. Let `Q i l ≠ 0`, and let `τ` be an automorphism swapping `α i` and `β l` and fixing
the other `β l'`. Applying `τ` and writing `s = τ t` gives
`h (β l) (P^τ s) = h (α i) (Q_l^τ s) * Θ_β (z')`, where `z'` is `Q^τ s` with coordinate `l` set to
`0`. So `h (α i)` has the second parametrization `P₂ = (Q i l)^τ`, `Q₂ l = (P i)^τ` and
`Q₂ l' = -(Q i l')^τ` for `l' ≠ l`. Comparing the two parametrizations by `ParamCompare.lean`
gives `deg Q i l + deg U = deg P i + deg U'` and `deg P i + deg U = deg Q i l + deg U'`, so
`deg Q i l = deg P i`.

With the roles of `α` and `β` swapped, `det_topMatrix_ne_zero` shows that the matrix of the
coefficients of `Q i l` at the degree of `P i` is invertible.

* `exists_param_det_ne_zero`: the parametrization, the degree bound and the invertible matrix.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

section Helpers

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] {N : ℕ}

private theorem isGenericFamilyOver_comp {J J' : Type*} {B : Set κ} {α : J → Fin N → κ}
    (hα : Words.IsGenericFamilyOver L B α) (f : J' → J) (hf : Function.Injective f) :
    Words.IsGenericFamilyOver L B (α ∘ f) := by
  have := Words.IsGenericTupleOver.comp hα (fun x : J' × Fin N => (f x.1, x.2))
    fun x y e => Prod.ext (hf (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
  exact this

variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {u : MvPolynomial (Fin N) L}
  {h : (Fin N → κ) → κ → G} (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
  (hu : IsWordFamily L u h)
include hinf hu

private theorem map_zero_of_aeval {α : Fin N → κ} (hα : MvPolynomial.aeval α u ≠ 0) :
    h α 0 = 1 :=
  mul_eq_left.1 (show h α 0 * h α 0 = h α 0 by
    rw [← hu.map_add_of_aeval_ne_zero hinf hα 0 0, add_zero])

/-- The value word at a family where `u` does not vanish is additive. -/
theorem valueWord_add_of_aeval {m : ℕ} {β : Fin m → Fin N → κ}
    (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) (s t : Fin m → κ) :
    valueWord h (fun _ => 1) β (s + t) =
      valueWord h (fun _ => 1) β s * valueWord h (fun _ => 1) β t :=
  valueWord_one_add (fun j => hu.map_add_of_aeval_ne_zero hinf (hβ j))
    (fun i j => hu.commute_of_aeval_ne_zero hinf (hβ i) (hβ j)) s t

/-- Value words at two families that differ only at `l` differ by the factor at `l`. -/
private theorem valueWord_update {m : ℕ} {β β' : Fin m → Fin N → κ}
    (hβ : ∀ j, MvPolynomial.aeval (β j) u ≠ 0) (hβ' : ∀ j, MvPolynomial.aeval (β' j) u ≠ 0)
    {l : Fin m} (heq : ∀ j, j ≠ l → β' j = β j) {γ : Fin N → κ} (hl : β' l = γ) (z : Fin m → κ) :
    valueWord h (fun _ => 1) β' z =
      h γ (z l) * valueWord h (fun _ => 1) β (Function.update z l 0) := by
  have hz : z = Pi.single l (z l) + Function.update z l 0 := by
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [hj]
  conv_lhs => rw [hz]
  rw [valueWord_add_of_aeval hinf hu hβ',
    valueWord_one_single (fun j => map_zero_of_aeval hinf hu (hβ' j))]
  rw [hl]
  congr 1
  simp only [valueWord]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  by_cases hj : j = l
  · rw [hj]
    simp [map_zero_of_aeval hinf hu (hβ' l), map_zero_of_aeval hinf hu (hβ l)]
  · rw [heq j hj]

end Helpers

section GenericParam

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] {N : ℕ}
  {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {u : MvPolynomial (Fin N) L}
  {h : (Fin N → κ) → κ → G} (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
  (hu : IsWordFamily L u h) {n : ℕ}
  (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n)
  (p : ℕ) [Fact p.Prime] {e : ℕ}
  (he : ∀ β : Fin e → Fin N → κ, Words.IsGenericFamilyOver L ∅ β →
    dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (Subgroup.closure (range (valueWord h (fun _ => 1) β))) = e)
include hinf hu hF he

private theorem eq_zero_of_valueWord {β : Fin e → Fin N → κ} (hβ : Words.IsGenericFamilyOver L ∅ β)
    (R : Fin e → κ[X])
    (hR : ∀ t, valueWord h (fun _ => 1) β (fun l => additivePolyEval p (R l) t) = 1) : R = 0 :=
  eq_zero_of_forall_eq_one_of_mem_closure p hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
      (finite_range fun q : Fin e × Fin N => β q.1 q.2)) (fun _ hz l =>
      mem_closure_of_valueWord_eq_one hinf hu hF
        (fun j => aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hβ.apply j)) (he β hβ).ge hz l) hR

variable [CharP κ p]
  (hcons : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
    Words.IsGenericFamilyOver L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) →
    ∀ s, ∃ z, valueWord h (fun _ => 1) β z = h α s)
include hcons

private theorem exists_param_aux {γ : Fin N → κ} {β : Fin e → Fin N → κ}
    (hγβ : Words.IsGenericFamilyOver L ∅ (Fin.cons γ β : Fin (e + 1) → Fin N → κ)) :
    ∃ (P : κ[X]) (Q : Fin e → κ[X]), P ≠ 0 ∧
      CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ)
        (range γ ∪ range fun q : Fin e × Fin N => β q.1 q.2)) : Set κ) P ∧
      (∀ l, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ)
        (range γ ∪ range fun q : Fin e × Fin N => β q.1 q.2)) : Set κ) (Q l)) ∧
      (∀ t, h γ (additivePolyEval p P t) =
        valueWord h (fun _ => 1) β fun l => additivePolyEval p (Q l) t) ∧
      ∀ l, (Q l).natDegree ≤ P.natDegree := by
  have hβ : Words.IsGenericFamilyOver L ∅ β := by
    simpa using (Words.isGenericFamilyOver_succ_iff.1 hγβ).2.mono (empty_subset _)
  have hγ : MvPolynomial.aeval γ u ≠ 0 := by
    simpa using aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hγβ.apply 0)
  have hβu : ∀ j, MvPolynomial.aeval (β j) u ≠ 0 := fun j =>
    aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hβ.apply j)
  have hfix : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ)
      (range γ ∪ range fun q : Fin e × Fin N => β q.1 q.2),
      ∀ y ∈ range γ ∪ range fun q : Fin e × Fin N => β q.1 q.2, σ y = y :=
    fun σ hσ y hy => (mem_fixingSubgroup_iff _).1 hσ y hy
  obtain ⟨P, Q, hP, hPc, hQc, hPQ⟩ := exists_param_of_equivariant hinf p
    (Θ := valueWord h (fun _ => 1) β) (f := h γ) (valueWord_add_of_aeval hinf hu hβu)
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
      ((finite_range γ).union (finite_range fun q : Fin e × Fin N => β q.1 q.2)))
    (fun σ hσ z => by
      rw [hu.smul_valueWord σ _ β hβu z]
      congr 1
      exact funext fun j => funext fun i => hfix σ hσ _ (Or.inr ⟨(j, i), rfl⟩))
    (fun z hz l => (AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right
      (mem_closure_of_valueWord_eq_one hinf hu hF hβu (he β hβ).ge hz l))
    (hu.map_add_of_aeval_ne_zero hinf hγ)
    (fun σ hσ s => by
      rw [hu.smul_eq σ γ s hγ]
      congr 1
      exact funext fun i => hfix σ hσ _ (Or.inl ⟨i, rfl⟩))
    (hcons γ β hγβ)
  refine ⟨P, Q, hP, hPc, hQc, hPQ, fun l => ?_⟩
  by_cases hQ : Q l = 0
  · rw [hQ, natDegree_zero]
    exact Nat.zero_le _
  obtain ⟨τ, -, hτ⟩ := hγβ.exists_algEquiv_map_eq
    (isGenericFamilyOver_comp hγβ _ (Equiv.swap 0 l.succ).injective)
  have hτγ : ∀ k, τ (γ k) = β l k := fun k => by simpa using hτ 0 k
  have hτl : ∀ k, τ (β l k) = γ k := fun k => by simpa using hτ l.succ k
  have hτj : ∀ j, j ≠ l → (fun k => τ (β j k)) = β j := fun j hj => funext fun k => by
    simpa [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) ((Fin.succ_injective _).ne hj)]
      using hτ j.succ k
  have hβ'u : ∀ j, MvPolynomial.aeval (fun k => τ (β j k)) u ≠ 0 := fun j => by
    by_cases hj : j = l
    · rw [hj, show (fun k => τ (β l k)) = γ from funext hτl]
      exact hγ
    · rw [hτj j hj]
      exact hβu j
  have hmap : ∀ (a : κ[X]) x, additivePolyEval p (a.map (τ : κ →+* κ)) (τ x) =
      τ (additivePolyEval p a x) := fun a x => additivePolyEval_map p (τ : κ →+* κ) a x
  have e1 : ∀ s, h (β l) (additivePolyEval p (P.map (τ : κ →+* κ)) s) =
      h γ (additivePolyEval p ((Q l).map (τ : κ →+* κ)) s) * valueWord h (fun _ => 1) β
        (Function.update (fun j => additivePolyEval p ((Q j).map (τ : κ →+* κ)) s) l 0) :=
    fun s => by
      obtain ⟨t, rfl⟩ := τ.surjective s
      have := congrArg (τ • ·) (hPQ t)
      simp only [hu.smul_eq τ γ _ hγ, hu.smul_valueWord τ (fun _ => 1) β hβu, ← hmap] at this
      rw [show (fun i => τ (γ i)) = β l from funext hτγ] at this
      rw [this, valueWord_update hinf hu hβu hβ'u hτj (funext hτl)]
  have e2 : ∀ s, h γ (additivePolyEval p ((Q l).map (τ : κ →+* κ)) s) =
      valueWord h (fun _ => 1) β fun j => additivePolyEval p
        (if j = l then P.map (τ : κ →+* κ) else -(Q j).map (τ : κ →+* κ)) s := fun s => by
    refine mul_right_cancel (b := valueWord h (fun _ => 1) β
      (Function.update (fun j => additivePolyEval p ((Q j).map (τ : κ →+* κ)) s) l 0)) ?_
    rw [← e1, ← valueWord_add_of_aeval hinf hu hβu,
      ← valueWord_one_single (fun j => map_zero_of_aeval hinf hu (hβu j))]
    congr 1
    funext j
    by_cases hj : j = l
    · rw [hj]
      simp
    · simp [hj, additivePolyEval_neg_left]
  have hP₂ : (Q l).map (τ : κ →+* κ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (τ : κ →+* κ).injective).2 hQ
  have hP₃ : P.map (τ : κ →+* κ) ≠ 0 := (Polynomial.map_ne_zero_iff (τ : κ →+* κ).injective).2 hP
  obtain ⟨U, U', hU, hU', eP, eQ⟩ := exists_additiveComp_eq_of_param p
    (valueWord_add_of_aeval hinf hu hβu) (eq_zero_of_valueWord hinf hu hF p he hβ) hP hP₂ hPQ e2
  have eQl := eQ l
  rw [ite_eq_left rfl] at eQl
  have d1 := natDegree_additiveComp p hP hU
  have d2 := natDegree_additiveComp p hP₂ hU'
  have d3 := natDegree_additiveComp p hQ hU
  have d4 := natDegree_additiveComp p hP₃ hU'
  rw [eP] at d1
  rw [eQl] at d3
  rw [natDegree_map_eq_of_injective (τ : κ →+* κ).injective] at d2 d4
  omega

/-- At a family `α, β` of `2e` tuples generic over `L`, with `e` the frame length, each `h (α i)`
has a parametrization `h (α i) (P i t) = valueWord h 1 β (Q i t)` with `P i ≠ 0`, coefficients in
the field fixed by the automorphisms fixing the entries of `α i` and `β`, every `Q i l` of degree at
most the degree of `P i`, and an invertible matrix of the coefficients of `Q i l` at the degree of
`P i`. The hypotheses `he` and `hcons` are the second and the third conjuncts of
`exists_frameLength`. -/
theorem exists_param_det_ne_zero {α β : Fin e → Fin N → κ}
    (hαβ : Words.IsGenericFamilyOver L ∅ (Sum.elim α β : Fin e ⊕ Fin e → Fin N → κ)) :
    ∃ (P : Fin e → κ[X]) (Q : Fin e → Fin e → κ[X]),
      (∀ i, P i ≠ 0) ∧
      (∀ i, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ)
        (range (α i) ∪ range fun q : Fin e × Fin N => β q.1 q.2)) : Set κ) (P i)) ∧
      (∀ i l, CoeffsMem (IntermediateField.fixedField (fixingSubgroup (κ ≃ₐ[L] κ)
        (range (α i) ∪ range fun q : Fin e × Fin N => β q.1 q.2)) : Set κ) (Q i l)) ∧
      (∀ i t, h (α i) (additivePolyEval p (P i) t) =
        valueWord h (fun _ => 1) β fun l => additivePolyEval p (Q i l) t) ∧
      (∀ i l, (Q i l).natDegree ≤ (P i).natDegree) ∧
      (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0 := by
  have hα : Words.IsGenericFamilyOver L ∅ α := by
    have := isGenericFamilyOver_comp hαβ Sum.inl Sum.inl_injective
    exact this
  have hβ : Words.IsGenericFamilyOver L ∅ β := by
    have := isGenericFamilyOver_comp hαβ Sum.inr Sum.inr_injective
    exact this
  have hc : ∀ (γ : Fin N → κ) (δ : Fin e → Fin N → κ) (x : Fin e ⊕ Fin e)
      (g : Fin e → Fin e ⊕ Fin e), Function.Injective g → x ∉ range g →
      Sum.elim α β x = γ → (∀ j, Sum.elim α β (g j) = δ j) →
      Words.IsGenericFamilyOver L ∅ (Fin.cons γ δ : Fin (e + 1) → Fin N → κ) :=
    fun γ δ x g hg hx hγ hδ => by
      have := isGenericFamilyOver_comp hαβ (Fin.cons x g : Fin (e + 1) → Fin e ⊕ Fin e)
        (Fin.cons_injective_iff.2 ⟨hx, hg⟩)
      convert this using 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [hγ, hδ]
  choose P Q hP hPc hQc hPQ hd using fun i => exists_param_aux hinf hu hF p he hcons
    (hc (α i) β (Sum.inl i) Sum.inr Sum.inr_injective (by simp) rfl fun _ => rfl)
  choose P' Q' hP' _h1 _h2 hPQ' hd' using fun l => exists_param_aux hinf hu hF p he hcons
    (hc (β l) α (Sum.inr l) Sum.inl Sum.inl_injective (by simp) rfl fun _ => rfl)
  have hαu : ∀ j, MvPolynomial.aeval (α j) u ≠ 0 := fun j =>
    aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hα.apply j)
  have hβu : ∀ j, MvPolynomial.aeval (β j) u ≠ 0 := fun j =>
    aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hβ.apply j)
  exact ⟨P, Q, hP, hPc, hQc, hPQ, hd, det_topMatrix_ne_zero p
    (Θa := valueWord h (fun _ => 1) α) (Θb := valueWord h (fun _ => 1) β)
    (fa := fun i => h (α i)) (fb := fun l => h (β l))
    (valueWord_add_of_aeval hinf hu hαu) (valueWord_add_of_aeval hinf hu hβu)
    (eq_zero_of_valueWord hinf hu hF p he hβ)
    (valueWord_one_single fun j => map_zero_of_aeval hinf hu (hαu j))
    (valueWord_one_single fun j => map_zero_of_aeval hinf hu (hβu j)) hP hP' hPQ hPQ' hd hd'⟩

end GenericParam

end Singularity.Charts.Letter
