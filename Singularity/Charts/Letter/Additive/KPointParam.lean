/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.GenericParam
import Singularity.Charts.Letter.Additive.KPointSpecialize
import Singularity.Charts.Letter.Additive.SpecializeParam

/-!
# Moving a generic parametrization to a point over a subfield

Statement C, issue #1435 (R1 block B3.3). Let `(u, h)` be a word family with frame length `e` and
let `k` be an infinite field under `L`. Take families `α, β` of `e` tuples, all generic over `L`
together, and the parametrizations `h (α i) (P₀ i t) = valueWord h 1 β (Q₀ i t)` of
`GenericParam.lean`. Let `K` be the closure field of the entries of `α`. The entries `y` of `β`
are algebraically independent over `K`.

The coefficients of `P₀, Q₀`, the inverses of `u (β j)`, of the leading coefficients of `P₀ i`
and of the top determinant are fixed by every automorphism fixing the entries of `α` and `β`, so
each has a `p ^ j`-th power in `K (y)`. The specialization of `KPointSpecialize.lean` gives a
subring `R` holding them and a map `φ : R →+* κ` over `K` sending `y` to a point `a` over `k`.
Applying `φ` to the coefficients keeps the degrees, the degree bound and the determinant, since
the inverses lie in `R`, and keeps `u ≠ 0` at the tuples. The coefficients after `φ` have a
`p ^ j`-th power in `K`, so they lie in the closure of the entries of `α`. A parameter outside
the closure of `K` and `y` is a root of no nonzero polynomial over `R`, so
`IsWordFamily.param_specialize` moves each parametrization to the point `a`.

* `exists_kPoint_param`: a generic family `α`, a point `a` over `k` and parametrizations of
  `h (α i)` by the value word at `a`, with coefficients in the closure of the entries of `α`, the
  degree bound and an invertible top matrix.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w

section KPointParam

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] {N : ℕ}
  {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {u : MvPolynomial (Fin N) L}
  {h : (Fin N → κ) → κ → G} (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
  (hu : IsWordFamily L u h) {n : ℕ}
  (hF : HasBoundedSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n)
  (p : ℕ) [Fact p.Prime] [CharP κ p]
include hinf hu hF

/-- For a frame length `e` and an infinite field `k` under `L`, there are a family `α` of `e`
tuples generic over `L`, a point `a` over `k` at which `u` does not vanish, and parametrizations
`h (α i) (P i t) = valueWord h 1 a (Q i t)` with `P i ≠ 0`, coefficients in the closure of the
entries of `α`, every `Q i l` of degree at most the degree of `P i`, and an invertible matrix of
the coefficients of `Q i l` at the degree of `P i`. The hypotheses `he` and `hcons` are the second
and the third conjuncts of `exists_frameLength`. -/
theorem exists_kPoint_param (k : Type*) [Field k] [Infinite k] [Algebra k L] {e : ℕ}
    (he : ∀ β : Fin e → Fin N → κ, Words.IsGenericFamilyOver L ∅ β →
      dim (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
        (Subgroup.closure (range (valueWord h (fun _ => 1) β))) = e)
    (hcons : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      Words.IsGenericFamilyOver L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) →
      ∀ s, ∃ z, valueWord h (fun _ => 1) β z = h α s) :
    ∃ (α : Fin e → Fin N → κ) (a : Fin e → Fin N → k) (P : Fin e → κ[X])
      (Q : Fin e → Fin e → κ[X]),
      Words.IsGenericFamilyOver L ∅ α ∧
      (∀ j, (MvPolynomial.aeval fun i => algebraMap L κ (algebraMap k L (a j i))) u ≠ 0) ∧
      (∀ i, P i ≠ 0) ∧
      (∀ i, CoeffsMem ((AlgebraicIndependent.matroid L κ).closure (⋃ j, range (α j))) (P i)) ∧
      (∀ i l,
        CoeffsMem ((AlgebraicIndependent.matroid L κ).closure (⋃ j, range (α j))) (Q i l)) ∧
      (∀ i t, h (α i) (additivePolyEval p (P i) t) = valueWord h (fun _ => 1)
        (fun j i => algebraMap L κ (algebraMap k L (a j i)))
          fun l => additivePolyEval p (Q i l) t) ∧
      (∀ i l, (Q i l).natDegree ≤ (P i).natDegree) ∧
      (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  -- the generic double frame and its parametrizations
  obtain ⟨γ, hγ⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite finite_empty) (Fin e ⊕ Fin e) N
  set α : Fin e → Fin N → κ := fun i => γ (Sum.inl i)
  set β : Fin e → Fin N → κ := fun l => γ (Sum.inr l)
  have hαβ : Sum.elim α β = γ := funext fun x => by cases x <;> rfl
  obtain ⟨P₀, Q₀, hP₀, hP₀c, hQ₀c, hPQ₀, hd₀, hdet₀⟩ :=
    exists_param_det_ne_zero hinf hu hF p he hcons (α := α) (β := β) (by rw [hαβ]; exact hγ)
  set det₀ := (Matrix.of fun i l => (Q₀ i l).coeff (P₀ i).natDegree).det with hdet₀_def
  let y : Fin e × Fin N → κ := fun q => β q.1 q.2
  let a₀ : Fin e × Fin N → κ := fun q => α q.1 q.2
  have hs : Words.IsGenericTupleOver L ∅ (Sum.elim a₀ y) := by
    have := Words.IsGenericTupleOver.comp hγ
      (Sum.elim (fun q : Fin e × Fin N => (Sum.inl q.1, q.2))
        fun q : Fin e × Fin N => (Sum.inr q.1, q.2))
      (by rintro (⟨i, m⟩ | ⟨i, m⟩) (⟨j, m'⟩ | ⟨j, m'⟩) hij <;> simp_all)
    convert this using 1
    exact funext fun x => by rcases x with x | x <;> rfl
  have hA : (∅ : Set κ) ∪ range a₀ = ⋃ j, range (α j) := by ext; simp [a₀, Prod.exists]
  obtain ⟨hα, hy₀⟩ := Words.isGenericTupleOver_sumElim_iff.1 hs
  rw [hA, ← Words.isGenericTupleOver_closure_iff, ← coe_closureField (κ₀ := L)] at hy₀
  set K := closureField L (⋃ j, range (α j))
  have hKc : (K : Set κ) = (AlgebraicIndependent.matroid L κ).closure (⋃ j, range (α j)) :=
    coe_closureField _
  have hy : AlgebraicIndependent K y := (Words.isGenericTupleOver_intermediateField_iff K).1 hy₀
  -- the elements to keep, all fixed by the automorphisms fixing the entries of `α` and `β`
  let T : Finset κ := (Finset.univ.biUnion fun i => (P₀ i).coeffs) ∪
    (Finset.univ.biUnion fun i => Finset.univ.biUnion fun l => (Q₀ i l).coeffs) ∪
    (Finset.univ.image fun j => (MvPolynomial.aeval (β j) u)⁻¹) ∪
    (Finset.univ.image fun i => (P₀ i).leadingCoeff⁻¹) ∪ {det₀⁻¹}
  let S : Set κ := (⋃ j, range (α j)) ∪ range y
  have hrow : ∀ i, fixingSubgroup (κ ≃ₐ[L] κ) S ≤
      fixingSubgroup (κ ≃ₐ[L] κ) (range (α i) ∪ range fun q : Fin e × Fin N => β q.1 q.2) :=
    fun i => fixingSubgroup_antitone _ _
      (union_subset_union_left _ (subset_iUnion (fun j => range (α j)) i))
  have hPfix : ∀ i m, ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, τ ((P₀ i).coeff m) = (P₀ i).coeff m :=
    fun i m τ hτ => (IntermediateField.mem_fixedField_iff _ _).1 (hP₀c i m) τ (hrow i hτ)
  have hQfix : ∀ i l m, ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S,
      τ ((Q₀ i l).coeff m) = (Q₀ i l).coeff m :=
    fun i l m τ hτ => (IntermediateField.mem_fixedField_iff _ _).1 (hQ₀c i l m) τ (hrow i hτ)
  have hfix : ∀ c ∈ T, ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, τ c = c := by
    intro c hc τ hτ
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_singleton, mem_coeffs_iff] at hc
    rcases hc with ((((⟨i, m, -, rfl⟩ | ⟨i, l, m, -, rfl⟩) | ⟨j, rfl⟩) | ⟨i, rfl⟩) | rfl)
    · exact hPfix i m τ hτ
    · exact hQfix i l m τ hτ
    · rw [map_inv₀]
      congr 1
      have := MvPolynomial.comp_aeval_apply (f := β j) (τ : κ →ₐ[L] κ) u
      simp only [AlgEquiv.coe_toAlgHom] at this
      rw [this]
      refine congrArg (fun f => MvPolynomial.aeval f u) (funext fun m => ?_)
      exact (mem_fixingSubgroup_iff _).1 hτ _ (Or.inr ⟨(j, m), rfl⟩)
    · rw [map_inv₀]
      exact congrArg _ (hPfix i (P₀ i).natDegree τ hτ)
    · rw [map_inv₀]
      congr 1
      rw [hdet₀_def, AlgEquiv.map_det]
      congr 1
      ext i l
      simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      exact hQfix i l _ τ hτ
  -- each has a `p ^ j`-th power in `K (y)`
  have : ExpChar L p := (algebraMap L κ).expChar (algebraMap L κ).injective p
  have hadj : IntermediateField.adjoin L S ≤
      (IntermediateField.adjoin K (range y)).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff, IntermediateField.coe_restrictScalars]
    refine union_subset (fun z hz => ?_) (IntermediateField.subset_adjoin K _)
    have hzK : z ∈ (K : Set κ) := by
      rw [hKc]
      exact (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _) hz
    exact (IntermediateField.adjoin K (range y)).algebraMap_mem ⟨z, hzK⟩
  have hx : ∀ c : T, ∃ j, (c : κ) ^ p ^ j ∈ IntermediateField.adjoin K (range y) := by
    rintro ⟨c, hc⟩
    obtain ⟨j, hj⟩ := exists_pow_mem_adjoin_of_forall_fixingSubgroup p (hfix c hc)
    exact ⟨j, hadj hj⟩
  -- the specialization
  let : Algebra k K := ((algebraMap L K).comp (algebraMap k L)).toAlgebra
  have hkK : ∀ c : k, algebraMap K κ (algebraMap k K c) = algebraMap L κ (algebraMap k L c) :=
    fun c => (IsScalarTower.algebraMap_apply L K κ _).symm
  obtain ⟨R, φ, a', hKR, hyR, hxR, hR4, hφK⟩ :=
    exists_subring_specialization (k := k) (K := K) p y hy (fun c : T => (c : κ)) hx
  have hLR : ∀ c : L, algebraMap L κ c ∈ R := fun c => by
    have := (hKR (algebraMap L K c)).1
    rwa [← IsScalarTower.algebraMap_apply L K κ c] at this
  let lam : L →+* R := (algebraMap L κ).codRestrict R hLR
  have hψ : R.subtype.comp lam = algebraMap L κ := RingHom.ext fun _ => rfl
  have hφ : φ.comp lam = algebraMap L κ := by
    ext c
    obtain ⟨hc, hc'⟩ := hKR (algebraMap L K c)
    have e1 : lam c = ⟨_, hc⟩ := Subtype.ext (IsScalarTower.algebraMap_apply L K κ c)
    rw [RingHom.comp_apply, e1, hc', ← IsScalarTower.algebraMap_apply L K κ c]
  have hαR : ∀ j m, ∃ hz : α j m ∈ R, φ ⟨_, hz⟩ = α j m := fun j m => by
    have hz : α j m ∈ (K : Set κ) := by
      rw [hKc]
      exact (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _)
        (mem_iUnion.2 ⟨j, m, rfl⟩)
    exact hKR ⟨_, hz⟩
  let aR : Fin e → Fin N → R := fun j m => ⟨α j m, (hαR j m).1⟩
  let bR : Fin e → Fin N → R := fun l m => ⟨β l m, (hyR (l, m)).1⟩
  let a : Fin e → Fin N → k := fun j m => a' (j, m)
  have hφa : ∀ j, φ ∘ aR j = α j := fun j => funext fun m => (hαR j m).2
  have hφb : ∀ l, φ ∘ bR l = fun m => algebraMap L κ (algebraMap k L (a l m)) :=
    fun l => funext fun m => (hyR (l, m)).2.trans (hkK _)
  -- the kept elements lie in `R`
  have hTR : ∀ c ∈ T, c ∈ R := fun c hc => hxR ⟨c, hc⟩
  have hPsub : ∀ i, ((P₀ i).coeffs : Set κ) ⊆ R := fun i c hc => hTR c (by
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hc⟩))))
  have hQsub : ∀ i l, ((Q₀ i l).coeffs : Set κ) ⊆ R := fun i l c hc => hTR c (by
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, l, hc⟩))))
  have huinv : ∀ j, (MvPolynomial.aeval (β j) u)⁻¹ ∈ R := fun j => hTR _ (by
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hPinv : ∀ i, (P₀ i).leadingCoeff⁻¹ ∈ R := fun i => hTR _ (by
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, rfl⟩))
  have hdetinv : det₀⁻¹ ∈ R := hTR _ (by simp [T])
  let Pl : Fin e → R[X] := fun i => (P₀ i).toSubring R (hPsub i)
  let Ql : Fin e → Fin e → R[X] := fun i l => (Q₀ i l).toSubring R (hQsub i l)
  have hPl : ∀ i m, ((Pl i).coeff m : κ) = (P₀ i).coeff m := fun i m => coeff_toSubring _ _ _
  have hQl : ∀ i l m, ((Ql i l).coeff m : κ) = (Q₀ i l).coeff m :=
    fun i l m => coeff_toSubring _ _ _
  -- an element of `R` with its inverse in `R` stays nonzero under `φ`
  have hunit : ∀ r : R, (r : κ) ≠ 0 → (r : κ)⁻¹ ∈ R → φ r ≠ 0 := by
    intro r hr hinv h0
    have e1 : r * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hr)
    have := congrArg φ e1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hPlead : ∀ i, φ ((Pl i).coeff (P₀ i).natDegree) ≠ 0 := fun i =>
    hunit _ (by rw [hPl]; exact leadingCoeff_ne_zero.2 (hP₀ i)) (by rw [hPl]; exact hPinv i)
  have hPdeg : ∀ i, ((Pl i).map φ).natDegree = (P₀ i).natDegree := fun i =>
    le_antisymm (natDegree_map_le.trans (natDegree_toSubring _ _ _).le)
      (le_natDegree_of_ne_zero (by rw [coeff_map]; exact hPlead i))
  have hua : ∀ j, (MvPolynomial.aeval fun m => algebraMap L κ (algebraMap k L (a j m))) u ≠ 0 := by
    intro j
    have e1 : φ (MvPolynomial.eval₂ lam (bR j) u) =
        MvPolynomial.aeval (fun m => algebraMap L κ (algebraMap k L (a j m))) u := by
      rw [MvPolynomial.eval₂_comp_left, hφ, hφb]
      rfl
    have e2 : ((MvPolynomial.eval₂ lam (bR j) u : R) : κ) = MvPolynomial.aeval (β j) u := by
      have := MvPolynomial.eval₂_comp_left R.subtype lam (bR j) u
      rw [hψ] at this
      exact this
    have h1 : ((MvPolynomial.eval₂ lam (bR j) u : R) : κ) ≠ 0 := by
      rw [e2]
      exact aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hγ.apply (Sum.inr j))
    have h2 : ((MvPolynomial.eval₂ lam (bR j) u : R) : κ)⁻¹ ∈ R := by
      rw [e2]
      exact huinv j
    rw [← e1]
    exact hunit _ h1 h2
  -- a parameter that is a root of no nonzero polynomial over `R`
  let B := (AlgebraicIndependent.matroid L κ).closure ((K : Set κ) ∪ range y)
  have hBfin : (AlgebraicIndependent.matroid L κ).IsRkFinite B := by
    refine Matroid.IsRkFinite.closure (Matroid.IsRkFinite.union ?_
      ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range y)))
    rw [hKc]
    exact Matroid.IsRkFinite.closure ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
      (finite_iUnion fun j => finite_range (α j)))
  obtain ⟨t, ht⟩ : ∃ t, t ∉ B := by
    by_contra! hall
    exact hinf (hBfin.subset fun z _ => hall z)
  have hRB : (R : Set κ) ⊆ B := by
    intro r hr
    obtain ⟨j, hj⟩ := hR4 ⟨r, hr⟩
    have h1 : r ^ p ^ j ∈ IntermediateField.adjoin L ((K : Set κ) ∪ range y) := by
      rw [← IntermediateField.restrictScalars_adjoin]
      exact hj
    have h2 := mem_closure_algebraicMatroid_iff.1 (Words.coe_adjoin_subset_closure _ h1)
    exact mem_closure_algebraicMatroid_iff.2 (h2.of_pow (pow_pos hp j))
  have ht' : ∀ g : R[X], g.eval₂ R.subtype t = 0 → g = 0 :=
    eval₂_subtype_eq_zero_of_notMem ((AlgebraicIndependent.matroid L κ).isFlat_closure _) hRB ht
  have hcl : ∀ r : R, φ r ∈ (AlgebraicIndependent.matroid L κ).closure (⋃ j, range (α j)) :=
    fun r => by
      obtain ⟨j, hj⟩ := hφK r
      rw [show range (algebraMap K κ) = _ from range_algebraMap_closureField _] at hj
      exact mem_closure_algebraicMatroid_iff.2
        ((mem_closure_algebraicMatroid_iff.1 hj).of_pow (pow_pos hp j))
  refine ⟨α, a, fun i => (Pl i).map φ, fun i l => (Ql i l).map φ, hα, hua, fun i h0 => ?_,
    fun i m => ?_, fun i l m => ?_, fun i t' => ?_, fun i l => ?_, ?_⟩
  · exact hPlead i (by rw [← coeff_map, show (Pl i).map φ = 0 from h0, coeff_zero])
  · rw [coeff_map]
    exact hcl _
  · rw [coeff_map]
    exact hcl _
  · have key := hu.param_specialize p lam hψ hφ ht' (aR i) bR (Pl i) (Ql i)
      (aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hγ.apply (Sum.inl i)))
      (fun l => aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hγ.apply (Sum.inr l)))
      (by rw [hφa]; exact aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hγ.apply (Sum.inl i)))
      (fun l => by rw [hφb]; exact hua l)
      (by simp only [Pl, Ql, map_toSubring]; exact hPQ₀ i t) t'
    simp only [hφa, hφb] at key
    exact key
  · show ((Ql i l).map φ).natDegree ≤ ((Pl i).map φ).natDegree
    rw [hPdeg]
    exact natDegree_map_le.trans ((natDegree_toSubring _ _ _).le.trans (hd₀ i l))
  · have e1 : (Matrix.of fun i l => ((Ql i l).map φ).coeff ((Pl i).map φ).natDegree) =
        φ.mapMatrix (Matrix.of fun i l => (Ql i l).coeff (P₀ i).natDegree) := by
      ext i l
      simp [hPdeg, coeff_map]
    have e2 : ((Matrix.of fun i l => (Ql i l).coeff (P₀ i).natDegree).det : κ) = det₀ := by
      have := R.subtype.map_det (Matrix.of fun i l => (Ql i l).coeff (P₀ i).natDegree)
      rw [Subring.coe_subtype] at this
      rw [this, hdet₀_def]
      congr 1
      ext i l
      simp [hQl]
    show (Matrix.of fun i l => ((Ql i l).map φ).coeff ((Pl i).map φ).natDegree).det ≠ 0
    rw [e1, ← RingHom.map_det]
    exact hunit _ (by rw [e2]; exact hdet₀) (by rw [e2]; exact hdetinv)

end KPointParam

end Singularity.Charts.Letter
