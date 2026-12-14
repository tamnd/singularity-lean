/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Monomialization.PBasis.MacLaneInfinite
import Singularity.Monomialization.PBasis.FrobeniusPower

/-!
# The count of the `p`-degree for infinite `p`-bases

Theorem 3.2.4(a) of Volume 10 of the handbook for a `p`-basis of `k` of any cardinality. Let `x_1, ..., x_d` be algebraically independent over `k`, and let `K` be separable algebraic over `k(x_1, ..., x_d)`. If `B` is a `p`-basis of `k`, then `B ∪ {x_1, ..., x_d}` is a `p`-basis of `K`, so `pdeg K = d + pdeg k`. The book states this for `K = k(x_1, ..., x_d)`. The case of a finite `B` is `Singularity.isPBasis_union_of_algebraicIndependent`.

The proof follows the finite case. The image of `B` stays `p`-independent in `K` by the criterion of Mac Lane, the set `{x_i}` is `p`-independent over `k K^p`, and the image of `B` lies in `k K^p`. So each finite subset of the union is `p`-independent, by adding the `x_i` one at a time. The union generates `K` over `K^p`, since `K^p(B)` contains `k`.

* `Singularity.mem_adjoin_pSubring_of_subset`: if `S ⊆ k K^p ∪ S'`, then `K^p(S) ⊆ (k K^p)(S')`.
* `Singularity.IsPIndependent.union_of_subset_pSubring`: a finite `p`-independent set inside `k K^p`, together with a finite set that is `p`-independent over `k`, is `p`-independent.
* `Singularity.isPBasisSet_union_of_algebraicIndependent`: Theorem 3.2.4(a).
* `Singularity.pDegree_eq_card_add_of_algebraicIndependent`: `pdeg K = d + pdeg k` in `ℕ∞`, for any field `k` of characteristic `p`.
-/

open Module Cardinal Singularity.Algebra Singularity.Algebra.MacLaneCriterion

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- If `S ⊆ k K^p ∪ S'`, then each element of `K^p(S)` lies in `(k K^p)(S')`. -/
theorem mem_adjoin_pSubring_of_subset {S S' : Set K}
    (hS : S ⊆ (pSubring (K := K) k p : Set K) ∪ S') {x : K}
    (hx : x ∈ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) S) :
    x ∈ IntermediateField.adjoin (pSubring (K := K) k p) S' := by
  rw [← IntermediateField.mem_toSubalgebra, adjoin_toSubalgebra_pSubring] at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hS hx with h | h
    · exact Subalgebra.algebraMap_mem _ (⟨x, h⟩ : pSubring (K := K) k p)
    · exact Algebra.subset_adjoin h
  | algebraMap r =>
    refine Subalgebra.algebraMap_mem _ (⟨r, ?_⟩ : pSubring (K := K) k p)
    obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := K)) (r : K)).mp r.2
    rw [← ha, frobenius_def]
    exact pow_mem_pSubring a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- Let `I` be a finite `p`-independent set inside `k K^p`, and let `J` be a finite set that is `p`-independent over `k`. Then `I ∪ J` is `p`-independent. Each `e ∈ J` stays outside `K^p(I ∪ J')` for `J' ⊆ J ∖ {e}`, since this field lies in `(k K^p)(J ∖ {e})`. -/
theorem IsPIndependent.union_of_subset_pSubring [DecidableEq K] {I J : Finset K}
    (hI : IsPIndependent (⊥ : Subfield K) p I) (hIk : (I : Set K) ⊆ pSubring (K := K) k p)
    (hJ : IsPIndependent k p J) : IsPIndependent (⊥ : Subfield K) p (I ∪ J) := by
  rw [isPIndependent_iff] at hJ
  suffices h : ∀ J' ⊆ J, IsPIndependent (⊥ : Subfield K) p (I ∪ J') from h J subset_rfl
  intro J'
  induction J' using Finset.induction_on with
  | empty => intro _; simpa using hI
  | @insert e J' he ih =>
    intro hsub
    rw [Finset.union_insert]
    refine isPIndependent_insert (ih ((Finset.subset_insert e J').trans hsub)) fun hmem => ?_
    refine hJ e (hsub (Finset.mem_insert_self e J')) ?_
    have hJ' : J' ⊆ J.erase e := fun x hx => Finset.mem_erase.mpr
      ⟨fun h => he (h ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
    refine IntermediateField.adjoin.mono _ _ _ (Finset.coe_subset.mpr hJ')
      (mem_adjoin_pSubring_of_subset ?_ hmem)
    rw [Finset.coe_union]
    exact Set.union_subset_union_left _ hIk

variable [CharP k p]

/-- Theorem 3.2.4(a) for a `p`-basis `B` of `k` of any cardinality: let `t_1, ..., t_d` be algebraically independent over `k`, and let `K` be separable algebraic over `k(t_1, ..., t_d)`. Then the images of `B` and the `t_i` are disjoint, and their union is a `p`-basis of `K`. -/
theorem isPBasisSet_union_of_algebraicIndependent {σ : Type*} [Fintype σ] {t : σ → K}
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] {B : Set k}
    (hB : IsPBasisSet (⊥ : Subfield k) p B) :
    IsPBasisSet (⊥ : Subfield K) p (algebraMap k K '' B ∪ Set.range t) ∧
      Disjoint (algebraMap k K '' B) (Set.range t) := by
  classical
  have hD : PreservesPIndep p k K :=
    PreservesPIndep.trans (E := IntermediateField.adjoin k (Set.range t))
      (preservesPIndep_adjoin ht.to_subtype_range)
      (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance)
  have hB' := IsPIndependentSet.image_of_preservesPIndep hD hB.1
  have hT := isPBasis_of_algebraicIndependent (p := p) ht
  have hBk : algebraMap k K '' B ⊆ pSubring (K := K) k p := by
    rintro _ ⟨b, -, rfl⟩
    exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
  -- `k K^p` lies in `K^p[B ∪ T]`
  have hk : ∀ y ∈ pSubring (K := K) k p, y ∈ Algebra.adjoin
      (pSubring (K := K) (⊥ : Subfield K) p) (algebraMap k K '' B ∪ Set.range t) := by
    intro y hy
    refine (Subring.closure_le (t := (Algebra.adjoin (pSubring (K := K) (⊥ : Subfield K) p)
      (algebraMap k K '' B ∪ Set.range t)).toSubring)).mpr ?_ hy
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · have hc : c ∈ IntermediateField.adjoin (pSubring (K := k) (⊥ : Subfield k) p) B := by
        rw [hB.2]; exact IntermediateField.mem_top
      rw [← IntermediateField.mem_toSubalgebra, adjoin_toSubalgebra_pSubring] at hc
      show algebraMap k K c ∈ Algebra.adjoin (pSubring (K := K) (⊥ : Subfield K) p)
        (algebraMap k K '' B ∪ Set.range t)
      induction hc using Algebra.adjoin_induction with
      | mem c hc => exact Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)
      | algebraMap r =>
        refine Subalgebra.algebraMap_mem _
          (⟨algebraMap k K (r : k), ?_⟩ : pSubring (K := K) (⊥ : Subfield K) p)
        obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := k)) (r : k)).mp r.2
        rw [← ha, frobenius_def, map_pow]
        exact pow_mem_pSubring _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    · exact Subalgebra.algebraMap_mem _
        (⟨a ^ p, pow_mem_pSubring a⟩ : pSubring (K := K) (⊥ : Subfield K) p)
  refine ⟨⟨fun F hF => ?_, ?_⟩, ?_⟩
  · -- each finite subset of the union is `p`-independent
    have hI : ((F.filter (· ∈ algebraMap k K '' B) : Finset K) : Set K) ⊆ algebraMap k K '' B :=
      fun x hx => (Finset.mem_filter.mp hx).2
    refine isPIndependent_of_subset
      (IsPIndependent.union_of_subset_pSubring (hB' _ hI) (hI.trans hBk) hT.1) fun x hx => ?_
    rcases hF (Finset.mem_coe.mpr hx) with h | ⟨i, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
  · -- the union generates `K` over `K^p`
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← IntermediateField.mem_toSubalgebra, adjoin_toSubalgebra_pSubring]
    refine mem_adjoin_of_forall_mem hk ?_
    have hx := hT.2 (Submodule.mem_top (x := x))
    rw [span_pMonomial_eq] at hx
    refine Algebra.adjoin_mono ?_ hx
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact Or.inr ⟨i, rfl⟩
  · -- the image of `B` lies in `k K^p`, which does not contain any `t_i`
    rw [Set.disjoint_left]
    rintro _ ⟨b, hb, rfl⟩ ⟨i, hi⟩
    refine (isPIndependent_iff _).mp hT.1 (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i)) ?_
    refine IntermediateField.algebraMap_mem _ (⟨t i, ?_⟩ : pSubring (K := K) k p)
    rw [hi]
    exact hBk ⟨b, hb, rfl⟩

/-- Theorem 3.2.4(a): if `t_1, ..., t_d` are algebraically independent over `k` and `K` is separable algebraic over `k(t_1, ..., t_d)`, then `pdeg K = d + pdeg k` in `ℕ∞`. The field `k` need not be F-finite. For an F-finite `k` this is `Singularity.pDegree_eq_card_add`. -/
theorem pDegree_eq_card_add_of_algebraicIndependent {σ : Type*} [Fintype σ] {t : σ → K}
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    pDegree K p = Fintype.card σ + pDegree k p := by
  classical
  obtain ⟨B, hB⟩ := exists_isPBasisSet (⊥ : Subfield k) k p
  obtain ⟨hU, hdisj⟩ := isPBasisSet_union_of_algebraicIndependent ht hB
  have himg : toENat #(algebraMap k K '' B) = toENat #B := by
    have h := congrArg toENat (mk_image_eq_lift (algebraMap k K) B (algebraMap k K).injective)
    rwa [toENat_lift, toENat_lift] at h
  have hrange : toENat #(Set.range t) = Fintype.card σ := by
    have h := congrArg toENat (mk_range_eq_of_injective ht.injective)
    rw [toENat_lift, toENat_lift] at h
    rw [h, mk_fintype, map_natCast]
  rw [hU.pDegree_eq, hB.pDegree_eq, mk_union_of_disjoint hdisj, map_add, himg, hrange, add_comm]

end Singularity
