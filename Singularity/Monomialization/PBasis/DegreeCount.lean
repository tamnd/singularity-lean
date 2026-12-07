/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Degree
import Mathlib.FieldTheory.FinTrdeg

/-!
# The count of the `p`-degree

This file proves Theorem 3.2.4(a) and (c) of Volume 10 of the handbook.

(a) Let `x_1, ..., x_d` be algebraically independent over `k`, and let `K` be separable algebraic over `k(x_1, ..., x_d)`. If `B` is a finite `p`-basis of `k`, then `B ∪ {x_1, ..., x_d}` is a `p`-basis of `K`, so `pdeg K = d + pdeg k`. The book states this for `K = k(x_1, ..., x_d)`.

(c) If `k` is F-finite and `L / k` is finitely generated, then `pdeg L = trdeg_k L + pdeg k`.

The proof of (a) has three steps. The set `{x_i}` is a `p`-basis of `K` over `k` (Volume 1, Proposition 6.2.5, `Singularity.Algebra.isPBasis_of_algebraicIndependent`). The set `B` stays `p`-independent in `K`, since `k(x) / k` is purely transcendental and `K / k(x)` is separable algebraic (`Singularity.Algebra.MacLaneCriterion.preservesPIndep_adjoin` and the criterion of Mac Lane). Then the tower `K^p ⊆ K^p(B) = k K^p ⊆ K` gives `[K : K^p] = p^{|B|} p^d`, and `B ∪ {x_i}` generates `K` over `K^p` (`Singularity.isPBasis_union`). Part (c) follows from (a) and Theorem 3.2.4(b), since `L` is finite over `k(x)` for a transcendence basis `x`.

## Main results

* `Singularity.isPBasis_of_isPIndependent_of_adjoin_eq_top`: a finite `p`-independent set that generates `K` over `k K^p` is a `p`-basis.
* `Singularity.isPBasis_union`: a finite `p`-basis of `k` that stays `p`-independent in `K`, together with a finite `p`-basis of `K` over `k`, is a `p`-basis of `K`.
* `Singularity.isPBasis_union_of_algebraicIndependent`, `Singularity.pDegree_eq_card_add`: Theorem 3.2.4(a).
* `Singularity.pDegree_eq_card_add_of_isTranscendenceBasis`: Theorem 3.2.4(c), with a transcendence basis indexed by a finite type.

## What is not here

Parts (d) and (e) of Theorem 3.2.4 are not in this file. Part (d) needs the dimension theory of schemes of finite type over a field.
-/

open Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion

namespace Singularity

variable {p : ℕ}

section Union

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A finite `p`-independent set `S` with `K = L(S)` for `L = k K^p` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_isPIndependent_of_adjoin_eq_top [Fact p.Prime] {S : Finset K}
    (hS : IsPIndependent k p S)
    (htop : IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K) = ⊤) : IsPBasis k p S := by
  refine ⟨hS, ?_⟩
  rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, htop]
  intro x _
  trivial

/-- Let `B` be a finite `p`-basis of `k` whose image stays `p`-independent in `K`, and let `T` be a finite `p`-basis of `K` over `k`. Then the image of `B` and `T` are disjoint, and their union is a `p`-basis of `K`. -/
theorem isPBasis_union [hp : Fact p.Prime] [CharP k p] [CharP K p] [DecidableEq K] {B : Finset k}
    {T : Finset K} (hB : IsPBasis (⊥ : Subfield k) p B)
    (hBK : IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K)))
    (hT : IsPBasis k p T) :
    IsPBasis (⊥ : Subfield K) p (B.image (algebraMap k K) ∪ T) ∧
      Disjoint (B.image (algebraMap k K)) T := by
  set Lp := pSubring (K := K) (⊥ : Subfield K) p
  set B' := B.image (algebraMap k K)
  set E := IntermediateField.adjoin Lp (B' : Set K)
  have hLpk : Lp ≤ pSubring (K := K) k p := by
    intro x hx
    obtain ⟨a, rfl⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := K)) x).mp hx
    exact pow_mem_pSubring a
  -- `E = k K^p`
  have hE : E.toSubalgebra.toSubring = pSubring (K := K) k p := by
    refine le_antisymm ?_ ?_
    · let A : Subalgebra Lp K :=
        { (pSubring (K := K) k p).toSubsemiring with algebraMap_mem' := fun c => hLpk c.2 }
      have hA : Algebra.adjoin Lp (B' : Set K) ≤ A := Algebra.adjoin_le fun x hx => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
      intro x hx
      have hx' : x ∈ Algebra.adjoin Lp (B' : Set K) := by
        rw [← adjoin_toSubalgebra_pSubring]
        exact hx
      exact hA hx'
    · refine (Subring.closure_le (t := E.toSubalgebra.toSubring)).mpr ?_
      rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
      · have hc := hB.2 (Submodule.mem_top (x := c))
        induction hc using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨α, rfl⟩ := hy
          rw [pMonomial, map_prod]
          refine prod_mem fun b _ => ?_
          rw [map_pow]
          exact pow_mem (IntermediateField.subset_adjoin _ _
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ b.2))) _
        | zero => rw [map_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | smul c y _ hy =>
          rw [Subring.smul_def, smul_eq_mul, map_mul]
          refine mul_mem ?_ hy
          obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := k)) (c : k)).mp c.2
          rw [← ha, frobenius_def, map_pow]
          exact E.algebraMap_mem ⟨_, pow_mem_pSubring _⟩
      · exact E.algebraMap_mem ⟨a ^ p, pow_mem_pSubring a⟩
  have hTE : finrank E K = p ^ T.card :=
    (finrank_subring_congr hE).trans (finrank_pSubring_eq hT)
  have hLE : finrank Lp E = p ^ B'.card := (isPIndependent_iff_finrank _).mp hBK
  have hLK : finrank Lp K = p ^ (B'.card + T.card) := by
    rw [pow_add, ← hLE, ← hTE, Module.finrank_mul_finrank]
  -- `B' ∪ T` generates `K` over `K^p`
  set S := B' ∪ T
  have hES : E ≤ IntermediateField.adjoin Lp (S : Set K) :=
    IntermediateField.adjoin.mono _ _ _ (by simp [S])
  have htop : IntermediateField.adjoin Lp (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro x -
    have hx := hT.2 (Submodule.mem_top (x := x))
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      refine prod_mem fun b _ => pow_mem (IntermediateField.subset_adjoin _ _ ?_) _
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ b.2)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      rw [Subring.smul_def, smul_eq_mul]
      refine mul_mem (hES ?_) hy
      have hc : (c : K) ∈ E.toSubalgebra.toSubring := by rw [hE]; exact c.2
      exact hc
  have hle := finrank_adjoin_le (k := (⊥ : Subfield K)) (p := p) S
  rw [htop, IntermediateField.finrank_top', hLK] at hle
  have hcard : S.card ≤ B'.card + T.card := Finset.card_union_le _ _
  have hcard' : S.card = B'.card + T.card :=
    le_antisymm hcard ((Nat.pow_le_pow_iff_right hp.out.two_le).mp hle)
  refine ⟨isPBasis_of_isPIndependent_of_adjoin_eq_top ((isPIndependent_iff_finrank _).mpr ?_) htop, ?_⟩
  · rw [htop, IntermediateField.finrank_top', hLK, hcard']
  · rw [← Finset.card_union_eq_card_add_card]
    exact hcard'

end Union

section Transcendental

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Theorem 3.2.4(a): let `t_1, ..., t_d` be algebraically independent over `k`, and let `K` be separable algebraic over `k(t_1, ..., t_d)`. For a finite `p`-basis `B` of `k`, the images of `B` and the `t_i` are disjoint, and their union is a `p`-basis of `K`. -/
theorem isPBasis_union_of_algebraicIndependent [Fact p.Prime] [CharP k p] [CharP K p]
    [DecidableEq K] {σ : Type*} [Fintype σ] {t : σ → K} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    IsPBasis (⊥ : Subfield K) p (B.image (algebraMap k K) ∪ Finset.univ.image t) ∧
      Disjoint (B.image (algebraMap k K)) (Finset.univ.image t) := by
  have hD : PreservesPIndep p k K :=
    PreservesPIndep.trans (E := IntermediateField.adjoin k (Set.range t))
      (preservesPIndep_adjoin ht.to_subtype_range)
      (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance)
  exact isPBasis_union hB (IsPIndependent.image_of_preservesPIndep hD hB.1)
    (isPBasis_of_algebraicIndependent ht)

/-- Theorem 3.2.4(a): if `t_1, ..., t_d` are algebraically independent over the F-finite field `k` and `K` is separable algebraic over `k(t_1, ..., t_d)`, then `pdeg K = d + pdeg k`. -/
theorem pDegree_eq_card_add [Fact p.Prime] [CharP k p] [CharP K p] (hk : IsFFiniteField k p)
    {σ : Type*} [Fintype σ] {t : σ → K} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    pDegree K p = Fintype.card σ + pDegree k p := by
  classical
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hk
  obtain ⟨hU, hdisj⟩ := isPBasis_union_of_algebraicIndependent ht hB
  rw [IsPBasis.pDegree_eq hU, IsPBasis.pDegree_eq hB, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (algebraMap k K).injective,
    Finset.card_image_of_injective _ ht.injective, Finset.card_univ]
  push_cast
  exact add_comm _ _

end Transcendental

section FinitelyGenerated

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The field `k(t)` is generated over `k` by the elements `t_i` seen inside `k(t)`. -/
private theorem adjoin_range_restrict_eq_top {ι : Type*} (t : ι → L) :
    IntermediateField.adjoin k (Set.range fun i =>
      (⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin k (Set.range t))) = ⊤ := by
  set E := IntermediateField.adjoin k (Set.range t)
  apply IntermediateField.map_injective E.val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

/-- Theorem 3.2.4(c): let `k` be F-finite and let `L / k` be finitely generated. For a transcendence basis `t` of `L / k` indexed by a finite type, `pdeg L = |t| + pdeg k`. So `pdeg L = trdeg_k L + pdeg k`. -/
theorem pDegree_eq_card_add_of_isTranscendenceBasis [Fact p.Prime] [CharP k p] [CharP L p]
    [Algebra.EssFiniteType k L] (hk : IsFFiniteField k p) {ι : Type*} [Fintype ι] {t : ι → L}
    (ht : IsTranscendenceBasis k t) :
    pDegree L p = Fintype.card ι + pDegree k p := by
  set E := IntermediateField.adjoin k (Set.range t)
  have : CharP E p := (Algebra.charP_iff E L p).mpr inferInstance
  have : Algebra.IsAlgebraic E L := ht.isAlgebraic_field
  have : Algebra.EssFiniteType E L := .of_comp k E L
  have : Module.Finite E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  rw [pDegree_eq_of_finite (M := E)]
  set t' : ι → E := fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ht' : AlgebraicIndependent k t' := AlgebraicIndependent.of_comp E.val ht.1
  have htop : IntermediateField.adjoin k (Set.range t') = ⊤ := adjoin_range_restrict_eq_top t
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t')) E := ⟨fun x => by
    have hx : x ∈ IntermediateField.adjoin k (Set.range t') := htop ▸ IntermediateField.mem_top
    exact isSeparable_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t'))⟩
  exact pDegree_eq_card_add hk ht'

end FinitelyGenerated

end Singularity
