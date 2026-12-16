/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasisExistence
import Singularity.Algebra.PIndependence
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# p-bases and separable extensions

This file proves Volume 1, Proposition 6.2.5 of the handbook. Let `k` be a field and let `K` be a field extension of `k` of characteristic `p`. If `t_1, ..., t_n` are algebraically independent over `k` and `K` is separable algebraic over `k(t_1, ..., t_n)`, then `t_1, ..., t_n` is a `p`-basis of `K` over `k`. So `[K : k K^p] = p^n` and `dim_K Ω_{K/k} = n`. If `k` is perfect, then `k K^p = K^p`, and `[K : K^p] = p^n`.

The proof does not follow the degree count of the handbook. It uses the module of differentials. A separable algebraic extension `L / M` is formally étale, so `L ⊗_M Ω_{M/k} = Ω_{L/k}`, and `Ω_{L/k}` has the same dimension as `Ω_{M/k}`. Also `L = M L^p`, because the `p`-th powers of a spanning family of `L` over `M` span `L` again. So a finite `p`-basis `B` of `M` over `k` gives a set of `p`-monomials that span `L` over `k L^p`, and `dim_L Ω_{L/k} = |B|`. By Corollary 6.2.4, `L` has a `p`-basis with `dim_L Ω_{L/k}` elements, so `[L : k L^p] = p^|B|`, and the spanning `p`-monomials of `B` are linearly independent. The base case is the field of fractions of `k[t_1, ..., t_n]`, where `Ω` is free with the basis `dt_1, ..., dt_n`. For this case the field `k` need not be perfect.

## Main results

* `Singularity.Algebra.pSubring_eq_top_of_isSeparable`: if `L / M` is separable algebraic of characteristic `p`, then `L = M L^p`.
* `Singularity.Algebra.finrank_kaehler_eq_of_formallyEtale`: if `L` is formally étale over `A`, then `dim_L Ω_{L/k} = rank_A Ω_{A/k}`.
* `Singularity.Algebra.isPBasis_of_adjoin_eq_top`: a finite set `B` with `K = L(B)` for `L = k K^p` and with `dim_K Ω_{K/k} = |B|` is a `p`-basis.
* `Singularity.Algebra.IsPBasis.image_of_isSeparable`: if `B` is a finite `p`-basis of `M` over `k` and `L / M` is separable algebraic, then the image of `B` is a `p`-basis of `L` over `k`.
* `Singularity.Algebra.isPBasis_image_X`: the variables are a `p`-basis of the field of fractions of `k[t_1, ..., t_n]` over `k`.
* `Singularity.Algebra.isPBasis_of_isSeparable_fractionRing`: Proposition 6.2.5, the `p`-basis claim, with `k(t_1, ..., t_n)` given as a field of fractions of a polynomial ring.
* `Singularity.Algebra.isPBasis_of_algebraicIndependent`: Proposition 6.2.5, the `p`-basis claim, for a family `t` that is algebraically independent over `k` with `K` separable over `k(t)`.
* `Singularity.Algebra.finrank_pSubring_of_algebraicIndependent`: `[K : k K^p] = p^n`.
* `Singularity.Algebra.finrank_kaehler_of_algebraicIndependent`: `dim_K Ω_{K/k} = n`.
* `Singularity.Algebra.pSubring_eq_frobenius_range`: if `k` is perfect, then `k K^p = K^p`.
* `Singularity.Algebra.finrank_frobenius_range_of_algebraicIndependent`: if `k` is perfect, then `[K : K^p] = p^n`.

## The existence of a separating transcendence basis

The handbook takes `K` finitely generated over a perfect field `k` of transcendence degree `n`, and it uses that such a `K` has a separating transcendence basis [Mat, Section 26]. The results here take a separating transcendence basis as a hypothesis. The file `Singularity/Algebra/SeparatingBasis.lean` gives the existence from Mathlib and proves the full proposition.

## References

* [Mat] H. Matsumura, Commutative ring theory, Section 26.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Algebra

open MvPolynomial Module

variable {p : ℕ}

section Separable

variable (M L : Type*) [Field M] [Field L] [Algebra M L]

/-- Let `L / M` be a separable algebraic extension of characteristic `p`. Then `L = M L^p`: the ring that `M` and the `p`-th powers generate is `L`. -/
theorem pSubring_eq_top_of_isSeparable [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable M L] :
    pSubring (K := L) M p = ⊤ := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  have h := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (F := M)
    (v := fun x : L => x) (by rw [Set.range_id', Submodule.span_univ])
  suffices key : ∀ x : L, x ∈ pSubring (K := L) M p from eq_top_iff.mpr fun x _ => key x
  intro x
  have hx : x ∈ Submodule.span M (Set.range fun y : L => y ^ p ^ 1) := h ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    change z ^ p ^ 1 ∈ _
    rw [pow_one]
    exact pow_mem_pSubring z
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul c y _ hy =>
    rw [Algebra.smul_def]
    exact mul_mem (Subring.subset_closure (Or.inl ⟨c, rfl⟩)) hy

end Separable

section Etale

/-- If `L` is a formally étale `A`-algebra and `Ω_{A/k}` is free, then `dim_L Ω_{L/k} = rank_A Ω_{A/k}`. -/
theorem finrank_kaehler_eq_of_formallyEtale (k A L : Type*) [CommRing k] [CommRing A] [Nontrivial A]
    [Field L] [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
    [Algebra.FormallyEtale A L] [Module.Free A (Ω[A⁄k])] :
    finrank L (Ω[L⁄k]) = finrank A (Ω[A⁄k]) := by
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L).finrank_eq,
    Module.finrank_baseChange]

end Etale

section Criterion

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A criterion for a `p`-basis. Let `L = k K^p` and let `B` be a finite set with `K = L(B)` and `dim_K Ω_{K/k} = |B|`. Then `B` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_adjoin_eq_top [hp : Fact p.Prime] [CharP K p] {B : Finset K}
    (htop : IntermediateField.adjoin (pSubring (K := K) k p) (B : Set K) = ⊤)
    (hdim : finrank K (Ω[K⁄k]) = B.card) : IsPBasis k p B := by
  classical
  have hspan : ⊤ ≤ Submodule.span (pSubring (K := K) k p) (Set.range (pMonomial (p := p) B)) := by
    rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, htop]
    intro x _
    trivial
  have : Module.Finite (pSubring (K := K) k p) K := by
    refine ⟨?_⟩
    rw [← top_le_iff.mp hspan]
    exact Submodule.fg_span (Set.finite_range _)
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨C, hC⟩ := exists_isPBasis (k := k) (p := p) (K := K)
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan ?_, hspan⟩
  rw [finrank_pSubring_eq hC, ← finrank_kaehler_eq_card hC, hdim, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]

end Criterion

section Transfer

variable {k M L : Type*} [Field k] [Field M] [Field L] [Algebra k M] [Algebra k L] [Algebra M L]
  [IsScalarTower k M L]

/-- The map `M → L` sends `k M^p` into `k L^p`. -/
theorem algebraMap_mem_pSubring {x : M} (hx : x ∈ pSubring (K := M) k p) :
    algebraMap M L x ∈ pSubring (K := L) k p := by
  refine (Subring.closure_le (t := (pSubring (K := L) k p).comap (algebraMap M L))).mpr ?_ hx
  rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
  · change algebraMap M L (algebraMap k M c) ∈ pSubring (K := L) k p
    rw [← IsScalarTower.algebraMap_apply]
    exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
  · change algebraMap M L (a ^ p) ∈ pSubring (K := L) k p
    rw [map_pow]
    exact pow_mem_pSubring _

/-- Let `B` be a finite `p`-basis of `M` over `k` and let `L / M` be separable algebraic. Then the image of `B` is a `p`-basis of `L` over `k`. -/
theorem IsPBasis.image_of_isSeparable [hp : Fact p.Prime] [CharP L p] [Algebra.IsSeparable M L]
    [DecidableEq L] {B : Finset M} (hB : IsPBasis k p B) :
    IsPBasis k p (B.image (algebraMap M L)) := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Algebra.FormallyEtale M L := Algebra.FormallyEtale.of_isSeparable M L
  refine isPBasis_of_adjoin_eq_top ?_ ?_
  · set F := IntermediateField.adjoin (pSubring (K := L) k p)
      ((B.image (algebraMap M L) : Finset L) : Set L)
    have hM : ∀ m : M, algebraMap M L m ∈ F := by
      intro m
      have hm := hB.2 (Submodule.mem_top (x := m))
      induction hm using Submodule.span_induction with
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
        exact mul_mem (F.algebraMap_mem ⟨_, algebraMap_mem_pSubring c.2⟩) hy
    refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ pSubring (K := L) M p := by
      rw [pSubring_eq_top_of_isSeparable M L]
      exact Subring.mem_top x
    refine (Subring.closure_le (t := F.toSubalgebra.toSubring)).mpr ?_ hx
    rintro _ (⟨m, rfl⟩ | ⟨a, rfl⟩)
    · exact hM m
    · exact F.algebraMap_mem ⟨a ^ p, pow_mem_pSubring a⟩
  · rw [finrank_kaehler_eq_of_formallyEtale k M L, finrank_kaehler_eq_card hB,
      Finset.card_image_of_injective _ (algebraMap M L).injective]

end Transfer

section RationalFunctions

variable (k σ E : Type*) [Field k] [Fintype σ] [Field E] [Algebra (MvPolynomial σ k) E]
  [IsFractionRing (MvPolynomial σ k) E] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E]

omit [Fintype σ] [Algebra k E] [IsScalarTower k (MvPolynomial σ k) E] in
theorem injective_algebraMap_X :
    Function.Injective fun i : σ => algebraMap (MvPolynomial σ k) E (X i) :=
  (IsFractionRing.injective (MvPolynomial σ k) E).comp MvPolynomial.X_injective

/-- The base case of Proposition 6.2.5. Let `E = k(t_1, ..., t_n)` be the field of fractions of the polynomial ring `k[t_1, ..., t_n]`. Then `t_1, ..., t_n` is a `p`-basis of `E` over `k`. The field `k` need not be perfect. -/
theorem isPBasis_image_X [hp : Fact p.Prime] [CharP E p] [DecidableEq E] :
    IsPBasis k p (Finset.univ.image fun i : σ => algebraMap (MvPolynomial σ k) E (X i)) := by
  refine isPBasis_of_adjoin_eq_top ?_ ?_
  · set F := IntermediateField.adjoin (pSubring (K := E) k p)
      ((Finset.univ.image fun i : σ => algebraMap (MvPolynomial σ k) E (X i) : Finset E) : Set E)
    have hA : ∀ a : MvPolynomial σ k, algebraMap (MvPolynomial σ k) E a ∈ F := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact F.algebraMap_mem ⟨_, Subring.subset_closure (Or.inl ⟨c, rfl⟩)⟩
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul]
        exact mul_mem ha (IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ k) x
    exact div_mem (hA a) (hA b)
  · have : Algebra.FormallyEtale (MvPolynomial σ k) E :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := E) (nonZeroDivisors (MvPolynomial σ k))
    have : Module.Free (MvPolynomial σ k) (Ω[MvPolynomial σ k⁄k]) :=
      Module.Free.of_basis (KaehlerDifferential.mvPolynomialBasis k σ)
    rw [finrank_kaehler_eq_of_formallyEtale k (MvPolynomial σ k) E,
      finrank_eq_card_basis (KaehlerDifferential.mvPolynomialBasis k σ),
      Finset.card_image_of_injective _ (injective_algebraMap_X k σ E), Finset.card_univ]

variable {K : Type*} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K]

/-- Volume 1, Proposition 6.2.5 of the handbook, the `p`-basis claim. Let `E = k(t_1, ..., t_n)` be the field of fractions of `k[t_1, ..., t_n]` and let `K / E` be separable algebraic of characteristic `p`. Then `t_1, ..., t_n` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_isSeparable_fractionRing [hp : Fact p.Prime] [CharP K p]
    [Algebra.IsSeparable E K] [DecidableEq K] :
    IsPBasis k p
      (Finset.univ.image fun i : σ => algebraMap E K (algebraMap (MvPolynomial σ k) E (X i))) := by
  classical
  have : CharP E p := (Algebra.charP_iff E K p).mpr inferInstance
  have h := (isPBasis_image_X k σ E (p := p)).image_of_isSeparable (L := K)
  rwa [Finset.image_image] at h

end RationalFunctions

section AlgebraicIndependent

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Fintype σ] {t : σ → K}

omit [Fintype σ] in
/-- The field `k(t)` is a field of fractions of `k[X_i : i ∈ σ]` for an algebraically independent family `t`. The data: the algebra structure that sends `X_i` to `t_i`, the scalar tower property, and the image of `X_i`. -/
theorem exists_isFractionRing_adjoin (ht : AlgebraicIndependent k t) :
    ∃ _ : Algebra (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)),
      ∃ _ : IsFractionRing (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)),
      ∃ _ : IsScalarTower k (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)),
      ∀ i, ((algebraMap (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)) (X i) :
        IntermediateField.adjoin k (Set.range t)) : K) = t i := by
  set E := IntermediateField.adjoin k (Set.range t)
  set e := ht.aevalEquivField
  let inst : Algebra (MvPolynomial σ k) E :=
    (e.toRingHom.comp (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))).toAlgebra
  let e' : FractionRing (MvPolynomial σ k) ≃ₐ[MvPolynomial σ k] E :=
    { e.toRingEquiv with commutes' := fun _ => rfl }
  refine ⟨inst, IsFractionRing.of_algEquiv e', ?_, fun i => ?_⟩
  · refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap k E c =
      e (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (algebraMap k _ c))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
  · change ((e (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (X i)) : E) : K) =
      t i
    rw [ht.aevalEquivField_algebraMap_apply_coe, aeval_X]

/-- Volume 1, Proposition 6.2.5 of the handbook, the `p`-basis claim. Let `t_1, ..., t_n` be algebraically independent over `k`, and let `K` be separable algebraic over `k(t_1, ..., t_n)`. Then `t_1, ..., t_n` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_algebraicIndependent [hp : Fact p.Prime] [CharP K p]
    [DecidableEq K] (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    IsPBasis k p (Finset.univ.image t) := by
  obtain ⟨_, _, _, hX⟩ := exists_isFractionRing_adjoin ht
  have h := isPBasis_of_isSeparable_fractionRing (p := p) k σ
    (IntermediateField.adjoin k (Set.range t)) (K := K)
  have heq : (fun i : σ => algebraMap (IntermediateField.adjoin k (Set.range t)) K
      (algebraMap (MvPolynomial σ k) (IntermediateField.adjoin k (Set.range t)) (X i))) = t :=
    funext hX
  rwa [heq] at h

/-- Volume 1, Proposition 6.2.5 of the handbook: `[K : k K^p] = p^n` for a separating transcendence basis `t_1, ..., t_n`. -/
theorem finrank_pSubring_of_algebraicIndependent [hp : Fact p.Prime] [CharP K p]
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    finrank (pSubring (K := K) k p) K = p ^ Fintype.card σ := by
  classical
  rw [finrank_pSubring_eq (isPBasis_of_algebraicIndependent (p := p) ht),
    Finset.card_image_of_injective _ ht.injective, Finset.card_univ]

/-- Volume 1, Proposition 6.2.5 of the handbook: `dim_K Ω_{K/k} = n` for a separating transcendence basis `t_1, ..., t_n`. -/
theorem finrank_kaehler_of_algebraicIndependent [hp : Fact p.Prime] [CharP K p]
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    finrank K (Ω[K⁄k]) = Fintype.card σ := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [finrank_kaehler_eq_card (isPBasis_of_algebraicIndependent (p := p) ht),
    Finset.card_image_of_injective _ ht.injective, Finset.card_univ]

end AlgebraicIndependent

section Perfect

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- If `k` is perfect of characteristic `p`, then `k K^p = K^p`, the image of the Frobenius of `K`. -/
theorem pSubring_eq_frobenius_range [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] :
    pSubring (K := K) k p = (frobenius K p).range := by
  refine le_antisymm (Subring.closure_le.mpr ?_) ?_
  · rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨c', hc'⟩ := surjective_frobenius k p c
      refine RingHom.mem_range.mpr ⟨algebraMap k K c', ?_⟩
      rw [frobenius_def, ← map_pow, ← hc', frobenius_def]
    · exact RingHom.mem_range.mpr ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩
    exact pow_mem_pSubring a

theorem finrank_subring_congr {S T : Subring K} (h : S = T) : finrank S K = finrank T K := by
  subst h
  rfl

/-- Volume 1, Proposition 6.2.5 of the handbook: if `k` is perfect and `t_1, ..., t_n` is a separating transcendence basis of `K` over `k`, then `[K : K^p] = p^n`. -/
theorem finrank_frobenius_range_of_algebraicIndependent [hp : Fact p.Prime]
    [CharP k p] [PerfectRing k p] [CharP K p] {σ : Type*} [Fintype σ] {t : σ → K}
    (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    finrank (frobenius K p).range K = p ^ Fintype.card σ := by
  rw [← finrank_subring_congr (pSubring_eq_frobenius_range (k := k))]
  exact finrank_pSubring_of_algebraicIndependent ht

end Perfect

end Singularity.Algebra
