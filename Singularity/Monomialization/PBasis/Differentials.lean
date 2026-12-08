/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Kunz
import Singularity.Monomialization.PBasis.Taylor

/-!
# `p`-bases and differentials

This file proves Theorem 3.3.4(a) of Volume 10 of the handbook for a field with a finite `p`-basis. Let `K` be a field of characteristic `p` with a finite `p`-basis `B` (Definition 3.2.1). The absolute differentials are `Ω_K = Ω[K⁄ℤ]`, the differentials over the prime field, and the absolute derivations into a `K`-vector space `M` are `Derivation ℤ K M`.

## Main results

* `Singularity.IsPBasis.kaehlerBasis`: the differentials `db`, `b ∈ B`, are a basis of `Ω_K`, so `Ω_K = ⊕_{b ∈ B} K db`.
* `Singularity.IsPBasis.derivationEquiv`: `D ↦ (D b)_b` is an isomorphism `Der(K, M) ≅ M^B` of `K`-vector spaces.
* `Singularity.IsPBasis.existsUnique_derivation`: for every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b`.
* `Singularity.IsPBasis.finrank_kaehlerDifferential` and `Singularity.IsPBasis.pDegree_eq_finrank_kaehlerDifferential`: `dim_K Ω_K = |B| = pdeg K`.

## The proof

A finite `p`-basis of the field `K` is a `p`-basis of the ring `K` (`Singularity.IsPBasis.isRingPBasis`), and for a `p`-basis of a ring the differentials are a basis of `Ω` (`Singularity.IsRingPBasis.kaehlerBasis`, proved for Theorem 3.4.4). They span, since every element is `∑_α f_α^p b^α` and a derivation kills `p`-th powers; they are independent, since the derivations `∂_b` of the `p`-basis have `∂_b b' = δ_{b b'}`. The isomorphism `Der(K, M) ≅ Hom_K(Ω_K, M) ≅ M^B` then comes from the universal property of `Ω_K` and the basis.

## What is not here

Infinite `p`-bases, and parts (b) and (c) of Theorem 3.3.4.
-/

open Module Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [DecidableEq K]
  {B : Finset K}

/-- **The basis of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a finite `p`-basis of the field `K`. Then the differentials `db`, `b ∈ B`, are a basis of the absolute differentials `Ω_K = Ω[K⁄ℤ]`: `Ω_K = ⊕_{b ∈ B} K db`. -/
noncomputable def IsPBasis.kaehlerBasis (hB : IsPBasis (⊥ : Subfield K) p B) :
    Basis B K Ω[K⁄ℤ] :=
  (IsPBasis.isRingPBasis hB).kaehlerBasis

/-- The basis vectors of `IsPBasis.kaehlerBasis` are the differentials `db` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasis.kaehlerBasis_apply (hB : IsPBasis (⊥ : Subfield K) p B) (b : B) :
    IsPBasis.kaehlerBasis hB b = KaehlerDifferential.D ℤ K b :=
  (IsPBasis.isRingPBasis hB).kaehlerBasis_apply b

/-- **Derivations and families** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a finite `p`-basis of `K` and `M` a `K`-vector space. Then `D ↦ (D b)_{b ∈ B}` is an isomorphism `Der(K, M) ≅ M^B`. It is the composite of the universal property `Der(K, M) ≅ Hom_K(Ω_K, M)` with the isomorphism `Hom_K(Ω_K, M) ≅ M^B` of the basis `db`. -/
noncomputable def IsPBasis.derivationEquiv (hB : IsPBasis (⊥ : Subfield K) p B) (M : Type*)
    [AddCommGroup M] [Module K M] : Derivation ℤ K M ≃ₗ[K] (B → M) :=
  (KaehlerDifferential.linearMapEquivDerivation ℤ K).symm ≪≫ₗ
    ((IsPBasis.kaehlerBasis hB).constr K).symm

/-- The isomorphism `Der(K, M) ≅ M^B` sends `D` to `(D b)_b` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasis.derivationEquiv_apply (hB : IsPBasis (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (D : Derivation ℤ K M) (b : B) :
    IsPBasis.derivationEquiv hB M D b = D b := by
  change D.liftKaehlerDifferential (IsPBasis.kaehlerBasis hB b) = D b
  rw [IsPBasis.kaehlerBasis_apply, D.liftKaehlerDifferential_comp_D]

/-- **Derivations are free on a `p`-basis** (Theorem 3.3.4(a) of Volume 10 of the handbook). Let `B` be a finite `p`-basis of `K` and `M` a `K`-vector space. For every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b` for all `b ∈ B`. -/
theorem IsPBasis.existsUnique_derivation (hB : IsPBasis (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (c : B → M) :
    ∃! D : Derivation ℤ K M, ∀ b : B, D b = c b := by
  refine ⟨(IsPBasis.derivationEquiv hB M).symm c, fun b => ?_, fun D hD => ?_⟩
  · rw [← IsPBasis.derivationEquiv_apply hB, LinearEquiv.apply_symm_apply]
  · apply (IsPBasis.derivationEquiv hB M).injective
    rw [LinearEquiv.apply_symm_apply]
    funext b
    rw [IsPBasis.derivationEquiv_apply, hD]

/-- **The dimension of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook). For a finite `p`-basis `B` of `K`, `dim_K Ω_K = |B|`. -/
theorem IsPBasis.finrank_kaehlerDifferential (hB : IsPBasis (⊥ : Subfield K) p B) :
    finrank K Ω[K⁄ℤ] = B.card := by
  rw [finrank_eq_card_basis (IsPBasis.kaehlerBasis hB), Fintype.card_coe]

/-- **`dim_K Ω_K = pdeg K`** (Theorem 3.3.4(a) of Volume 10 of the handbook), for a field `K` with a finite `p`-basis `B`. -/
theorem IsPBasis.pDegree_eq_finrank_kaehlerDifferential (hB : IsPBasis (⊥ : Subfield K) p B) :
    pDegree K p = finrank K Ω[K⁄ℤ] := by
  rw [IsPBasis.pDegree_eq hB, IsPBasis.finrank_kaehlerDifferential hB]

end Singularity
