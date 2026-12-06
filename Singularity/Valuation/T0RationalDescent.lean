/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.AdjoinRootRegular
import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The base change of a local ring along a finite extension of the constants

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the commutative algebra of Lemma 14.28.2 of Volume 9, Section 14.28 of the handbook, the rational descent.

Let `K` be a field, let `L` be a finite field extension of `K`, and let `S` be a `K`-algebra. We put `S' = L ⊗[K] S`. This is the ring `S[K']` of the handbook, with `K' = L`. We give `S'` the structure of an `S`-algebra by `s ↦ 1 ⊗ s` (`Algebra.TensorProduct.rightAlgebra`).

## Main results

* Lemma 14.28.2, part 2, the algebra over `S`.
  * `module_finite` and `module_free`: `S'` is a finite free `S`-module.
  * `comap_map_eq`: `I S' ∩ S = I` for each ideal `I` of `S` (part 3, second claim).
* Lemma 14.28.2, part 2, the local ring. Let `S` be local with the maximal ideal `𝔪` and the residue field `κ`.
  * `ker_residueMap`: the kernel of `L ⊗[K] S → L ⊗[K] κ` is `𝔪 S'`.
  * `isMaximal_map_of_isField` and `isLocalRing_of_isField`: if `L ⊗[K] κ` is a field, then `𝔪 S'` is a maximal ideal and `S'` is a local ring with the maximal ideal `𝔪 S'` (`maximalIdeal_eq_of_isField`).
  * `isLocalRing_tensorProduct` and `maximalIdeal_tensorProduct`: this holds if `κ = K`, that is, if `K → κ` is surjective.
* Lemma 14.28.2, part 4.
  * `ringKrullDim_tensorProduct`: `dim S' = dim S`. This holds for each `K`-algebra `S`.
  * `finrank_cotangentSpace_tensorProduct` and `spanFinrank_maximalIdeal_tensorProduct`: if `S` is a noetherian local ring with `κ = K`, then `S'` has the same embedding dimension as `S`.
  * `isNoetherianRing_tensorProduct`: `S'` is noetherian if `S` is noetherian.
  * `isRegularLocalRing_tensorProduct_iff`: so `S'` is a regular local ring if and only if `S` is a regular local ring.
* Lemma 14.28.1, the first step of the proof of part 1, for a valuation `v` of a field `F` over `K`.
  * `valuation_le_one_of_isIntegral`: if `v ≤ 1` on `K`, then `v ≤ 1` on each element of `F` that is integral over `K`.
  * `valuation_eq_one_of_isIntegral`: if `v ≤ 1` on `K`, then `v = 1` on each nonzero element of `F` that is integral over `K`. So a valuation that is trivial on `K` is trivial on `K'`.

## The proof

The ring `S'` is a finite free `S`-module, because `L` is a finite free `K`-module. So `S'` is integral over `S`, and `S → S'` is injective. Going up and incomparability give `dim S' = dim S` (`Singularity.Algebra.ringKrullDim_eq_of_isIntegral`). Each maximal ideal of `S'` lies over `𝔪`, so it contains `𝔪 S'`. The tensor product is right exact, so `S' / 𝔪 S' = L ⊗[K] κ`. If this is a field, then `𝔪 S'` is the only maximal ideal. If `κ = K`, then `L ⊗[K] κ = L`. The cotangent space of `𝔪 S'` is `L ⊗[K] 𝔪/𝔪²`, because `L` is flat over `K` (`Ideal.tensorCotangentEquiv`). So its dimension over `L` is the dimension of `𝔪/𝔪²` over `K`. The residue fields are `K` and `L`, so the two embedding dimensions are equal. A noetherian local ring is regular if and only if its embedding dimension is its dimension.

## Differences from the handbook

* The handbook takes a model `A` of a valuation `ν` and its local ring `S = S_A`, and it uses Lemma 14.28.1 to show that `S[K']` is the local ring of `ν'` on `A[K']`. Here `S` is any `K`-algebra, and the hypothesis on the valuation is replaced by the hypothesis `κ = K` on the residue field. In the setting of the handbook, `κ = K` is part 1 of Lemma 14.28.2. The handbook also allows an infinite algebraic extension `K'`. Here `L` is finite over `K`.
* Of Lemma 14.28.1, only the first step of the proof of part 1 is in Lean: the valuation is trivial on `K'`. The formula `ν'(∑ aᵢθᵢ) = min ν(aᵢ)`, the uniqueness of `ν'` and part 3 are not in Lean. Part 1 of Lemma 14.28.2, the claim `S[K'] = A'_{𝔭'}` of part 2 and the first claim of part 3 are not in Lean.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989, Theorem 15.1.
* Volume 9, Section 14.28 of the handbook.
-/

open IsLocalRing TensorProduct

namespace Singularity.T0RationalDescent

variable (K L S : Type*) [Field K] [Field L] [Algebra K L] [CommRing S] [Algebra K S]

/-! ### The map to `L ⊗[K] κ` -/

section Residue

variable [IsLocalRing S]

/-- The map `L ⊗[K] S → L ⊗[K] κ`, where `κ` is the residue field of `S`. -/
noncomputable abbrev residueMap : L ⊗[K] S →ₐ[K] L ⊗[K] ResidueField S :=
  Algebra.TensorProduct.map (AlgHom.id K L) (IsScalarTower.toAlgHom K S (ResidueField S))

theorem residueMap_surjective : Function.Surjective (residueMap K L S) :=
  Algebra.TensorProduct.map_surjective _ _ Function.surjective_id (residue_surjective (R := S))

variable {K L S}

/-- If `K → κ` is surjective, then it is an isomorphism of `K`-algebras. -/
noncomputable def residueEquiv (h : Function.Surjective (algebraMap K (ResidueField S))) :
    K ≃ₐ[K] ResidueField S :=
  AlgEquiv.ofBijective (Algebra.ofId K (ResidueField S)) ⟨(algebraMap K _).injective, h⟩

/-- If `κ = K`, then `L ⊗[K] κ = L`. -/
noncomputable def fieldEquiv (h : Function.Surjective (algebraMap K (ResidueField S))) :
    L ⊗[K] ResidueField S ≃ₐ[K] L :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (residueEquiv h).symm).trans
    (Algebra.TensorProduct.rid K K L)

/-- If `κ = K`, then the map `L ⊗[K] S → L ⊗[K] κ = L`. -/
noncomputable def toField (h : Function.Surjective (algebraMap K (ResidueField S))) :
    L ⊗[K] S →ₐ[K] L :=
  (fieldEquiv h).toAlgHom.comp (residueMap K L S)

theorem toField_tmul_one (h : Function.Surjective (algebraMap K (ResidueField S))) (l : L) :
    toField h (l ⊗ₜ[K] (1 : S)) = l := by
  change fieldEquiv h (residueMap K L S (l ⊗ₜ 1)) = l
  simp [fieldEquiv, residueMap]

theorem toField_surjective (h : Function.Surjective (algebraMap K (ResidueField S))) :
    Function.Surjective (toField h (L := L)) :=
  fun l => ⟨l ⊗ₜ 1, toField_tmul_one h l⟩

theorem ker_toField_eq (h : Function.Surjective (algebraMap K (ResidueField S))) :
    RingHom.ker (toField h (L := L)) = RingHom.ker (residueMap K L S) := by
  ext x
  simp only [RingHom.mem_ker]
  change fieldEquiv h (residueMap K L S x) = 0 ↔ _
  exact map_eq_zero_iff _ (fieldEquiv h).injective

/-- If `κ = K`, then `L ⊗[K] κ` is a field. -/
theorem isField_tensorProduct (h : Function.Surjective (algebraMap K (ResidueField S))) :
    IsField (L ⊗[K] ResidueField S) :=
  (fieldEquiv h).toMulEquiv.isField (Field.toIsField L)

end Residue

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-! ### The algebra over `S` -/

section Algebra

/-- The isomorphism `S ⊗[K] L ≃ L ⊗[K] S` of `S`-algebras. -/
noncomputable def commEquiv : S ⊗[K] L ≃ₐ[S] L ⊗[K] S :=
  AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm K S L).toRingEquiv) fun s => by
    simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.right_algebraMap_apply]

/-- Lemma 14.28.2, part 2: `L ⊗[K] S` is a free `S`-module. -/
theorem module_free : Module.Free S (L ⊗[K] S) :=
  Module.Free.of_equiv (commEquiv K L S).toLinearEquiv

/-- Lemma 14.28.2, part 2: if `L` is finite over `K`, then `L ⊗[K] S` is a finite `S`-module. -/
theorem module_finite [FiniteDimensional K L] : Module.Finite S (L ⊗[K] S) :=
  Module.Finite.equiv (commEquiv K L S).toLinearEquiv

/-- The map `S → L ⊗[K] S` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap S (L ⊗[K] S)) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective

/-- Lemma 14.28.2, part 3, second claim: `I S' ∩ S = I` for each ideal `I` of `S`. -/
theorem comap_map_eq [Nontrivial S] (I : Ideal S) :
    (I.map (algebraMap S (L ⊗[K] S))).comap (algebraMap S (L ⊗[K] S)) = I := by
  have := module_free K L S
  have : Nontrivial (L ⊗[K] S) := (algebraMap_injective K L S).nontrivial
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

/-- Lemma 14.28.2, part 4, first claim: if `L` is finite over `K`, then `dim L ⊗[K] S = dim S`. -/
theorem ringKrullDim_tensorProduct [FiniteDimensional K L] :
    ringKrullDim (L ⊗[K] S) = ringKrullDim S := by
  have := module_finite K L S
  have : FaithfulSMul S (L ⊗[K] S) :=
    (faithfulSMul_iff_algebraMap_injective S _).mpr (algebraMap_injective K L S)
  exact Singularity.Algebra.ringKrullDim_eq_of_isIntegral

/-- If `S` is noetherian and `L` is finite over `K`, then `L ⊗[K] S` is noetherian. -/
theorem isNoetherianRing_tensorProduct [FiniteDimensional K L] [IsNoetherianRing S] :
    IsNoetherianRing (L ⊗[K] S) := by
  have := module_finite K L S
  exact isNoetherian_of_tower S inferInstance

end Algebra

/-! ### The local ring -/

section Local

variable [IsLocalRing S]

/-- The kernel of `L ⊗[K] S → L ⊗[K] κ` is `𝔪 (L ⊗[K] S)`. -/
theorem ker_residueMap :
    RingHom.ker (residueMap K L S) = (maximalIdeal S).map (algebraMap S (L ⊗[K] S)) := by
  rw [Algebra.TensorProduct.lTensor_ker _ (residue_surjective (R := S))]
  congr 1
  ext x
  simp [RingHom.mem_ker, ResidueField.algebraMap_eq, residue_eq_zero_iff]

/-- Each maximal ideal of `L ⊗[K] S` contains `𝔪 (L ⊗[K] S)`. -/
theorem map_le_of_isMaximal [FiniteDimensional K L] (M : Ideal (L ⊗[K] S)) [M.IsMaximal] :
    (maximalIdeal S).map (algebraMap S (L ⊗[K] S)) ≤ M := by
  have := module_finite K L S
  exact Singularity.Algebra.map_maximalIdeal_le_of_isMaximal M

/-- Lemma 14.28.2, part 2: if `L ⊗[K] κ` is a field, then `𝔪 (L ⊗[K] S)` is a maximal ideal. -/
theorem isMaximal_map_of_isField (h : IsField (L ⊗[K] ResidueField S)) :
    ((maximalIdeal S).map (algebraMap S (L ⊗[K] S))).IsMaximal := by
  rw [← ker_residueMap, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective (residueMap_surjective K L S)).toMulEquiv.isField h

/-- Lemma 14.28.2, part 2: if `L` is finite over `K` and `L ⊗[K] κ` is a field, then each maximal ideal of `L ⊗[K] S` is `𝔪 (L ⊗[K] S)`. -/
theorem eq_map_of_isField [FiniteDimensional K L] (h : IsField (L ⊗[K] ResidueField S))
    (M : Ideal (L ⊗[K] S)) (hM : M.IsMaximal) :
    M = (maximalIdeal S).map (algebraMap S (L ⊗[K] S)) :=
  Singularity.Algebra.eq_of_isMaximal_of_forall_le (isMaximal_map_of_isField K L S h)
    (fun M _ => map_le_of_isMaximal K L S M) M hM

/-- Lemma 14.28.2, part 2: if `L` is finite over `K` and `L ⊗[K] κ` is a field, then `L ⊗[K] S` is a local ring. -/
theorem isLocalRing_of_isField [FiniteDimensional K L] (h : IsField (L ⊗[K] ResidueField S)) :
    IsLocalRing (L ⊗[K] S) := by
  have : Nontrivial (L ⊗[K] S) := (algebraMap_injective K L S).nontrivial
  exact Singularity.Algebra.isLocalRing_of_forall_eq (eq_map_of_isField K L S h)

/-- Lemma 14.28.2, part 2: if `L` is finite over `K` and `L ⊗[K] κ` is a field, then the maximal ideal of `L ⊗[K] S` is `𝔪 (L ⊗[K] S)`. -/
theorem maximalIdeal_eq_of_isField [FiniteDimensional K L] (h : IsField (L ⊗[K] ResidueField S))
    [IsLocalRing (L ⊗[K] S)] :
    maximalIdeal (L ⊗[K] S) = (maximalIdeal S).map (algebraMap S (L ⊗[K] S)) :=
  Singularity.Algebra.maximalIdeal_eq_of_forall_eq (eq_map_of_isField K L S h)

/-! ### The rational case: `κ = K` -/

section Rational

variable {K L S}
variable (h : Function.Surjective (algebraMap K (ResidueField S)))
include h

theorem ker_toField :
    RingHom.ker (toField h (L := L)) = (maximalIdeal S).map (algebraMap S (L ⊗[K] S)) := by
  rw [ker_toField_eq, ker_residueMap]

/-- **Lemma 14.28.2, part 2.** If `L` is finite over `K` and `κ = K`, then `L ⊗[K] S` is a local ring. -/
theorem isLocalRing_tensorProduct [FiniteDimensional K L] : IsLocalRing (L ⊗[K] S) :=
  isLocalRing_of_isField K L S (isField_tensorProduct h)

/-- **Lemma 14.28.2, part 2.** If `L` is finite over `K` and `κ = K`, then the maximal ideal of `L ⊗[K] S` is `𝔪 (L ⊗[K] S)`. -/
theorem maximalIdeal_tensorProduct [FiniteDimensional K L] [IsLocalRing (L ⊗[K] S)] :
    maximalIdeal (L ⊗[K] S) = (maximalIdeal S).map (algebraMap S (L ⊗[K] S)) :=
  maximalIdeal_eq_of_isField K L S (isField_tensorProduct h)

/-- If `L` is finite over `K` and `κ = K`, then the map `L → κ'` to the residue field of `L ⊗[K] S` is surjective. -/
theorem algebraMap_residueField_surjective [FiniteDimensional K L] [IsLocalRing (L ⊗[K] S)] :
    Function.Surjective (algebraMap L (ResidueField (L ⊗[K] S))) := by
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  refine ⟨toField h x, ?_⟩
  rw [IsScalarTower.algebraMap_apply L (L ⊗[K] S), ResidueField.algebraMap_eq, ← sub_eq_zero,
    ← map_sub, residue_eq_zero_iff, maximalIdeal_tensorProduct h, ← ker_toField h,
    RingHom.mem_ker, map_sub, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, toField_tmul_one, sub_self]

omit h in
/-- The dimension of `L ⊗[K] 𝔪/𝔪²` over `L`, for an ideal `J = 𝔪 (L ⊗[K] S)`. -/
theorem finrank_cotangent_map (J : Ideal (L ⊗[K] S))
    (hJ : J = (maximalIdeal S).map
      (Algebra.TensorProduct.includeRight.toRingHom : S →+* L ⊗[K] S)) :
    Module.finrank L J.Cotangent = Module.finrank K (maximalIdeal S).Cotangent := by
  subst hJ
  rw [← ((maximalIdeal S).tensorCotangentEquiv K L).finrank_eq, Module.finrank_baseChange]

/-- The dimension of `𝔪/𝔪²` over `K` is its dimension over `κ`. -/
theorem finrank_cotangentSpace_eq :
    Module.finrank K (CotangentSpace S) = Module.finrank (ResidueField S) (CotangentSpace S) := by
  have : IsScalarTower K (ResidueField S) (CotangentSpace S) :=
    IsScalarTower.of_algebraMap_smul fun k x => by
      rw [IsScalarTower.algebraMap_apply K S (ResidueField S), algebraMap_smul, algebraMap_smul]
  rw [← Module.finrank_mul_finrank K (ResidueField S) (CotangentSpace S),
    ← (residueEquiv h).toLinearEquiv.finrank_eq, Module.finrank_self, one_mul]

/-- **Lemma 14.28.2, part 4, second claim.** If `S` is a noetherian local ring with `κ = K` and `L` is finite over `K`, then `𝔪'/𝔪'²` over `L` and `𝔪/𝔪²` over `K` have the same dimension. -/
theorem finrank_cotangentSpace_tensorProduct [FiniteDimensional K L] [IsLocalRing (L ⊗[K] S)] :
    Module.finrank (ResidueField (L ⊗[K] S)) (CotangentSpace (L ⊗[K] S)) =
      Module.finrank (ResidueField S) (CotangentSpace S) := by
  have : IsScalarTower L (ResidueField (L ⊗[K] S)) (CotangentSpace (L ⊗[K] S)) :=
    IsScalarTower.of_algebraMap_smul fun k x => by
      rw [IsScalarTower.algebraMap_apply L (L ⊗[K] S) (ResidueField (L ⊗[K] S)), algebraMap_smul,
        algebraMap_smul]
  have hL : Module.finrank L (ResidueField (L ⊗[K] S)) = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId L (ResidueField (L ⊗[K] S)))
      ⟨(algebraMap L _).injective, algebraMap_residueField_surjective h⟩).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  rw [← finrank_cotangentSpace_eq h, ← one_mul (Module.finrank (ResidueField (L ⊗[K] S)) _), ← hL,
    Module.finrank_mul_finrank]
  exact finrank_cotangent_map _ (maximalIdeal_tensorProduct h)

/-- **Lemma 14.28.2, part 4, second claim.** If `S` is a noetherian local ring with `κ = K` and `L` is finite over `K`, then `L ⊗[K] S` and `S` have the same embedding dimension. -/
theorem spanFinrank_maximalIdeal_tensorProduct [FiniteDimensional K L] [IsNoetherianRing S]
    [IsLocalRing (L ⊗[K] S)] :
    (maximalIdeal (L ⊗[K] S)).spanFinrank = (maximalIdeal S).spanFinrank := by
  have := isNoetherianRing_tensorProduct K L S
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, finrank_cotangentSpace_tensorProduct h]

/-- **Lemma 14.28.2, part 4.** If `S` is a noetherian local ring with `κ = K` and `L` is finite over `K`, then `L ⊗[K] S` is a regular local ring if and only if `S` is a regular local ring. -/
theorem isRegularLocalRing_tensorProduct_iff [FiniteDimensional K L] [IsNoetherianRing S] :
    IsRegularLocalRing (L ⊗[K] S) ↔ IsRegularLocalRing S := by
  have := isLocalRing_tensorProduct h (L := L)
  have := isNoetherianRing_tensorProduct K L S
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, spanFinrank_maximalIdeal_tensorProduct h,
    ringKrullDim_tensorProduct]

end Rational

end Local

/-! ### Lemma 14.28.1: the valuation on the constants -/

section Valuation

variable {K} {F : Type*} [Field F] [Algebra K F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Lemma 14.28.1, proof of part 1, first step: if `v ≤ 1` on `K` and `x` is integral over `K`, then `v(x) ≤ 1`. -/
theorem valuation_le_one_of_isIntegral (v : Valuation F Γ)
    (hv : ∀ c : K, v (algebraMap K F c) ≤ 1) {x : F} (hx : IsIntegral K x) : v x ≤ 1 := by
  let : Algebra K v.integer := ((algebraMap K F).codRestrict v.integer hv).toAlgebra
  have : IsScalarTower K v.integer F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers v).mem_of_integral hx.tower_top

/-- Lemma 14.28.1, proof of part 1, first step: if `v` is trivial on `K`, then `v` is trivial on each nonzero element that is algebraic over `K`. So `v` is trivial on `K'`. -/
theorem valuation_eq_one_of_isIntegral (v : Valuation F Γ)
    (hv : ∀ c : K, v (algebraMap K F c) ≤ 1) {x : F} (hx : IsIntegral K x) (h0 : x ≠ 0) :
    v x = 1 := by
  have h1 := valuation_le_one_of_isIntegral v hv hx
  have h2 := valuation_le_one_of_isIntegral v hv hx.inv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).mpr h0)] at h2
  exact le_antisymm h1 h2

end Valuation

end Singularity.T0RationalDescent
