/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GenericFormalFibre

/-!
# The completion of a finite extension of a discrete valuation ring

This file proves Step 2 of the proof of Volume 1, Proposition 5.3.8 of the handbook, in a general form. Let `R` be a discrete valuation ring with completion `R̂`. Let `R'` be a discrete valuation ring that is a finite `R`-algebra, with an injective structure map `R → R'`. Then `R' ⊗_R R̂` is a domain.

The proof follows the handbook. First we work in a general setting. Let `R` be a Noetherian ring with an ideal `I`, and let `S` be a finite `R`-algebra with an ideal `J`. Suppose that `I S ≤ J` and that `J ^ c ≤ I S` for some `c`. There is a natural map of `R`-algebras from `R̂ ⊗_R S` to the `J`-adic completion `Ŝ` of `S`, where `R̂` is the `I`-adic completion of `R`. By Theorem 4.2.6 (`AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian`), the module `R̂ ⊗_R S` is the `I`-adic completion of `S`, that is the limit of the system `(S ⧸ I ^ n S)`. The two conditions on `J` make the systems `(S ⧸ I ^ n S)` and `(S ⧸ J ^ n)` cofinal. So the map `R̂ ⊗_R S → Ŝ` is an isomorphism.

In the application, `I` is the maximal ideal of `R` and `J` is the maximal ideal of `R'`. The ideal `I R'` is a nonzero ideal of the discrete valuation ring `R'`, so it is a power of `J`. Thus `R' ⊗_R R̂` is isomorphic to the completion of `R'` at its maximal ideal. This completion is a domain (`Singularity.Algebra.isDomain_adicCompletion_of_isDiscreteValuationRing`).

## Main results

* `Singularity.Algebra.tensorAdicCompletionAlgHom`: the natural map of `R`-algebras from `R̂ ⊗_R S` to the `J`-adic completion of `S`, for `I S ≤ J`.
* `Singularity.Algebra.tensorAdicCompletionAlgHom_injective`: this map is injective if `R` is Noetherian, `S` is a finite `R`-module and `J ^ c ≤ I S`.
* `Singularity.Algebra.tensorAdicCompletionAlgHom_surjective`: under the same conditions, this map is surjective.
* `Singularity.Algebra.tensorAdicCompletionAlgEquiv`: under the same conditions, `R̂ ⊗_R S` is isomorphic to the `J`-adic completion of `S`.
* `Singularity.Algebra.tensorProductAdicCompletionAlgEquivOfIsDiscreteValuationRing`: for a finite extension `R → R'` of discrete valuation rings, `R' ⊗_R R̂` is isomorphic to the completion of `R'`.
* `Singularity.Algebra.isDomain_tensorProduct_adicCompletion_of_isDiscreteValuationRing`: Step 2 of the proof of Proposition 5.3.8. For a finite extension `R → R'` of discrete valuation rings, `R' ⊗_R R̂` is a domain.

## References

* [AM69] M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra.
* [Nag62] M. Nagata, Local rings.
-/

universe u

open IsLocalRing TensorProduct

namespace Singularity.Algebra

section General

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (J : Ideal S)

/-- If `I S ≤ J`, then the contraction of `J ^ n` to `R` contains `I ^ n`. -/
theorem pow_le_comap_pow_of_map_le (hIJ : I.map (algebraMap R S) ≤ J) (n : ℕ) :
    I ^ n ≤ (J ^ n).comap (algebraMap R S) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono hIJ n

/-- If `I S ≤ J`, then the submodule `I ^ n S` of `S` is contained in `J ^ n`. -/
theorem mem_pow_of_mem_pow_smul_top (hIJ : I.map (algebraMap R S) ≤ J) {n : ℕ} {y : S}
    (hy : y ∈ (I ^ n • ⊤ : Submodule R S)) : y ∈ J ^ n := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at hy
  exact Ideal.pow_right_mono hIJ n hy

/-- If `J ^ c ≤ I S`, then `J ^ (c n + n)` is contained in the submodule `I ^ n S` of `S`. -/
theorem mem_pow_smul_top_of_mem_pow {c : ℕ} (hc : J ^ c ≤ I.map (algebraMap R S)) {n : ℕ}
    {y : S} (hy : y ∈ J ^ (c * n + n)) : y ∈ (I ^ n • ⊤ : Submodule R S) := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
  have h : J ^ (c * n + n) ≤ I.map (algebraMap R S) ^ n :=
    calc J ^ (c * n + n) ≤ J ^ (c * n) := Ideal.pow_le_pow_right (Nat.le_add_right _ _)
      _ = (J ^ c) ^ n := pow_mul J c n
      _ ≤ I.map (algebraMap R S) ^ n := Ideal.pow_right_mono hc n
  exact h hy

/-- The natural `R`-linear map from `S ⧸ I ^ n S` to `S ⧸ J ^ n`, for `I S ≤ J`. -/
noncomputable def adicQuotientMapPow (hIJ : I.map (algebraMap R S) ≤ J) (n : ℕ) :
    S ⧸ (I ^ n • ⊤ : Submodule R S) →ₗ[R] S ⧸ J ^ n :=
  Submodule.liftQ _ (Ideal.Quotient.mkₐ R (J ^ n)).toLinearMap fun y hy => by
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact mem_pow_of_mem_pow_smul_top I J hIJ hy

/-- The map `S ⧸ I ^ n S → S ⧸ J ^ n` sends the class of `y` to the class of `y`. -/
theorem adicQuotientMapPow_mk (hIJ : I.map (algebraMap R S) ≤ J) (n : ℕ) (y : S) :
    adicQuotientMapPow I J hIJ n (Submodule.Quotient.mk y) = Ideal.Quotient.mk (J ^ n) y :=
  rfl

/-- Let `I S ≤ J` and `J ^ c ≤ I S`. Let `x` be an element of the `I`-adic completion of `S`. If the image of each component of `x` in `S ⧸ J ^ n` is zero, then `x` is zero. This is the cofinality of the two systems of quotients. -/
theorem adicCompletion_eq_zero_of_adicQuotientMapPow_eq_zero
    (hIJ : I.map (algebraMap R S) ≤ J) {c : ℕ} (hc : J ^ c ≤ I.map (algebraMap R S))
    (x : AdicCompletion I S) (hx : ∀ n, adicQuotientMapPow I J hIJ n (x.val n) = 0) :
    x = 0 := by
  ext n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (c * n + n))
  have h1 : y ∈ J ^ (c * n + n) := by
    have h := hx (c * n + n)
    rwa [← hy, adicQuotientMapPow_mk, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [AdicCompletion.val_zero_apply, ← x.property (Nat.le_add_left n (c * n)), ← hy]
  show (Submodule.Quotient.mk y : S ⧸ (I ^ n • ⊤ : Submodule R S)) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_pow_smul_top_of_mem_pow I J hc h1)

/-- The natural map of `R`-algebras from the `I`-adic completion of `R` to the `J`-adic completion of `S`, for `I S ≤ J`. -/
noncomputable def adicCompletionAlgHomOfMapLE (hIJ : I.map (algebraMap R S) ≤ J) :
    AdicCompletion I R →ₐ[R] AdicCompletion J S :=
  AdicCompletion.liftAlgHom J
    (fun n => (Ideal.quotientMapₐ (J ^ n) (Algebra.ofId R S)
      (pow_le_comap_pow_of_map_le I J hIJ n)).comp (AdicCompletion.evalₐ I n))
    (fun {m n} hle => by
      ext r
      obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I R r
      have hx : x.val n - x.val m ∈ I ^ m :=
        Ideal.Quotient.eq.1 (AdicCompletion.Ideal.mk_eq_mk I hle x)
      simp only [AlgHom.comp_apply, AdicCompletion.evalₐ_mk]
      change Ideal.Quotient.mk (J ^ m) (algebraMap R S (x.val n)) =
        Ideal.Quotient.mk (J ^ m) (algebraMap R S (x.val m))
      rw [Ideal.Quotient.eq, ← map_sub]
      exact pow_le_comap_pow_of_map_le I J hIJ m hx)

/-- The natural map of `R`-algebras from `R̂ ⊗_R S` to the `J`-adic completion of `S`, for `I S ≤ J`. Here `R̂` is the `I`-adic completion of `R`. -/
noncomputable def tensorAdicCompletionAlgHom (hIJ : I.map (algebraMap R S) ≤ J) :
    AdicCompletion I R ⊗[R] S →ₐ[R] AdicCompletion J S :=
  Algebra.TensorProduct.productMap (adicCompletionAlgHomOfMapLE I J hIJ)
    (IsScalarTower.toAlgHom R S (AdicCompletion J S))

/-- The map `R̂ ⊗_R S → Ŝ` sends `r ⊗ y` to the product of the images of `r` and `y`. -/
theorem tensorAdicCompletionAlgHom_tmul (hIJ : I.map (algebraMap R S) ≤ J)
    (r : AdicCompletion I R) (y : S) :
    tensorAdicCompletionAlgHom I J hIJ (r ⊗ₜ y) =
      adicCompletionAlgHomOfMapLE I J hIJ r * AdicCompletion.of J S y :=
  rfl

/-- The map `R̂ ⊗_R S → Ŝ` is compatible with the map from the `I`-adic completion of `S` to the quotients `S ⧸ J ^ n`. -/
theorem adicQuotientMapPow_ofTensorProduct (hIJ : I.map (algebraMap R S) ≤ J)
    (t : AdicCompletion I R ⊗[R] S) (n : ℕ) :
    adicQuotientMapPow I J hIJ n ((AdicCompletion.ofTensorProduct I S t).val n) =
      AdicCompletion.evalₐ J n (tensorAdicCompletionAlgHom I J hIJ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r y =>
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I R r
    have h : (AdicCompletion.ofTensorProduct I S (AdicCompletion.mk I R x ⊗ₜ y)).val n =
        Submodule.Quotient.mk (x.val n • y) := rfl
    rw [h, adicQuotientMapPow_mk, tensorAdicCompletionAlgHom_tmul]
    simp only [map_mul, adicCompletionAlgHomOfMapLE, AdicCompletion.evalₐ_of, Algebra.smul_def]
    rfl
  | add a b ha hb =>
    simp only [map_add, AdicCompletion.val_add_apply, ha, hb]

/-- Let `R` be Noetherian, let `S` be a finite `R`-module, and let `I S ≤ J` and `J ^ c ≤ I S`. Then the map `R̂ ⊗_R S → Ŝ` is injective. -/
theorem tensorAdicCompletionAlgHom_injective [IsNoetherianRing R] [Module.Finite R S]
    (hIJ : I.map (algebraMap R S) ≤ J) {c : ℕ} (hc : J ^ c ≤ I.map (algebraMap R S)) :
    Function.Injective (tensorAdicCompletionAlgHom I J hIJ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  apply (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I S).1
  rw [map_zero]
  refine adicCompletion_eq_zero_of_adicQuotientMapPow_eq_zero I J hIJ hc _ fun n => ?_
  rw [adicQuotientMapPow_ofTensorProduct, ht, map_zero]

/-- Let `z` be an element of the `J`-adic completion of `S`, and let `k ≤ l`. If the class of `y` in `S ⧸ J ^ l` is the component of `z`, then the class of `y` in `S ⧸ J ^ k` is the component of `z`. -/
theorem quotient_mk_eq_evalₐ_of_le {k l : ℕ} (hkl : k ≤ l) (z : AdicCompletion J S) {y : S}
    (hy : Ideal.Quotient.mk (J ^ l) y = AdicCompletion.evalₐ J l z) :
    Ideal.Quotient.mk (J ^ k) y = AdicCompletion.evalₐ J k z := by
  obtain ⟨w, rfl⟩ := AdicCompletion.mk_surjective J S z
  rw [AdicCompletion.evalₐ_mk] at hy ⊢
  rw [← AdicCompletion.Ideal.mk_eq_mk J hkl w, Ideal.Quotient.eq]
  exact Ideal.pow_le_pow_right hkl (Ideal.Quotient.eq.1 hy)

/-- Let `R` be Noetherian, let `S` be a finite `R`-module, and let `I S ≤ J` and `J ^ c ≤ I S`. Then the map `R̂ ⊗_R S → Ŝ` is surjective. -/
theorem tensorAdicCompletionAlgHom_surjective [IsNoetherianRing R] [Module.Finite R S]
    (hIJ : I.map (algebraMap R S) ≤ J) {c : ℕ} (hc : J ^ c ≤ I.map (algebraMap R S)) :
    Function.Surjective (tensorAdicCompletionAlgHom I J hIJ) := by
  intro z
  choose y hy using fun n => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J (c * n + n) z)
  have hcauchy : AdicCompletion.IsAdicCauchy I S y := by
    intro m n hmn
    rw [SModEq.sub_mem]
    apply mem_pow_smul_top_of_mem_pow I J hc
    rw [← Ideal.Quotient.eq, hy m]
    exact (quotient_mk_eq_evalₐ_of_le J
      (Nat.add_le_add (Nat.mul_le_mul_left c hmn) hmn) z (hy n)).symm
  obtain ⟨t, ht⟩ := (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I S).2
    (AdicCompletion.mk I S ⟨y, hcauchy⟩)
  refine ⟨t, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [← adicQuotientMapPow_ofTensorProduct, ht]
  exact quotient_mk_eq_evalₐ_of_le J (Nat.le_add_left n (c * n)) z (hy n)

/-- Completion as a tensor product, for two cofinal systems of ideals. Let `R` be Noetherian, let `S` be a finite `R`-module, and let `I S ≤ J` and `J ^ c ≤ I S`. Then `R̂ ⊗_R S` is isomorphic to the `J`-adic completion of `S` as an `R`-algebra. -/
noncomputable def tensorAdicCompletionAlgEquiv [IsNoetherianRing R] [Module.Finite R S]
    (hIJ : I.map (algebraMap R S) ≤ J) {c : ℕ} (hc : J ^ c ≤ I.map (algebraMap R S)) :
    AdicCompletion I R ⊗[R] S ≃ₐ[R] AdicCompletion J S :=
  AlgEquiv.ofBijective (tensorAdicCompletionAlgHom I J hIJ)
    ⟨tensorAdicCompletionAlgHom_injective I J hIJ hc,
      tensorAdicCompletionAlgHom_surjective I J hIJ hc⟩

end General

section Local

variable (R S : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
  [Algebra.IsIntegral R S]

/-- Let `R → S` be an integral map of local rings. Then the maximal ideal of `R` maps into the maximal ideal of `S`. This holds because the maximal ideal of `S` contracts to a maximal ideal of `R`. -/
theorem map_maximalIdeal_le_maximalIdeal_of_isIntegral :
    (maximalIdeal R).map (algebraMap R S) ≤ maximalIdeal S := by
  rw [Ideal.map_le_iff_le_comap]
  have h : ((maximalIdeal S).comap (algebraMap R S)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R S)
      (fun x => Algebra.IsIntegral.isIntegral x) (maximalIdeal S)
  rw [IsLocalRing.eq_maximalIdeal h]

end Local

section DVR

variable (R R' : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']

/-- Let `R → R'` be an injective map of discrete valuation rings. Then the extension of the maximal ideal of `R` to `R'` is a power of the maximal ideal of `R'`. -/
theorem exists_maximalIdeal_pow_eq_map_maximalIdeal
    (hinj : Function.Injective (algebraMap R R')) :
    ∃ e : ℕ, maximalIdeal R' ^ e = (maximalIdeal R).map (algebraMap R R') := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hne : (maximalIdeal R).map (algebraMap R R') ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective hinj]
    exact IsDiscreteValuationRing.not_a_field R
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  exact ⟨e, by
    rw [he, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.span_singleton_pow]⟩

/-- Let `R → R'` be an injective finite map of discrete valuation rings, and let `R̂` be the completion of `R`. Then `R̂ ⊗_R R'` is isomorphic to the completion of `R'` at its maximal ideal. -/
noncomputable def adicCompletionTensorProductAlgEquivOfIsDiscreteValuationRing
    [Module.Finite R R'] (hinj : Function.Injective (algebraMap R R')) :
    AdicCompletion (maximalIdeal R) R ⊗[R] R' ≃ₐ[R] AdicCompletion (maximalIdeal R') R' :=
  tensorAdicCompletionAlgEquiv (maximalIdeal R) (maximalIdeal R')
    (map_maximalIdeal_le_maximalIdeal_of_isIntegral R R')
    (exists_maximalIdeal_pow_eq_map_maximalIdeal R R' hinj).choose_spec.le

/-- Let `R → R'` be an injective finite map of discrete valuation rings, and let `R̂` be the completion of `R`. Then `R' ⊗_R R̂` is isomorphic to the completion of `R'` at its maximal ideal. This is the first part of Step 2 of the proof of Volume 1, Proposition 5.3.8 of the handbook. -/
noncomputable def tensorProductAdicCompletionAlgEquivOfIsDiscreteValuationRing
    [Module.Finite R R'] (hinj : Function.Injective (algebraMap R R')) :
    R' ⊗[R] AdicCompletion (maximalIdeal R) R ≃ₐ[R] AdicCompletion (maximalIdeal R') R' :=
  (Algebra.TensorProduct.comm R R' (AdicCompletion (maximalIdeal R) R)).trans
    (adicCompletionTensorProductAlgEquivOfIsDiscreteValuationRing R R' hinj)

/-- Let `R → R'` be an injective finite map of discrete valuation rings, and let `R̂` be the completion of `R`. Then `R̂ ⊗_R R'` is a domain. -/
theorem isDomain_adicCompletion_tensorProduct_of_isDiscreteValuationRing [Module.Finite R R']
    (hinj : Function.Injective (algebraMap R R')) :
    IsDomain (AdicCompletion (maximalIdeal R) R ⊗[R] R') :=
  Function.Injective.isDomain _
    (adicCompletionTensorProductAlgEquivOfIsDiscreteValuationRing R R' hinj).injective

/-- Volume 1, Proposition 5.3.8 of the handbook, Step 2. Let `R → R'` be an injective finite map of discrete valuation rings, and let `R̂` be the completion of `R`. Then `R' ⊗_R R̂` is a domain, because it is isomorphic to the completion of `R'`, and this completion is a domain. -/
theorem isDomain_tensorProduct_adicCompletion_of_isDiscreteValuationRing [Module.Finite R R']
    (hinj : Function.Injective (algebraMap R R')) :
    IsDomain (R' ⊗[R] AdicCompletion (maximalIdeal R) R) :=
  Function.Injective.isDomain _
    (tensorProductAdicCompletionAlgEquivOfIsDiscreteValuationRing R R' hinj).injective

end DVR

end Singularity.Algebra
