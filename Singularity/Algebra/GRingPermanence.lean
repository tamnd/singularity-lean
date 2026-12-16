/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Completion
import Singularity.Algebra.ExcellenceCores
import Singularity.Algebra.Regular
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Localizations of G-rings and the reduced and normal properties of the completion

This file proves parts of Volume 1, Theorem 5.1.7 of the handbook (Grothendieck). It gives part 1 for localizations, and it gives part 3 for the reduced property. For the normal property, it gives the direction from the completion to the ring.

Part 1 for localizations follows from the definitions. Let `M` be a submonoid of a G-ring `A`, and let `P` be a prime of `M⁻¹A`. The local ring of `M⁻¹A` at `P` is isomorphic to the local ring of `A` at the preimage of `P`. An isomorphism of local rings gives an isomorphism of their completions, and an isomorphism of the formal fibres. So it is sufficient to show that a regular homomorphism stays regular along ring isomorphisms. The file proves this transport in general.

For part 3, let `A` be a Noetherian local ring with completion `Â`. The map `A → Â` is injective and faithfully flat. So `A` is reduced if `Â` is reduced, and `A` is an integrally closed domain if `Â` is an integrally closed domain. These directions do not need the G-ring property. For the converse for the reduced property, let `A` be a reduced G-ring. Then `A → Â` is regular. The map from `A` to the finite product of the residue fields at the minimal primes is injective, because `A` is reduced. Since `Â` is flat over `A`, the map from `Â` to the product of the formal fibres at the minimal primes is injective. Each formal fibre is regular, so it is reduced. Thus `Â` is reduced.

## Main results

* `Singularity.Algebra.IsGRing.localization`: a localization `M⁻¹A` of a G-ring `A` is a G-ring.
* `Singularity.Algebra.IsGRing.of_isLocalization`: the same result for an arbitrary localization `B` of `A` at a submonoid.
* `Singularity.Algebra.IsGRing.of_ringEquiv`: the G-ring property passes along a ring isomorphism.
* `Singularity.Algebra.IsRegularAlgebra.of_ringEquiv`: a regular homomorphism stays regular along compatible ring isomorphisms.
* `Singularity.Algebra.adicCompletionRingEquiv`: a ring isomorphism `R ≃ S` that maps `I` onto `J` gives a ring isomorphism of the `I`-adic and `J`-adic completions.
* `Singularity.Algebra.IsGRing.isRegularAlgebra_adicCompletion`: for a local G-ring `A`, the map `A → Â` is regular.
* `Singularity.Algebra.isReduced_of_flat_of_isReduced_fibre`: a flat algebra over a reduced Noetherian ring is reduced if its fibres at the minimal primes are reduced.
* `Singularity.Algebra.IsRegularAlgebra.isReduced`: a regular algebra over a reduced Noetherian ring is reduced.
* `Singularity.Algebra.IsGRing.isReduced_iff_isReduced_adicCompletion`: a Noetherian local G-ring `A` is reduced if and only if `Â` is reduced.
* `Singularity.Algebra.isDomain_of_isDomain_adicCompletion`: if `Â` is a domain, then `A` is a domain.
* `Singularity.Algebra.isIntegrallyClosed_of_faithfullyFlat`: integral closedness descends along a faithfully flat injective map of domains.
* `Singularity.Algebra.isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion`: if `Â` is an integrally closed domain, then `A` is an integrally closed domain.

## What is not proved

* This file does not prove part 1 for quotients. The file `Singularity/Algebra/GRingQuotient.lean` proves it.
* For the normal property, the direction from `A` to `Â` is not proved. It needs Serre's criterion for normality, or the ascent of normality along regular homomorphisms [Mat89, Theorem 23.9 and Corollary]. The file proves the converse direction only, for an integrally closed domain.
* Part 2 and part 4 are not in this file.

## References

* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.
* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing TensorProduct

universe u v w

namespace Singularity.Algebra

/-! ### Isomorphisms of tensor products and of completions -/

/-- Let `σ : R ≃ R'` be a ring isomorphism, and let `τ : M ≃ M'` and `ρ : N ≃ N'` be ring isomorphisms that are compatible with `σ`. Then `M ⊗_R N` and `M' ⊗_R' N'` are isomorphic rings, by `m ⊗ n ↦ τ m ⊗ ρ n`. -/
theorem exists_tensorProduct_ringEquiv {R R' M M' N N' : Type*} [CommRing R] [CommRing R']
    [CommRing M] [CommRing M'] [CommRing N] [CommRing N'] [Algebra R M] [Algebra R N]
    [Algebra R' M'] [Algebra R' N'] (σ : R ≃+* R') (τ : M ≃+* M') (ρ : N ≃+* N')
    (hτ : ∀ r, τ (algebraMap R M r) = algebraMap R' M' (σ r))
    (hρ : ∀ r, ρ (algebraMap R N r) = algebraMap R' N' (σ r)) :
    ∃ e : M ⊗[R] N ≃+* M' ⊗[R'] N', ∀ m n, e (m ⊗ₜ n) = τ m ⊗ₜ ρ n := by
  let : Algebra R (M' ⊗[R'] N') :=
    ((algebraMap R' (M' ⊗[R'] N')).comp σ.toRingHom).toAlgebra
  let : Algebra R' (M ⊗[R] N) :=
    ((algebraMap R (M ⊗[R] N)).comp σ.symm.toRingHom).toAlgebra
  let f : M →ₐ[R] M' ⊗[R'] N' :=
    { (Algebra.TensorProduct.includeLeftRingHom : M' →+* M' ⊗[R'] N').comp τ.toRingHom with
      commutes' := fun r => by
        show τ (algebraMap R M r) ⊗ₜ[R'] (1 : N') = algebraMap R' (M' ⊗[R'] N') (σ r)
        rw [hτ, Algebra.TensorProduct.algebraMap_apply] }
  let g : N →ₐ[R] M' ⊗[R'] N' :=
    { (Algebra.TensorProduct.includeRight : N' →ₐ[R'] M' ⊗[R'] N').toRingHom.comp ρ.toRingHom with
      commutes' := fun r => by
        show (1 : M') ⊗ₜ[R'] ρ (algebraMap R N r) = algebraMap R' (M' ⊗[R'] N') (σ r)
        rw [hρ, Algebra.TensorProduct.algebraMap_apply'] }
  have hτ' : ∀ r, τ.symm (algebraMap R' M' r) = algebraMap R M (σ.symm r) := fun r => by
    rw [RingEquiv.symm_apply_eq, hτ, RingEquiv.apply_symm_apply]
  have hρ' : ∀ r, ρ.symm (algebraMap R' N' r) = algebraMap R N (σ.symm r) := fun r => by
    rw [RingEquiv.symm_apply_eq, hρ, RingEquiv.apply_symm_apply]
  let f' : M' →ₐ[R'] M ⊗[R] N :=
    { (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[R] N).comp τ.symm.toRingHom with
      commutes' := fun r => by
        show τ.symm (algebraMap R' M' r) ⊗ₜ[R] (1 : N) = algebraMap R (M ⊗[R] N) (σ.symm r)
        rw [hτ', Algebra.TensorProduct.algebraMap_apply] }
  let g' : N' →ₐ[R'] M ⊗[R] N :=
    { (Algebra.TensorProduct.includeRight : N →ₐ[R] M ⊗[R] N).toRingHom.comp ρ.symm.toRingHom with
      commutes' := fun r => by
        show (1 : M) ⊗ₜ[R] ρ.symm (algebraMap R' N' r) = algebraMap R (M ⊗[R] N) (σ.symm r)
        rw [hρ', Algebra.TensorProduct.algebraMap_apply'] }
  let Φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  let Ψ := Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)
  have hΦ : ∀ m n, Φ (m ⊗ₜ n) = τ m ⊗ₜ ρ n := fun m n => by
    rw [Algebra.TensorProduct.lift_tmul]
    show (τ m ⊗ₜ[R'] (1 : N')) * ((1 : M') ⊗ₜ[R'] ρ n) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hΨ : ∀ m n, Ψ (m ⊗ₜ n) = τ.symm m ⊗ₜ ρ.symm n := fun m n => by
    rw [Algebra.TensorProduct.lift_tmul]
    show (τ.symm m ⊗ₜ[R] (1 : N)) * ((1 : M) ⊗ₜ[R] ρ.symm n) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨RingEquiv.ofRingHom Φ.toRingHom Ψ.toRingHom ?_ ?_, hΦ⟩
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      show Φ (Ψ (m ⊗ₜ n)) = m ⊗ₜ n
      rw [hΨ, hΦ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul m n =>
      show Ψ (Φ (m ⊗ₜ n)) = m ⊗ₜ n
      rw [hΦ, hΨ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

section AdicCompletionMap

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Let `f : R → S` be a ring homomorphism, and let `I`, `J` be ideals with `f(I) ⊆ J`. The maps `R̂ → R / I ^ n → S / J ^ n` are compatible with the transition maps. -/
theorem adicCompletionRingHom_compat (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp
        ((Ideal.quotientMap (I := I ^ n) (J ^ n) f (Ideal.map_le_iff_le_comap.1
          (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))).comp
          (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (I := I ^ m) (J ^ m) f (Ideal.map_le_iff_le_comap.1
        (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf m))).comp
        (AdicCompletion.evalₐ I m).toRingHom := by
  ext x
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective I R x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq, ← map_sub]
  have hr := Ideal.Quotient.eq.1 (AdicCompletion.Ideal.mk_eq_mk I hle r)
  have hIJ : (I ^ m).map f ≤ J ^ m := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hf m
  exact hIJ (Ideal.mem_map_of_mem f hr)

/-- Let `f : R → S` be a ring homomorphism, and let `I`, `J` be ideals with `f(I) ⊆ J`. This is the induced ring homomorphism from the `I`-adic completion of `R` to the `J`-adic completion of `S`. -/
noncomputable def adicCompletionRingHom (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J
    (fun n => (Ideal.quotientMap (I := I ^ n) (J ^ n) f (Ideal.map_le_iff_le_comap.1
      (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))).comp
        (AdicCompletion.evalₐ I n).toRingHom)
    (adicCompletionRingHom_compat I J f hf)

theorem evalₐ_adicCompletionRingHom (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicCompletionRingHom I J f hf x) =
      Ideal.quotientMap (I := I ^ n) (J ^ n) f (Ideal.map_le_iff_le_comap.1
        (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))
        (AdicCompletion.evalₐ I n x) := by
  unfold adicCompletionRingHom
  exact AdicCompletion.evalₐ_liftRingHom J _ (adicCompletionRingHom_compat I J f hf) n x

/-- The map of completions commutes with the maps from `R` and `S`. -/
theorem adicCompletionRingHom_algebraMap (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hf : I.map f ≤ J) (r : R) :
    adicCompletionRingHom I J f hf (algebraMap R (AdicCompletion I R) r) =
      algebraMap S (AdicCompletion J S) (f r) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_adicCompletionRingHom, AlgHom.commutes, AlgHom.commutes,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Ideal.quotientMap_mk]

theorem adicCompletionRingHom_comp_apply (I : Ideal R) (J : Ideal S) (K : Ideal T) (f : R →+* S)
    (g : S →+* T) (hf : I.map f ≤ J) (hg : J.map g ≤ K) (hgf : I.map (g.comp f) ≤ K)
    (x : AdicCompletion I R) :
    adicCompletionRingHom J K g hg (adicCompletionRingHom I J f hf x) =
      adicCompletionRingHom I K (g.comp f) hgf x := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_adicCompletionRingHom, evalₐ_adicCompletionRingHom, evalₐ_adicCompletionRingHom]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, RingHom.comp_apply]

/-- A ring isomorphism `e : R ≃ S` with `e(I) = J` induces a ring isomorphism from the `I`-adic completion of `R` to the `J`-adic completion of `S`. -/
noncomputable def adicCompletionRingEquiv (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map (e : R →+* S) = J) : AdicCompletion I R ≃+* AdicCompletion J S :=
  have h' : J.map (e.symm : S →+* R) ≤ I := by rw [← h, Ideal.map_of_equiv]
  RingEquiv.ofRingHom (adicCompletionRingHom I J e h.le)
    (adicCompletionRingHom J I e.symm h')
    (RingHom.ext fun x => by
      have hid : (e : R →+* S).comp (e.symm : S →+* R) = RingHom.id S :=
        RingHom.ext fun z => e.apply_symm_apply z
      rw [RingHom.comp_apply, adicCompletionRingHom_comp_apply J I J _ _ h' h.le
        (by rw [hid, Ideal.map_id])]
      refine AdicCompletion.ext_evalₐ fun n => ?_
      rw [evalₐ_adicCompletionRingHom]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n x)
      rw [← hy, Ideal.quotientMap_mk, hid, RingHom.id_apply, RingHom.id_apply, ← hy])
    (RingHom.ext fun x => by
      have hid : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R :=
        RingHom.ext fun z => e.symm_apply_apply z
      rw [RingHom.comp_apply, adicCompletionRingHom_comp_apply I J I _ _ h.le h'
        (by rw [hid, Ideal.map_id])]
      refine AdicCompletion.ext_evalₐ fun n => ?_
      rw [evalₐ_adicCompletionRingHom]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← hy, Ideal.quotientMap_mk, hid, RingHom.id_apply, RingHom.id_apply, ← hy])

theorem adicCompletionRingEquiv_algebraMap (e : R ≃+* S) (I : Ideal R) (J : Ideal S)
    (h : I.map (e : R →+* S) = J) (r : R) :
    adicCompletionRingEquiv e I J h (algebraMap R (AdicCompletion I R) r) =
      algebraMap S (AdicCompletion J S) (e r) :=
  adicCompletionRingHom_algebraMap I J e h.le r

end AdicCompletionMap

/-! ### Transport of regular homomorphisms along isomorphisms -/

/-- Geometric regularity passes along compatible ring isomorphisms `σ : k ≃ k'` and `τ : B ≃ B'`. For a finite extension `K` of `k'`, the field `K` is a finite extension of `k` by `σ`, and `B ⊗_k K` is isomorphic to `B' ⊗_k' K`. -/
theorem IsGeometricallyRegular.of_ringEquiv {k k' : Type u} {B : Type v} {B' : Type w} [Field k]
    [Field k'] [CommRing B] [CommRing B'] [Algebra k B] [Algebra k' B'] (σ : k ≃+* k')
    (τ : B ≃+* B') (hτ : ∀ c, τ (algebraMap k B c) = algebraMap k' B' (σ c))
    (h : IsGeometricallyRegular k B) : IsGeometricallyRegular k' B' := by
  intro K _ _ _
  let : Algebra k K := ((algebraMap k' K).comp σ.toRingHom).toAlgebra
  have : Module.Finite k K :=
    RingHom.Finite.comp (RingHom.finite_algebraMap.2 inferInstance)
      (RingHom.Finite.of_surjective _ σ.surjective)
  have := h K
  obtain ⟨e, -⟩ := exists_tensorProduct_ringEquiv σ τ (RingEquiv.refl K) hτ (fun _ => rfl)
  exact IsRegularRing.of_ringEquiv e

/-- Regularity of a homomorphism passes along compatible ring isomorphisms `e : A ≃ A'` and `f : B ≃ B'`. -/
theorem IsRegularAlgebra.of_ringEquiv {A A' : Type u} {B : Type v} {B' : Type w} [CommRing A]
    [CommRing A'] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A' B'] (e : A ≃+* A')
    (f : B ≃+* B') (hf : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a))
    (h : IsRegularAlgebra A B) : IsRegularAlgebra A' B' := by
  refine ⟨?_, fun p' _ => ?_⟩
  · have h1 : algebraMap A' B' =
        f.toRingHom.comp ((algebraMap A B).comp e.symm.toRingHom) := by
      ext a
      simp [hf]
    have h2 : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.2 h.1
    rw [← RingHom.flat_algebraMap_iff, h1]
    exact ((RingHom.Flat.of_bijective e.symm.bijective).comp h2).comp
      (RingHom.Flat.of_bijective f.bijective)
  · let p : Ideal A := p'.comap (e : A →+* A')
    have h1 : p = p'.comap (e : A →+* A') := rfl
    have h2 : p' = p.comap (e.symm : A' →+* A) := by
      ext x
      change x ∈ p' ↔ e (e.symm x) ∈ p'
      rw [RingEquiv.apply_symm_apply]
    let φ := Ideal.ResidueField.map p p' (e : A →+* A') h1
    let ψ := Ideal.ResidueField.map p' p (e.symm : A' →+* A) h2
    have hφ : ∀ a, φ (algebraMap A p.ResidueField a) = algebraMap A' p'.ResidueField (e a) :=
      fun a => Ideal.ResidueField.map_algebraMap p p' _ h1 a
    have hψ : ∀ a, ψ (algebraMap A' p'.ResidueField a) =
        algebraMap A p.ResidueField (e.symm a) :=
      fun a => Ideal.ResidueField.map_algebraMap p' p _ h2 a
    let σ : p.ResidueField ≃+* p'.ResidueField := RingEquiv.ofRingHom φ ψ
      (Ideal.ResidueField.ringHom_ext (RingHom.ext fun a => by simp [hφ, hψ]))
      (Ideal.ResidueField.ringHom_ext (RingHom.ext fun a => by simp [hφ, hψ]))
    obtain ⟨τ, hτ⟩ := exists_tensorProduct_ringEquiv e σ f hφ hf
    refine (h.2 p).of_ringEquiv σ τ fun c => ?_
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, hτ, map_one]

/-- Let `e : R ≃ R'` be an isomorphism of local rings. If `R → R̂` is regular, then `R' → R̂'` is regular. -/
theorem isRegularAlgebra_adicCompletion_of_ringEquiv {R R' : Type u} [CommRing R] [CommRing R']
    [IsLocalRing R] [IsLocalRing R'] (e : R ≃+* R')
    (h : IsRegularAlgebra R (AdicCompletion (maximalIdeal R) R)) :
    IsRegularAlgebra R' (AdicCompletion (maximalIdeal R') R') :=
  h.of_ringEquiv e (adicCompletionRingEquiv e _ _ (map_ringEquiv_maximalIdeal e))
    (adicCompletionRingEquiv_algebraMap e _ _ _)

/-! ### Localizations of G-rings -/

/-- The G-ring property passes along a ring isomorphism. -/
theorem IsGRing.of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A'] (e : A ≃+* A')
    (h : IsGRing A) : IsGRing A' := by
  intro p' _
  exact isRegularAlgebra_adicCompletion_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p'.comap e))
      (Localization.AtPrime p') e (e.map_primeCompl_comap_eq p')) (h _)

/-- Let `A` be a G-ring and let `M` be a submonoid of `A`. Then `M⁻¹A` is a G-ring (Theorem 5.1.7, part 1, for localizations). The local ring of `M⁻¹A` at a prime `P` is isomorphic to the local ring of `A` at the preimage of `P`. -/
theorem IsGRing.localization {A : Type u} [CommRing A] (h : IsGRing A) (M : Submonoid A) :
    IsGRing (Localization M) := by
  intro P _
  exact isRegularAlgebra_adicCompletion_of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P).toRingEquiv (h _)

/-- Let `A` be a G-ring and let `B` be a localization of `A` at a submonoid. Then `B` is a G-ring. -/
theorem IsGRing.of_isLocalization {A : Type u} [CommRing A] (h : IsGRing A) (M : Submonoid A)
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization M B] : IsGRing B :=
  (h.localization M).of_ringEquiv (IsLocalization.algEquiv M (Localization M) B).toRingEquiv

/-- Let `A` be a local G-ring. Then `A → Â` is regular: the formal fibres of `A` are geometrically regular. The ring `A` is isomorphic to its localization at the maximal ideal. -/
theorem IsGRing.isRegularAlgebra_adicCompletion {A : Type u} [CommRing A] [IsLocalRing A]
    (h : IsGRing A) : IsRegularAlgebra A (AdicCompletion (maximalIdeal A) A) :=
  isRegularAlgebra_adicCompletion_of_ringEquiv
    (IsLocalization.atUnits A (maximalIdeal A).primeCompl
      (S := Localization.AtPrime (maximalIdeal A))
      (fun x ↦ by simpa using! fun a ↦ a)).toRingEquiv.symm (h (maximalIdeal A))

/-! ### Reduced rings -/

/-- A regular ring is reduced, because each of its local rings is a domain. -/
theorem isReduced_of_isRegularRing (R : Type*) [CommRing R] [IsRegularRing R] : IsReduced R :=
  isReduced_ofLocalizationMaximal R fun J hJ => by
    have : J.IsPrime := hJ.isPrime
    have := isDomain_of_isRegularLocalRing (Localization.AtPrime J)
    infer_instance

/-- Let `A` be a reduced Noetherian ring, and let `B` be a flat `A`-algebra. If the fibre `κ(p) ⊗_A B` is reduced for each minimal prime `p` of `A`, then `B` is reduced. The map from `A` to the finite product of the fields `κ(p)` is injective, because `A` is reduced. Since `B` is flat, the map from `B` to the product of the fibres is injective. A nilpotent element of `B` maps to `0` in each fibre. -/
theorem isReduced_of_flat_of_isReduced_fibre {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [IsReduced A] [Module.Flat A B]
    (h : ∀ (p : Ideal A) [p.IsPrime], p ∈ minimalPrimes A →
      IsReduced (p.ResidueField ⊗[A] B)) : IsReduced B := by
  classical
  have : Fintype (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  have hprime : ∀ p : minimalPrimes A, (p : Ideal A).IsPrime :=
    fun p => Ideal.IsMinimalPrime.isPrime p.2
  let F := Algebra.ofId A (∀ p : minimalPrimes A, (p : Ideal A).ResidueField)
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : a ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Ideal.mem_sInf.2 fun {p} hp => ?_
      have := Ideal.IsMinimalPrime.isPrime hp
      have h0 : algebraMap A p.ResidueField a = 0 := congrFun ha ⟨p, hp⟩
      exact Ideal.algebraMap_residueField_eq_zero.1 h0
    obtain ⟨n, hn⟩ := hmem
    exact IsNilpotent.eq_zero ⟨n, hn⟩
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := B) F.toLinearMap hF
  constructor
  intro x hx
  have hred : ∀ p : minimalPrimes A, IsReduced (B ⊗[A] (p : Ideal A).ResidueField) := fun p => by
    have := h (p : Ideal A) p.2
    exact isReduced_of_injective (Algebra.TensorProduct.comm A B (p : Ideal A).ResidueField)
      (AlgEquiv.injective _)
  have key : Algebra.TensorProduct.piRight A A B
      (fun p : minimalPrimes A => (p : Ideal A).ResidueField)
      (F.toLinearMap.lTensor B (x ⊗ₜ (1 : A))) = 0 := by
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one,
      Algebra.TensorProduct.piRight_tmul]
    funext p
    have := hred p
    exact (hx.map (Algebra.TensorProduct.includeLeft :
      B →ₐ[A] B ⊗[A] (p : Ideal A).ResidueField)).eq_zero
  have h0 : x ⊗ₜ[A] (1 : A) = 0 := by
    apply hinj
    rw [map_zero]
    exact (Algebra.TensorProduct.piRight A A B
      (fun p : minimalPrimes A => (p : Ideal A).ResidueField)).injective
      (key.trans (map_zero _).symm)
  simpa using congrArg (TensorProduct.rid A B) h0

/-- Let `A → B` be a regular homomorphism with `A` reduced and Noetherian. Then `B` is reduced. Each fibre is geometrically regular, so it is regular and reduced. -/
theorem IsRegularAlgebra.isReduced {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsReduced A] (h : IsRegularAlgebra A B) : IsReduced B := by
  have := h.1
  refine isReduced_of_flat_of_isReduced_fibre (A := A) fun p _ _ => ?_
  have := (h.2 p).isRegularRing
  exact isReduced_of_isRegularRing _

/-- Let `A` be a Noetherian local ring. If `Â` is reduced, then `A` is reduced (Theorem 5.1.7, part 3, one direction). The map `A → Â` is injective. -/
theorem isReduced_of_isReduced_adicCompletion (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsReduced (AdicCompletion (maximalIdeal A) A)] : IsReduced A :=
  isReduced_of_injective (algebraMap A _) (adicCompletion_isLocalRing A).2.2.2

/-- Let `A` be a Noetherian local ring with `A → Â` regular. If `A` is reduced, then `Â` is reduced. -/
theorem isReduced_adicCompletion_of_isRegularAlgebra (A : Type*) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsReduced A]
    (h : IsRegularAlgebra A (AdicCompletion (maximalIdeal A) A)) :
    IsReduced (AdicCompletion (maximalIdeal A) A) :=
  h.isReduced

/-- Let `A` be a Noetherian local G-ring. Then `A` is reduced if and only if `Â` is reduced (Theorem 5.1.7, part 3, for the reduced property). -/
theorem IsGRing.isReduced_iff_isReduced_adicCompletion {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (h : IsGRing A) :
    IsReduced A ↔ IsReduced (AdicCompletion (maximalIdeal A) A) :=
  ⟨fun _ => isReduced_adicCompletion_of_isRegularAlgebra A h.isRegularAlgebra_adicCompletion,
    fun _ => isReduced_of_isReduced_adicCompletion A⟩

/-! ### Domains and normal rings -/

/-- Let `A` be a Noetherian local ring. If `Â` is a domain, then `A` is a domain. The map `A → Â` is injective. -/
theorem isDomain_of_isDomain_adicCompletion (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [IsDomain (AdicCompletion (maximalIdeal A) A)] : IsDomain A :=
  Function.Injective.isDomain (algebraMap A _) (adicCompletion_isLocalRing A).2.2.2

/-- Let `B` be a faithfully flat `A`-algebra, where `A` and `B` are domains. If `B` is integrally closed, then `A` is integrally closed. Let `x = a / s` be integral over `A`. Its image in the fraction field of `B` is integral over `B`, so it lies in `B`, and `a ∈ sB`. By faithful flatness, `sB ∩ A = sA`, so `x ∈ A`. -/
theorem isIntegrallyClosed_of_faithfullyFlat {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain A] [IsDomain B] [Module.FaithfullyFlat A B] [IsIntegrallyClosed B]
    (hinj : Function.Injective (algebraMap A B)) : IsIntegrallyClosed A := by
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  have hM : nonZeroDivisors A ≤ (nonZeroDivisors B).comap (algebraMap A B) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
  let φ : FractionRing A →+* FractionRing B :=
    IsLocalization.map (FractionRing B) (algebraMap A B) hM
  have hφ : φ.comp (algebraMap A (FractionRing A)) =
      (algebraMap B (FractionRing B)).comp (algebraMap A B) := IsLocalization.map_comp _
  obtain ⟨p, hpm, hp⟩ := hx
  have hint : IsIntegral B (φ x) := ⟨p.map (algebraMap A B), hpm.map _, by
    rw [Polynomial.eval₂_map, ← hφ, ← Polynomial.hom_eval₂, hp, map_zero]⟩
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) x
  rw [IsLocalization.map_mk', IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hc
  have hc' := IsFractionRing.injective B (FractionRing B) hc
  have ha : a ∈ ((Ideal.span {(s : A)}).map (algebraMap A B)).comap (algebraMap A B) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
    exact ⟨c, hc'⟩
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton'] at ha
  obtain ⟨d, hd⟩ := ha
  refine ⟨d, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, hd]

/-- Let `A` be a Noetherian local ring. If `Â` is an integrally closed domain, then `A` is an integrally closed domain (Theorem 5.1.7, part 3, one direction for the normal property). The completion is faithfully flat over `A`. -/
theorem isIntegrallyClosed_of_isIntegrallyClosed_adicCompletion (A : Type*) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain (AdicCompletion (maximalIdeal A) A)]
    [IsIntegrallyClosed (AdicCompletion (maximalIdeal A) A)] :
    IsDomain A ∧ IsIntegrallyClosed A := by
  have hA := isDomain_of_isDomain_adicCompletion A
  have : Module.FaithfullyFlat A (AdicCompletion (maximalIdeal A) A) :=
    (faithfullyFlat_and_injective_of_flat_of_isLocalHom A _).1
  exact ⟨hA, isIntegrallyClosed_of_faithfullyFlat (adicCompletion_isLocalRing A).2.2.2⟩

end Singularity.Algebra
