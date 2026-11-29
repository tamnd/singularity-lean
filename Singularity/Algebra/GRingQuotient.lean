/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GRingPermanence
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.SurjectiveOnStalks

/-!
# Quotients of Noetherian G-rings

This file proves Volume 1, Theorem 5.1.7, part 1 of the handbook (Grothendieck) for quotients. Let `A` be a Noetherian G-ring and let `I` be an ideal of `A`. Then `A ⧸ I` is a G-ring. The file `GRingPermanence` proves part 1 for localizations.

The proof has three steps.

First, let `R` be a Noetherian ring, and let `I` and `J` be ideals of `R`. The ring map from the `I`-adic completion `R̂` of `R` to the `I (R ⧸ J)`-adic completion of `R ⧸ J` is surjective, and its kernel is `J R̂`. Surjectivity follows from the completeness of `R̂`, because the map is surjective modulo `I`. For the kernel, an element of the kernel maps to `0` in the module completion of `R ⧸ J`. The completion is exact on finite modules over a Noetherian ring, so the element comes from the completion of `J`. The completion of `J` is the image of `R̂ ⊗ J`, so the element is in `J R̂`. Thus the completion of `R ⧸ J` is isomorphic to `R̂ ⧸ J R̂` as a ring.

Second, let `A → N` be a regular homomorphism and let `I` be an ideal of `A`. Then `A ⧸ I → N ⧸ I N` is regular. Flatness is stable under base change. Let `P` be a prime of `A ⧸ I` with preimage `p` in `A`. The residue fields `κ(p)` and `κ(P)` are isomorphic, and the fibre `κ(P) ⊗ (N ⧸ I N)` is isomorphic to the fibre `κ(p) ⊗ N`.

Third, let `f : A → B` be a surjective homomorphism and let `P` be a prime of `B` with preimage `p` in `A`. The map `A_p → B_P` is surjective. If `A_p` is Noetherian and `A_p → (A_p)^` is regular, then the first two steps show that `B_P → (B_P)^` is regular.

## Main results

* `Singularity.Algebra.adicCompletionQuotientRingEquiv`: for a Noetherian ring `R` and ideals `I`, `J`, the ring `R̂ ⧸ J R̂` is isomorphic to the completion of `R ⧸ J` at `I (R ⧸ J)`. The isomorphism is compatible with the maps from `R`.
* `Singularity.Algebra.IsRegularAlgebra.quotient`: if `A → N` is regular, then `A ⧸ I → N ⧸ I N` is regular.
* `Singularity.Algebra.isRegularAlgebra_adicCompletion_of_surjective`: let `B → C` be a surjective map of local rings with `B` Noetherian. If `B → B̂` is regular, then `C → Ĉ` is regular.
* `Singularity.Algebra.IsGRing.of_surjective`: if `A` is a Noetherian G-ring and `A → B` is surjective, then `B` is a G-ring.
* `Singularity.Algebra.IsGRing.quotient`: if `A` is a Noetherian G-ring and `I` is an ideal of `A`, then `A ⧸ I` is a G-ring (Theorem 5.1.7, part 1, for quotients).

## References

* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.4.
* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
-/

open IsLocalRing TensorProduct

universe u v

namespace Singularity.Algebra

/-! ### Regular homomorphisms and quotients -/

section Fibre

variable {A : Type u} {N : Type v} [CommRing A] [CommRing N] [Algebra A N] (I : Ideal A)

/-- Let `P` be a prime of `A ⧸ I`, and let `p` be its preimage in `A`. Then the residue fields `κ(p)` and `κ(P)` are isomorphic. The map `A → A ⧸ I` is surjective on stalks. -/
noncomputable def residueFieldQuotientEquiv (P : Ideal (A ⧸ I)) [P.IsPrime] :
    (P.comap (Ideal.Quotient.mk I)).ResidueField ≃+* P.ResidueField :=
  RingEquiv.ofBijective (Ideal.ResidueField.map _ P (Ideal.Quotient.mk I) rfl)
    ((RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective).residueFieldMap_bijective
      _ P rfl)

theorem residueFieldQuotientEquiv_algebraMap (P : Ideal (A ⧸ I)) [P.IsPrime] (a : A) :
    residueFieldQuotientEquiv I P (algebraMap A _ a) =
      algebraMap (A ⧸ I) P.ResidueField (Ideal.Quotient.mk I a) :=
  Ideal.ResidueField.map_algebraMap _ P _ rfl a

/-- Let `P` be a prime of `A ⧸ I`, and let `p` be its preimage in `A`. Then the fibre `κ(p) ⊗_A N` is isomorphic to the fibre `κ(P) ⊗_{A/I} N ⧸ I N`, by `c ⊗ n ↦ c ⊗ n`. -/
theorem exists_residueField_tensor_quotient_ringEquiv (P : Ideal (A ⧸ I)) [P.IsPrime] :
    ∃ e : (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N ≃+*
        P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)),
      ∀ c n, e (c ⊗ₜ n) = residueFieldQuotientEquiv I P c ⊗ₜ Ideal.Quotient.mk _ n := by
  let φ₀ : A →+* P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)) :=
    (algebraMap (A ⧸ I) (P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)))).comp
      (Ideal.Quotient.mk I)
  let iA : Algebra A (P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N))) := φ₀.toAlgebra
  have : @IsScalarTower A A (P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)))
      (Algebra.id A).toSMul iA.toSMul iA.toSMul :=
    @IsScalarTower.mk A A (P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)))
      (Algebra.id A).toSMul iA.toSMul iA.toSMul fun x y z => by
        change φ₀ (x * y) * z = φ₀ x * (φ₀ y * z)
        rw [map_mul, mul_assoc]
  let f : (P.comap (Ideal.Quotient.mk I)).ResidueField →ₐ[A]
      P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)) :=
    { (Algebra.TensorProduct.includeLeftRingHom :
        P.ResidueField →+* P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N))).comp
        (residueFieldQuotientEquiv I P).toRingHom with
      commutes' := fun a => by
        show residueFieldQuotientEquiv I P (algebraMap A _ a) ⊗ₜ[A ⧸ I]
            (1 : N ⧸ I.map (algebraMap A N)) =
          algebraMap (A ⧸ I) (P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)))
            (Ideal.Quotient.mk I a)
        rw [residueFieldQuotientEquiv_algebraMap, Algebra.TensorProduct.algebraMap_apply] }
  let g : N →ₐ[A] P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)) :=
    { (Algebra.TensorProduct.includeRight : (N ⧸ I.map (algebraMap A N)) →ₐ[A ⧸ I]
        P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N))).toRingHom.comp
        (Ideal.Quotient.mk (I.map (algebraMap A N))) with
      commutes' := fun a => by
        show (1 : P.ResidueField) ⊗ₜ[A ⧸ I] Ideal.Quotient.mk (I.map (algebraMap A N))
            (algebraMap A N a) =
          algebraMap (A ⧸ I) (P.ResidueField ⊗[A ⧸ I] (N ⧸ I.map (algebraMap A N)))
            (Ideal.Quotient.mk I a)
        rw [Algebra.TensorProduct.algebraMap_apply', Ideal.Quotient.algebraMap_quotient_map_quotient] }
  let Φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have hI : ∀ a ∈ I, algebraMap A ((P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N) a = 0 :=
    fun a ha => by
      have h0 : algebraMap A (P.comap (Ideal.Quotient.mk I)).ResidueField a = 0 := by
        rw [Ideal.algebraMap_residueField_eq_zero, Ideal.mem_comap,
          Ideal.Quotient.eq_zero_iff_mem.2 ha]
        exact P.zero_mem
      rw [Algebra.TensorProduct.algebraMap_apply, h0, TensorProduct.zero_tmul]
  let ι : A ⧸ I →+* (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N :=
    Ideal.Quotient.lift I (algebraMap A _) hI
  let : Algebra (A ⧸ I) ((P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N) := ι.toAlgebra
  let f' : P.ResidueField →ₐ[A ⧸ I] (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N :=
    { (Algebra.TensorProduct.includeLeftRingHom :
        (P.comap (Ideal.Quotient.mk I)).ResidueField →+*
          (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N).comp
        (residueFieldQuotientEquiv I P).symm.toRingHom with
      commutes' := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        show (residueFieldQuotientEquiv I P).symm
            (algebraMap (A ⧸ I) P.ResidueField (Ideal.Quotient.mk I a)) ⊗ₜ[A] (1 : N) =
          ι (Ideal.Quotient.mk I a)
        rw [← residueFieldQuotientEquiv_algebraMap, RingEquiv.symm_apply_apply,
          Ideal.Quotient.lift_mk, Algebra.TensorProduct.algebraMap_apply] }
  have hJ : ∀ x ∈ I.map (algebraMap A N),
      (Algebra.TensorProduct.includeRight :
        N →ₐ[A] (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N) x = 0 := by
    have hle : I.map (algebraMap A N) ≤ RingHom.ker (Algebra.TensorProduct.includeRight :
        N →ₐ[A] (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N).toRingHom :=
      Ideal.map_le_iff_le_comap.2 fun a ha => by
        rw [Ideal.mem_comap, RingHom.mem_ker]
        exact ((Algebra.TensorProduct.includeRight :
          N →ₐ[A] (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N).commutes a).trans
          (hI a ha)
    exact fun x hx => RingHom.mem_ker.1 (hle hx)
  let g' : (N ⧸ I.map (algebraMap A N)) →ₐ[A ⧸ I]
      (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N :=
    { Ideal.Quotient.lift (I.map (algebraMap A N)) (Algebra.TensorProduct.includeRight :
        N →ₐ[A] (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N).toRingHom hJ with
      commutes' := fun x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
        show (Algebra.TensorProduct.includeRight :
            N →ₐ[A] (P.comap (Ideal.Quotient.mk I)).ResidueField ⊗[A] N) (algebraMap A N a) =
          ι (Ideal.Quotient.mk I a)
        rw [AlgHom.commutes, Ideal.Quotient.lift_mk] }
  let Ψ := Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)
  have hΦ : ∀ c n, Φ (c ⊗ₜ n) = residueFieldQuotientEquiv I P c ⊗ₜ Ideal.Quotient.mk _ n :=
    fun c n => by
      rw [Algebra.TensorProduct.lift_tmul]
      show (residueFieldQuotientEquiv I P c ⊗ₜ[A ⧸ I] (1 : N ⧸ I.map (algebraMap A N))) *
        ((1 : P.ResidueField) ⊗ₜ[A ⧸ I] Ideal.Quotient.mk (I.map (algebraMap A N)) n) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hΨ : ∀ k n, Ψ (k ⊗ₜ Ideal.Quotient.mk _ n) = (residueFieldQuotientEquiv I P).symm k ⊗ₜ n :=
    fun k n => by
      rw [Algebra.TensorProduct.lift_tmul]
      show ((residueFieldQuotientEquiv I P).symm k ⊗ₜ[A] (1 : N)) *
        ((1 : (P.comap (Ideal.Quotient.mk I)).ResidueField) ⊗ₜ[A] n) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨RingEquiv.ofRingHom Φ.toRingHom Ψ.toRingHom ?_ ?_, hΦ⟩
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul k y =>
      obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective y
      show Φ (Ψ (k ⊗ₜ Ideal.Quotient.mk _ n)) = k ⊗ₜ Ideal.Quotient.mk _ n
      rw [hΨ, hΦ, RingEquiv.apply_symm_apply]
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  · refine RingHom.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul c n =>
      show Ψ (Φ (c ⊗ₜ n)) = c ⊗ₜ n
      rw [hΦ, hΨ, RingEquiv.symm_apply_apply]
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

/-- If `N` is flat over `A`, then `N ⧸ I N` is flat over `A ⧸ I`. It is the base change of `N` along `A → A ⧸ I`. -/
theorem flat_quotient_map_algebraMap [Module.Flat A N] :
    Module.Flat (A ⧸ I) (N ⧸ I.map (algebraMap A N)) :=
  Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor N I).toLinearEquiv

/-- Let `A → N` be a regular homomorphism and let `I` be an ideal of `A`. Then `A ⧸ I → N ⧸ I N` is regular. The fibre of `N ⧸ I N` at a prime `P` of `A ⧸ I` is the fibre of `N` at the preimage of `P`. -/
theorem IsRegularAlgebra.quotient (h : IsRegularAlgebra A N) :
    IsRegularAlgebra (A ⧸ I) (N ⧸ I.map (algebraMap A N)) := by
  have := h.1
  refine ⟨flat_quotient_map_algebraMap I, fun P _ => ?_⟩
  obtain ⟨e, he⟩ := exists_residueField_tensor_quotient_ringEquiv (N := N) I P
  refine (h.2 (P.comap (Ideal.Quotient.mk I))).of_ringEquiv (residueFieldQuotientEquiv I P) e
    fun c => ?_
  simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    he, map_one]

end Fibre

/-! ### The completion of a quotient ring -/

section Completion

variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- In the completion `R̂` of `R`, the map `R̂ ⊗_R R → R̂` sends `r ⊗ s` to the product of `r` and the image of `s`. The scalar multiplication of `R̂` on its module completion `R̂` is the multiplication of the ring `R̂`. -/
theorem ofTensorProduct_tmul_eq_mul (r : AdicCompletion I R) (s : R) :
    AdicCompletion.ofTensorProduct I R (r ⊗ₜ s) = r * AdicCompletion.of I R s := by
  rw [AdicCompletion.ofTensorProduct_tmul]
  refine AdicCompletion.ext fun n => ?_
  rw [AdicCompletion.smul_eval, AdicCompletion.val_mul]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (r.val n)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((AdicCompletion.of I R s).val n)
  rw [← ha, ← hb]
  rfl

variable [IsNoetherianRing R]

/-- Let `R` be a Noetherian ring and let `I`, `J` be ideals of `R`. The map from the `I`-adic completion of `R` to the `I (R ⧸ J)`-adic completion of `R ⧸ J` is surjective. The map is surjective modulo `I`, and the completion of `R` is complete. -/
theorem adicCompletionRingHom_quotient_surjective :
    Function.Surjective (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J) le_rfl) := by
  have hfg : I.FG := IsNoetherian.noetherian I
  have hfg' : (I.map (Ideal.Quotient.mk J)).FG := hfg.map _
  have hmap : (I.map (algebraMap R (AdicCompletion I R))).map
      (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) le_rfl) =
      (I.map (Ideal.Quotient.mk J)).map (algebraMap (R ⧸ J)
        (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J))) := by
    have hcomp : (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J)
        le_rfl).comp (algebraMap R (AdicCompletion I R)) = (algebraMap (R ⧸ J)
          (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J))).comp (Ideal.Quotient.mk J) :=
      RingHom.ext fun r => adicCompletionRingHom_algebraMap I _ _ le_rfl r
    rw [Ideal.map_map, Ideal.map_map, hcomp]
  have : IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) :=
    AdicCompletion.isAdicComplete_self I hfg
  have h2 := AdicCompletion.isAdicComplete_self (I.map (Ideal.Quotient.mk J)) hfg'
  have : IsHausdorff ((I.map (algebraMap R (AdicCompletion I R))).map
      (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) le_rfl))
      (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J)) := by
    rw [hmap]
    infer_instance
  refine surjective_of_mk_map_comp_surjective (I := I.map (algebraMap R (AdicCompletion I R))) _
    fun y => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (I.map (Ideal.Quotient.mk J)) y)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine ⟨algebraMap R (AdicCompletion I R) r, ?_⟩
  rw [RingHom.comp_apply, adicCompletionRingHom_algebraMap, Ideal.Quotient.eq, hmap,
    ← AdicCompletion.ker_evalOneₐ_eq_map _ hfg', RingHom.mem_ker, map_sub]
  show AdicCompletion.evalOneₐ (I.map (Ideal.Quotient.mk J)) (algebraMap (R ⧸ J) _
      (Ideal.Quotient.mk J r)) - AdicCompletion.evalOneₐ (I.map (Ideal.Quotient.mk J)) y = 0
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hc, sub_self]

/-- Let `R` be a Noetherian ring and let `I`, `J` be ideals of `R`. The kernel of the map from the `I`-adic completion `R̂` of `R` to the completion of `R ⧸ J` is `J R̂`. The completion is exact on finite modules, and the completion of `J` is the image of `R̂ ⊗ J`. -/
theorem ker_adicCompletionRingHom_quotient :
    RingHom.ker (adicCompletionRingHom I (I.map (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J) le_rfl) = J.map (algebraMap R (AdicCompletion I R)) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun j hj => ?_)
  · obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
    have h0 : AdicCompletion.map I J.mkQ (AdicCompletion.mk I R a) = 0 := by
      ext n
      have h1 := congrArg (AdicCompletion.evalₐ (I.map (Ideal.Quotient.mk J)) n)
        (RingHom.mem_ker.1 hx)
      rw [evalₐ_adicCompletionRingHom, map_zero, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk,
        Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_pow] at h1
      obtain ⟨z, hz, hz'⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
      have h3 : J.mkQ (a.val n) ∈ (I ^ n • ⊤ : Submodule R (R ⧸ J)) := by
        have h4 : J.mkQ (a.val n) = z • J.mkQ 1 := by
          rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
          exact hz'.symm
        rw [h4]
        exact Submodule.smul_mem_smul hz Submodule.mem_top
      rw [AdicCompletion.map_val_apply, AdicCompletion.mk_apply_coe, Submodule.mkQ_apply,
        LinearMap.reduceModIdeal_apply, AdicCompletion.val_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 h3
    obtain ⟨y, hy⟩ := (AdicCompletion.map_exact (I := I) (Submodule.injective_subtype J)
      (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J) _).1 h0
    obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I J y
    have h5 := LinearMap.congr_fun (AdicCompletion.ofTensorProduct_naturality I J.subtype) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h5
    rw [← hy, h5]
    clear hy h5
    induction t using TensorProduct.inductionOn with
    | tmul r j =>
      rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply,
        ofTensorProduct_tmul_eq_mul]
      exact Ideal.mul_mem_left _ r (Ideal.mem_map_of_mem (algebraMap R (AdicCompletion I R)) j.2)
    | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
  · rw [Ideal.mem_comap, RingHom.mem_ker, adicCompletionRingHom_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem.2 hj, map_zero]

/-- Let `R` be a Noetherian ring and let `I`, `J` be ideals of `R`. Let `R̂` be the `I`-adic completion of `R`. Then `R̂ ⧸ J R̂` is isomorphic to the `I (R ⧸ J)`-adic completion of `R ⧸ J` as a ring. -/
noncomputable def adicCompletionQuotientRingEquiv :
    (AdicCompletion I R ⧸ J.map (algebraMap R (AdicCompletion I R))) ≃+*
      AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J) :=
  (Ideal.quotEquivOfEq (ker_adicCompletionRingHom_quotient I J).symm).trans
    (RingHom.quotientKerEquivOfSurjective (adicCompletionRingHom_quotient_surjective I J))

theorem adicCompletionQuotientRingEquiv_mk (x : AdicCompletion I R) :
    adicCompletionQuotientRingEquiv I J (Ideal.Quotient.mk _ x) =
      adicCompletionRingHom I (I.map (Ideal.Quotient.mk J)) (Ideal.Quotient.mk J) le_rfl x :=
  rfl

/-- The isomorphism `R̂ ⧸ J R̂ ≃ (R ⧸ J)^` commutes with the maps from `R`. -/
theorem adicCompletionQuotientRingEquiv_algebraMap (r : R) :
    adicCompletionQuotientRingEquiv I J
        (Ideal.Quotient.mk _ (algebraMap R (AdicCompletion I R) r)) =
      algebraMap (R ⧸ J) (AdicCompletion (I.map (Ideal.Quotient.mk J)) (R ⧸ J))
        (Ideal.Quotient.mk J r) :=
  adicCompletionRingHom_algebraMap I _ _ le_rfl r

end Completion

/-! ### Quotients of G-rings -/

/-- Let `f : B → C` be a surjective homomorphism of local rings, with `B` Noetherian. If `B → B̂` is regular, then `C → Ĉ` is regular. Let `J` be the kernel of `f`. Then `Ĉ` is isomorphic to `B̂ ⧸ J B̂`, and `B ⧸ J → B̂ ⧸ J B̂` is regular. -/
theorem isRegularAlgebra_adicCompletion_of_surjective {B C : Type u} [CommRing B] [CommRing C]
    [IsNoetherianRing B] [IsLocalRing B] [IsLocalRing C] (f : B →+* C)
    (hf : Function.Surjective f) (h : IsRegularAlgebra B (AdicCompletion (maximalIdeal B) B)) :
    IsRegularAlgebra C (AdicCompletion (maximalIdeal C) C) := by
  let e : B ⧸ RingHom.ker f ≃+* C := RingHom.quotientKerEquivOfSurjective hf
  have hm : ((maximalIdeal B).map (Ideal.Quotient.mk (RingHom.ker f))).map
      (e : B ⧸ RingHom.ker f →+* C) = maximalIdeal C := by
    rw [Ideal.map_map]
    have he : (e : B ⧸ RingHom.ker f →+* C).comp (Ideal.Quotient.mk (RingHom.ker f)) = f :=
      RingHom.ext fun b => RingHom.quotientKerEquivOfSurjective_apply_mk hf b
    rw [he, map_maximalIdeal_of_surjective f hf]
  refine (h.quotient (RingHom.ker f)).of_ringEquiv e
    ((adicCompletionQuotientRingEquiv (maximalIdeal B) (RingHom.ker f)).trans
      (adicCompletionRingEquiv e _ _ hm)) fun a => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient, RingEquiv.trans_apply,
    adicCompletionQuotientRingEquiv_algebraMap, adicCompletionRingEquiv_algebraMap]

/-- Let `A` be a Noetherian G-ring and let `f : A → B` be a surjective homomorphism. Then `B` is a G-ring. For a prime `P` of `B` with preimage `p`, the map `A_p → B_P` is surjective. -/
theorem IsGRing.of_surjective {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A]
    (h : IsGRing A) (f : A →+* B) (hf : Function.Surjective f) : IsGRing B := by
  intro P _
  exact isRegularAlgebra_adicCompletion_of_surjective
    (Localization.localRingHom (P.comap f) P f rfl)
    (RingHom.surjectiveOnStalks_of_surjective hf P ‹_›) (h (P.comap f))

/-- Let `A` be a Noetherian G-ring and let `I` be an ideal of `A`. Then `A ⧸ I` is a G-ring (Theorem 5.1.7, part 1, for quotients). -/
theorem IsGRing.quotient {A : Type u} [CommRing A] [IsNoetherianRing A] (h : IsGRing A)
    (I : Ideal A) : IsGRing (A ⧸ I) :=
  h.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end Singularity.Algebra
