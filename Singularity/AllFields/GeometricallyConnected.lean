/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Connected schemes with a rational point are geometrically connected

Appendix A.6.8(a) of Volume 10 of the handbook cites [Stacks, Tag 04KV]: a connected scheme `X`
over a field `k` with a `k`-rational point is geometrically connected. This file proves it.

The proof has three steps.

1. Over an algebraically closed field `k`, the tensor product `K ⊗_k L` of two field extensions
   has no idempotents other than `0` and `1`, so `Spec K ⟶ Spec k` is geometrically connected.
   An idempotent lies in `A ⊗_k B` for finitely generated subalgebras `A ⊆ K` and `B ⊆ L`. By the
   Nullstellensatz the maximal ideals of `A ⊗_k B` are its `k`-points, pairs of `k`-points of `A`
   and of `B`, and the value of the idempotent at such a pair does not depend on the pair. So the
   idempotent minus a constant `0` or `1` is nilpotent.
2. For an algebraic extension `k ⊆ k'`, the projection `X_{k'} ⟶ X` is open and closed, and only
   one point lies over the rational point `x`. A splitting of `X_{k'}` into two nonempty open
   and closed sets would give two open and closed images, both equal to `X`, so two points over
   `x`. Hence `X_{k'}` is connected.
3. For a field `K` over `k`, embed the algebraic closure `k̄` of `k` into an algebraic closure `Ω`
   of `K`. Then `X_Ω = (X_{k̄})_Ω` is connected by Steps 1 and 2, and it maps onto `X_K`.

## Main results

* `isNilpotent_of_forall_algHom_eq_zero`: the Nullstellensatz in the form used here.
* `isIdempotentElem_tensorProduct_eq_zero_or_one`: over an algebraically closed field the tensor
  product of two domains has only the idempotents `0` and `1`.
* `geometricallyConnected_SpecMap_of_isAlgClosed`: `Spec K ⟶ Spec k` is geometrically connected
  when `k` is algebraically closed.
* `connectedSpace_pullback_of_isIntegralHom`: Step 2.
* `geometricallyConnected_of_connectedSpace_of_section`: Appendix A.6.8(a).
-/

universe u

open AlgebraicGeometry CategoryTheory Limits TensorProduct

namespace Singularity

section Algebra

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- A maximal ideal of a finitely generated algebra over an algebraically closed field `k` is the
kernel of a `k`-point. The residue field is finite over `k` by the Nullstellensatz, hence equal
to `k`. -/
theorem exists_algHom_forall_eq_zero_iff {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] (M : Ideal B) [M.IsMaximal] :
    ∃ φ : B →ₐ[k] k, ∀ b, φ b = 0 ↔ b ∈ M := by
  let := Ideal.Quotient.field M
  have : Module.Finite k (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ M)
  let e : k ≃ₐ[k] B ⧸ M := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ M))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ M))
  refine ⟨(e.symm : B ⧸ M →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M), fun b ↦ ?_⟩
  change e.symm (Ideal.Quotient.mkₐ k M b) = 0 ↔ b ∈ M
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- **The Nullstellensatz.** In a finitely generated algebra over an algebraically closed field
`k`, an element that vanishes at every `k`-point is nilpotent. It lies in every maximal ideal,
and the algebra is a Jacobson ring. -/
theorem isNilpotent_of_forall_algHom_eq_zero {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] {b : B} (hb : ∀ φ : B →ₐ[k] k, φ b = 0) : IsNilpotent b := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  rw [nilpotent_iff_mem_prime]
  intro P hP
  rw [← IsJacobsonRing.out ‹_› hP.isRadical]
  refine Ideal.mem_sInf.2 fun J hJ ↦ ?_
  have : J.IsMaximal := hJ.2
  obtain ⟨φ, hφ⟩ := exists_algHom_forall_eq_zero_iff (k := k) J
  exact (hφ b).1 (hb φ)

/-- Over an algebraically closed field `k`, let `A` and `B` be finitely generated algebras whose
only idempotents are `0` and `1`, with `B` nontrivial. Then `0` and `1` are the only idempotents
of `A ⊗_k B`. -/
theorem isIdempotentElem_tensorProduct_eq_zero_or_one_of_finiteType {A B : Type*} [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [Nontrivial B] (hA : ∀ a : A, IsIdempotentElem a → a = 0 ∨ a = 1)
    (hB : ∀ b : B, IsIdempotentElem b → b = 0 ∨ b = 1) {e : A ⊗[k] B}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have : Algebra.FiniteType k (A ⊗[k] B) := Algebra.FiniteType.trans (R := k) (S := A)
    (A := A ⊗[k] B) inferInstance inferInstance
  -- evaluation at a `k`-point of `A`, and at a `k`-point of `B`
  let rA (φ : A →ₐ[k] k) : A ⊗[k] B →ₐ[k] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId k B).comp φ) (AlgHom.id k B)
      fun _ _ ↦ Commute.all _ _
  let rB (ψ : B →ₐ[k] k) : A ⊗[k] B →ₐ[k] A :=
    Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp ψ)
      fun _ _ ↦ Commute.all _ _
  have hAB (φ : A →ₐ[k] k) (ψ : B →ₐ[k] k) (z : A ⊗[k] B) : ψ (rA φ z) = φ (rB ψ z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [rA, rB, Algebra.ofId_apply, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hχ (χ : A ⊗[k] B →ₐ[k] k) (z : A ⊗[k] B) :
      χ z = (χ.comp Algebra.TensorProduct.includeRight) (rA (χ.comp
        Algebra.TensorProduct.includeLeft) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [rA, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
        map_mul, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.ofId_apply, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  obtain ⟨ψ₀, -⟩ := exists_algHom_forall_eq_zero_iff (k := k) M
  -- an idempotent that vanishes at `ψ₀` vanishes
  have key : ∀ e : A ⊗[k] B, IsIdempotentElem e → rB ψ₀ e = 0 → e = 0 := by
    intro e he h0
    refine he.eq_zero_of_isNilpotent (isNilpotent_of_forall_algHom_eq_zero (k := k) fun χ ↦ ?_)
    have hφ (φ : A →ₐ[k] k) : rA φ e = 0 := by
      rcases hB _ (he.map (rA φ)) with h | h
      · exact h
      · have := hAB φ ψ₀ e
        rw [h, h0, map_one, map_zero] at this
        exact absurd this one_ne_zero
    rw [hχ χ e, hφ, map_zero]
  rcases hA _ (he.map (rB ψ₀)) with h | h
  · exact Or.inl (key e he h)
  · refine Or.inr (sub_eq_zero.1 ?_).symm
    exact key _ he.one_sub (by rw [map_sub, map_one, h, sub_self])

omit [IsAlgClosed k] in
/-- Every element of `K ⊗_k L` comes from `A ⊗_k B` for finitely generated subalgebras `A ⊆ K`
and `B ⊆ L`. -/
theorem exists_fg_mem_range_tensorProductMap {K L : Type*} [CommRing K] [CommRing L]
    [Algebra k K] [Algebra k L] (z : K ⊗[k] L) :
    ∃ (A : Subalgebra k K) (B : Subalgebra k L), A.FG ∧ B.FG ∧
      z ∈ (Algebra.TensorProduct.map A.val B.val).range := by
  have hmono {A A' : Subalgebra k K} {B B' : Subalgebra k L} (hA : A ≤ A') (hB : B ≤ B') :
      (Algebra.TensorProduct.map A.val B.val).range ≤
        (Algebra.TensorProduct.map A'.val B'.val).range := by
    rw [← Subalgebra.val_comp_inclusion hA, ← Subalgebra.val_comp_inclusion hB,
      Algebra.TensorProduct.map_comp]
    exact AlgHom.range_comp_le_range _ _
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    refine ⟨Algebra.adjoin k {x}, Algebra.adjoin k {y}, ⟨{x}, by simp⟩, ⟨{y}, by simp⟩,
      ⟨⟨x, Algebra.subset_adjoin rfl⟩ ⊗ₜ ⟨y, Algebra.subset_adjoin rfl⟩, ?_⟩⟩
    simp
  | add x y hx hy =>
    obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := hx
    obtain ⟨A₂, B₂, hA₂, hB₂, h₂⟩ := hy
    exact ⟨A₁ ⊔ A₂, B₁ ⊔ B₂, hA₁.sup hA₂, hB₁.sup hB₂,
      add_mem (hmono le_sup_left le_sup_left h₁) (hmono le_sup_right le_sup_right h₂)⟩

/-- Over an algebraically closed field `k`, the tensor product `K ⊗_k L` of two domains has no
idempotents other than `0` and `1`. -/
theorem isIdempotentElem_tensorProduct_eq_zero_or_one {K L : Type*} [CommRing K] [IsDomain K]
    [CommRing L] [IsDomain L] [Algebra k K] [Algebra k L] {e : K ⊗[k] L}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨A, B, hA, hB, e', rfl⟩ := exists_fg_mem_range_tensorProductMap e
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  let m := Algebra.TensorProduct.map A.val B.val
  have hm : Function.Injective m := by
    have h : (m : A ⊗[k] B →ₗ[k] K ⊗[k] L) =
        LinearMap.rTensor L A.val.toLinearMap ∘ₗ LinearMap.lTensor A B.val.toLinearMap :=
      (LinearMap.rTensor_comp_lTensor (f := A.val.toLinearMap) (g := B.val.toLinearMap)).symm
    change Function.Injective (m : A ⊗[k] B →ₗ[k] K ⊗[k] L)
    rw [h]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  have he' : IsIdempotentElem e' := hm (by rw [map_mul]; exact he)
  rcases isIdempotentElem_tensorProduct_eq_zero_or_one_of_finiteType
    (fun a ha ↦ IsIdempotentElem.iff_eq_zero_or_one.1 ha)
    (fun b hb ↦ IsIdempotentElem.iff_eq_zero_or_one.1 hb) he' with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [h, map_one])

/-- Over an algebraically closed field `k`, the spectrum of `K ⊗_k L` is connected for field
extensions `K` and `L` of `k`. -/
theorem connectedSpace_primeSpectrum_tensorProduct (K L : Type*) [Field K] [Field L]
    [Algebra k K] [Algebra k L] : ConnectedSpace (PrimeSpectrum (K ⊗[k] L)) := by
  have : Nontrivial (K ⊗[k] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k K L
      (algebraMap k K).injective (algebraMap k L).injective
  refine (connectedSpace_iff_clopen).2 ⟨inferInstance, fun s hs ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
  rcases isIdempotentElem_tensorProduct_eq_zero_or_one (k := k) he with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

end Algebra

/-- Over an algebraically closed field `k`, every morphism `Spec K ⟶ Spec k` from the spectrum of
a field is geometrically connected: for a field `L` over `k`, the fibre product is
`Spec (K ⊗_k L)`, which is connected. -/
theorem geometricallyConnected_SpecMap_of_isAlgClosed {k K : Type u} [Field k] [IsAlgClosed k]
    [Field K] (f : Spec (.of K) ⟶ Spec (.of k)) : GeometricallyConnected f := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  algebraize [φ.hom]
  refine ⟨(geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
    (P := (ConnectedSpace ·))).2 fun L _ _ ↦ ?_⟩
  have := connectedSpace_primeSpectrum_tensorProduct (k := k) K L
  have : ConnectedSpace (Spec (.of (K ⊗[k] L))) := this
  exact (pullbackSpecIso k K L).inv.homeomorph.surjective.connectedSpace
    (pullbackSpecIso k K L).inv.homeomorph.continuous

/-- **Step 2.** Let `X` be a connected scheme over a field `k` with a `k`-rational point `x`, and
let `Spec k' ⟶ Spec k` be integral, for instance for an algebraic extension `k ⊆ k'`. Then
`X_{k'}` is connected.

The projection `p : X_{k'} ⟶ X` is open, as every morphism to the spectrum of a field is
universally open, and closed, as integral morphisms are universally closed. The fibre product of
`p` with `x` is `Spec k ×_k Spec k' = Spec k'`, a point, so `p` has one point over `x`. A
nonempty open and closed subset of `X_{k'}` has a nonempty open and closed image, equal to `X`,
so it contains that point. -/
theorem connectedSpace_pullback_of_isIntegralHom {k k' : Type u} [Field k] [Field k']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    [ConnectedSpace X] (g : Spec (.of k') ⟶ Spec (.of k)) [IsIntegralHom g] :
    ConnectedSpace ↥(pullback f g) := by
  let p := pullback.fst f g
  have hpo : IsOpenMap p := p.isOpenMap
  have hpc : IsClosedMap p := p.isClosedMap
  obtain ⟨t⟩ : Nonempty (Spec (.of k)) := inferInstance
  have huniq (z₁ z₂ : ↥(pullback f g)) (h₁ : p z₁ = x t) (h₂ : p z₂ = x t) : z₁ = z₂ := by
    have : IsIso (x ≫ f) := by rw [hx]; infer_instance
    have : Subsingleton ↥(pullback (x ≫ f) g) :=
      (pullback.snd (x ≫ f) g).homeomorph.injective.subsingleton
    have : Subsingleton ↥(pullback x p) :=
      (pullbackRightPullbackFstIso f g x).hom.homeomorph.injective.subsingleton
    obtain ⟨q₁, -, hq₁⟩ := Scheme.Pullback.exists_preimage_pullback t z₁ h₁.symm
    obtain ⟨q₂, -, hq₂⟩ := Scheme.Pullback.exists_preimage_pullback t z₂ h₂.symm
    rw [← hq₁, ← hq₂, Subsingleton.elim q₁ q₂]
  have hne : Nonempty ↥(pullback f g) := by
    obtain ⟨t'⟩ : Nonempty (Spec (.of k')) := inferInstance
    exact ⟨(Scheme.Pullback.exists_preimage_pullback (x t) t' (Subsingleton.elim _ _)).choose⟩
  have himg (s : Set ↥(pullback f g)) (hs : IsClopen s) (hs' : s.Nonempty) :
      ∃ z ∈ s, p z = x t := by
    have : p '' s = Set.univ :=
      IsClopen.eq_univ ⟨hpc _ hs.isClosed, hpo _ hs.isOpen⟩ (hs'.image _)
    have hm : x t ∈ p '' s := by rw [this]; exact Set.mem_univ _
    obtain ⟨z, hz, hzx⟩ := hm
    exact ⟨z, hz, hzx⟩
  refine (connectedSpace_iff_clopen).2 ⟨hne, fun s hs ↦ ?_⟩
  by_contra! h
  obtain ⟨z₁, hz₁, h₁⟩ := himg s hs h.1
  obtain ⟨z₂, hz₂, h₂⟩ := himg sᶜ hs.compl (Set.nonempty_compl.2 h.2)
  exact hz₂ (huniq z₁ z₂ h₁ h₂ ▸ hz₁)

/-- **Connected schemes with a rational point** (Appendix A.6.8(a), [Stacks, Tag 04KV]). A
connected scheme `X` over a field `k` with a `k`-rational point `x` is geometrically connected.

For a field `K` over `k`, let `Ω` be an algebraic closure of `K`, and embed the algebraic closure
`k̄` of `k` into `Ω` over `k`. Then `X_{k̄}` is connected
(`connectedSpace_pullback_of_isIntegralHom`), and `Spec Ω ⟶ Spec k̄` is geometrically connected
(`geometricallyConnected_SpecMap_of_isAlgClosed`) and universally open, so
`X_Ω = (X_{k̄})_Ω` is connected. It maps onto `X_K`, which is therefore connected. -/
theorem geometricallyConnected_of_connectedSpace_of_section {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    [ConnectedSpace X] : GeometricallyConnected f := by
  let k' := AlgebraicClosure k
  let g : Spec (.of k') ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  have : ConnectedSpace ↥(pullback f g) := connectedSpace_pullback_of_isIntegralHom f x hx g
  refine ⟨(geometrically_iff_of_isClosedUnderIsomorphisms (P := (ConnectedSpace ·))).2
    fun K _ y ↦ ?_⟩
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  let Ω := AlgebraicClosure K
  let : Algebra k Ω := ((algebraMap K Ω).comp ψ.hom).toAlgebra
  let σ : k' →ₐ[k] Ω := IsAlgClosed.lift
  let h : Spec (.of Ω) ⟶ Spec (.of k') := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let ι : Spec (.of Ω) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have : GeometricallyConnected h := geometricallyConnected_SpecMap_of_isAlgClosed h
  have h₁ : ConnectedSpace ↥(pullback (pullback.snd f g) h) := inferInstance
  have hgh : h ≫ g = ι ≫ Spec.map ψ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a
  have h₂ : ConnectedSpace ↥(pullback f (ι ≫ Spec.map ψ)) := by
    rw [← hgh]
    exact (pullbackLeftPullbackSndIso f g h).hom.homeomorph.surjective.connectedSpace
      (pullbackLeftPullbackSndIso f g h).hom.homeomorph.continuous
  have h₃ : ConnectedSpace ↥(pullback (pullback.snd f (Spec.map ψ)) ι) :=
    (pullbackLeftPullbackSndIso f (Spec.map ψ) ι).inv.homeomorph.surjective.connectedSpace
      (pullbackLeftPullbackSndIso f (Spec.map ψ) ι).inv.homeomorph.continuous
  have : Surjective ι := ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  exact (pullback.fst (pullback.snd f (Spec.map ψ)) ι).surjective.connectedSpace
    (pullback.fst (pullback.snd f (Spec.map ψ)) ι).continuous

end Singularity
