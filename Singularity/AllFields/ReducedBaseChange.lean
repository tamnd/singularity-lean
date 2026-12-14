/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.RingTheory.Unramified.Field
import Singularity.AllFields.BaseChange

/-!
# Reducedness of a base change along a separable field extension

This file proves the first claim of Appendix A.6.4 of Volume 10 of the handbook
([Stacks, Tag 030U]), so `ReducedBaseChangeSeparable` holds (`reducedBaseChangeSeparable_holds`).

Let `E ⊆ K` be fields with `K / E` separable, that is `Algebra.IsTranscendentalSeparable E K`:
every finitely generated subextension is separably generated. If `A` is a reduced `E`-algebra,
then `A ⊗_E K` is reduced. The proof is the one of Stacks.

* A nilpotent element of `A ⊗_E K` comes from `B ⊗_E B'` for finitely generated subalgebras
  `B ⊆ A` and `B' ⊆ K` (`IsReduced.tensorProduct_of_flat_of_forall_fg`), and tensor products
  over a field preserve injective maps. So `A` may be taken Noetherian, and `K` finitely
  generated, hence separably generated.
* A reduced Noetherian ring embeds in the finite product of its quotients by its minimal primes,
  which are domains, and a domain embeds in its fraction field
  (`isReduced_tensorProduct_of_isNoetherianRing`).
* For a field `F` and `K` separably generated over `E`, with separating transcendence basis `s`
  and `T = E(s)`, the ring `T ⊗_E F` is a localization of `F[s]`, so a domain
  (`isDomain_fractionRing_tensorProduct`), and `K ⊗_E F = (T ⊗_E F) ⊗_T K`.
* For `K / T` separable algebraic and a field `Q` over `T`, the ring `Q ⊗_T K` is reduced: a
  finitely generated subalgebra of `K` lies in a finite separable extension `L'` of `T`, which
  is unramified, so `Q ⊗_T L'` is unramified of finite type over `Q`, hence reduced
  (`isReduced_field_tensorProduct_of_isSeparable`).
-/

open TensorProduct

universe u

namespace Singularity

/-- Let `L / M` be a separable algebraic extension and `Q` a field over `M`. Then `Q ⊗_M L` is
reduced: a finitely generated subalgebra of `L` lies in a finite separable extension `L'` of `M`,
and `Q ⊗_M L'` is unramified and finite over `Q`. -/
theorem isReduced_field_tensorProduct_of_isSeparable (M L Q : Type*) [Field M] [Field L] [Field Q]
    [Algebra M L] [Algebra M Q] [Algebra.IsSeparable M L] : IsReduced (Q ⊗[M] L) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  obtain ⟨t, rfl⟩ := hB
  let L' := IntermediateField.adjoin M (t : Set L)
  have : FiniteDimensional M L' := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsSeparable.isSeparable M x).isIntegral
  have : Algebra.IsSeparable M L' := Algebra.isSeparable_tower_bot_of_isSeparable M L' L
  have : Algebra.FormallyUnramified M L' := Algebra.FormallyUnramified.of_isSeparable M L'
  have : Algebra.EssFiniteType Q (Q ⊗[M] L') := inferInstance
  have : IsReduced (Q ⊗[M] L') := Algebra.FormallyUnramified.isReduced_of_field Q (Q ⊗[M] L')
  have hle := IntermediateField.algebra_adjoin_le_adjoin M (t : Set L)
  let ι : Algebra.adjoin M (t : Set L) →ₐ[M] L' := Subalgebra.inclusion hle
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := Q) ι.toLinearMap
    (Subalgebra.inclusion_injective hle)
  exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id M Q) ι) fun a b hab => h hab

/-- Let `L / M` be a separable algebraic extension and `D` a domain over `M`. Then `D ⊗_M L` is
reduced, as it embeds in `Frac(D) ⊗_M L`. -/
theorem isReduced_tensorProduct_of_isSeparable_of_isDomain (M L D : Type*) [Field M] [Field L]
    [CommRing D] [IsDomain D] [Algebra M L] [Algebra M D] [Algebra.IsSeparable M L] :
    IsReduced (D ⊗[M] L) := by
  have := isReduced_field_tensorProduct_of_isSeparable M L (FractionRing D)
  have h := Module.Flat.rTensor_preserves_injective_linearMap (M := L)
    (IsScalarTower.toAlgHom M D (FractionRing D)).toLinearMap (IsFractionRing.injective D _)
  exact isReduced_of_injective (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom M D (FractionRing D)) (AlgHom.id M L)) fun a b hab => h hab

/-- Let `F` be a field over `E`. Then `E(σ) ⊗_E F` is a domain: it is the localization of
`E[σ] ⊗_E F = F[σ]` at the nonzero polynomials over `E`. -/
theorem isDomain_fractionRing_tensorProduct (E F σ : Type*) [Field E] [Field F] [Algebra E F] :
    IsDomain (FractionRing (MvPolynomial σ E) ⊗[E] F) := by
  let P := MvPolynomial σ E
  let X := P ⊗[E] F
  have : IsDomain X := MulEquiv.isDomain (MvPolynomial σ F)
    ((Algebra.TensorProduct.comm E P F).toMulEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv (R := E) (A := F) (σ := σ)).toMulEquiv)
  let _ : Algebra X (FractionRing P ⊗[P] X) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid X (nonZeroDivisors P))
      (FractionRing P ⊗[P] X) :=
    IsLocalization.tensorRight (FractionRing P) (nonZeroDivisors P)
  have hinj : Function.Injective (algebraMap P X) := fun a b hab =>
    Algebra.TensorProduct.includeLeft_injective (R := E) (A := P) (B := F) (S := P)
      (algebraMap E F).injective hab
  have : IsDomain (FractionRing P ⊗[P] X) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (FractionRing P ⊗[P] X)
      (M := Algebra.algebraMapSubmonoid X (nonZeroDivisors P))
      (map_le_nonZeroDivisors_of_injective (algebraMap P X) hinj le_rfl)
  exact MulEquiv.isDomain (FractionRing P ⊗[P] X)
    (Algebra.TensorProduct.cancelBaseChange E P P (FractionRing P) F).symm.toMulEquiv

/-- Let `L` be separably generated over `E` and `F` a field over `E`. Then `L ⊗_E F` is reduced:
with a separating transcendence basis `s` and `T = E(s)`, it is `(T ⊗_E F) ⊗_T L`, where
`T ⊗_E F` is a domain and `L / T` is separable algebraic. -/
theorem isReduced_tensorProduct_of_isSeparablyGenerated (E L F : Type*) [Field E] [Field L]
    [Field F] [Algebra E L] [Algebra E F] [Algebra.IsSeparablyGenerated E L] :
    IsReduced (L ⊗[E] F) := by
  obtain ⟨s, hs, hsep⟩ := ‹Algebra.IsSeparablyGenerated E L›.isSeparable
  let T := IntermediateField.adjoin E s
  have : Algebra.IsSeparable T L := hsep
  let e : FractionRing (MvPolynomial s E) ≃ₐ[E] T :=
    hs.1.aevalEquivField.trans (IntermediateField.equivOfEq (by simp [T]))
  have := isDomain_fractionRing_tensorProduct E F s
  have : IsDomain (T ⊗[E] F) := MulEquiv.isDomain (FractionRing (MvPolynomial s E) ⊗[E] F)
    (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).toMulEquiv
  have := isReduced_tensorProduct_of_isSeparable_of_isDomain T L (T ⊗[E] F)
  let e' :=
    (Algebra.TensorProduct.cancelBaseChange E T T L F).symm.trans
      (Algebra.TensorProduct.comm T L (T ⊗[E] F))
  exact isReduced_of_injective e' e'.injective

/-- Let `L` be separably generated over `E` and `D` a domain over `E`. Then `L ⊗_E D` is
reduced, as it embeds in `L ⊗_E Frac(D)`. -/
theorem isReduced_tensorProduct_of_isSeparablyGenerated_of_isDomain (E L D : Type*) [Field E]
    [Field L] [CommRing D] [IsDomain D] [Algebra E L] [Algebra E D]
    [Algebra.IsSeparablyGenerated E L] : IsReduced (L ⊗[E] D) := by
  have := isReduced_tensorProduct_of_isSeparablyGenerated E L (FractionRing D)
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := L)
    (IsScalarTower.toAlgHom E D (FractionRing D)).toLinearMap (IsFractionRing.injective D _)
  exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id E L)
    (IsScalarTower.toAlgHom E D (FractionRing D))) fun a b hab => h hab

/-- Let `L` be separably generated over `E` and `B` a reduced Noetherian `E`-algebra. Then
`L ⊗_E B` is reduced: `B` embeds in the finite product of the domains `B / p` over its minimal
primes `p`, and the tensor product commutes with finite products. -/
theorem isReduced_tensorProduct_of_isNoetherianRing (E L B : Type*) [Field E] [Field L]
    [CommRing B] [IsReduced B] [IsNoetherianRing B] [Algebra E L] [Algebra E B]
    [Algebra.IsSeparablyGenerated E L] : IsReduced (L ⊗[E] B) := by
  classical
  let ι := minimalPrimes B
  have : Finite ι := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  have : Fintype ι := Fintype.ofFinite ι
  have (p : ι) : IsReduced (L ⊗[E] (B ⧸ p.1)) := by
    have : p.1.IsPrime := p.2.1.1
    exact isReduced_tensorProduct_of_isSeparablyGenerated_of_isDomain E L (B ⧸ p.1)
  let π : B →ₐ[E] (p : ι) → B ⧸ p.1 := AlgHom.pi fun p => Ideal.Quotient.mkₐ E p.1
  have hπ : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).2 fun x hx => ?_
    have hmem : x ∈ sInf (Ideal.minimalPrimes (⊥ : Ideal B)) := by
      refine Submodule.mem_sInf.2 fun p hp => ?_
      have := congr_fun hx ⟨p, hp⟩
      simpa [π, Ideal.Quotient.eq_zero_iff_mem] using this
    rw [Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact IsReduced.eq_zero x ⟨n, Ideal.mem_bot.1 hn⟩
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := L) π.toLinearMap hπ
  let φ := Algebra.TensorProduct.piRight E E L fun p : ι => B ⧸ p.1
  exact isReduced_of_injective (φ.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id E L) π))
    (φ.injective.comp fun a b hab => h hab)

/-- Appendix A.6.4, first claim, holds: `A ⊗_E K` is reduced for a reduced `E`-algebra `A` and
a separable extension `K / E` ([Stacks, Tag 030U]). -/
theorem reducedBaseChangeSeparable_holds : ReducedBaseChangeSeparable.{u} :=
  fun E K A _ _ _ _ _ _ _ => by
    refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
    obtain ⟨t, rfl⟩ := hB
    let L := IntermediateField.adjoin E (t : Set K)
    have : Algebra.IsSeparablyGenerated E L :=
      ‹Algebra.IsTranscendentalSeparable E K›.forall_isSeparablyGenerated L inferInstance
    have : IsReduced (L ⊗[E] A) := by
      refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B' hB' => ?_
      have : IsReduced B' := isReduced_of_injective B'.val Subtype.val_injective
      have : Algebra.FiniteType E B' := (Subalgebra.fg_iff_finiteType B').1 hB'
      have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing E B'
      exact isReduced_tensorProduct_of_isNoetherianRing E L B'
    have : IsReduced (A ⊗[E] L) :=
      isReduced_of_injective (Algebra.TensorProduct.comm E A L)
        (Algebra.TensorProduct.comm E A L).injective
    have hle := IntermediateField.algebra_adjoin_le_adjoin E (t : Set K)
    let ι : Algebra.adjoin E (t : Set K) →ₐ[E] L := Subalgebra.inclusion hle
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := A) ι.toLinearMap
      (Subalgebra.inclusion_injective hle)
    exact isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id E A) ι)
      fun a b hab => h hab

end Singularity
