/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Singularity.Algebra.Dimension.AlgebraicMatroid
import Singularity.Algebra.Dimension.Specialization
import Singularity.Charts.IsometricEmbedding

/-!
# Algebraic specialization

Let `κ` be an algebraically closed field and `x, x'` finite tuples in `κ` such that every relation
of `x` over a subfield `L` vanishes at `x'`. This file moves `x` by an automorphism of `κ` over
`L` so that, over a bigger subfield `κ₀` of `κ` over which `κ` has infinite rank, every relation of
the moved tuple still vanishes at `x'`.

## Main results

* `Charts.Letter.algebraicSpecialization`: the statement `Dimension.AlgebraicSpecialization` holds
  for every algebraically closed `κ`.
* `Charts.Letter.exists_isPrime_le_ker_aeval_of_ker_le`: going down for `L[X] → κ₀[X]`, a prime of
  `κ₀[X]` inside the relations of `x'` over `κ₀` that meets `L[X]` in the relations of `x`.
* `Charts.Letter.exists_ker_aeval_eq_of_isPrime`: when `κ` has infinite transcendence degree over
  `κ₀`, every prime of `κ₀[X]` is the ideal of relations of a point of `κ`.
* `Charts.Letter.exists_algEquiv_comp_eq_of_ker_eq`: two tuples with the same relations over `L`
  differ by an automorphism of `κ` over `L`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial Cardinal

universe u

namespace Singularity.Charts.Letter

section Helpers

variable {L κ₀ κ : Type u} [Field L] [Field κ₀] [Field κ]

attribute [local instance] RingHom.ker_isPrime in
/-- **Going down for the relations.** If every relation of `x` over `L` vanishes at `x'`, some
prime of `κ₀[X]` inside the relations of `x'` over `κ₀` meets `L[X]` in the relations of `x`. The
map `L[X] → κ₀[X]` is flat, being a base change of the field extension `κ₀ / L`. -/
theorem exists_isPrime_le_ker_aeval_of_ker_le [Algebra L κ₀] [Algebra κ₀ κ] [Algebra L κ]
    [IsScalarTower L κ₀ κ] {ι : Type} {x x' : ι → κ}
    (h : RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ) ≤
      RingHom.ker (aeval x' : MvPolynomial ι L →ₐ[L] κ)) :
    ∃ P : Ideal (MvPolynomial ι κ₀), P.IsPrime ∧
      P ≤ RingHom.ker (aeval x' : MvPolynomial ι κ₀ →ₐ[κ₀] κ) ∧
      P.comap (MvPolynomial.map (algebraMap L κ₀)) =
        RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ) := by
  let : Algebra (MvPolynomial ι L) (MvPolynomial ι κ₀) := algebraMvPolynomial
  have : Module.Flat (MvPolynomial ι L) (MvPolynomial ι κ₀) :=
    Module.Flat.isBaseChange L (MvPolynomial ι L) κ₀ (MvPolynomial ι κ₀)
      (Algebra.IsPushout.out (R := L) (S := MvPolynomial ι L) (R' := κ₀))
  have hcomap : ∀ y : ι → κ, (RingHom.ker (aeval y : MvPolynomial ι κ₀ →ₐ[κ₀] κ)).comap
      (MvPolynomial.map (algebraMap L κ₀)) = RingHom.ker (aeval y : MvPolynomial ι L →ₐ[L] κ) :=
    fun y => by
      ext f
      simp [RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
  have : (RingHom.ker (aeval x' : MvPolynomial ι κ₀ →ₐ[κ₀] κ)).LiesOver
      (RingHom.ker (aeval x' : MvPolynomial ι L →ₐ[L] κ)) := ⟨(hcomap x').symm⟩
  obtain ⟨P, hPQ, hP, hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ))
    (RingHom.ker (aeval x' : MvPolynomial ι κ₀ →ₐ[κ₀] κ)) h
  exact ⟨P, hP, hPQ, hPp.over.symm⟩

/-- **A point with given relations.** If `κ` is algebraically closed of infinite transcendence
degree over `κ₀`, every prime `P` of `κ₀[X]`, `X` finite, is the ideal of relations over `κ₀` of a
point of `κ`: the fraction field of `κ₀[X] / P` has finite transcendence degree, so it embeds into
`κ` over `κ₀`. -/
theorem exists_ker_aeval_eq_of_isPrime [Algebra κ₀ κ] [IsAlgClosed κ]
    (hinf : ℵ₀ ≤ Algebra.trdeg κ₀ κ) {ι : Type} [Finite ι] (P : Ideal (MvPolynomial ι κ₀))
    [P.IsPrime] : ∃ z : ι → κ, RingHom.ker (aeval z : MvPolynomial ι κ₀ →ₐ[κ₀] κ) = P := by
  let A := MvPolynomial ι κ₀ ⧸ P
  have : Algebra.EssFiniteType A (FractionRing A) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
  have : Algebra.EssFiniteType κ₀ (FractionRing A) := Algebra.EssFiniteType.comp κ₀ A _
  obtain ⟨φ⟩ := nonempty_algHom_of_finTrdeg κ₀ (F := FractionRing A) hinf
  let ψ : MvPolynomial ι κ₀ →ₐ[κ₀] κ :=
    (φ.comp (IsScalarTower.toAlgHom κ₀ A (FractionRing A))).comp (Ideal.Quotient.mkₐ κ₀ P)
  have hψ : Function.Injective (φ.comp (IsScalarTower.toAlgHom κ₀ A (FractionRing A))) :=
    φ.toRingHom.injective.comp (IsFractionRing.injective A (FractionRing A))
  refine ⟨fun i => ψ (X i), ?_⟩
  have e : (aeval fun i => ψ (X i) : MvPolynomial ι κ₀ →ₐ[κ₀] κ) = ψ := by
    ext i
    simp
  rw [e]
  ext f
  rw [RingHom.mem_ker]
  change (φ.comp (IsScalarTower.toAlgHom κ₀ A (FractionRing A))) (Ideal.Quotient.mk P f) = 0 ↔
    f ∈ P
  rw [map_eq_zero_iff _ hψ, Ideal.Quotient.eq_zero_iff_mem]

/-- **Same relations, same orbit.** Over an algebraically closed `κ`, two finite tuples with the
same relations over `L` differ by an automorphism of `κ` over `L`. -/
theorem exists_algEquiv_comp_eq_of_ker_eq [Algebra L κ] [IsAlgClosed κ] {ι : Type} [Finite ι]
    {x z : ι → κ} (h : RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ) =
      RingHom.ker (aeval z : MvPolynomial ι L →ₐ[L] κ)) :
    ∃ τ : κ ≃ₐ[L] κ, ∀ i, τ (x i) = z i := by
  obtain ⟨f, hf, hfX⟩ : ∃ f : (MvPolynomial ι L ⧸ RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ))
      →ₐ[L] κ, Function.Injective f ∧ ∀ a, f (Ideal.Quotient.mk _ a) = aeval x a :=
    ⟨Ideal.kerLiftAlg (aeval x : MvPolynomial ι L →ₐ[L] κ), Ideal.kerLiftAlg_injective _,
      fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (MvPolynomial ι L ⧸ RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ))
      →ₐ[L] κ, ∀ a, g (Ideal.Quotient.mk _ a) = aeval z a :=
    ⟨Ideal.Quotient.liftₐ _ (aeval z) fun a ha => RingHom.mem_ker.1 (h ▸ ha), fun _ => rfl⟩
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hg] at hr
    rw [Ideal.Quotient.eq_zero_iff_mem, h]
    exact RingHom.mem_ker.2 hr
  have : Algebra.FiniteType L
      (MvPolynomial ι L ⧸ RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L _) (Ideal.Quotient.mkₐ_surjective L _)
  have hR := trdeg_lt_aleph0_of_finiteType (R := L)
    (S := MvPolynomial ι L ⧸ RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ))
  obtain ⟨τ, hτ⟩ := Dimension.exists_algEquiv_comp_eq_of_injective hR f g hf hinj
  refine ⟨τ, fun i => ?_⟩
  have := hτ (Ideal.Quotient.mk _ (X i))
  rw [hfX, hg, aeval_X, aeval_X] at this
  exact this

end Helpers

/-- **Algebraic specialization.** Over an algebraically closed `κ`, if every relation of `x` over
`L` vanishes at `x'` and `κ` has infinite rank over `κ₀ ⊇ L`, some automorphism `τ` of `κ` over `L`
makes every relation of `τ ∘ x` over `κ₀` vanish at `x'`. Going down gives a prime `P` of `κ₀[X]`
inside the relations of `x'` over the relations of `x`, a point `z` has the relations `P`, and `τ`
moves `x` to `z`. -/
theorem algebraicSpecialization {k κ : Type*} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] :
    Dimension.AlgebraicSpecialization k κ := by
  intro L κ₀ hL hinf ι _ x x' hsp
  let : Algebra L κ₀ := (IntermediateField.inclusion hL).toAlgebra
  have : IsScalarTower L κ₀ κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htr : ℵ₀ ≤ Algebra.trdeg κ₀ κ := by
    rw [← AlgebraicIndependent.matroid_cRank_eq, ← Matroid.rankInfinite_iff_aleph0_le_cRank,
      ← Matroid.not_rankFinite_iff, ← Matroid.isRkFinite_ground_iff_rankFinite]
    exact hinf
  obtain ⟨P, hP, hPQ, hPp⟩ := exists_isPrime_le_ker_aeval_of_ker_le (κ₀ := κ₀)
    (x := x) (x' := x') fun f hf => hsp f hf
  obtain ⟨z, hz⟩ := exists_ker_aeval_eq_of_isPrime htr P
  have hxz : RingHom.ker (aeval x : MvPolynomial ι L →ₐ[L] κ) =
      RingHom.ker (aeval z : MvPolynomial ι L →ₐ[L] κ) := by
    rw [← hPp, ← hz]
    ext f
    simp [RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_ker_eq hxz
  refine ⟨τ, fun f hf => ?_⟩
  rw [show (fun i => τ (x i)) = z from funext hτ] at hf
  exact hPQ (hz ▸ RingHom.mem_ker.2 hf : f ∈ P)

end Singularity.Charts.Letter
