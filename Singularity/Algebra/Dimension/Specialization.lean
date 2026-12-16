/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic

/-!
# Specializations of tuples in a field

Block B3.4b, section E, of route R1 of Statement C (issue #1435). A tuple `x'` of a field `κ` is a
specialization of a tuple `x` over a subfield when every polynomial relation of `x` over the
subfield also holds at `x'`.

## Main results

* `Singularity.Dimension.AlgebraicSpecialization`: the statement that a specialization over a
  subfield `L` becomes, after moving `x` by an automorphism of `κ` over `L`, a specialization over
  any larger subfield `κ₀` over which `κ` has infinite rank.
* `Singularity.Dimension.exists_subalgebra_algHom_of_specialization`: a specialization `z ↦ z'`
  over `κ₀` extends to an algebra map on a subalgebra of `κ` that contains `κ₀`, the tuple `z`
  and the inverses of the values `g(z)` of polynomials `g` with `g(z') ≠ 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity.Dimension

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

variable (k κ) in
/-- Specializations move to larger subfields: if every relation of `x` over `L` holds at `x'`,
and `κ` has infinite rank over `κ₀ ⊇ L`, then some automorphism `τ` of `κ` over `L` moves `x` so
that every relation of `τ ∘ x` over `κ₀` holds at `x'`. -/
def AlgebraicSpecialization : Prop :=
  ∀ (L κ₀ : IntermediateField k κ), L ≤ κ₀ →
    ¬ (AlgebraicIndependent.matroid κ₀ κ).IsRkFinite Set.univ →
    ∀ {ι : Type} [Finite ι] (x x' : ι → κ),
      (∀ f : MvPolynomial ι L, aeval x f = 0 → aeval x' f = 0) →
      ∃ τ : κ ≃ₐ[L] κ, ∀ f : MvPolynomial ι κ₀, aeval (fun i => τ (x i)) f = 0 → aeval x' f = 0

/-- A specialization `z ↦ z'` over `κ₀` extends to a `k`-algebra map `φ` on a subalgebra of `κ`
that contains `κ₀`, fixed by `φ`, the tuple `z`, sent to `z'`, and an inverse of `g(z)` for every
`g ∈ G`, when no `g ∈ G` vanishes at `z'`. The subalgebra is the localization of `κ₀[z]` at the
elements whose image under evaluation at `z'` is nonzero. -/
theorem exists_subalgebra_algHom_of_specialization {ι : Type*} {κ₀ : IntermediateField k κ}
    (z z' : ι → κ) (hsp : ∀ f : MvPolynomial ι κ₀, aeval z f = 0 → aeval z' f = 0)
    (G : Set (MvPolynomial ι κ₀)) (hG : ∀ g ∈ G, aeval z' g ≠ 0) :
    ∃ (Rs : Subalgebra k κ) (φ : Rs →ₐ[k] κ),
      (∀ c : κ₀, ∃ h : (c : κ) ∈ Rs, φ ⟨c, h⟩ = c) ∧
      (∀ i, ∃ h : z i ∈ Rs, φ ⟨z i, h⟩ = z' i) ∧
      ∀ g ∈ G, ∃ e ∈ Rs, e * aeval z g = 1 := by
  -- `A = κ₀[z]` and evaluation `ψ : A → κ` at `z'`.
  set f : MvPolynomial ι κ₀ →ₐ[κ₀] κ := aeval z
  let A := f.range
  let ψ : A →ₐ[κ₀] κ := AlgHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective
    (aeval z') fun a ha => hsp a (congrArg Subtype.val ha)
  have hψ (a) : ψ (f.rangeRestrict a) = aeval z' a := AlgHom.liftOfSurjective_apply _ _ _ _ a
  -- The elements of `A` where `ψ` does not vanish, and the localization at them.
  let M : Submonoid A := (nonZeroDivisors κ).comap ψ
  have hψM (m : M) : ψ m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 m.2
  have hM (m : M) : (m : κ) ≠ 0 := fun h => hψM m (by
    rw [show (m : A) = 0 from Subtype.ext h, map_zero])
  have hMA : M ≤ nonZeroDivisors A := fun m hm =>
    mem_nonZeroDivisors_of_ne_zero fun h => hM ⟨m, hm⟩ (congrArg Subtype.val h)
  let ι' : Localization M →ₐ[κ₀] κ :=
    IsLocalization.liftAlgHom (M := M) (f := A.val) fun m => (hM m).isUnit
  let Φ : Localization M →ₐ[κ₀] κ :=
    IsLocalization.liftAlgHom (M := M) (f := ψ) fun m => (hψM m).isUnit
  have hι (a : A) : ι' (algebraMap A _ a) = a := IsLocalization.lift_eq _ a
  have hΦ (a : A) : Φ (algebraMap A _ a) = ψ a := IsLocalization.lift_eq _ a
  have hinj : Function.Injective ι' := (IsLocalization.lift_injective_iff _).2 fun x y =>
    ((IsLocalization.injective (Localization M) hMA).eq_iff).trans Subtype.val_injective.eq_iff.symm
  let e := AlgEquiv.ofInjective ι' hinj
  let φ := (Φ.comp e.symm.toAlgHom).restrictScalars k
  -- Every value `ι' x` lies in the range, and `φ` sends it to `Φ x`.
  have key (x : Localization M) (y : κ) (hy : ι' x = y) :
      ∃ h : y ∈ ι'.range.restrictScalars k, φ ⟨y, h⟩ = Φ x := by
    subst hy
    refine ⟨⟨x, rfl⟩, congrArg Φ ((e.symm_apply_eq).2 (Subtype.ext ?_))⟩
    exact (AlgEquiv.ofInjective_apply ι' hinj x).symm
  refine ⟨ι'.range.restrictScalars k, φ, fun c => ?_, fun i => ?_, fun g hg => ?_⟩
  · obtain ⟨h, hc⟩ := key (algebraMap κ₀ _ c) c (ι'.commutes c)
    exact ⟨h, hc.trans (Φ.commutes c)⟩
  · obtain ⟨h, hi⟩ := key (algebraMap A _ (f.rangeRestrict (X i))) (z i)
      ((hι _).trans (aeval_X z i))
    exact ⟨h, hi.trans ((hΦ _).trans ((hψ _).trans (aeval_X z' i)))⟩
  · have hm : f.rangeRestrict g ∈ M := by
      change ψ _ ∈ nonZeroDivisors κ
      exact mem_nonZeroDivisors_of_ne_zero ((hψ g).symm ▸ hG g hg)
    refine ⟨ι' (IsLocalization.mk' _ 1 ⟨_, hm⟩), ⟨_, rfl⟩, ?_⟩
    rw [← show ι' (algebraMap A _ (f.rangeRestrict g)) = aeval z g from hι _, ← map_mul,
      IsLocalization.mk'_spec, map_one, map_one]

end Singularity.Dimension
