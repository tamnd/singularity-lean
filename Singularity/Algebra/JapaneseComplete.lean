/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Singularity.Algebra.CoefficientFieldCharZero
import Singularity.Statements.Excellent
import Singularity.Threefold.InseparableStep.CompleteNoether

/-!
# Complete local domains are Japanese, the reductions

This file proves the parts of the theorem that a complete Noetherian local domain is Japanese ([Mat89, Corollary 2 of Theorem 32.3], [Stacks, Tag 032W]) that do not need the lemma of Tate. This is a step of the proof that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook), used for Volume 10, Theorem 6.2.4.

1. A domain that is a finite extension of a Japanese domain is Japanese (`Singularity.Algebra.IsJapanese.of_injective_of_finite`). Let `A ⊆ B` be finite and `L` a finite extension of the fraction field of `B`. Then `L` is a finite extension of the fraction field of `A`, an element of `L` is integral over `B` if and only if it is integral over `A`, and the integral closure of `A` in `L` is a finite `A`-module.
2. A Noetherian integrally closed domain of characteristic `0` is Japanese (`Singularity.Algebra.isJapanese_of_charZero`): every finite extension of its fraction field is separable, and Mathlib proves the finiteness with the trace form.
3. Let `A` be a complete Noetherian local domain of dimension `d` with a field `K → A` onto the residue field. By the Noether normalization of a complete local ring (`Singularity.exists_injective_finite_mvPowerSeries`), `A` is a finite extension of `K[[X_1, ..., X_d]]`. So if `K[[X_1, ..., X_d]]` is Japanese, so is `A` (`Singularity.Algebra.isJapanese_of_isAdicComplete_of_field`).
4. If the residue field has characteristic `0`, then `A` has a coefficient field `K` (Volume 1, Theorem 4.4.4), and `K[[X_1, ..., X_d]]` is a regular, hence integrally closed, Noetherian domain of characteristic `0`. So `A` is Japanese (`Singularity.Algebra.isJapanese_of_isAdicComplete_of_charZero`).

In characteristic `p`, step 3 still applies, and `K[[X_1, ..., X_d]]` is Japanese by the lemma of Tate and induction on `d`. The mixed characteristic case uses a Cohen ring in place of `K`.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
* [Stacks] The Stacks project, Section 10.162.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing
open scoped nonZeroDivisors

universe u

namespace Singularity.Algebra

section Finite

attribute [local instance] FractionRing.liftAlgebra

/-- **A finite extension domain of a Japanese domain is Japanese.** Let `A → B` be an injective map of domains that makes `B` a finite `A`-module. If `A` is Japanese, then so is `B`. -/
theorem IsJapanese.of_injective_of_finite {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B] (hinj : Function.Injective (algebraMap A B))
    (hA : IsJapanese A) : IsJapanese B := by
  intro L _ _ _ _ _
  let KA := FractionRing A
  let KB := FractionRing B
  let : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hBL : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B KB L]
    exact (algebraMap KB L).injective.comp (IsFractionRing.injective B KB)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr <| by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact hBL.comp hinj
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : IsScalarTower KA KB L := IsScalarTower.of_algebraMap_eq' <|
    IsLocalization.ringHom_ext A⁰ <| RingHom.ext fun a => by
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply A KA L, ← IsScalarTower.algebraMap_apply A KA KB,
        IsScalarTower.algebraMap_apply A B KB, ← IsScalarTower.algebraMap_apply B KB L,
        ← IsScalarTower.algebraMap_apply A B L]
  have : FiniteDimensional KA L := Module.Finite.trans KB L
  have hfin : Module.Finite A (integralClosure A L) := hA L
  -- The two integral closures agree as subsets of `L`.
  have hmem : ∀ x : L, x ∈ integralClosure A L ↔ x ∈ integralClosure B L := fun x =>
    ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans (R := A) x hx⟩
  obtain ⟨T, hT⟩ := Module.Finite.iff_fg.mp
    (show Module.Finite A (integralClosure A L).toSubmodule from hfin)
  have heq : (integralClosure B L).toSubmodule = Submodule.span B (T : Set L) := by
    apply le_antisymm
    · intro x hx
      have h1 : x ∈ (integralClosure A L).toSubmodule := (hmem x).mpr hx
      rw [← hT] at h1
      exact Submodule.span_le_restrictScalars A B _ h1
    · rw [Submodule.span_le]
      intro x hx
      have h1 : x ∈ (integralClosure A L).toSubmodule := by
        rw [← hT]
        exact Submodule.subset_span hx
      exact (hmem x).mp h1
  show Module.Finite B (integralClosure B L).toSubmodule
  rw [Module.Finite.iff_fg, heq]
  exact Submodule.fg_span T.finite_toSet

end Finite

/-- **A Noetherian normal domain of characteristic `0` is Japanese.** Every finite extension of its fraction field is separable, so the integral closure in it is a finite module (Mathlib, with the trace form). -/
theorem isJapanese_of_charZero (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [CharZero A] : IsJapanese A := by
  intro L _ _ _ _ _
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  exact IsIntegralClosure.finite A (FractionRing A) L (integralClosure A L)

/-- **Reduction to power series.** Let `A` be a complete Noetherian local domain and `K` a field with a map `K → A` onto the residue field. If the power series rings `K[[X_1, ..., X_d]]` are Japanese, then so is `A`. By the Noether normalization of a complete local ring, `A` is a finite extension of `K[[X_1, ..., X_d]]` with `d` the dimension of `A`. -/
theorem isJapanese_of_isAdicComplete_of_field {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] {K : Type u}
    [Field K] [Algebra K A] (hres : Function.Surjective fun k : K => residue A (algebraMap K A k))
    (hK : ∀ (d : ℕ) [IsDomain (MvPowerSeries (Fin d) K)], IsJapanese (MvPowerSeries (Fin d) K)) :
    IsJapanese A := by
  obtain ⟨s, -, hcard⟩ := exists_card_eq_ringKrullDim (R := A)
  obtain ⟨φ, hφ, hfin, -⟩ := exists_injective_finite_mvPowerSeries hres hcard.symm
  have : IsDomain (MvPowerSeries (Fin s.card) K) := NoZeroDivisors.to_isDomain _
  let : Algebra (MvPowerSeries (Fin s.card) K) A := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin s.card) K) A := hfin
  exact (hK s.card).of_injective_of_finite hφ

/-- **A complete local domain of residue characteristic `0` is Japanese.** Let `A` be a complete Noetherian local domain whose residue field has characteristic `0`. Then `A` has a coefficient field `K`, the rings `K[[X_1, ..., X_d]]` are Noetherian integrally closed domains of characteristic `0`, hence Japanese, and `A` is finite over one of them. -/
theorem isJapanese_of_isAdicComplete_of_charZero (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [CharZero (ResidueField A)] : IsJapanese A := by
  obtain ⟨K, hunit, hres⟩ := exists_coefficientField_of_charZero (R := A)
  have hK : IsField K := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩, mul_comm,
    fun {a} ha => (hunit a ha).exists_right_inv⟩
  let : Field K := hK.toField
  let ψ : K →+* ResidueField A := (residue A).comp (algebraMap K A)
  have : CharZero K := (RingHom.charZero_iff ψ.injective).mpr inferInstance
  refine isJapanese_of_isAdicComplete_of_field hres fun d _ => ?_
  have : IsIntegrallyClosed (MvPowerSeries (Fin d) K) := isIntegrallyClosed_mvPowerSeries K d
  have : CharZero (MvPowerSeries (Fin d) K) :=
    charZero_of_injective_algebraMap (algebraMap K (MvPowerSeries (Fin d) K)).injective
  exact isJapanese_of_charZero (MvPowerSeries (Fin d) K)

end Singularity.Algebra
