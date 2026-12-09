/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CoefficientFieldSmooth
import Singularity.Algebra.JapaneseComplete
import Singularity.Algebra.TateNagata

/-!
# Complete local domains of characteristic `p` are Japanese

This file proves that a complete Noetherian local domain of characteristic `p` is Japanese. This is the complete case in characteristic `p` of the theorem that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook, and the first clause of Volume 10, Theorem 6.2.4).

Let `K` be a field of characteristic `p`. The ring `K[[X_1, ..., X_d]]` is Japanese, by induction on `d`. A field is Japanese. The ring `K[[X_1, ..., X_{d+1}]]` is a Noetherian integrally closed domain of characteristic `p`, complete for the `X_{d+1}`-adic topology, and its quotient by `X_{d+1}` is `K[[X_1, ..., X_d]]`. Tate's lemma `Singularity.Algebra.isJapanese_of_isAdicComplete_span_singleton` then shows that it is Japanese.

A complete Noetherian local ring `A` of characteristic `p` has a coefficient field, because its residue field is formally smooth over `𝔽_p`. If `A` is a domain, it is finite over a subring `K[[X_1, ..., X_d]]`, so it is Japanese.

## Main results

* `Singularity.Algebra.IsJapanese.of_bijective`: being Japanese is preserved by ring isomorphisms.
* `Singularity.Algebra.isJapanese_of_field`: a field is Japanese.
* `Singularity.Algebra.isJapanese_mvPowerSeries_of_charP`: for a field `K` of characteristic `p`, the ring `K[[X_1, ..., X_d]]` is Japanese.
* `Singularity.Algebra.isJapanese_of_isAdicComplete_of_charP`: a complete Noetherian local domain of characteristic `p` is Japanese.

## References

* [Mat80] H. Matsumura, Commutative Algebra, second edition, Section 31.
* [Stacks] The Stacks project, Lemma 10.162.8 (tag 032W) and Proposition 10.162.16 (tag 0335).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing nonZeroDivisors

/-- Let `f : A → B` be a ring isomorphism of domains. If `A` is Japanese, so is `B`. -/
theorem IsJapanese.of_bijective {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (f : A →+* B) (hf : Function.Bijective f) (hA : IsJapanese A) :
    IsJapanese B := by
  let _ : Algebra A B := f.toAlgebra
  have : Module.Finite A B := RingHom.Finite.of_surjective f hf.2
  exact IsJapanese.of_injective_of_finite hf.1 hA

/-- A field `K` is Japanese: a finite extension `L` of `K` is a finite `K`-module, so the integral closure of `K` in `L` is a finite `K`-module. -/
theorem isJapanese_of_field (K : Type u) [Field K] : IsJapanese K := by
  intro L _ _ _ _ _
  let e : K ≃ₐ[K] FractionRing K := IsLocalization.atUnits K K⁰ (S := FractionRing K) fun x hx =>
    (IsUnit.mem_submonoid_iff x).2 (isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero hx))
  have : Module.Finite K (FractionRing K) := Module.Finite.equiv e.toLinearEquiv
  have : Module.Finite K L := Module.Finite.trans (FractionRing K) L
  have : IsNoetherian K L := IsNoetherian.iff_fg.2 inferInstance
  exact Module.Finite.of_injective (integralClosure K L).val.toLinearMap Subtype.val_injective

/-- For a commutative ring `R`, the power series ring `R[[X]]` has quotient `R ⧸ (X)` isomorphic to `R`: the constant power series give a ring isomorphism `R → R[[X]] ⧸ (X)`. -/
theorem bijective_mk_comp_C_powerSeries (R : Type u) [CommRing R] :
    Function.Bijective ((Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})).comp
      (PowerSeries.C (R := R))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C] at ha
    exact ha
  · intro g
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    refine ⟨PowerSeries.constantCoeff g, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton,
      PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]

/-- A power series ring in finitely many variables over a field is a domain. -/
theorem isDomain_mvPowerSeries_fin (K : Type u) [Field K] (d : ℕ) :
    IsDomain (MvPowerSeries (Fin d) K) :=
  NoZeroDivisors.to_isDomain _

attribute [local instance] isDomain_mvPowerSeries_fin

/-- **Power series rings over a field of characteristic `p` are Japanese.** Let `K` be a field of characteristic `p`. Then `K[[X_1, ..., X_d]]` is Japanese. By induction on `d`, using `K[[X_1, ..., X_{d+1}]] ≅ K[[X_1, ..., X_d]][[X]]` and Tate's lemma for the `X`-adic topology. -/
theorem isJapanese_mvPowerSeries_of_charP (K : Type u) [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (d : ℕ) : IsJapanese (MvPowerSeries (Fin d) K) := by
  induction d with
  | zero =>
    refine (isJapanese_of_field K).of_bijective (MvPowerSeries.C (σ := Fin 0) (R := K))
      ⟨MvPowerSeries.C_injective, fun f => ⟨MvPowerSeries.constantCoeff f, ?_⟩⟩
    ext n
    rw [Subsingleton.elim n 0, MvPowerSeries.coeff_C]
    simp
  | succ d ih =>
    let S := MvPowerSeries (Fin d) K
    let R := PowerSeries S
    have : IsDomain S := NoZeroDivisors.to_isDomain _
    let E : MvPowerSeries (Fin (d + 1)) K ≃+* R := (MvPowerSeries.finSuccEquiv K d).toRingEquiv
    have : IsIntegrallyClosed (MvPowerSeries (Fin (d + 1)) K) :=
      isIntegrallyClosed_mvPowerSeries K (d + 1)
    have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv E
    have : CharP R p := charP_of_injective_ringHom
      (f := (E : MvPowerSeries (Fin (d + 1)) K →+* R).comp (algebraMap K _))
      (E.injective.comp (algebraMap K _).injective) p
    have hX : (PowerSeries.X : R) ≠ 0 := PowerSeries.X_ne_zero
    have : (Ideal.span {(PowerSeries.X : R)}).IsPrime :=
      (Ideal.span_singleton_prime hX).2 PowerSeries.X_prime
    have hR : IsJapanese R :=
      isJapanese_of_isAdicComplete_span_singleton p PowerSeries.X hX
        (ih.of_bijective _ (bijective_mk_comp_C_powerSeries S))
    exact hR.of_bijective (E.symm : R →+* MvPowerSeries (Fin (d + 1)) K) E.symm.bijective

/-- **A complete local domain of characteristic `p` is Japanese** (the complete case of Appendix A.1.19 in characteristic `p`). Let `A` be a Noetherian local domain of characteristic `p`, complete for the `m`-adic topology. The residue field of `A` is formally smooth over `𝔽_p`, so `A` has a coefficient field `K`. Then `A` is finite over a subring `K[[X_1, ..., X_d]]`, which is Japanese. -/
theorem isJapanese_of_isAdicComplete_of_charP (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (p : ℕ)
    [Fact p.Prime] [CharP A p] : IsJapanese A := by
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have := formallySmooth_zmod_of_field p (ResidueField A)
  have : CharP (ResidueField A) p :=
    (Algebra.charP_iff (ZMod p) (ResidueField A) p).mp inferInstance
  obtain ⟨τ, hτ⟩ := exists_algHom_residue_section_of_formallySmooth (k := ZMod p) (R := A)
  let _ : Algebra (ResidueField A) A := τ.toRingHom.toAlgebra
  exact isJapanese_of_isAdicComplete_of_field (K := ResidueField A) (fun k => ⟨k, hτ k⟩)
    fun d _ => isJapanese_mvPowerSeries_of_charP (ResidueField A) p d

end Singularity.Algebra
