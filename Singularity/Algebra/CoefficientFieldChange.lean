/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMap
import Singularity.Algebra.CohenRegular

/-!
# Moving one coefficient field to another

This file proves Theorem 3.5.3(d) of Volume 10 of the handbook. Let `R` be a regular local ring
that is complete and separated for the `𝔪`-adic topology, with a regular system of parameters
`u_1, ..., u_N`. Let `C` and `C'` be coefficient fields of `R`, and let `σ : C → C'` be the
isomorphism with `σ(c) + 𝔪 = c + 𝔪`. Then
`∑_γ c_γ u^γ ↦ ∑_γ σ(c_γ) u^γ` is a ring automorphism of `R`. It fixes each `u_i`, maps `C` onto
`C'` and induces the identity on the residue field.

A coefficient field is given here as a field `K` with a ring map `K → R` whose composite with the
residue map is surjective, as in
`Singularity.Algebra.nonempty_algEquiv_mvPowerSeries_of_isRegularLocalRing`.
Theorem 3.5.3(d) holds in any characteristic, and the proof does not use `p`.

## Main results

* `Singularity.Algebra.residue_apply_eq_constantCoeff`: if `φ : K[[X]] → R` is an isomorphism of
  `K`-algebras, the residue of `φ f` is the residue of the constant coefficient of `f`.
* `Singularity.Algebra.exists_ringEquiv_coefficientField_change`: Theorem 3.5.3(d).

## The proof

The Cohen map `Singularity.Algebra.exists_cohenMap` gives `K`-algebra maps `φ : C[[X]] → R` and
`φ' : C'[[X]] → R` with `X_i ↦ u_i`. They are surjective because the `u_i` generate `𝔪`, and
injective because `R` is regular of dimension `N`
(`Singularity.Algebra.injective_of_surjective_of_ringKrullDim_eq`). The automorphism is
`φ' ∘ map σ ∘ φ⁻¹`. A series with constant coefficient zero is not a unit, so its image lies in
`𝔪`. Hence the residue of `φ f` is the residue of the constant coefficient of `f`, and the
automorphism induces the identity on the residue field.
-/

namespace Singularity.Algebra

open IsLocalRing

variable {R : Type*} [CommRing R]

/-- The residue of `φ f` is the residue of the constant coefficient of `f`, for an isomorphism
`φ : K[[X]] → R` of `K`-algebras onto a local ring. -/
theorem residue_apply_eq_constantCoeff [IsLocalRing R] {K : Type*} [Field K] [Algebra K R]
    {σ : Type*} (φ : MvPowerSeries σ K ≃ₐ[K] R) (f : MvPowerSeries σ K) :
    residue R (φ f) = residue R (algebraMap K R (MvPowerSeries.constantCoeff f)) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← φ.commutes, ← map_sub, mem_maximalIdeal,
    mem_nonunits_iff]
  intro h
  have h' := (h.map φ.symm).map MvPowerSeries.constantCoeff
  simp [MvPowerSeries.algebraMap_apply] at h'

variable [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {K K' : Type*} [Field K] [Field K'] [Algebra K R] [Algebra K' R]

/-- **Theorem 3.5.3(d)**. Let `R` be a complete regular local ring with regular system of
parameters `u_1, ..., u_N`, and let `K`, `K'` be coefficient fields of `R`. Let `σ : K → K'` be
the isomorphism with `σ(c) + 𝔪 = c + 𝔪`. There are isomorphisms `φ : K[[X]] → R` and
`φ' : K'[[X]] → R` with `X_i ↦ u_i`, and a ring automorphism `θ` of `R` with
`θ(∑_γ c_γ u^γ) = ∑_γ σ(c_γ) u^γ`. It fixes each `u_i`, maps `K` onto `K'` through `σ` and
induces the identity on the residue field. -/
theorem exists_ringEquiv_coefficientField_change
    (hK : Function.Surjective fun k : K => residue R (algebraMap K R k))
    (hK' : Function.Surjective fun k : K' => residue R (algebraMap K' R k))
    (σ : K ≃+* K') (hσ : ∀ c, residue R (algebraMap K' R (σ c)) = residue R (algebraMap K R c))
    (u : Fin (maximalIdeal R).spanFinrank → R) (hu : maximalIdeal R = Ideal.span (Set.range u)) :
    ∃ (φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) K ≃ₐ[K] R)
      (φ' : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) K' ≃ₐ[K'] R) (θ : R ≃+* R),
      (∀ i, φ (MvPowerSeries.X i) = u i) ∧ (∀ i, φ' (MvPowerSeries.X i) = u i) ∧
      (∀ f, θ (φ f) = φ' (MvPowerSeries.map (σ : K →+* K') f)) ∧ (∀ i, θ (u i) = u i) ∧
      (∀ c, θ (algebraMap K R c) = algebraMap K' R (σ c)) ∧ ∀ r, residue R (θ r) = residue R r := by
  have hmem : ∀ i, u i ∈ maximalIdeal R := fun i => hu ▸ Ideal.subset_span ⟨i, rfl⟩
  have hdim : ringKrullDim R = (maximalIdeal R).spanFinrank :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  obtain ⟨ψ, hψX, -, hψs⟩ := exists_cohenMap (K := K) u hmem
  obtain ⟨ψ', hψ'X, -, hψ's⟩ := exists_cohenMap (K := K') u hmem
  let φ := AlgEquiv.ofBijective ψ
    ⟨injective_of_surjective_of_ringKrullDim_eq hdim ψ.toRingHom (hψs hu hK), hψs hu hK⟩
  let φ' := AlgEquiv.ofBijective ψ'
    ⟨injective_of_surjective_of_ringKrullDim_eq hdim ψ'.toRingHom (hψ's hu hK'), hψ's hu hK'⟩
  let m : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) K ≃+*
      MvPowerSeries (Fin (maximalIdeal R).spanFinrank) K' :=
    RingEquiv.ofRingHom (MvPowerSeries.map (σ : K →+* K'))
      (MvPowerSeries.map (σ.symm : K' →+* K))
      (by rw [← MvPowerSeries.map_comp, RingEquiv.comp_symm, MvPowerSeries.map_id])
      (by rw [← MvPowerSeries.map_comp, RingEquiv.symm_comp, MvPowerSeries.map_id])
  let θ : R ≃+* R := (φ.symm.toRingEquiv.trans m).trans φ'.toRingEquiv
  have hθ : ∀ f, θ (φ f) = φ' (MvPowerSeries.map (σ : K →+* K') f) := fun f => by
    simp [θ, m]
  refine ⟨φ, φ', θ, hψX, hψ'X, hθ, fun i => ?_, fun c => ?_, fun r => ?_⟩
  · rw [← hψX i]
    change θ (φ _) = φ (MvPowerSeries.X i)
    rw [hθ, MvPowerSeries.map_X]
    exact (hψ'X i).trans (hψX i).symm
  · rw [← φ.commutes, hθ, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
    exact φ'.commutes (σ c)
  · obtain ⟨f, rfl⟩ := φ.surjective r
    rw [hθ, residue_apply_eq_constantCoeff, residue_apply_eq_constantCoeff,
      MvPowerSeries.constantCoeff_map]
    exact hσ _

end Singularity.Algebra
