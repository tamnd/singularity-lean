/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.HomResidueIndep
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Persistence of residue independence

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. It shows that residue independence of quotients of power series (`Singularity.MvPowerSeries.HomResidueIndep`) survives three operations:

* a renaming of the variables along an embedding (`Singularity.MvPowerSeries.HomResidueIndep.rename`);
* a change of coefficients along a local homomorphism of local rings (`Singularity.MvPowerSeries.HomResidueIndep.map`), and both at once (`Singularity.MvPowerSeries.HomResidueIndep.map_rename`);
* a change of the series by elements with all coefficients in the maximal ideal (`Singularity.MvPowerSeries.HomResidueIndep.of_sub_mem`).

## The proof for a change of coefficients

Let `φ : R → S` be local, with residue fields `κ_R → κ_S`, and let `q` over `S` have a unit coefficient at `α₀`. Choose a `κ_R`-linear form `ℓ` on `κ_S` that does not vanish at the residue of `q_α₀`. Lift the values `ℓ(q̄_α)` to a polynomial `q'` over `R`. It has a unit coefficient at `α₀` and degree at most `D`, so its form for the old family has a unit coefficient at some `d`. Applying `ℓ` to the residue of the coefficient at `d` of the new form gives the residue of the coefficient at `d` of the old form of `q'`, which is not zero.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity

namespace MvPowerSeries

variable {σ σ' R S : Type*} {ρ : ℕ}

section Ring

variable [CommRing R] [CommRing S]

/-- The coefficients of a form. -/
theorem coeff_residueForm (F G : Fin ρ → _root_.MvPowerSeries σ R) (D : ℕ)
    (q : MvPolynomial (Fin ρ) R) (d : σ →₀ ℕ) :
    _root_.MvPowerSeries.coeff d (residueForm F G D q) =
      ∑ α ∈ q.support, q.coeff α *
        _root_.MvPowerSeries.coeff d (∏ i, F i ^ α i * G i ^ (D - α i)) := by
  simp only [residueForm, map_sum, _root_.MvPowerSeries.coeff_C_mul]

/-- The image of a form under a change of coefficients. -/
theorem map_residueForm (φ : R →+* S) (F G : Fin ρ → _root_.MvPowerSeries σ R) (D : ℕ)
    (q : MvPolynomial (Fin ρ) R) :
    _root_.MvPowerSeries.map φ (residueForm F G D q) =
      ∑ α ∈ q.support, _root_.MvPowerSeries.C (φ (q.coeff α)) *
        ∏ i, _root_.MvPowerSeries.map φ (F i) ^ α i *
          _root_.MvPowerSeries.map φ (G i) ^ (D - α i) := by
  simp only [residueForm, map_sum, map_mul, _root_.MvPowerSeries.map_C, map_prod, map_pow]

/-- **Renaming.** Residue independence survives a renaming of the variables along an embedding. -/
theorem HomResidueIndep.rename {F G : Fin ρ → _root_.MvPowerSeries σ R} (e : σ ↪ σ')
    (h : HomResidueIndep F G) :
    HomResidueIndep (fun i => _root_.MvPowerSeries.rename e (F i))
      (fun i => _root_.MvPowerSeries.rename e (G i)) := by
  intro D q hq hdeg
  obtain ⟨d, hd⟩ := h D q hq hdeg
  refine ⟨Finsupp.embDomain e d, ?_⟩
  have hform : residueForm (fun i => _root_.MvPowerSeries.rename e (F i))
      (fun i => _root_.MvPowerSeries.rename e (G i)) D q =
      _root_.MvPowerSeries.rename e (residueForm F G D q) := by
    simp only [residueForm, map_sum, map_mul, map_prod, map_pow, _root_.MvPowerSeries.rename_C]
  rw [hform, _root_.MvPowerSeries.coeff_embDomain_rename]
  exact hd

end Ring

section Local

variable [CommRing R] [IsLocalRing R]

/-- **Congruence.** Residue independence only depends on the series modulo the maximal ideal. -/
theorem HomResidueIndep.of_sub_mem {F G F' G' : Fin ρ → _root_.MvPowerSeries σ R}
    (h : HomResidueIndep F G)
    (hF : ∀ i d, _root_.MvPowerSeries.coeff d (F' i - F i) ∈ maximalIdeal R)
    (hG : ∀ i d, _root_.MvPowerSeries.coeff d (G' i - G i) ∈ maximalIdeal R) :
    HomResidueIndep F' G' := by
  have key : ∀ H H' : Fin ρ → _root_.MvPowerSeries σ R,
      (∀ i d, _root_.MvPowerSeries.coeff d (H' i - H i) ∈ maximalIdeal R) →
        ∀ i, _root_.MvPowerSeries.map (residue R) (H' i) =
          _root_.MvPowerSeries.map (residue R) (H i) := by
    intro H H' hH i
    ext d
    rw [_root_.MvPowerSeries.coeff_map, _root_.MvPowerSeries.coeff_map, ← sub_eq_zero,
      ← map_sub, ← map_sub, residue_eq_zero_iff]
    exact hH i d
  intro D q hq hdeg
  rw [exists_isUnit_coeff_iff, map_residueForm]
  simp only [key F F' hF, key G G' hG]
  rw [← map_residueForm (residue R) F G D q, ← exists_isUnit_coeff_iff]
  exact h D q hq hdeg

variable [CommRing S] [IsLocalRing S]

/-- **Change of coefficients.** Residue independence survives a local homomorphism of local rings. -/
theorem HomResidueIndep.map (φ : R →+* S) [IsLocalHom φ]
    {F G : Fin ρ → _root_.MvPowerSeries σ R} (h : HomResidueIndep F G) :
    HomResidueIndep (fun i => _root_.MvPowerSeries.map φ (F i))
      (fun i => _root_.MvPowerSeries.map φ (G i)) := by
  classical
  intro D q hq hdeg
  obtain ⟨α₀, hα₀⟩ := hq
  let : Algebra (ResidueField R) (ResidueField S) := (ResidueField.map φ).toAlgebra
  have hsmul : ∀ (y : ResidueField R) (z : ResidueField S), z * ResidueField.map φ y = y • z :=
    fun y z => (mul_comm _ _).trans (Algebra.smul_def y z).symm
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero (ResidueField R)
    ((residue_ne_zero_iff_isUnit _).2 hα₀)
  let lift : ResidueField R → R := Function.surjInv residue_surjective
  have hlift : ∀ x, residue R (lift x) = x := Function.surjInv_eq residue_surjective
  let q' : MvPolynomial (Fin ρ) R :=
    ∑ α ∈ q.support, MvPolynomial.monomial α (lift (ℓ (residue S (q.coeff α))))
  have hq' : ∀ β, q'.coeff β =
      if β ∈ q.support then lift (ℓ (residue S (q.coeff β))) else 0 := by
    intro β
    simp only [q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  have hres : ∀ β ∈ q.support, residue R (q'.coeff β) = ℓ (residue S (q.coeff β)) := by
    intro β hβ
    rw [hq', ite_eq_left hβ, hlift]
  have hsupp : q'.support ⊆ q.support := by
    intro β hβ
    by_contra hn
    rw [MvPolynomial.mem_support_iff, hq', ite_eq_right hn] at hβ
    exact hβ rfl
  have hα₀' : α₀ ∈ q.support := MvPolynomial.mem_support_iff.2 hα₀.ne_zero
  obtain ⟨d, hd⟩ := h D q' ⟨α₀, (residue_ne_zero_iff_isUnit _).1 (by rw [hres α₀ hα₀']; exact hℓ)⟩
    fun i => MvPolynomial.degreeOf_le_iff.2 fun β hβ =>
      MvPolynomial.degreeOf_le_iff.1 (hdeg i) β (hsupp hβ)
  refine ⟨d, (residue_ne_zero_iff_isUnit _).1 fun h0 => ?_⟩
  apply (residue_ne_zero_iff_isUnit _).2 hd
  have e1 : residue R (_root_.MvPowerSeries.coeff d (residueForm F G D q')) =
      ∑ α ∈ q.support, ℓ (residue S (q.coeff α)) *
        residue R (_root_.MvPowerSeries.coeff d (∏ i, F i ^ α i * G i ^ (D - α i))) := by
    rw [coeff_residueForm, map_sum, Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun α hα => ?_
      rw [map_mul, hres α hα]
    · intro α _ hα
      rw [MvPolynomial.notMem_support_iff.1 hα, zero_mul, map_zero]
  rw [e1, ← map_zero ℓ, ← h0, coeff_residueForm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hprod : ∏ i, _root_.MvPowerSeries.map φ (F i) ^ α i *
      _root_.MvPowerSeries.map φ (G i) ^ (D - α i) =
      _root_.MvPowerSeries.map φ (∏ i, F i ^ α i * G i ^ (D - α i)) := by
    simp only [map_prod, map_mul, map_pow]
  rw [hprod, _root_.MvPowerSeries.coeff_map, map_mul, ← ResidueField.map_residue φ, hsmul,
    map_smul, smul_eq_mul, mul_comm]

/-- **Persistence.** Residue independence survives a local homomorphism of local rings followed by a renaming of the variables along an embedding. -/
theorem HomResidueIndep.map_rename (φ : R →+* S) [IsLocalHom φ] (e : σ ↪ σ')
    {F G : Fin ρ → _root_.MvPowerSeries σ R} (h : HomResidueIndep F G) :
    HomResidueIndep (fun i => _root_.MvPowerSeries.rename e (_root_.MvPowerSeries.map φ (F i)))
      (fun i => _root_.MvPowerSeries.rename e (_root_.MvPowerSeries.map φ (G i))) :=
  (h.map φ).rename e

end Local

end MvPowerSeries

end Singularity
