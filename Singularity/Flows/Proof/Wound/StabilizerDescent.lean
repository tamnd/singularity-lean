/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.FractionRing
import Singularity.Flows.Proof.Wound.Levels
import Singularity.Flows.Proof.Wound.Stabilizer

/-!
# Descent of stabilizers and inverse carrying matrices

This file is part of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). For a set `J` of bounded total degree over a field `κ`, the span of `J` has a reduced echelon basis, and stabilization is the vanishing of the reduced substitutions. Since these commute with injective changes of coefficients, stabilization descends along injective ring maps; in particular a curve over `κ[t]` that stabilizes the image of `J` over `E[t]` stabilizes `J`. Over a domain the stabilizer of `J` in the lower unitriangular group is closed under inverses, by passing to the fraction field.

The images of the echelon basis under two ring maps `T₁, T₂ : κ → E` into a field are linearly independent families of the same size. So an invertible matrix carrying the span under `T₂` into the span under `T₁` carries it onto it, and its inverse carries back.

## Main results

* `Singularity.Wound.Stabilizes.of_map`: stabilization descends along an injective ring map.
* `Singularity.Wound.Stabilizes.of_map_polynomial`: from `E[t]` to `κ[t]`.
* `Singularity.Wound.Stabilizes.inv_of_isDomain`: inverses of lower unitriangular stabilizers over a domain.
* `Singularity.Wound.Carries.inv`: the inverse of an invertible carrying matrix carries back.
-/

open MvPolynomial

namespace Singularity

namespace Wound

variable {m : ℕ} {κ : Type*} [Field κ] {J : Set (MvPolynomial (Fin m) κ)}

/-- Stabilization descends along an injective ring map. -/
theorem Stabilizes.of_map {R S : Type*} [CommRing R] [CommRing S] {φ : κ →+* R} (ψ : R →+* S)
    (hψ : Function.Injective ψ) (hJ : BoundedTotalDegree J) {g : Matrix (Fin m) (Fin m) R}
    (hs : Stabilizes (ψ.comp φ) J (g.map ψ)) : Stabilizes φ J g := by
  letI := φ.toAlgebra
  letI := (ψ.comp φ).toAlgebra
  let f : R →ₐ[κ] S := { ψ with commutes' := fun _ => rfl }
  obtain ⟨k, G, π, hE, hspan⟩ := exists_isReducedEchelon_of_boundedTotalDegree MonomialOrder.lex hJ
  have h1 := (hE.stabilizes_iff hspan (R := S) (g.map f)).mp hs
  refine (hE.stabilizes_iff hspan (R := R) g).mpr fun s => ?_
  apply MvPolynomial.map_injective (f : R →+* S) hψ
  rw [map_reducedSubst, map_zero]
  exact h1 s

/-- A curve over `κ[t]` whose image over `E[t]` stabilizes the image of `J` stabilizes `J`. -/
theorem Stabilizes.of_map_polynomial {E : Type*} [Field E] (T : κ →+* E) (hJ : BoundedTotalDegree J)
    {γ : Matrix (Fin m) (Fin m) (Polynomial κ)}
    (hs : Stabilizes (Polynomial.C.comp T) J (γ.map (Polynomial.map T))) :
    Stabilizes Polynomial.C J γ := by
  have h : (Polynomial.mapRingHom T).comp Polynomial.C = Polynomial.C.comp T := by
    ext x
    simp
  refine Stabilizes.of_map (Polynomial.mapRingHom T) (Polynomial.map_injective T T.injective) hJ ?_
  rw [h]
  exact hs

/-- Over a domain, the inverse of a lower unitriangular stabilizer of `J` stabilizes `J`. -/
theorem Stabilizes.inv_of_isDomain {R : Type*} [CommRing R] [IsDomain R] {φ : κ →+* R}
    (hJ : BoundedTotalDegree J) {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g)
    (hs : Stabilizes φ J g) : Stabilizes φ J g⁻¹ := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  obtain ⟨k, G, π, hE, hspan⟩ := exists_isReducedEchelon_of_boundedTotalDegree MonomialOrder.lex hJ
  have h1 := (stabilizes_congr_span hspan).mpr (hs.map ι)
  have h2 := (stabilizes_congr_span hspan).mp (Stabilizes.inv_of_finite (Set.finite_range G)
    (hg.map ι) h1)
  have hm : g.map ι * g⁻¹.map ι = 1 := by
    rw [← Matrix.map_mul, hg.mul_inv]
    exact Matrix.map_one _ (map_zero ι) (map_one ι)
  rw [Matrix.inv_eq_right_inv hm] at h2
  exact Stabilizes.of_map ι hι hJ h2

/-- The images of a reduced echelon family under a ring map into a field are linearly
independent. -/
theorem IsReducedEchelon.linearIndependent_map {mo : MonomialOrder (Fin m)} {k : ℕ}
    {G : Fin k → MvPolynomial (Fin m) κ} {π : Fin k → Fin m →₀ ℕ} (hE : IsReducedEchelon mo G π)
    {E : Type*} [Field E] (T : κ →+* E) :
    LinearIndependent E fun s => MvPolynomial.map T (G s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have := congrArg (MvPolynomial.coeff (π t)) hc
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_map, hE.coeff_eq] using this

/-- **Inverse carrying.** An invertible matrix that carries the span of `J` under `T₂` into the
span under `T₁` carries it onto it, so its inverse carries the span under `T₁` into that under
`T₂`. -/
theorem Carries.inv {E : Type*} [Field E] (hJ : BoundedTotalDegree J) {T₁ T₂ : κ →+* E}
    {A : Matrix (Fin m) (Fin m) E} (hA : IsUnit A.det) (hc : Carries T₁ T₂ J A) :
    Carries T₂ T₁ J A⁻¹ := by
  obtain ⟨k, G, π, hE, hspan⟩ := exists_isReducedEchelon_of_boundedTotalDegree MonomialOrder.lex hJ
  have hsp : ∀ T : κ →+* E,
      spanMap T J = Submodule.span E (Set.range fun s => MvPolynomial.map T (G s)) := by
    intro T
    rw [← spanMap_congr_span T hspan, spanMap, ← Set.range_comp]
    rfl
  have hleft : ∀ P, linearSubst A⁻¹ (linearSubst A P) = P := fun P => by
    rw [← linearSubst_mul_apply, Matrix.mul_nonsing_inv A hA, linearSubst_one, AlgHom.id_apply]
  have hinj : Function.Injective (linearSubst A).toLinearMap :=
    Function.LeftInverse.injective (g := linearSubst A⁻¹) hleft
  have hli : LinearIndependent E fun s => linearSubst A (MvPolynomial.map T₂ (G s)) :=
    (hE.linearIndependent_map T₂).map' (linearSubst A).toLinearMap
      (LinearMap.ker_eq_bot_of_injective hinj)
  unfold Carries at hc ⊢
  rw [hsp T₁] at hc ⊢
  rw [hsp T₂] at hc ⊢
  haveI := FiniteDimensional.span_of_finite E
    (Set.finite_range fun s => MvPolynomial.map T₁ (G s))
  have hW : Submodule.span E (Set.range fun s => linearSubst A (MvPolynomial.map T₂ (G s))) =
      Submodule.span E (Set.range fun s => MvPolynomial.map T₁ (G s)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.range_subset_iff]
      exact fun s => hc _ (Submodule.subset_span ⟨s, rfl⟩)
    · rw [finrank_span_eq_card hli, finrank_span_eq_card (hE.linearIndependent_map T₁)]
  have hle : Submodule.span E (Set.range fun s => linearSubst A (MvPolynomial.map T₂ (G s))) ≤
      (Submodule.span E (Set.range fun s => MvPolynomial.map T₂ (G s))).comap
        (linearSubst A⁻¹).toLinearMap := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro s
    change linearSubst A⁻¹ (linearSubst A (MvPolynomial.map T₂ (G s))) ∈ _
    rw [hleft]
    exact Submodule.subset_span ⟨s, rfl⟩
  intro H hH
  rw [← hW] at hH
  exact hle hH

end Wound

end Singularity
