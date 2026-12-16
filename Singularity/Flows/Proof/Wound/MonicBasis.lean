/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.Stabilizer
import Singularity.Flows.Proof.Wound.Towers

/-!
# Wound transporters: monic triangular bases

This file is part of item F32 of the plan for the proof of Statement F (issue #1434). It proves the last two parts of `Singularity.Wound.TowersAndMonicBases` and assembles the whole input `Singularity.Wound.towersAndMonicBases`.

For a monomial order increasing on the variables, a lower unitriangular substitution changes a polynomial only below its leading monomial. So it keeps monic polynomials monic with the same leading monomial (`Singularity.Wound.monic_linearSubst`), and when its entries lie in a subring `O` it keeps coefficients in `O` (`Singularity.Wound.coeff_linearSubst_mem`). Hence it carries a monic triangular basis over `O` of a space to one of the image (`Singularity.Wound.HasMonicTriangularBasisOver.map_linearSubst`).

The span of a set of bounded total degree over `κ` has a reduced echelon basis, whose members are monic with pairwise distinct leading monomials. Its image under a ring map `φ` with values in `O` is a monic triangular basis over `O` of the span of the image (`Singularity.Wound.hasMonicTriangularBasisOver_spanMap`).

## Main results

* `Singularity.Wound.HasMonicTriangularBasisOver.map_linearSubst`: integral lower unitriangular substitutions keep integral monic triangular bases.
* `Singularity.Wound.hasMonicTriangularBasisOver_spanMap`: the span of a set of bounded total degree has an integral monic triangular basis.
* `Singularity.Wound.towersAndMonicBases`: the proof of `Singularity.Wound.TowersAndMonicBases`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity

namespace Wound

variable {m : ℕ} {mo : MonomialOrder.{0, 0} (Fin m)}

/-- A linear substitution with entries in a subring `O` keeps coefficients in `O`. -/
theorem coeff_linearSubst_mem {R : Type*} [CommRing R] (O : Subring R)
    {g : Matrix (Fin m) (Fin m) R} (hg : ∀ a l, g a l ∈ O) {x : MvPolynomial (Fin m) R}
    (hx : ∀ β, x.coeff β ∈ O) (β : Fin m →₀ ℕ) : (linearSubst g x).coeff β ∈ O := by
  obtain ⟨x', rfl⟩ : x ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨γ, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hx γ⟩, rfl⟩
  have hg' : g = (Matrix.of fun a l => (⟨g a l, hg a l⟩ : O)).map O.subtype := by
    ext a l
    rfl
  rw [hg', ← map_linearSubst, coeff_map]
  exact Subtype.mem _

/-- A lower unitriangular substitution keeps a monic polynomial monic, with the same leading
monomial. -/
theorem monic_linearSubst {R : Type*} [CommRing R] [Nontrivial R] (hmo : IsIncreasingOnVariables mo)
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) {x : MvPolynomial (Fin m) R}
    (hx : mo.Monic x) : mo.Monic (linearSubst g x) ∧ mo.degree (linearSubst g x) = mo.degree x := by
  have h1 := mem_supportedLE_degree (mo := mo) x
  have hc : (linearSubst g x).coeff (mo.degree x) = 1 := by
    rw [coeff_linearSubst_of_mem_supportedLE hmo hg h1]
    exact hx
  have hd := degree_eq_of_mem_supportedLE (linearSubst_mem_supportedLE hmo hg h1)
    (by rw [hc]; exact one_ne_zero)
  refine ⟨?_, hd⟩
  rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hd]
  exact hc

/-- **Substitutions keep monic triangular bases.** An integral lower unitriangular substitution
carries an integral monic triangular basis of `V` to one of the image of `V`. -/
theorem HasMonicTriangularBasisOver.map_linearSubst (hmo : IsIncreasingOnVariables mo)
    {R : Type*} [Field R] {O : Subring R} {V : Submodule R (MvPolynomial (Fin m) R)}
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hgO : ∀ a l, g a l ∈ O)
    (hV : HasMonicTriangularBasisOver mo O V) :
    HasMonicTriangularBasisOver mo O (V.map (linearSubst g).toLinearMap) := by
  obtain ⟨r, G, hspan, hGO, hGm, hGi⟩ := hV
  refine ⟨r, fun s => linearSubst g (G s), ?_, fun s β => coeff_linearSubst_mem O hgO (hGO s) β,
    fun s => (monic_linearSubst hmo hg (hGm s)).1, fun s t hst => hGi ?_⟩
  · rw [← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  · simpa only [(monic_linearSubst hmo hg (hGm _)).2] using hst

variable (mo) in
/-- **Monic triangular bases exist.** The span of the image of a set of bounded total degree under
a ring map with values in `O` has a monic triangular basis over `O`. -/
theorem hasMonicTriangularBasisOver_spanMap {κ R : Type*} [Field κ] [Field R] (φ : κ →+* R)
    (O : Subring R) {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J)
    (hφ : ∀ x, φ x ∈ O) : HasMonicTriangularBasisOver mo O (spanMap φ J) := by
  obtain ⟨k, G, π, hE, hspan⟩ := exists_isReducedEchelon_of_boundedTotalDegree mo hJ
  have hc : ∀ s, (MvPolynomial.map φ (G s)).coeff (π s) = 1 := fun s => by
    rw [coeff_map, hE.coeff_eq]
    simp
  have hd : ∀ s, mo.degree (MvPolynomial.map φ (G s)) = π s := fun s =>
    degree_eq_of_mem_supportedLE (map_mem_supportedLE φ (hE.mem_supportedLE s))
      (by rw [hc]; exact one_ne_zero)
  refine ⟨k, fun s => MvPolynomial.map φ (G s), ?_, fun s β => by rw [coeff_map]; exact hφ _,
    fun s => ?_, fun s t hst => ?_⟩
  · rw [← spanMap_congr_span φ hspan, spanMap, ← Set.range_comp]
    rfl
  · rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hd]
    exact hc s
  · simp only [hd] at hst
    by_contra hne
    have h1 := hE.coeff_eq s t
    rw [← hst, hE.coeff_eq s s] at h1
    simp [hne] at h1

/-- **Towers and monic triangular bases.** The proof of
`Singularity.Wound.TowersAndMonicBases`. -/
theorem towersAndMonicBases : TowersAndMonicBases.{u} :=
  ⟨fun m => ⟨revLex m, isIncreasingOnVariables_revLex m⟩,
    fun κ _ m => ⟨_, fullTower κ m, fun R _ _ => fullTower_points κ m R⟩,
    fun _ _ _ _ _ T => ⟨T.subtower, fun R _ _ => T.subtower_points R⟩,
    fun _ _ hmo _ _ _ _ _ hg hgO hV => hV.map_linearSubst hmo hg hgO,
    fun _ mo _ _ _ _ φ O _ hJ hφ => hasMonicTriangularBasisOver_spanMap mo φ O hJ hφ⟩

end Wound

end Singularity
