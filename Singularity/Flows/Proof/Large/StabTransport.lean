/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Large.GaussPoint
import Singularity.Valuation.T3DenseGenerator

/-!
# Transport to a complete algebraically closed extension

Let `j : P →+* Ω` be an embedding of fields with `v (j a) = w a`. The hypotheses of the dense orthonormal family
step move along `j`: a Gauss point `s` over a subfield `K'` gives the Gauss point `j ∘ s` over `K'.map j`
(`isGaussPoint_comp_isometry`), spherical completeness of `K'` passes to `K'.map j` (`isSphericallyComplete_map`),
and so do the values with all `p ^ n`-th roots (`exists_valuation_eq_map`) and separability
(`isSeparable_map_subfield`). Separability over a subfield passes to every larger subfield
(`isSeparable_of_le_subfield`). When the valuation of `Ω` is sequentially complete, the closure of a subfield on
which the valuation is not trivial is henselian (`isHenselianIn_closure_of_isSequentiallyComplete`).

These statements are used with the sequentially complete algebraically closed extension of
`Hensel.exists_isSequentiallyComplete_isAlgClosed_extension`. Completeness of `P` itself is never needed.

## Source

The transport to a complete algebraically closed extension follows the anonymous Lean proof of resolution of
singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField.Stab

section Transport

variable {P Ω : Type*} [Field P] [Field Ω] {w : Valuation P ℝ≥0} {v : Valuation Ω ℝ≥0} (j : P →+* Ω)

/-- The isomorphism of a subfield `K'` of `P` with its image under a field embedding `j`. -/
noncomputable def equivSubfieldMap (K' : Subfield P) : K' ≃+* K'.map j :=
  RingEquiv.ofBijective
    ((j.comp K'.subtype).codRestrict (K'.map j) fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
    ⟨fun x y h => Subtype.ext <| j.injective <| by
        have h' := congrArg Subtype.val h
        exact h',
      fun y => by
        obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- The isomorphism `equivSubfieldMap` is `j` on elements. -/
@[simp]
theorem coe_equivSubfieldMap (K' : Subfield P) (x : K') : (equivSubfieldMap j K' x : Ω) = j x :=
  rfl

/-- Evaluation commutes with `j`: for a polynomial `F` over `K'`, the image of `F` over `K'.map j` evaluated at
`j ∘ s` is `j (F (s))`. -/
theorem aeval_map_equivSubfieldMap {K' : Subfield P} {e : ℕ} (s : Fin e → P) (F : MvPolynomial (Fin e) K') :
    MvPolynomial.aeval (j ∘ s) (F.map (equivSubfieldMap j K').toRingHom) = j (MvPolynomial.aeval s F) := by
  induction F using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    rfl
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp, Function.comp_apply]

variable {j} (hj : ∀ a, v (j a) = w a)
include hj

/-- **Gauss points move along an isometric embedding.** If `s` is a Gauss point over `K'`, then `j ∘ s` is a Gauss
point over `K'.map j`. -/
theorem isGaussPoint_comp_isometry {K' : Subfield P} {e : ℕ} {s : Fin e → P} (H : IsGaussPoint w K' s) :
    IsGaussPoint v (K'.map j) (j ∘ s) := by
  intro G I
  obtain ⟨G', rfl⟩ : ∃ G' : MvPolynomial (Fin e) K', G'.map (equivSubfieldMap j K').toRingHom = G :=
    ⟨G.map (equivSubfieldMap j K').symm.toRingHom, by
      rw [MvPolynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, MvPolynomial.map_id]⟩
  rw [MvPolynomial.coeff_map, aeval_map_equivSubfieldMap,
    show (((equivSubfieldMap j K').toRingHom (G'.coeff I) : K'.map j) : Ω) = j (G'.coeff I) from rfl, hj, hj]
  exact H G' I

/-- The inverse of `equivSubfieldMap` keeps the values. -/
theorem valuation_equivSubfieldMap_symm {K' : Subfield P} (y : K'.map j) :
    w ((equivSubfieldMap j K').symm y : P) = v (y : Ω) := by
  rw [← hj, ← coe_equivSubfieldMap, RingEquiv.apply_symm_apply]

/-- **Spherical completeness moves along an isometric embedding.** -/
theorem isSphericallyComplete_map {K' : Subfield P} (H : IsSphericallyComplete (w.comap K'.subtype)) :
    IsSphericallyComplete (v.comap (K'.map j).subtype) := by
  intro B hB
  obtain ⟨x, hx⟩ := H (Prod.map (equivSubfieldMap j K').symm id '' B) (by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    show w (((equivSubfieldMap j K').symm b.1 - (equivSubfieldMap j K').symm b'.1 : K') : P) ≤ max b.2 b'.2
    rw [← map_sub, valuation_equivSubfieldMap_symm hj]
    exact hB b hb b' hb')
  refine ⟨equivSubfieldMap j K' x, fun b hb => ?_⟩
  have h := hx (Prod.map (equivSubfieldMap j K').symm id b) ⟨b, hb, rfl⟩
  show v ((equivSubfieldMap j K' x - b.1 : K'.map j) : Ω) ≤ b.2
  rw [← valuation_equivSubfieldMap_symm hj, map_sub, RingEquiv.symm_apply_apply]
  exact h

/-- **Values with all `p ^ n`-th roots move along an isometric embedding.** -/
theorem exists_valuation_eq_map {p : ℕ} {K' : Subfield P}
    (H : ∀ r : ℝ≥0, ∃ x ∈ K', w x = r ∧ ∀ n : ℕ, ∃ y ∈ K', y ^ p ^ n = x) (r : ℝ≥0) :
    ∃ x ∈ K'.map j, v x = r ∧ ∀ n : ℕ, ∃ y ∈ K'.map j, y ^ p ^ n = x := by
  obtain ⟨x, hx, hxr, hroot⟩ := H r
  refine ⟨j x, Subfield.mem_map.2 ⟨x, hx, rfl⟩, (hj x).trans hxr, fun n => ?_⟩
  obtain ⟨y, hy, hyx⟩ := hroot n
  exact ⟨j y, Subfield.mem_map.2 ⟨y, hy, rfl⟩, by rw [← map_pow, hyx]⟩

end Transport

section Separable

variable {P Ω : Type*} [Field P] [Field Ω]

/-- **Separability moves along a field embedding.** If `θ` is separable over `E`, then `j θ` is separable over
`E.map j`. -/
theorem isSeparable_map_subfield (j : P →+* Ω) {E : Subfield P} {θ : P} (h : IsSeparable E θ) :
    IsSeparable (E.map j) (j θ) := by
  have hint : aeval (j θ) ((minpoly E θ).map (equivSubfieldMap j E).toRingHom) = 0 := by
    rw [aeval_def, eval₂_map,
      show (algebraMap (E.map j) Ω).comp (equivSubfieldMap j E).toRingHom = j.comp (algebraMap E P) from
        RingHom.ext fun _ => rfl, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map h).of_dvd (minpoly.dvd _ _ hint)

/-- **Separability passes to a larger subfield.** -/
theorem isSeparable_of_le_subfield {E F : Subfield Ω} (hEF : E ≤ F) {x : Ω} (h : IsSeparable E x) :
    IsSeparable F x := by
  have hint : aeval x ((minpoly E x).map (Subfield.inclusion hEF)) = 0 := by
    rw [aeval_def, eval₂_map,
      show (algebraMap F Ω).comp (Subfield.inclusion hEF) = algebraMap E Ω from RingHom.ext fun _ => rfl,
      ← aeval_def, minpoly.aeval]
  exact (Polynomial.Separable.map h).of_dvd (minpoly.dvd _ _ hint)

end Separable

section Henselian

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- **The closure of a subfield is henselian.** If the valuation of `Ω` is sequentially complete and not trivial on
the subfield `L`, then conjugates over the closure of `L` have the same value. -/
theorem isHenselianIn_closure_of_isSequentiallyComplete
    (hv : IsSequentiallyComplete (Valued.v : Valuation Ω ℝ≥0)) {L : Subfield Ω}
    (hL : ∃ x ∈ L, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    T3AxSenTate.IsHenselianIn L.topologicalClosure := by
  obtain ⟨x, hx, h0, h1⟩ := hL
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := ⟨⟨x, h0, h1⟩⟩
  have := T3DenseGenerator.completeSpace_of_isSequentiallyComplete hv
  exact T3ClosurePDegree.isHenselianIn_of_isClosed (Subfield.isClosed_topologicalClosure L)
    ⟨x, L.le_topologicalClosure hx, h0, h1⟩

end Henselian

end Singularity.LargeField.Stab
