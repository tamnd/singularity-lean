/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Monomials with a nonzero Vandermonde-type determinant

This file is part of item F25 of the proof of Statement F (issue #1434). Given `n` pairwise distinct
points of `k^N`, some `n` monomials have a nonzero determinant of values at the points. In F25 the
points are the residues of the rescaled conjugates of finitely many elements, and the monomials give
a basis that is orthogonal together with its `p`-th powers (`PBasis/SeparatedBasis.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

/-- **Monomials separate finitely many points.** If `r_1, ..., r_n ∈ k^N` are pairwise distinct,
then some `n` monomials `X^{α_1}, ..., X^{α_n}` have `det (r_j^{α_l}) ≠ 0`. The Lagrange
polynomials show that the evaluation map from polynomials to `k^n` is onto, so the evaluation
vectors of the monomials span `k^n`. -/
theorem exists_det_monomial_ne_zero {k : Type*} [Field k] {n N : ℕ}
    {r : Fin n → Fin N → k} (hr : ∀ j l, j ≠ l → ∃ m, r j m ≠ r l m) :
    ∃ α : Fin n → (Fin N →₀ ℕ), (Matrix.of fun j l => (α l).prod fun m e => r j m ^ e).det ≠ 0 := by
  classical
  let Φ : MvPolynomial (Fin N) k →ₗ[k] Fin n → k :=
    LinearMap.pi fun j => (MvPolynomial.aeval (r j)).toLinearMap
  have hΦ : ∀ f j, Φ f j = MvPolynomial.eval (r j) f := fun f j => by
    simp [Φ]
  choose m hm using hr
  have hsurj : Function.Surjective Φ := by
    let L : Fin n → MvPolynomial (Fin N) k := fun j => ∏ l, if h : j = l then 1 else
      MvPolynomial.C (r j (m j l h) - r l (m j l h))⁻¹ *
        (MvPolynomial.X (m j l h) - MvPolynomial.C (r l (m j l h)))
    have hL : ∀ i j, MvPolynomial.eval (r i) (L j) = if i = j then 1 else 0 := by
      intro i j
      simp only [L, map_prod]
      split_ifs with hij
      · subst hij
        refine Finset.prod_eq_one fun l _ => ?_
        split_ifs with h
        · exact map_one _
        · simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
          exact inv_mul_cancel₀ (sub_ne_zero.2 (hm _ l h))
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [Ne.symm hij]
    intro v
    refine ⟨∑ j, MvPolynomial.C (v j) * L j, funext fun i => ?_⟩
    simp [hΦ, hL]
  have hspan : Submodule.span k (Set.range (Φ ∘ MvPolynomial.basisMonomials (Fin N) k)) = ⊤ := by
    rw [Set.range_comp, Submodule.span_image, Module.Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.2 hsurj]
  obtain ⟨κ, a, -, hκ, hli⟩ :=
    exists_linearIndependent' k (Φ ∘ MvPolynomial.basisMonomials (Fin N) k)
  have : Finite κ := hli.finite
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hli, hκ, hspan, finrank_top, Module.finrank_fin_fun]
  let eκ := Fintype.equivFinOfCardEq hcard
  refine ⟨fun l => a (eκ.symm l), ?_⟩
  have hcol : (Matrix.of fun j l => (a (eκ.symm l)).prod fun m e => r j m ^ e).col =
      ((Φ ∘ MvPolynomial.basisMonomials (Fin N) k) ∘ a) ∘ eκ.symm := by
    ext l j
    simp [Matrix.col, hΦ, MvPolynomial.eval_monomial]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit, hcol]
  exact hli.comp _ eκ.symm.injective

end Singularity
