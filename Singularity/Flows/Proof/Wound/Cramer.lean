/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices of automorphisms on the generators of a subfield, as rational functions

Let `K₁ ⊆ L` be fields, `e_1, …, e_N` elements of `L`, and `x_1, …, x_m` elements of `K₁(e)`, linearly independent over `K₁`. Let `g` be a `K₁`-algebra map of `L` that acts on `e` by a matrix `B` with entries in a subfield `κ` of `K₁`, `g e_i = ∑_l B_il e_l`, and on `x` by a matrix `A` over `K₁`, `g x_a = ∑_l A_al x_l`. This file shows that `A` is a rational function of `B` over `K₁`: there are finitely many pairs of a polynomial `μ` and a matrix `a` of polynomials over `K₁` in the entries of `B` such that for each such `g`, one of them has `μ(B) ≠ 0` and `μ(B) A = a(B)`.

This is a step of item F33 of the plan for the proof of Statement F (issue #1434): the finite orbit lemma over a field with a finite `p`-basis.

## Main results

* `Singularity.Wound.exists_det_submatrix_ne_zero`: a matrix with linearly independent columns has a nonzero maximal minor.
* `Singularity.Wound.exists_cramer`: the matrix `A` is a rational function of `B`.

## The proof

Write `x_a = R_a(e) / D(e)` with a common denominator. Applying `g` gives `∑_l A_al R_l(e) D(B e) = R_a(B e) D(e)`. Both sides are combinations of finitely many monomials in `e` with coefficients polynomial in `B`, so coordinates in a basis of the span of those monomials turn the identity into a linear system `C(B) A_a = V_a(B)` over `K₁`, with polynomial entries. The columns of `C(B)` are linearly independent, since the `x_l` are, so a maximal minor of `C(B)` is nonzero, and Cramer's rule solves the system.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

section Minor

variable {K : Type*} [Field K] {n m : ℕ}

/-- A matrix with linearly independent columns has a nonzero maximal minor. -/
theorem exists_det_submatrix_ne_zero {M : Matrix (Fin n) (Fin m) K}
    (hM : LinearIndependent K M.col) : ∃ ι : Fin m → Fin n, (M.submatrix ι id).det ≠ 0 := by
  classical
  have hrow : Module.finrank K (Submodule.span K (Set.range M.row)) = m := by
    rw [← M.rank_eq_finrank_span_row, M.rank_eq_finrank_span_cols, finrank_span_eq_card hM,
      Fintype.card_fin]
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range M.row)
  have : Fintype s := ((Set.finite_range _).subset hs).fintype
  have hcard : Fintype.card s = m := by
    rw [← finrank_span_eq_card hli, Subtype.range_coe, hspan, hrow]
  set f := (Fintype.equivFinOfCardEq hcard).symm
  choose ι hι using fun l => hs (f l).2
  refine ⟨ι, fun h0 => ?_⟩
  have hli' : LinearIndependent K (M.submatrix ι id).row := by
    have hrows : (M.submatrix ι id).row = (fun y : s => (y : Fin m → K)) ∘ f :=
      funext fun l => hι l
    rw [hrows]
    exact hli.comp f f.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_row_iff_isUnit.1 hli')).ne_zero h0

end Minor

section Cramer

variable {κ K₁ L : Type*} [Field κ] [Field K₁] [Field L] [Algebra κ K₁] [Algebra K₁ L]
  [Algebra κ L] [IsScalarTower κ K₁ L] {m N : ℕ}

/-- Evaluation of polynomials over `K₁` in the entries of a matrix at a matrix over `κ`. -/
noncomputable abbrev evalMat (B : Matrix (Fin N) (Fin N) κ) :
    MvPolynomial (Fin N × Fin N) K₁ →ₐ[K₁] K₁ :=
  aeval fun q => algebraMap κ K₁ (B q.1 q.2)

/-- A common denominator: if every `x_a` lies in `K₁(e)`, then `x_a D(e) = R_a(e)` for
polynomials `R_a` and `D` over `K₁` with `D(e) ≠ 0`. -/
theorem exists_common_denominator {e : Fin N → L} {x : Fin m → L}
    (hxe : ∀ a, x a ∈ IntermediateField.adjoin K₁ (Set.range e)) :
    ∃ (D : MvPolynomial (Fin N) K₁) (R : Fin m → MvPolynomial (Fin N) K₁),
      aeval e D ≠ 0 ∧ ∀ a, x a * aeval e D = aeval e (R a) := by
  classical
  have h1 : ∀ a, ∃ r d : MvPolynomial (Fin N) K₁,
      aeval e d ≠ 0 ∧ x a * aeval e d = aeval e r := by
    intro a
    obtain ⟨r, d, h⟩ := (IntermediateField.mem_adjoin_range_iff K₁ e (x a)).1 (hxe a)
    by_cases hd : aeval e d = 0
    · exact ⟨0, 1, by simp, by simp [h, hd]⟩
    · exact ⟨r, d, hd, by rw [h, div_mul_cancel₀ _ hd]⟩
  choose r d hd hrd using h1
  refine ⟨∏ a, d a, fun a => r a * ∏ b ∈ Finset.univ.erase a, d b, ?_, fun a => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hd a
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun b => aeval e (d b)) (Finset.mem_univ a), ← mul_assoc, hrd]

/-- The universal linear substitution `Y_i ↦ ∑_l B_il Y_l`, with the entries of `B` as
variables. -/
noncomputable def univSubst (N : ℕ) (K₁ : Type*) [Field K₁] :
    Fin N → MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁) :=
  fun i => ∑ l, C (X (i, l)) * X l

variable (φ : MvPolynomial (Fin N × Fin N) K₁ →ₐ[K₁] K₁)

theorem algHom_C (c : K₁) : φ (C c) = c := by
  rw [← MvPolynomial.algebraMap_eq, φ.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Evaluating at `e` after specialising the entries by `φ` is evaluating at `φ(B) e`. -/
theorem aeval_map_aeval_univSubst (e : Fin N → L) (P : MvPolynomial (Fin N) K₁) :
    aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (aeval (univSubst N K₁) P)) =
      aeval (fun i => ∑ l, algebraMap K₁ L (φ (X (i, l))) * e l) P := by
  set ψ : MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁) →ₐ[K₁] L :=
    (aeval e).comp (mapAlgHom φ)
  have h := DFunLike.congr_fun (comp_aeval (R := K₁) (univSubst N K₁) ψ) P
  refine h.trans (congrArg (fun f => aeval f P) (funext fun i => ?_))
  simp only [ψ, univSubst, AlgHom.comp_apply, map_sum, map_mul, mapAlgHom_apply, map_C, map_X,
    aeval_C, aeval_X, AlgHom.coe_toRingHom]

/-- An algebra map over `K₁` commutes with evaluation of polynomials over `K₁`. -/
theorem algHom_aeval (g : L →ₐ[K₁] L) (e : Fin N → L) (P : MvPolynomial (Fin N) K₁) :
    g (aeval e P) = aeval (fun i => g (e i)) P :=
  DFunLike.congr_fun (comp_aeval (R := K₁) e g) P

variable {n : ℕ}

/-- The coordinates of a polynomial in `e` with polynomial coefficients, through coordinates
`Λ` of the monomials in a finite set `T`. -/
noncomputable def coordPoly (T : Finset (Fin N →₀ ℕ)) (Λ : L →ₗ[K₁] Fin n → K₁) (e : Fin N → L)
    (P : MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁)) (k : Fin n) :
    MvPolynomial (Fin N × Fin N) K₁ :=
  ∑ ν ∈ T, P.coeff ν * C (Λ (aeval e (monomial ν (1 : K₁))) k)

/-- Specialising the entries of `P` and evaluating at `e` gives a combination of the monomials
of `T`, if the support of `P` lies in `T`. -/
theorem aeval_map_eq_sum (e : Fin N → L) {T : Finset (Fin N →₀ ℕ)}
    {P : MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁)} (hP : P.support ⊆ T) :
    aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) P) =
      ∑ ν ∈ T, φ (P.coeff ν) • aeval e (monomial ν (1 : K₁)) := by
  rw [aeval_def, eval₂_map, eval₂_eq, Finset.sum_subset hP fun ν _ hν => by
    rw [notMem_support_iff.1 hν, map_zero, zero_mul]]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [aeval_monomial, map_one, one_mul, Algebra.smul_def]
  rfl

theorem algHom_coordPoly (e : Fin N → L) {T : Finset (Fin N →₀ ℕ)} (Λ : L →ₗ[K₁] Fin n → K₁)
    {P : MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁)} (hP : P.support ⊆ T)
    (k : Fin n) :
    φ (coordPoly T Λ e P k) =
      Λ (aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) P)) k := by
  rw [aeval_map_eq_sum φ e hP, map_sum, Finset.sum_apply, coordPoly, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_mul, algHom_C, map_smul, Pi.smul_apply, smul_eq_mul]

/-- **The matrix on `x` is a rational function of the matrix on `e`.** Let `x_1, …, x_m` be
elements of `K₁(e)`, linearly independent over `K₁`, and let `G` be a set of triples `(g, A, B)`
of a `K₁`-algebra map `g` of `L` with `g x_a = ∑_l A_al x_l` and `g e_i = ∑_l B_il e_l`, the
matrix `B` over `κ`. Then there are finitely many polynomials `μ_c` and matrices `a_c` of
polynomials over `K₁` in the entries of `B` such that for each triple, some `c` has
`μ_c(B) ≠ 0` and `μ_c(B) A = a_c(B)`. -/
theorem exists_cramer {e : Fin N → L} {x : Fin m → L} (hx : LinearIndependent K₁ x)
    (hxe : ∀ a, x a ∈ IntermediateField.adjoin K₁ (Set.range e))
    {G : Set ((L →ₐ[K₁] L) × Matrix (Fin m) (Fin m) K₁ × Matrix (Fin N) (Fin N) κ)}
    (hG : ∀ s ∈ G, (∀ a, s.1 (x a) = ∑ l, s.2.1 a l • x l) ∧
      ∀ i, s.1 (e i) = ∑ l, s.2.2 i l • e l) :
    ∃ (ι : Type) (_ : Fintype ι) (μ : ι → MvPolynomial (Fin N × Fin N) K₁)
      (aR : ι → Matrix (Fin m) (Fin m) (MvPolynomial (Fin N × Fin N) K₁)),
      ∀ s ∈ G, ∃ c, evalMat s.2.2 (μ c) ≠ 0 ∧
        ∀ a l, evalMat s.2.2 (μ c) * s.2.1 a l = evalMat s.2.2 (aR c a l) := by
  classical
  obtain ⟨D, R, hD, hRD⟩ := exists_common_denominator (K₁ := K₁) hxe
  -- The two sides of `∑_l A_al R_l(e) D(B e) = R_a(B e) D(e)`, with `B` as variables.
  set F : Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁) := fun l =>
    map C (R l) * aeval (univSubst N K₁) D
  set H : Fin m → MvPolynomial (Fin N) (MvPolynomial (Fin N × Fin N) K₁) := fun a =>
    aeval (univSubst N K₁) (R a) * map C D
  set T : Finset (Fin N →₀ ℕ) :=
    (Finset.univ.biUnion fun l => (F l).support) ∪ Finset.univ.biUnion fun a => (H a).support
  have hFT : ∀ l, (F l).support ⊆ T := fun l ν hν =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hν⟩)
  have hHT : ∀ a, (H a).support ⊆ T := fun a ν hν =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hν⟩)
  -- Coordinates on the span `W` of the monomials of `T`.
  set W : Submodule K₁ L := Submodule.span K₁ ((fun ν => aeval e (monomial ν (1 : K₁))) '' T)
  have : FiniteDimensional K₁ W := FiniteDimensional.span_of_finite K₁ (T.finite_toSet.image _)
  set bW := Module.finBasis K₁ W
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  set Λ : L →ₗ[K₁] Fin (Module.finrank K₁ W) → K₁ := bW.equivFun.toLinearMap ∘ₗ r
  have hΛ : ∀ w ∈ W, Λ w = 0 → w = 0 := fun w hw h0 => by
    have h1 : r w = 0 := bW.equivFun.injective (by rw [map_zero]; exact h0)
    have h2 := DFunLike.congr_fun hr ⟨w, hw⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, h1] at h2
    exact congrArg Subtype.val h2.symm
  set CU : Matrix (Fin (Module.finrank K₁ W)) (Fin m) (MvPolynomial (Fin N × Fin N) K₁) :=
    fun k l => coordPoly T Λ e (F l) k
  set VU : Fin m → Fin (Module.finrank K₁ W) → MvPolynomial (Fin N × Fin N) K₁ :=
    fun a k => coordPoly T Λ e (H a) k
  refine ⟨Fin m → Fin (Module.finrank K₁ W), inferInstance, fun ι => (CU.submatrix ι id).det,
    fun ι a l => Matrix.mulVec (CU.submatrix ι id).adjugate (fun j => VU a (ι j)) l, ?_⟩
  rintro ⟨g, A, B⟩ hs
  obtain ⟨hgx, hge⟩ := hG _ hs
  dsimp only at hgx hge ⊢
  set φ := evalMat (K₁ := K₁) B with hφ
  have hmemW : ∀ {P}, P.support ⊆ T →
      aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) P) ∈ W := fun hP => by
    rw [aeval_map_eq_sum φ e hP]
    exact Submodule.sum_mem _ fun ν hν =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, hν, rfl⟩)
  set eB : Fin N → L := fun i => ∑ l, algebraMap K₁ L (φ (X (i, l))) * e l
  have hgP : ∀ P : MvPolynomial (Fin N) K₁, g (aeval e P) = aeval eB P := fun P => by
    rw [algHom_aeval]
    refine congrArg (fun y => aeval y P) (funext fun i => ?_)
    rw [hge]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hφ, evalMat, aeval_X, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  have hφC : (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁).comp C = RingHom.id K₁ :=
    RingHom.ext fun c => algHom_C φ c
  have hF : ∀ l, aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (F l)) =
      aeval e (R l) * aeval eB D := fun l => by
    rw [map_mul, map_mul, map_map, hφC, map_id, aeval_map_aeval_univSubst]
  have hH : ∀ a, aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (H a)) =
      aeval eB (R a) * aeval e D := fun a => by
    rw [map_mul, map_mul, map_map, hφC, map_id, aeval_map_aeval_univSubst]
  have hDB : aeval eB D ≠ 0 := by
    rw [← hgP]
    exact (map_ne_zero g).2 hD
  -- The identity `∑_l A_al F_l = H_a` at `B`.
  have hid : ∀ a, ∑ l, A a l • aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (F l)) =
      aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (H a)) := fun a => by
    have h := congrArg g (hRD a)
    rw [map_mul, hgx, hgP, hgP] at h
    simp only [Algebra.smul_def] at h ⊢
    rw [hH, ← h, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hF, ← hRD l]
    ring
  set CB := CU.map φ
  have hCB : ∀ k l, CB k l =
      Λ (aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (F l))) k := fun k l =>
    algHom_coordPoly φ e Λ (hFT l) k
  have hVB : ∀ a k, φ (VU a k) =
      Λ (aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (H a))) k := fun a k =>
    algHom_coordPoly φ e Λ (hHT a) k
  -- The columns of `C(B)` are linearly independent.
  have hcol : LinearIndependent K₁ CB.col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have hw : ∑ l, c l • aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (F l)) ∈ W :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hmemW (hFT l))
    have h0 : Λ (∑ l, c l • aeval e (map (φ : MvPolynomial (Fin N × Fin N) K₁ →+* K₁) (F l))) =
        0 := by
      rw [map_sum]
      funext k
      have := congrFun hc k
      simpa [Matrix.col, hCB, map_smul] using this
    have h1 := hΛ _ hw h0
    simp only [hF] at h1
    have h2 : (∑ l, c l • x l) * (aeval e D * aeval eB D) = 0 := by
      rw [Finset.sum_mul, ← h1]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hRD l]
      simp only [Algebra.smul_def]
      ring
    have h3 := (mul_eq_zero.1 h2).resolve_right (mul_ne_zero hD hDB)
    exact Fintype.linearIndependent_iff.1 hx c h3
  obtain ⟨ι, hι⟩ := exists_det_submatrix_ne_zero hcol
  have hsub : CB.submatrix ι id = φ.mapMatrix (CU.submatrix ι id) := rfl
  have hdet : (CB.submatrix ι id).det = φ (CU.submatrix ι id).det := by
    rw [hsub, AlgHom.map_det]
  refine ⟨ι, ?_, fun a l => ?_⟩
  · rw [← hdet]
    exact hι
  · -- Cramer's rule for the rows `ι`.
    have hsys : Matrix.mulVec (CB.submatrix ι id) (fun l => A a l) = fun j => φ (VU a (ι j)) := by
      funext j
      rw [hVB, ← hid, map_sum]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, hCB, map_smul,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hcr := congrArg (fun v => Matrix.mulVec (CB.submatrix ι id).adjugate v l) hsys
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at hcr
    rw [← hdet, hcr, hsub, ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rfl

end Cramer

end Wound

end Singularity
