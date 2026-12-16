/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.FlagTwist
import Singularity.Flows.Proof.Action.TaylorPoints
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor

/-!
# Residue rigidity

This file proves the residue rigidity of item F41 of the plan for Statement F (issue #1434). The
twist matrix of a lower triangular matrix over the field `K'` of a curve setting carries the flag
vectors of the matrix to their images under an isometry at the level of Taylor series, and
evaluating it at the displacement of a transport gives residue rigidity.

* Taylor matrices. For a lower triangular matrix `A` over `K'` with diagonal in `P₀`, the matrix
  `T(A)` of the Taylor series of its entries is lower triangular with constant diagonal `A_aa`
  (`Singularity.Arc.CurveSetting.det_map_taylorK'`).
* The twist matrix. For an isometry `h` of `P` and a pair `(τ, σ)` induced by `h`, the twist
  matrix is `Θ = σ(h(T(A))) T(A)⁻¹`, over power series in the base variables
  (`Singularity.Arc.GenericFrameSetting.twistMatrix`). Its constant term is `h(A) A⁻¹`
  (`Singularity.Arc.GenericFrameSetting.constantCoeff_twistMatrix`).
* Lemma TW. If the diagonal of `A` is nonzero and the flag vectors `y_a = ∑_l A_al η(g_l)` lie in
  the ring of the curve, have absolute value at most `1` and are orthonormal over `K'`, then `Θ`
  is lower triangular with constant diagonal `h(A_aa) / A_aa`, its entries are bounded with sup
  norm at most `1`, and moving the Taylor series of `y_a` by `h` and substituting `τ` gives
  `∑_b Θ_ab(base) taylor(y_b)` (`Singularity.Arc.GenericFrameSetting.twistMatrix_spec`). The
  identity `Θ T(A) = σ(h(T(A)))` holds by definition, and integrality comes from the
  orthonormality of the Taylor series of `y` over bounded series in the base series.
* The twist at points. For a transport `x'` of `x` along `h`, `h(x(y_a))` is the value of
  `∑_b Θ_ab x'(y_b)` at the displacement of `x'`
  (`Singularity.Arc.GenericFrameSetting.hasValueAt_twistMatrix`).
* Residue rigidity. The constant term `h(A) A⁻¹` of `Θ` is integral with determinant of absolute
  value `1`, so its inverse `A h(A)⁻¹` is integral, and the value of `Θ` at the displacement of
  `x'` differs from it by less than `1`. So `x'(y)` is congruent to `A h(A)⁻¹ h(x(y))` modulo the
  maximal ideal (`Singularity.Arc.GenericFrameSetting.residueRigidity`).

## Main definitions

* `Singularity.Arc.GenericFrameSetting.twistMatrix`: the twist matrix.

## Main results

* `Singularity.Arc.CurveSetting.det_map_taylorK'`: the determinant of a Taylor matrix.
* `Singularity.Arc.GenericFrameSetting.constantCoeff_twistMatrix`: the constant term of the twist
  matrix is `h(A) A⁻¹`.
* `Singularity.Arc.GenericFrameSetting.isUnitBounded_twistMatrix`: the twist matrix has bounded
  entries.
* `Singularity.Arc.GenericFrameSetting.subst_map_taylor_flagVec`: the twist of the Taylor series
  of flag vectors.
* `Singularity.Arc.GenericFrameSetting.twistMatrix_spec`: Lemma TW.
* `Singularity.Arc.GenericFrameSetting.hasValueAt_twistMatrix`: the twist at points.
* `Singularity.Arc.GenericFrameSetting.residueRigidity`: residue rigidity holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

open scoped Matrix

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc Hull

/-- **A perturbed inverse.** Let `Θ` be a matrix with integral entries and determinant of absolute
value `1`, and let `θ` differ from `Θ` by at most `c` entrywise. If `θ X = Y` for a vector `X`
with integral entries, then `X` and `Θ⁻¹ Y` differ by at most `c` entrywise. -/
theorem valuation_sub_inv_mulVec_le {F : Type*} [Field F] {w : Valuation F ℝ≥0} {m : ℕ}
    {Θ θ : Matrix (Fin m) (Fin m) F} {c : ℝ≥0} (hΘ : ∀ a b, w (Θ a b) ≤ 1) (hdet : w Θ.det = 1)
    (hE : ∀ a b, w (Θ a b - θ a b) ≤ c) {X Y : Fin m → F} (hX : ∀ l, w (X l) ≤ 1)
    (hY : θ *ᵥ X = Y) (a : Fin m) : w (X a - ∑ b, Θ⁻¹ a b * Y b) ≤ c := by
  have hunit : IsUnit Θ.det :=
    isUnit_iff_ne_zero.2 fun h0 => by rw [h0, map_zero] at hdet; exact zero_ne_one hdet
  have key : X - Θ⁻¹ *ᵥ Y = (Θ⁻¹ * (Θ - θ)) *ᵥ X := by
    rw [Matrix.mul_sub, Matrix.sub_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hY]
  have e := congrFun key a
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply] at e
  rw [e]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine (mul_le_mul' (w.map_sum_le fun b _ => ?_) (hX l)).trans_eq (mul_one c)
  rw [map_mul]
  exact (mul_le_mul' (valuation_inv_apply_le_one hΘ hdet a b) (hE b l)).trans_eq (one_mul c)

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v) {M : ℕ} {A : Matrix (Fin M) (Fin M) S.K'}

/-- The Taylor matrix of a lower triangular matrix over `K'` is lower triangular. -/
theorem isLowerTriangular_map_taylorK' (hA : A.IsLowerTriangular) :
    (A.map S.taylorK').IsLowerTriangular := by
  intro a l hal
  rw [Matrix.map_apply, hA hal, map_zero]

/-- **The determinant of a Taylor matrix.** For a lower triangular matrix `A` over `K'` with
diagonal in `P₀`, the determinant of `T(A)` is the constant `∏_a A_aa`. -/
theorem det_map_taylorK' (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) :
    (A.map S.taylorK').det = C (∏ a, (A a a : S.P)) := by
  rw [Matrix.det_of_isLowerTriangular _ (S.isLowerTriangular_map_taylorK' hA), map_prod]
  exact Finset.prod_congr rfl fun a _ => S.taylorK'_of_mem_P₀ (A a a) (hdiag a)

/-- A Taylor matrix of a lower triangular matrix over `K'` with nonzero diagonal in `P₀` is
invertible. -/
theorem isUnit_det_map_taylorK' (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀)
    (hd : ∀ a, A a a ≠ 0) : IsUnit (A.map S.taylorK').det := by
  rw [S.det_map_taylorK' hA hdiag]
  exact (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ h0 =>
    hd a (Subtype.ext h0))).map C

/-- The displacement `x(u) - u` of a point bounded and close to the inclusion lies in a closed
polydisc of radius less than `1`, since the `p`-basis `u` has absolute value `1`. -/
theorem exists_displacement_le {x : S.A →+* S.P} (hx : IsBoundedCloseToInclusion S.w S.K' S.A x) :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ i, S.w (x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i) ≤ c := by
  obtain ⟨c, hc, hcl⟩ := hx.2
  refine ⟨c, hc, fun i => ?_⟩
  have h1 : S.w (S.u i) = 1 := by simpa using S.isOrthonormalPBasis_u.2 i
  simpa [h1] using hcl ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ (S.u i).2

/-- The displacement of a point bounded and close to the inclusion lies in the open unit
polydisc. -/
theorem inOpenUnitPolydisc_displacement {x : S.A →+* S.P}
    (hx : IsBoundedCloseToInclusion S.w S.K' S.A x) :
    InOpenUnitPolydisc S.w fun i => x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i :=
  let ⟨_, hc, hδ⟩ := S.exists_displacement_le hx
  fun i => (hδ i).trans_lt hc

end CurveSetting

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)

/-- **The twist matrix** of a matrix `A` over `K'`: `Θ = σ(h(T(A))) T(A)⁻¹` over power series in
the base variables, for an automorphism `h` of `P` and a family `σ` of series. -/
def twistMatrix (σ : Fin S.j → MvPowerSeries (Fin S.j) S.P) (h : S.P ≃ₐ[k] S.P)
    {M : ℕ} (A : Matrix (Fin M) (Fin M) S.K') :
    Matrix (Fin M) (Fin M) (MvPowerSeries (Fin S.j) S.P) :=
  (A.map fun κ => subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ))) *
    (A.map S.taylorK')⁻¹

variable {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P} {M : ℕ} {A : Matrix (Fin M) (Fin M) S.K'}

/-- The twist matrix is lower triangular with constant diagonal `h(A_aa) / A_aa`. -/
theorem twistMatrix_isLowerTriangular (h : S.P ≃ₐ[k] S.P) (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) (hd : ∀ a, A a a ≠ 0) :
    (twistMatrix σ h A).IsLowerTriangular ∧
      ∀ a, twistMatrix σ h A a a = C (h (A a a) / A a a) := by
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hd' : ∀ a, (A a a : S.P) ≠ 0 := fun a h0 => hd a (Subtype.ext h0)
  have hB : (A.map fun κ =>
      subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ))).IsLowerTriangular := by
    intro a l hal
    rw [Matrix.map_apply, hA hal, map_zero, map_zero, ← substAlgHom_apply hσs, map_zero]
  obtain ⟨h1, h2⟩ := isLowerTriangular_mul_inv (S.isLowerTriangular_map_taylorK' hA) hB
    fun a => by
      rw [Matrix.map_apply, S.taylorK'_of_mem_P₀ _ (hdiag a)]
      exact (isUnit_iff_ne_zero.2 (hd' a)).map C
  refine ⟨h1, fun a => ?_⟩
  have h3 : twistMatrix σ h A a a * C (A a a : S.P) = C (h (A a a)) := by
    have := h2 a
    rw [Matrix.map_apply, Matrix.map_apply, S.taylorK'_of_mem_P₀ _ (hdiag a), map_C,
      subst_C] at this
    exact this
  calc twistMatrix σ h A a a
      = twistMatrix σ h A a a * C (A a a : S.P) * C (A a a : S.P)⁻¹ := by
        rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (hd' a), map_one, mul_one]
    _ = C (h (A a a) / A a a) := by rw [h3, ← map_mul, div_eq_mul_inv]

/-- **The constant term of the twist matrix.** For a family `σ` without constant terms, the
constant term of the twist matrix of `A` is `h(A) A⁻¹` over `P`. -/
theorem constantCoeff_twistMatrix (h : S.P ≃ₐ[k] S.P) (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) (hd : ∀ a, A a a ≠ 0)
    (a b : Fin M) :
    constantCoeff (twistMatrix σ h A a b) =
      ((A.map S.K'.subtype).map ⇑h * (A.map S.K'.subtype)⁻¹) a b := by
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hT : (A.map S.taylorK').map constantCoeff = A.map S.K'.subtype := by
    ext a b
    exact S.constantCoeff_taylorK' (A a b)
  have hB : (A.map fun κ => subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ))).map
      constantCoeff = (A.map S.K'.subtype).map ⇑h := by
    ext a b
    simp only [Matrix.map_apply]
    rw [constantCoeff_subst_of_constantCoeff_zero hσs hσ0, constantCoeff_map,
      S.constantCoeff_taylorK']
    rfl
  have hinv : (A.map S.K'.subtype)⁻¹ = (A.map S.taylorK')⁻¹.map constantCoeff := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← hT, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (S.isUnit_det_map_taylorK' hA hdiag hd),
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hinv, ← hB, ← Matrix.map_mul]
  rfl

/-- **The twist matrix is bounded.** For an isometry `h` and an automorphism `σ` of the closed
unit polydisc without constant terms, the entries of the twist matrix are bounded: `T(A)⁻¹` is
the adjugate of `T(A)` divided by the constant `∏_a A_aa`. -/
theorem isUnitBounded_twistMatrix (h : S.P ≃ₐ[k] S.P) (hh : ∀ x, S.w (h x) = S.w x)
    (hσ : IsUnitPolydiscAutomorphism S.w σ) (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) (hd : ∀ a, A a a ≠ 0)
    (a b : Fin M) : IsUnitBounded S.w (twistMatrix σ h A a b) := by
  have hc : ∏ a, (A a a : S.P) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ h0 => hd a (Subtype.ext h0)
  have hinv : (A.map S.taylorK')⁻¹ =
      (C (∏ a, (A a a : S.P))⁻¹ : MvPowerSeries (Fin S.j) S.P) • (A.map S.taylorK').adjugate := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.adjugate_mul, S.det_map_taylorK' hA hdiag, smul_smul, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_smul]
  let T' : Matrix (Fin M) (Fin M) (unitBoundedSubring (Fin S.j) S.w) := Matrix.of fun a b =>
    ⟨S.taylorK' (A a b), mem_unitBoundedSubring.2 (S.isUnitBounded_taylorK' _)⟩
  have hT' : (unitBoundedSubring (Fin S.j) S.w).subtype.mapMatrix T' = A.map S.taylorK' := by
    ext
    rfl
  have hadj : ∀ l b, (A.map S.taylorK').adjugate l b ∈ unitBoundedSubring (Fin S.j) S.w :=
    fun l b => by
      rw [← hT', ← RingHom.map_adjugate]
      exact (T'.adjugate l b).2
  refine mem_unitBoundedSubring.1 ?_
  rw [twistMatrix, hinv, Matrix.mul_apply]
  refine Subring.sum_mem _ fun l _ => Subring.mul_mem _ ?_ ?_
  · exact mem_unitBoundedSubring.2 (unitNorm_subst_map_of_isUnitPolydiscAutomorphism hσ hσ0
      (h : S.P →+* S.P) hh (S.isUnitBounded_taylorK' (A a l))).1
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ (mem_unitBoundedSubring.2 (isUnitBounded_C _)) (hadj l b)

/-- The twist matrix carries the Taylor matrix `T(A)` to `σ(h(T(A)))`. -/
theorem twistMatrix_mul_map_taylorK' (h : S.P ≃ₐ[k] S.P) (hA : A.IsLowerTriangular)
    (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) (hd : ∀ a, A a a ≠ 0) :
    twistMatrix σ h A * A.map S.taylorK' =
      A.map fun κ => subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ)) := by
  rw [twistMatrix, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (S.isUnit_det_map_taylorK' hA hdiag hd), Matrix.mul_one]

/-- A flag vector `y_a = ∑_l A_al η(g_l)` as a combination in the ring of the curve. -/
theorem flagVec_eq_sum {g : Fin M → K} {y : Fin M → S.A}
    (hy : ∀ a, (y a : S.P) = flagVec (A.map S.K'.subtype) S.η g a) (a : Fin M) :
    y a = ∑ l, (⟨A a l, S.mem_A_of_mem_K' (A a l).2⟩ : S.A) * ⟨S.η (g l), S.mem_A (g l)⟩ :=
  Subtype.ext (by rw [hy a]; simp [flagVec])

variable {G}

/-- **Twisting the Taylor series of flag vectors.** For a pair `(τ, σ)` induced by `h` and flag
vectors `y_a = ∑_l A_al η(g_l)` of a lower triangular matrix `A` over `K'` with nonzero diagonal in
`P₀`, moving the Taylor series of `y_a` by `h` and substituting `τ` gives
`∑_b Θ_ab(base) taylor(y_b)`, with `Θ` the twist matrix. -/
theorem subst_map_taylor_flagVec {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ) {g : Fin M → K}
    (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) (hd : ∀ a, A a a ≠ 0)
    {y : Fin M → S.A} (hy : ∀ a, (y a : S.P) = flagVec (A.map S.K'.subtype) S.η g a) (a : Fin M) :
    subst τ (MvPowerSeries.map (h : S.P →+* S.P) (G.taylor (y a))) =
      ∑ b, subst G.base (twistMatrix σ h A a b) * G.taylor (y b) := by
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτσ.2.1
  obtain ⟨Sb, hSb⟩ : ∃ Sb : MvPowerSeries (Fin S.j) S.P →+* MvPowerSeries (Fin G.n) S.P,
      ∀ F, Sb F = subst G.base F := ⟨(substAlgHom hb).toRingHom, fun F => substAlgHom_apply hb F⟩
  obtain ⟨H, hH⟩ : ∃ H : MvPowerSeries (Fin G.n) S.P →+* MvPowerSeries (Fin G.n) S.P,
      ∀ F, H F = subst τ (MvPowerSeries.map (h : S.P →+* S.P) F) :=
    ⟨(substAlgHom hτs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P)),
      fun F => substAlgHom_apply hτs _⟩
  have hY : ∀ a, G.taylor (y a) =
      ∑ l, Sb (S.taylorK' (A a l)) * G.taylor ⟨S.η (g l), S.mem_A (g l)⟩ := fun a => by
    rw [flagVec_eq_sum hy a, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, G.taylor_K', hSb]
  have hHY : H (G.taylor (y a)) = ∑ l, Sb (subst σ (MvPowerSeries.map (h : S.P →+* S.P)
      (S.taylorK' (A a l)))) * G.taylor ⟨S.η (g l), S.mem_A (g l)⟩ := by
    rw [hY, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hH, hH, hSb, subst_map_subst_base hτσ, hτσ.2.2.2.2.1, hSb]
  have hBT : ∀ l, ∑ b, twistMatrix σ h A a b * S.taylorK' (A b l) =
      subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' (A a l))) := fun l => by
    have e := congrFun (congrFun (twistMatrix_mul_map_taylorK' (σ := σ) h hA hdiag hd) a) l
    simp only [Matrix.mul_apply, Matrix.map_apply] at e
    exact e
  rw [← hH, hHY]
  simp only [← hSb, hY, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul, ← map_sum, hBT]

variable (G)

/-- **Lemma TW.** Let `h` be an isometry of `P` fixing `η(K)` with an induced pair `(τ, σ)`, and
let `A` be a lower triangular matrix over `K'` with nonzero diagonal in `P₀` whose flag vectors
`y_a = ∑_l A_al η(g_l)` lie in the ring of the curve, have absolute value at most `1` and are
orthonormal over `K'`. Then the twist matrix `Θ` is lower triangular with constant diagonal
`h(A_aa) / A_aa`, its entries are bounded with sup norm at most `1`, and twisting the Taylor
series of `y` multiplies them by `Θ`. -/
theorem twistMatrix_spec {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
    (hh : IsIsometryFixing S.w (Set.range S.η) h)
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ) {g : Fin M → K}
    (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀) (hd : ∀ a, A a a ≠ 0)
    {y : Fin M → S.A} (hy : ∀ a, (y a : S.P) = flagVec (A.map S.K'.subtype) S.η g a)
    (hy1 : ∀ a, S.w (y a) ≤ 1)
    (horth : ∀ c : Fin M → S.P, (∀ a, c a ∈ S.K') → ∀ a, S.w (c a) ≤ S.w (∑ b, c b * y b)) :
    (twistMatrix σ h A).IsLowerTriangular ∧
    (∀ a, twistMatrix σ h A a a = C (h (A a a) / A a a)) ∧
    (∀ a b, IsUnitBounded S.w (twistMatrix σ h A a b) ∧
      unitNorm S.w (twistMatrix σ h A a b) ≤ 1) ∧
    ∀ a, subst τ (MvPowerSeries.map (h : S.P →+* S.P) (G.taylor (y a))) =
      ∑ b, subst G.base (twistMatrix σ h A a b) * G.taylor (y b) := by
  have hid := subst_map_taylor_flagVec hτσ hA hdiag hd hy
  have hbd := isUnitBounded_twistMatrix h hh.1 hτσ.2.2.1 hτσ.2.2.2.1 hA hdiag hd
  obtain ⟨h1, h2⟩ := twistMatrix_isLowerTriangular h hτσ.2.2.2.1 hA hdiag hd
  refine ⟨h1, h2, fun a b => ⟨hbd a b, ?_⟩, hid⟩
  refine (G.unitNorm_le_of_eq_sum hy1 horth (hbd a) (hid a) b).trans ?_
  rw [(unitNorm_subst_map_of_isUnitPolydiscAutomorphism hτσ.1 hτσ.2.1 (h : S.P →+* S.P) hh.1
    (G.isUnitBounded_taylor (y a)).1).2]
  exact (G.isUnitBounded_taylor (y a)).2.trans (by exact_mod_cast hy1 a)

variable {G}

/-- **The twist at points, with values.** If `θ_ab` is the value of `Θ_ab` at the displacement of
a transport `x'` of `x`, then `∑_b θ_ab x'(y_b) = h(x(y_a))`: evaluate `Θ T(A) = σ(h(T(A)))` at
the displacement of `x'`. -/
theorem sum_mul_eq_of_hasValueAt {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
    (hh : IsIsometryFixing S.w (Set.range S.η) h) {x x' : S.A →+* S.P}
    (hx : IsBoundedCloseToInclusion S.w S.K' S.A x)
    (hx' : IsBoundedCloseToInclusion S.w S.K' S.A x') (htr : G.IsTransport h τ σ x x')
    {g : Fin M → K} (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀)
    (hd : ∀ a, A a a ≠ 0) {y : Fin M → S.A}
    (hy : ∀ a, (y a : S.P) = flagVec (A.map S.K'.subtype) S.η g a)
    {θ : Matrix (Fin M) (Fin M) S.P}
    (hθ : ∀ a b, HasValueAt S.w (fun i => x' ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i)
      (twistMatrix σ h A a b) (θ a b)) (a : Fin M) :
    ∑ b, θ a b * x' (y b) = h (x (y a)) := by
  have hsc : IsSphericallyComplete S.w := S.isLarge.isSphericallyComplete
  have hz := S.inOpenUnitPolydisc_displacement hx'
  have hrow : ∀ l, ∑ b, θ a b * x' ⟨A b l, S.mem_A_of_mem_K' (A b l).2⟩ =
      h (x ⟨A a l, S.mem_A_of_mem_K' (A a l).2⟩) := fun l => by
    have e := congrFun (congrFun (twistMatrix_mul_map_taylorK' (σ := σ) h hA hdiag hd) a) l
    simp only [Matrix.mul_apply, Matrix.map_apply] at e
    have h1 := HasValueAt.sum (t := Finset.univ) fun b _ =>
      (hθ a b).mul hsc (isUnitBounded_twistMatrix h hh.1 htr.1.2.2.1 htr.1.2.2.2.1 hA hdiag hd a b)
        (S.isUnitBounded_taylorK' (A b l)) hz (S.hasValueAt_taylorK' hx' (A b l))
    have h2 := HasValueAt.subst hsc (fun i u => htr.1.2.2.1.1 i u) htr.1.2.2.2.1
      ((S.isUnitBounded_taylorK' (A a l)).map_of_isometry (h : S.P →+* S.P) hh.1) hz htr.2.2
      ((S.hasValueAt_taylorK' hx (A a l)).map (h : S.P →+* S.P) hh.1)
    rw [e] at h1
    exact h1.unique h2
  have hxy : ∀ b, x' (y b) = ∑ l, x' ⟨A b l, S.mem_A_of_mem_K' (A b l).2⟩ *
      h (x ⟨S.η (g l), S.mem_A (g l)⟩) := fun b => by
    rw [flagVec_eq_sum hy b, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, htr.2.1]
  calc ∑ b, θ a b * x' (y b)
      = ∑ l, (∑ b, θ a b * x' ⟨A b l, S.mem_A_of_mem_K' (A b l).2⟩) *
          h (x ⟨S.η (g l), S.mem_A (g l)⟩) := by
        simp only [hxy, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = h (x (y a)) := by
        simp only [hrow]
        rw [flagVec_eq_sum hy a, map_sum, map_sum]
        simp only [map_mul]

/-- **The twist at points** (5.3). For a transport `x'` of `x` along `h` and flag vectors `y_a` of
a lower triangular matrix `A` over `K'` with nonzero diagonal in `P₀`, `h(x(y_a))` is the value of
`∑_b Θ_ab x'(y_b)` at the displacement of `x'`, with `Θ` the twist matrix. -/
theorem hasValueAt_twistMatrix {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
    (hh : IsIsometryFixing S.w (Set.range S.η) h) {x x' : S.A →+* S.P}
    (hx : IsBoundedCloseToInclusion S.w S.K' S.A x)
    (hx' : IsBoundedCloseToInclusion S.w S.K' S.A x') (htr : G.IsTransport h τ σ x x')
    {g : Fin M → K} (hA : A.IsLowerTriangular) (hdiag : ∀ a, (A a a : S.P) ∈ S.P₀)
    (hd : ∀ a, A a a ≠ 0) {y : Fin M → S.A}
    (hy : ∀ a, (y a : S.P) = flagVec (A.map S.K'.subtype) S.η g a) (a : Fin M) :
    HasValueAt S.w (fun i => x' ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i)
      (∑ b, twistMatrix σ h A a b * C (x' (y b))) (h (x (y a))) := by
  have hsc : IsSphericallyComplete S.w := S.isLarge.isSphericallyComplete
  have hz := S.inOpenUnitPolydisc_displacement hx'
  have hbd := isUnitBounded_twistMatrix h hh.1 htr.1.2.2.1 htr.1.2.2.2.1 hA hdiag hd
  obtain ⟨θ, hθ⟩ : ∃ θ : Matrix (Fin M) (Fin M) S.P, ∀ a b, HasValueAt S.w
      (fun i => x' ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i) (twistMatrix σ h A a b) (θ a b) :=
    ⟨fun a b => (exists_hasValueAt hsc (hbd a b) hz).choose,
      fun a b => (exists_hasValueAt hsc (hbd a b) hz).choose_spec⟩
  rw [← sum_mul_eq_of_hasValueAt hh hx hx' htr hA hdiag hd hy hθ a]
  exact HasValueAt.sum fun b _ =>
    (hθ a b).mul hsc (hbd a b) (isUnitBounded_C _) hz (hasValueAt_C _ _)

variable (G)

/-- **Residue rigidity holds** for every generic frame setting. The constant term
`Θ(0) = h(A) A⁻¹` of the twist matrix is integral by Lemma TW, with determinant
`h(det A) / det A` of absolute value `1`, so `Θ(0)⁻¹ = A h(A)⁻¹` is integral. The value `θ` of `Θ`
at the displacement of `x'` differs from `Θ(0)` by less than `1`, and `θ x'(y) = h(x(y))`, so
`x'(y) - Θ(0)⁻¹ h(x(y)) = Θ(0)⁻¹ (Θ(0) - θ) x'(y)` is small. -/
theorem residueRigidity : G.ResidueRigidity := by
  intro h hh τ σ x x' hx hx' htr M B g hK hdiag hd hlt y hy hy1 horth
  obtain ⟨A, hAB, hAe⟩ : ∃ A : Matrix (Fin M) (Fin M) S.K', A.map S.K'.subtype = B ∧
      ∀ a l, (A a l : S.P) = B a l :=
    ⟨Matrix.of fun a l => ⟨B a l, hK a l⟩, by ext; rfl, fun _ _ => rfl⟩
  have hB : B.IsLowerTriangular := fun a l hal => hlt a l (OrderDual.toDual_lt_toDual.1 hal)
  have hA : A.IsLowerTriangular := fun a l hal => Subtype.ext (by simpa [hAe] using hB hal)
  have hdiag' : ∀ a, (A a a : S.P) ∈ S.P₀ := fun a => by rw [hAe]; exact hdiag a
  have hd' : ∀ a, A a a ≠ 0 := fun a h0 => hd a (by simpa [hAe] using congrArg Subtype.val h0)
  have hy' : ∀ a, (y a : S.P) = flagVec (A.map S.K'.subtype) S.η g a := by rw [hAB]; exact hy
  have hsc : IsSphericallyComplete S.w := S.isLarge.isSphericallyComplete
  obtain ⟨c, hc, hδ⟩ := S.exists_displacement_le hx'
  have hz := S.inOpenUnitPolydisc_displacement hx'
  have hbd := isUnitBounded_twistMatrix h hh.1 htr.1.2.2.1 htr.1.2.2.2.1 hA hdiag' hd'
  obtain ⟨θ, hθ⟩ : ∃ θ : Matrix (Fin M) (Fin M) S.P, ∀ a b, HasValueAt S.w
      (fun i => x' ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i) (twistMatrix σ h A a b) (θ a b) :=
    ⟨fun a b => (exists_hasValueAt hsc (hbd a b) hz).choose,
      fun a b => (exists_hasValueAt hsc (hbd a b) hz).choose_spec⟩
  have hcore : θ *ᵥ (fun b => x' (y b)) = fun a => h (x (y a)) := funext fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact sum_mul_eq_of_hasValueAt hh hx hx' htr hA hdiag' hd' hy' hθ a
  obtain ⟨-, -, hint, -⟩ := G.twistMatrix_spec hh htr.1 hA hdiag' hd' hy' hy1 horth
  have hcc : ∀ a b, constantCoeff (twistMatrix σ h A a b) = (B.map ⇑h * B⁻¹) a b := fun a b => by
    rw [constantCoeff_twistMatrix h htr.1.2.2.2.1 hA hdiag' hd', hAB]
  have hcoef : ∀ a b u, S.w (coeff u (twistMatrix σ h A a b)) ≤ 1 := fun a b u => by
    exact_mod_cast ((hint a b).1.coeff_le u).trans (hint a b).2
  have hΘ : ∀ a b, S.w ((B.map ⇑h * B⁻¹) a b) ≤ 1 := fun a b => by
    rw [← hcc a b, ← coeff_zero_eq_constantCoeff_apply]
    exact hcoef a b 0
  have hE : ∀ a b, S.w ((B.map ⇑h * B⁻¹) a b - θ a b) ≤ c := fun a b => by
    have e := (hθ a b).valuation_sub_constantCoeff_le (hcoef a b) hc.le hδ
    rwa [one_mul, hcc, Valuation.map_sub_swap] at e
  have hdetB : B.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular B hB]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hd a
  have hdet : S.w (B.map ⇑h * B⁻¹).det = 1 := by
    have e : (B.map ⇑h).det = h B.det := ((h : S.P →+* S.P).map_det B).symm
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, e, map_mul, map_inv₀, hh.1,
      mul_inv_cancel₀ (S.w.ne_zero_iff.2 hdetB)]
  have hinv : (B.map ⇑h * B⁻¹)⁻¹ = B * (B.map ⇑h)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.2 hdetB)]
  rw [← hinv]
  exact ⟨fun a b => ⟨hΘ a b, valuation_inv_apply_le_one hΘ hdet a b⟩, fun a =>
    (valuation_sub_inv_mulVec_le hΘ hdet hE (fun l => (hx'.1 (y l)).trans (hy1 l)) hcore
      a).trans_lt hc⟩

end GenericFrameSetting

end Arc

end Singularity
