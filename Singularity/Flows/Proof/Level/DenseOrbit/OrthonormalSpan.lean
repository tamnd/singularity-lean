/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Level.Isometric.OrthonormalReduce
import Singularity.Flows.Proof.Model.LimitLinear

/-!
# Orthonormal bases of a span of series with attained sup norms

Item L4 of the plan for Statement F (issue #1434), part 2: the dense orbit at radius `1` needs an
orthonormal basis of the span of finitely many bounded series over a valued field `(P, w)`, with
the coefficients of the basis in the family and of the family in the basis recorded. The field
`P` need not be spherically complete. Instead every series of the span is assumed to have a
coefficient whose absolute value is its sup norm on the closed unit polydisc.

* Pivots. Under that assumption the span has a basis `e_b` with pivot exponents `u_b` such that
  the coefficient of `X^{u_{b'}}` in `e_b` is `1` for `b = b'` and `0` otherwise, and every
  coefficient of every `e_b` has absolute value at most `1`
  (`Singularity.Polydisc.exists_pivot_span_mem`).
* Orthonormality. Such a family is orthonormal: the sup norm of `∑ δ_b e_b` is `max_b |δ_b|`
  (`Singularity.Polydisc.unitNorm_sum_smul_eq_rowNorm`,
  `Singularity.Polydisc.exists_orthonormal_span_mem`).
* Unimodular matrices. A square matrix with integral entries and a determinant of absolute value
  `1` keeps the max norm of row and column vectors (`Singularity.Polydisc.rowNorm_vecMul_of_det`,
  `Singularity.Polydisc.rowNorm_mulVec_of_det`).

## The proof

Gaussian elimination on coefficient positions adds the series one at a time. The part of a new
series off the span of the pivots so far is scaled by its largest coefficient, which is a new pivot.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Matrix

noncomputable section

namespace Singularity.Polydisc

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The coefficient of `X^v` in a combination `∑ δ_b e_b`. -/
private theorem coeff_sum_smul {r : ℕ} (δ : Fin r → P) (e : Fin r → MvPowerSeries σ P)
    (v : σ →₀ ℕ) : coeff v (∑ b, δ b • e b) = ∑ b, δ b * coeff v (e b) := by
  simp [map_sum]

/-- **Orthonormality of a pivot family.** If the coefficient of `X^{u_{b'}}` in `e_b` is `1` for
`b = b'` and `0` otherwise, and every coefficient of every `e_b` is integral, then the sup norm of
`∑ δ_b e_b` is the max norm of `δ`. -/
theorem unitNorm_sum_smul_eq_rowNorm {r : ℕ} {e : Fin r → MvPowerSeries σ P}
    {u : Fin r → σ →₀ ℕ} (hu : ∀ b b', coeff (u b') (e b) = if b = b' then 1 else 0)
    (hb : ∀ b v, w (coeff v (e b)) ≤ 1) (δ : Fin r → P) :
    unitNorm w (∑ b, δ b • e b) = (Model.rowNorm w δ : ℝ) := by
  have hle : ∀ v, (w (coeff v (∑ b, δ b • e b)) : ℝ) ≤ Model.rowNorm w δ := fun v => by
    rw [coeff_sum_smul, NNReal.coe_le_coe]
    refine w.map_sum_le fun b _ => ?_
    rw [w.map_mul]
    simpa using mul_le_mul' (Model.valuation_le_rowNorm δ b) (hb b v)
  refine le_antisymm (unitNorm_le_of_forall (NNReal.coe_nonneg _) hle) ?_
  have hbd := isUnitBounded_of_forall hle
  have hnn := unitNorm_nonneg (w := w) (∑ b, δ b • e b)
  have : Model.rowNorm w δ ≤ (unitNorm w (∑ b, δ b • e b)).toNNReal :=
    Model.rowNorm_le_iff.2 fun b => by
      rw [Real.le_toNNReal_iff_coe_le hnn]
      convert hbd.coeff_le (u b) using 2
      simp [hu]
  exact (Real.le_toNNReal_iff_coe_le hnn).1 this

/-- One step of the pivot elimination: in a submodule `V` whose nonzero members have a nonzero
coefficient of maximal absolute value, a pivot family in `V` can be enlarged so that its span also
contains a given member `y` of `V`. -/
private theorem exists_pivot_insert {V : Submodule P (MvPowerSeries σ P)}
    (hV : ∀ x ∈ V, x ≠ 0 → ∃ u₀, coeff u₀ x ≠ 0 ∧ ∀ v, w (coeff v x) ≤ w (coeff u₀ x))
    {r : ℕ} (e : Fin r → MvPowerSeries σ P) (u : Fin r → σ →₀ ℕ) (he : ∀ b, e b ∈ V)
    (hu : ∀ b b', coeff (u b') (e b) = if b = b' then 1 else 0)
    (hb : ∀ b v, w (coeff v (e b)) ≤ 1) {y : MvPowerSeries σ P} (hy : y ∈ V) :
    ∃ (r' : ℕ) (e' : Fin r' → MvPowerSeries σ P) (u' : Fin r' → σ →₀ ℕ), (∀ b, e' b ∈ V) ∧
      Submodule.span P (Set.range e) ≤ Submodule.span P (Set.range e') ∧
      y ∈ Submodule.span P (Set.range e') ∧
      (∀ b b', coeff (u' b') (e' b) = if b = b' then 1 else 0) ∧
      ∀ b v, w (coeff v (e' b)) ≤ 1 := by
  classical
  set z := y - ∑ b, coeff (u b) y • e b with hz
  have hzV : z ∈ V := V.sub_mem hy (V.sum_mem fun b _ => V.smul_mem _ (he b))
  have hzu : ∀ b', coeff (u b') z = 0 := fun b' => by
    simp [hz, hu]
  have hysum : y = z + ∑ b, coeff (u b) y • e b := by rw [hz, sub_add_cancel]
  by_cases hz0 : z = 0
  · refine ⟨r, e, u, he, le_rfl, ?_, hu, hb⟩
    rw [hysum, hz0, zero_add]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  obtain ⟨u₀, hc, hmax⟩ := hV z hzV hz0
  set c := coeff u₀ z
  set m := c⁻¹ • z with hm
  have hmu : ∀ b', coeff (u b') m = 0 := fun b' => by simp [hm, hzu]
  have hm0 : coeff u₀ m = 1 := by simp [hm, c, hc]
  have hmb : ∀ v, w (coeff v m) ≤ 1 := fun v => by
    rw [hm, coeff_smul, w.map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hmax v) zero_le
  let e' : Fin (r + 1) → MvPowerSeries σ P := Fin.cons m fun b => e b - coeff u₀ (e b) • m
  have hm' : m ∈ Submodule.span P (Set.range e') := Submodule.subset_span ⟨0, rfl⟩
  have he' : ∀ b, e b ∈ Submodule.span P (Set.range e') := fun b => by
    have : e b = e' b.succ + coeff u₀ (e b) • m := by simp [e']
    rw [this]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨b.succ, rfl⟩) (Submodule.smul_mem _ _ hm')
  refine ⟨r + 1, e', Fin.cons u₀ u, fun b => ?_, Submodule.span_le.2 ?_, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun b => ?_) b
    · exact V.smul_mem _ hzV
    · exact V.sub_mem (he b) (V.smul_mem _ (V.smul_mem _ hzV))
  · rintro _ ⟨b, rfl⟩
    exact he' b
  · rw [hysum]
    have hz' : z = c • m := by simp [hm, c, smul_smul, hc]
    rw [hz']
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm')
      (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (he' b))
  · intro b b'
    refine Fin.cases ?_ (fun b => ?_) b <;> refine Fin.cases ?_ (fun b' => ?_) b'
    · simp [e', hm0]
    · simp [e', hmu]
      exact (Fin.succ_ne_zero b').symm
    · simp [e', hm0]
    · simp [e', hmu, hu, Fin.succ_inj]
  · intro b v
    refine Fin.cases (hmb v) (fun b => ?_) b
    simp only [e', Fin.cons_succ, map_sub, coeff_smul]
    refine w.map_sub_le (hb b v) ?_
    rw [w.map_mul]
    exact mul_le_one' (hb b u₀) (hmb v)

/-- **Pivot bases of a span.** Let `f_1, ..., f_r` be bounded series such that every combination
`∑ c_s f_s` has a coefficient whose absolute value is its sup norm. Then the span of the `f_s` has
a basis `e_b` of members of the span, recorded by coefficients `α` and `a`, with pivot exponents
`u_b`: the coefficient of `X^{u_{b'}}` in `e_b` is `1` for `b = b'` and `0` otherwise, and every
coefficient of every `e_b` has absolute value at most `1`. The pivots make the `e_b` linearly
independent, so `r' ≤ r`. -/
theorem exists_pivot_span_mem {r : ℕ} (f : Fin r → MvPowerSeries σ P)
    (hf : ∀ s, IsUnitBounded w (f s)) (hatt : ∀ c : Fin r → P,
      ∃ u, (w (coeff u (∑ s, c s • f s)) : ℝ) = unitNorm w (∑ s, c s • f s)) :
    ∃ (r' : ℕ) (e : Fin r' → MvPowerSeries σ P) (α : Fin r' → Fin r → P) (a : Fin r → Fin r' → P)
      (u : Fin r' → σ →₀ ℕ), (∀ b, e b = ∑ s, α b s • f s) ∧ (∀ s, f s = ∑ b, a s b • e b) ∧
      (∀ b b', coeff (u b') (e b) = if b = b' then 1 else 0) ∧ ∀ b v, w (coeff v (e b)) ≤ 1 := by
  classical
  set V := Submodule.span P (Set.range f)
  have hV : ∀ x ∈ V, x ≠ 0 → ∃ u₀, coeff u₀ x ≠ 0 ∧ ∀ v, w (coeff v x) ≤ w (coeff u₀ x) := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 hx
    obtain ⟨u₀, hu₀⟩ := hatt c
    have hbd : IsUnitBounded w (∑ s, c s • f s) := isUnitBounded_finsetSum _ fun s => by
      rw [smul_eq_C_mul]
      exact IsGaussBounded.C_mul (hf s) _
    have hmax : ∀ v, w (coeff v (∑ s, c s • f s)) ≤ w (coeff u₀ (∑ s, c s • f s)) := fun v => by
      rw [← NNReal.coe_le_coe, hu₀]
      exact hbd.coeff_le v
    refine ⟨u₀, fun h0 => hx0 (MvPowerSeries.ext fun v => ?_), hmax⟩
    have := hmax v
    rw [h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    simpa using this
  have key : ∀ S : Finset (Fin r), ∃ (r' : ℕ) (e : Fin r' → MvPowerSeries σ P)
      (u : Fin r' → σ →₀ ℕ), (∀ b, e b ∈ V) ∧ (∀ s ∈ S, f s ∈ Submodule.span P (Set.range e)) ∧
      (∀ b b', coeff (u b') (e b) = if b = b' then 1 else 0) ∧ ∀ b v, w (coeff v (e b)) ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0, Fin.elim0, Fin.elim0, fun b => b.elim0, by simp, fun b => b.elim0, fun b => b.elim0⟩
    | insert s S _ ih =>
      obtain ⟨r', e, u, he, hS, hu, hb⟩ := ih
      obtain ⟨r'', e', u', he', hle, hy, hu', hb'⟩ :=
        exists_pivot_insert hV e u he hu hb (Submodule.subset_span ⟨s, rfl⟩)
      refine ⟨r'', e', u', he', fun s' hs' => ?_, hu', hb'⟩
      rcases Finset.mem_insert.1 hs' with rfl | hs'
      exacts [hy, hle (hS s' hs')]
  obtain ⟨r', e, u, he, hfe, hu, hb⟩ := key Finset.univ
  choose α hα using fun b => (Submodule.mem_span_range_iff_exists_fun P).1 (he b)
  choose a ha using fun s =>
    (Submodule.mem_span_range_iff_exists_fun P).1 (hfe s (Finset.mem_univ s))
  exact ⟨r', e, α, a, u, fun b => (hα b).symm, fun s => (ha s).symm, hu, hb⟩

/-- **Orthonormal bases of a span.** Let `f_1, ..., f_r` be bounded series such that every
combination `∑ c_s f_s` has a coefficient whose absolute value is its sup norm. Then the span of
the `f_s` has an orthonormal basis `e_b` of members of the span, recorded by coefficients `α` and
`a`: the sup norm of `∑ δ_b e_b` is `max_b |δ_b|`. No spherical completeness is needed. -/
theorem exists_orthonormal_span_mem {r : ℕ} (f : Fin r → MvPowerSeries σ P)
    (hf : ∀ s, IsUnitBounded w (f s)) (hatt : ∀ c : Fin r → P,
      ∃ u, (w (coeff u (∑ s, c s • f s)) : ℝ) = unitNorm w (∑ s, c s • f s)) :
    ∃ (r' : ℕ) (e : Fin r' → MvPowerSeries σ P) (α : Fin r' → Fin r → P) (a : Fin r → Fin r' → P),
      (∀ b, e b = ∑ s, α b s • f s) ∧ (∀ s, f s = ∑ b, a s b • e b) ∧
      ∀ δ, unitNorm w (∑ b, δ b • e b) = (Model.rowNorm w δ : ℝ) := by
  obtain ⟨r', e, α, a, u, hα, ha, hu, hb⟩ := exists_pivot_span_mem f hf hatt
  exact ⟨r', e, α, a, hα, ha, unitNorm_sum_smul_eq_rowNorm hu hb⟩

/-- **A unimodular matrix keeps the max norm.** A square matrix with integral entries and a
determinant of absolute value `1` keeps the max norm of row vectors. -/
theorem rowNorm_vecMul_of_det {r : ℕ} (M : Matrix (Fin r) (Fin r) P) (hM : ∀ a b, w (M a b) ≤ 1)
    (hdet : w M.det = 1) (δ : Fin r → P) : Model.rowNorm w (δ ᵥ* M) = Model.rowNorm w δ := by
  refine le_antisymm ((Model.rowNorm_vecMul_le hM δ).trans_eq (one_mul _)) ?_
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 fun h => by simp [h] at hdet
  calc Model.rowNorm w δ = Model.rowNorm w ((δ ᵥ* M) ᵥ* M⁻¹) := by
        rw [vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
    _ ≤ Model.rowNorm w (δ ᵥ* M) :=
        (Model.rowNorm_vecMul_le (valuation_inv_apply_le_one hM hdet) _).trans_eq (one_mul _)

/-- A square matrix with integral entries and a determinant of absolute value `1` keeps the max
norm of column vectors. -/
theorem rowNorm_mulVec_of_det {r : ℕ} (M : Matrix (Fin r) (Fin r) P) (hM : ∀ a b, w (M a b) ≤ 1)
    (hdet : w M.det = 1) (δ : Fin r → P) : Model.rowNorm w (M *ᵥ δ) = Model.rowNorm w δ := by
  rw [← vecMul_transpose]
  exact rowNorm_vecMul_of_det Mᵀ (fun a b => hM b a) (by rwa [det_transpose]) δ

/-- In one variable, the family `![X]` satisfies the hypotheses of
`Singularity.Polydisc.exists_orthonormal_span_mem`: every multiple `c X` attains its sup norm
`|c|` at the exponent `1`. -/
example : ∃ (r' : ℕ) (e : Fin r' → MvPowerSeries (Fin 1) P) (α : Fin r' → Fin 1 → P)
    (a : Fin 1 → Fin r' → P), (∀ b, e b = ∑ s, α b s • ![X 0] s) ∧
      (∀ s, ![X 0] s = ∑ b, a s b • e b) ∧
      ∀ δ, unitNorm w (∑ b, δ b • e b) = (Model.rowNorm w δ : ℝ) := by
  refine exists_orthonormal_span_mem _ (fun s => by simpa using isUnitBounded_X 0) fun c =>
    ⟨Finsupp.single 0 1, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero, smul_eq_C_mul]
  rw [unitNorm, gaussNorm_C_mul, ← unitNorm, unitNorm_X, coeff_C_mul, coeff_X]
  simp

/-- The identity matrix keeps the max norm. -/
example {r : ℕ} (δ : Fin r → P) : Model.rowNorm w ((1 : Matrix (Fin r) (Fin r) P) *ᵥ δ) =
    Model.rowNorm w δ :=
  rowNorm_mulVec_of_det 1 (fun a b => by rw [one_apply]; split_ifs <;> simp) (by simp) δ

end Singularity.Polydisc
