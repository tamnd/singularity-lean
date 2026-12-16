/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Singularity.Flows.Proof.Model.ChartCoordinates

/-!
# The limit of the linear parts

Item F19 of the plan for Statement F (issue #1434), part 4. This file proves step 4 of the
initial model, `Singularity.Model.ExistsLimitLinearPart`: over a spherically complete field `P`
whose absolute value takes all values, a family of matrices `A_c`, `1 < c ≤ c₀`, with
`A_{c₀} = 1` and `A_{c'} = A_c M` for a matrix `M` unitary up to `c` whenever `c' ≤ c`, has a
limit `B = A_c M_c` with `M_c` unitary up to `c` for every `c`.

* On row vectors put the max norm `|x|` and the norms `μ_c(x) = |x A_c|`. A matrix has entries of
  absolute value at most `c` exactly when it stretches the max norm by at most `c`. So for
  `c' ≤ c` the norms satisfy `μ_{c'} ≤ c μ_c` and `μ_c ≤ c μ_{c'}`.
* The infimum `ν = inf_c c μ_c` is an ultrametric norm with `ν ≤ c μ_c` and `μ_c ≤ c ν` for
  every `c`.
* Over a spherically complete field every point has a best approximation in the span of an
  orthonormal family for `ν`. The difference is orthogonal to the span, and since the absolute
  value takes all values it can be scaled to norm `1`. So `ν` has an orthonormal basis: an
  invertible matrix `E` with `ν(y E) = |y|`.
* Then `B = E⁻¹` works: `M_c = A_c⁻¹ B` stretches by at most `c` because `ν ≤ c μ_c`, and its
  inverse `E A_c` does because `μ_c ≤ c ν`.

## Main definitions

* `Singularity.Model.rowNorm w x`: the max norm of a row vector.
* `Singularity.Model.IsRowNorm w ν`: `ν` is an ultrametric norm on row vectors.

## Main results

* `Singularity.Model.IsRowNorm.exists_orthonormal`: an ultrametric norm over a spherically
  complete field onto all values has an orthonormal family of every length up to the dimension.
* `Singularity.Model.IsRowNorm.exists_eq_rowNorm`: such a norm is `x ↦ |x B|` for an invertible
  matrix `B`.
* `Singularity.Model.existsLimitLinearPart`: step 4 of the initial model.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Matrix

universe u

noncomputable section

namespace Singularity

namespace Model

section RowNorm

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {k n : ℕ}

/-- The max norm `max_i |x_i|` of a row vector. -/
def rowNorm (x : Fin k → P) : ℝ≥0 :=
  Finset.univ.sup fun i => w (x i)

variable {w}

theorem rowNorm_le_iff {x : Fin k → P} {r : ℝ≥0} : rowNorm w x ≤ r ↔ ∀ i, w (x i) ≤ r := by
  simp [rowNorm, Finset.sup_le_iff]

theorem valuation_le_rowNorm (x : Fin k → P) (i : Fin k) : w (x i) ≤ rowNorm w x :=
  rowNorm_le_iff.1 le_rfl i

theorem rowNorm_eq_zero_iff {x : Fin k → P} : rowNorm w x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · have := valuation_le_rowNorm (w := w) x i
    rw [h, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    exact this
  · exact le_antisymm (rowNorm_le_iff.2 fun i => by simp [h]) zero_le

theorem rowNorm_smul (a : P) (x : Fin k → P) : rowNorm w (a • x) = w a * rowNorm w x := by
  simp [rowNorm, NNReal.mul_finset_sup]

theorem rowNorm_add_le (x y : Fin k → P) :
    rowNorm w (x + y) ≤ max (rowNorm w x) (rowNorm w y) :=
  rowNorm_le_iff.2 fun i => (w.map_add _ _).trans
    (max_le_max (valuation_le_rowNorm x i) (valuation_le_rowNorm y i))

theorem rowNorm_sub_comm (x y : Fin k → P) : rowNorm w (x - y) = rowNorm w (y - x) := by
  simp only [rowNorm, Pi.sub_apply]
  congr 1
  funext i
  exact w.map_sub_swap _ _

theorem rowNorm_single (i : Fin k) : rowNorm w (Pi.single i 1) = 1 := by
  refine le_antisymm (rowNorm_le_iff.2 fun i' => ?_) ?_
  · rcases eq_or_ne i' i with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  · simpa using valuation_le_rowNorm (w := w) (Pi.single i (1 : P)) i

/-- The max norm of a row vector with a first entry `a`. -/
theorem rowNorm_cons (a : P) (y : Fin k → P) :
    rowNorm w (Matrix.vecCons a y) = max (w a) (rowNorm w y) := by
  refine le_antisymm (rowNorm_le_iff.2 fun i => ?_) (max_le ?_ (rowNorm_le_iff.2 fun i => ?_))
  · cases i using Fin.cases with
    | zero => simp
    | succ i =>
    · simpa using le_max_of_le_right (valuation_le_rowNorm y i)
  · simpa using valuation_le_rowNorm (w := w) (Matrix.vecCons a y) 0
  · simpa using valuation_le_rowNorm (w := w) (Matrix.vecCons a y) i.succ

/-- A matrix with entries of absolute value at most `c` stretches the max norm by at most `c`. -/
theorem rowNorm_vecMul_le {M : Matrix (Fin k) (Fin n) P} {c : ℝ≥0} (hM : ∀ i j, w (M i j) ≤ c)
    (x : Fin k → P) : rowNorm w (x ᵥ* M) ≤ c * rowNorm w x := by
  refine rowNorm_le_iff.2 fun j => ?_
  simp only [vecMul, dotProduct]
  refine w.map_sum_le fun i _ => ?_
  rw [w.map_mul, mul_comm]
  exact mul_le_mul' (hM i j) (valuation_le_rowNorm x i)

/-- A matrix that stretches the max norm by at most `c` has entries of absolute value at most
`c`. -/
theorem valuation_le_of_rowNorm_vecMul_le {M : Matrix (Fin k) (Fin n) P} {c : ℝ≥0}
    (h : ∀ x, rowNorm w (x ᵥ* M) ≤ c * rowNorm w x) (i : Fin k) (j : Fin n) : w (M i j) ≤ c := by
  have := h (Pi.single i 1)
  rw [single_one_vecMul, rowNorm_single, mul_one] at this
  exact (valuation_le_rowNorm (M.row i) j).trans this

end RowNorm

section Orthonormal

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {k n : ℕ}

/-- The function `ν` is an ultrametric norm on row vectors of length `n` over `(P, w)`. -/
structure IsRowNorm (ν : (Fin n → P) → ℝ≥0) : Prop where
  ne_zero : ∀ x, x ≠ 0 → ν x ≠ 0
  smul : ∀ (a : P) x, ν (a • x) = w a * ν x
  add_le : ∀ x y, ν (x + y) ≤ max (ν x) (ν y)

/-- The rows of `e` are orthonormal for `ν`: `ν (Σ_i y_i e_i) = max_i |y_i|`. -/
def IsOrthonormalRows (ν : (Fin n → P) → ℝ≥0) (e : Matrix (Fin k) (Fin n) P) : Prop :=
  ∀ y, ν (y ᵥ* e) = rowNorm w y

variable {w}

namespace IsRowNorm

variable {ν : (Fin n → P) → ℝ≥0} (hν : IsRowNorm w ν)
include hν

theorem zero : ν 0 = 0 := by
  simpa using hν.smul 0 0

theorem neg (x : Fin n → P) : ν (-x) = ν x := by
  simpa using hν.smul (-1) x

theorem sub_comm (x y : Fin n → P) : ν (x - y) = ν (y - x) := by
  rw [← neg_sub, hν.neg]

theorem sub_le (x y : Fin n → P) : ν (x - y) ≤ max (ν x) (ν y) := by
  simpa [sub_eq_add_neg, hν.neg] using hν.add_le x (-y)

/-- The norm of `x` is at most the larger of the norms of `x + y` and `y`. -/
theorem le_max_add (x y : Fin n → P) : ν x ≤ max (ν (x + y)) (ν y) := by
  simpa using hν.sub_le (x + y) y

/-- Over a spherically complete field, every vector has a best approximation in the span of an
orthonormal family. -/
theorem exists_best_approx (hP : IsSphericallyComplete w) {e : Matrix (Fin k) (Fin n) P}
    (he : IsOrthonormalRows w ν e) (x : Fin n → P) :
    ∃ z : Fin k → P, ∀ y, ν (x - z ᵥ* e) ≤ ν (x - y ᵥ* e) := by
  have hdist : ∀ y y' : Fin k → P,
      rowNorm w (y - y') ≤ max (ν (x - y ᵥ* e)) (ν (x - y' ᵥ* e)) := fun y y' => by
    have h : y ᵥ* e - y' ᵥ* e = (x - y' ᵥ* e) - (x - y ᵥ* e) := by abel
    rw [← he, sub_vecMul, h, max_comm]
    exact hν.sub_le _ _
  choose z hz using fun i => hP.exists_forall (fun y : Fin k → P => y i)
    (fun y => ν (x - y ᵥ* e)) fun y y' =>
      (valuation_le_rowNorm (y - y') i).trans (hdist y y')
  refine ⟨z, fun y => ?_⟩
  have hzy : rowNorm w (z - y) ≤ ν (x - y ᵥ* e) := rowNorm_le_iff.2 fun i => hz i y
  have : x - z ᵥ* e = (x - y ᵥ* e) + (y - z) ᵥ* e := by
    rw [sub_vecMul]
    abel
  rw [this]
  refine (hν.add_le _ _).trans (max_le le_rfl ?_)
  rw [he, rowNorm_sub_comm]
  exact hzy

/-- The difference of a vector and its best approximation is orthogonal to the span. -/
theorem norm_smul_add_eq {e : Matrix (Fin k) (Fin n) P} (he : IsOrthonormalRows w ν e)
    {x : Fin n → P} {z : Fin k → P} (hz : ∀ y, ν (x - z ᵥ* e) ≤ ν (x - y ᵥ* e)) (a : P)
    (y : Fin k → P) :
    ν (a • (x - z ᵥ* e) + y ᵥ* e) = max (w a * ν (x - z ᵥ* e)) (rowNorm w y) := by
  have h1 : w a * ν (x - z ᵥ* e) ≤ ν (a • (x - z ᵥ* e) + y ᵥ* e) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have : a • (x - z ᵥ* e) + y ᵥ* e = a • (x - (z - a⁻¹ • y) ᵥ* e) := by
      simp only [sub_vecMul, smul_vecMul, smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul]
      abel
    rw [this, hν.smul]
    exact mul_le_mul' le_rfl (hz _)
  refine le_antisymm ?_ (max_le h1 ?_)
  · rw [← he, ← hν.smul]
    exact hν.add_le _ _
  · rw [← he]
    have := hν.le_max_add (y ᵥ* e) (a • (x - z ᵥ* e))
    rw [add_comm, hν.smul] at this
    exact this.trans (max_le le_rfl h1)

/-- An ultrametric norm over a spherically complete field onto all values has an orthonormal
family of every length `k ≤ n`. -/
theorem exists_orthonormal (hP : IsSphericallyComplete w) (hw : Function.Surjective w) :
    ∀ k ≤ n, ∃ e : Matrix (Fin k) (Fin n) P, IsOrthonormalRows w ν e := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, fun y => ?_⟩
    rw [vecMul_zero, hν.zero, eq_comm, rowNorm_eq_zero_iff]
    exact Subsingleton.elim _ _
  | succ k ih =>
    intro hk
    obtain ⟨e, he⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨x, hx⟩ : ∃ x : Fin n → P, x ∉ Submodule.span P (Set.range e) := by
      by_contra! h
      have htop : Submodule.span P (Set.range e) = ⊤ := eq_top_iff.2 fun x _ => h x
      have := finrank_range_le_card (R := P) e
      rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at this
      omega
    obtain ⟨z, hz⟩ := hν.exists_best_approx hP he x
    have hd : ν (x - z ᵥ* e) ≠ 0 := by
      refine hν.ne_zero _ fun h0 => hx ?_
      rw [sub_eq_zero.1 h0, vecMul_eq_sum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨l, hl⟩ := hw (ν (x - z ᵥ* e))⁻¹
    refine ⟨of (vecCons (l • (x - z ᵥ* e)) e), fun y => ?_⟩
    obtain ⟨a, y, rfl⟩ : ∃ (a : P) (y' : Fin k → P), y = vecCons a y' :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    have key : vecCons a y ᵥ* of (vecCons (l • (x - z ᵥ* e)) e) =
        (a * l) • (x - z ᵥ* e) + y ᵥ* e := by
      ext j
      simp only [vecMul, dotProduct, Fin.sum_univ_succ, of_apply, cons_val_zero, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [key, hν.norm_smul_add_eq he hz, rowNorm_cons, w.map_mul, hl, mul_assoc,
      inv_mul_cancel₀ hd, mul_one]

/-- An ultrametric norm over a spherically complete field onto all values is `x ↦ |x B|` for an
invertible matrix `B` with inverse `E`. -/
theorem exists_eq_rowNorm (hP : IsSphericallyComplete w) (hw : Function.Surjective w) :
    ∃ B E : Matrix (Fin n) (Fin n) P, B * E = 1 ∧ E * B = 1 ∧ ∀ x, ν x = rowNorm w (x ᵥ* B) := by
  obtain ⟨E, hE⟩ := hν.exists_orthonormal hP hw n le_rfl
  have hinj : Function.Injective fun v : Fin n → P => v ᵥ* E := fun y y' h => by
    have h' : y ᵥ* E = y' ᵥ* E := h
    have := hE (y - y')
    rw [sub_vecMul, h', sub_self, hν.zero, eq_comm, rowNorm_eq_zero_iff] at this
    exact sub_eq_zero.1 this
  have hdet := (isUnit_iff_isUnit_det E).1 (vecMul_injective_iff_isUnit.1 hinj)
  refine ⟨E⁻¹, E, nonsing_inv_mul E hdet, mul_nonsing_inv E hdet, fun x => ?_⟩
  rw [← hE, vecMul_vecMul, nonsing_inv_mul E hdet, vecMul_one]

end IsRowNorm

end Orthonormal

section Limit

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {n : ℕ} {c₀ : ℝ≥0}
  {A : ℝ≥0 → Matrix (Fin n) (Fin n) P}

/-- The parameters `1 < c ≤ c₀`. -/
abbrev LimitParams (c₀ : ℝ≥0) : Type := {c : ℝ≥0 // 1 < c ∧ c ≤ c₀}

/-- The norm `ν(x) = inf_c c |x A_c|`. -/
def limitNorm (w : Valuation P ℝ≥0) (c₀ : ℝ≥0) (A : ℝ≥0 → Matrix (Fin n) (Fin n) P)
    (x : Fin n → P) : ℝ≥0 :=
  ⨅ c : LimitParams c₀, (c : ℝ≥0) * rowNorm w (x ᵥ* A c)

/-- `ν ≤ c μ_c`. -/
theorem limitNorm_le (c : LimitParams c₀) (x : Fin n → P) :
    limitNorm w c₀ A x ≤ c * rowNorm w (x ᵥ* A c) :=
  ciInf_le (OrderBot.bddBelow _) c

variable (hA : ∀ c c' : ℝ≥0, 1 < c' → c' ≤ c → c ≤ c₀ →
  ∃ M, IsAlmostUnitary w c M ∧ A c' = A c * M)
include hA

/-- For `c' ≤ c` the norms satisfy `μ_{c'} ≤ c μ_c` and `μ_c ≤ c μ_{c'}`. -/
theorem rowNorm_vecMul_le_of_le {c c' : ℝ≥0} (hc' : 1 < c') (hcc : c' ≤ c) (hc : c ≤ c₀)
    (x : Fin n → P) : rowNorm w (x ᵥ* A c') ≤ c * rowNorm w (x ᵥ* A c) ∧
      rowNorm w (x ᵥ* A c) ≤ c * rowNorm w (x ᵥ* A c') := by
  obtain ⟨M, ⟨hM, N, hMN, -, hN⟩, hAM⟩ := hA c c' hc' hcc hc
  have hAN : A c = A c' * N := by rw [hAM, mul_assoc, hMN, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hAM, ← vecMul_vecMul]
    exact rowNorm_vecMul_le hM _
  · rw [hAN, ← vecMul_vecMul]
    exact rowNorm_vecMul_le hN _

/-- `μ_c ≤ c c'' μ_{c''}` for all parameters `c`, `c''`. -/
theorem rowNorm_vecMul_le_mul (c c'' : LimitParams c₀) (x : Fin n → P) :
    rowNorm w (x ᵥ* A c) ≤ c * ((c'' : ℝ≥0) * rowNorm w (x ᵥ* A c'')) := by
  rcases le_total (c'' : ℝ≥0) c with h | h
  · refine (rowNorm_vecMul_le_of_le hA c''.2.1 h c.2.2 x).2.trans ?_
    exact mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le c''.2.1.le)
  · refine (rowNorm_vecMul_le_of_le hA c.2.1 h c''.2.2 x).1.trans ?_
    exact le_mul_of_one_le_left zero_le c.2.1.le

/-- `μ_c ≤ c ν`. -/
theorem rowNorm_vecMul_le_limitNorm (hc₀ : 1 < c₀) (c : LimitParams c₀) (x : Fin n → P) :
    rowNorm w (x ᵥ* A c) ≤ c * limitNorm w c₀ A x := by
  have : Nonempty (LimitParams c₀) := ⟨⟨c₀, hc₀, le_rfl⟩⟩
  rw [limitNorm, NNReal.mul_iInf]
  exact le_ciInf fun c'' => rowNorm_vecMul_le_mul hA c c'' x

/-- The infimum `ν` is an ultrametric norm. -/
theorem isRowNorm_limitNorm (hc₀ : 1 < c₀) (h1 : A c₀ = 1) : IsRowNorm w (limitNorm w c₀ A) where
  ne_zero x hx h0 := by
    have : rowNorm w (x ᵥ* A c₀) ≤ c₀ * limitNorm w c₀ A x :=
      rowNorm_vecMul_le_limitNorm hA hc₀ ⟨c₀, hc₀, le_rfl⟩ x
    rw [h0, mul_zero, nonpos_iff_eq_zero, h1, vecMul_one, rowNorm_eq_zero_iff] at this
    exact hx this
  smul a x := by
    simp only [limitNorm, smul_vecMul, rowNorm_smul, NNReal.mul_iInf]
    exact iInf_congr fun c => mul_left_comm _ _ _
  add_le x y := by
    have : Nonempty (LimitParams c₀) := ⟨⟨c₀, hc₀, le_rfl⟩⟩
    by_contra! hlt
    obtain ⟨c₁, h₁⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
    obtain ⟨c₂, h₂⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
    refine (max_lt h₁ h₂).not_ge (le_of_forall_one_lt_le_mul_pow (d := 1) fun c hc => ?_)
    set c₃ : LimitParams c₀ := ⟨min c (min c₁ c₂), lt_min hc (lt_min c₁.2.1 c₂.2.1),
      (min_le_right _ _).trans ((min_le_left _ _).trans c₁.2.2)⟩
    have hc₃ : (c₃ : ℝ≥0) ≤ c := min_le_left _ _
    have hx := (rowNorm_vecMul_le_of_le hA c₃.2.1
      ((min_le_right _ _).trans (min_le_left _ _)) c₁.2.2 x).1
    have hy := (rowNorm_vecMul_le_of_le hA c₃.2.1
      ((min_le_right _ _).trans (min_le_right _ _)) c₂.2.2 y).1
    refine (limitNorm_le c₃ (x + y)).trans ?_
    rw [add_vecMul, pow_one, mul_comm _ c]
    exact mul_le_mul' hc₃ ((rowNorm_add_le _ _).trans (max_le_max hx hy))

end Limit

/-- **Step 4 of the initial model.** Over a spherically complete field onto all values, a family
of matrices `A_c` with `A_{c₀} = 1` and `A_{c'} = A_c M` for `M` unitary up to `c` whenever
`c' ≤ c` has a limit `B = A_c M_c` with `M_c` unitary up to `c` for every `1 < c ≤ c₀`. -/
theorem existsLimitLinearPart : ExistsLimitLinearPart.{u} := by
  intro P _ w hP hw n c₀ hc₀ A h1 hA
  obtain ⟨B, E, hBE, hEB, hν⟩ :=
    (isRowNorm_limitNorm hA hc₀ h1).exists_eq_rowNorm hP hw
  refine ⟨B, fun c hc hcc => ?_⟩
  obtain ⟨M₀, ⟨-, N₀, hMN, hNM, -⟩, hAc⟩ := hA c₀ c hc hcc le_rfl
  rw [h1, one_mul] at hAc
  have hμ : ∀ x, rowNorm w (x ᵥ* A c) ≤ c * limitNorm w c₀ A x :=
    rowNorm_vecMul_le_limitNorm hA hc₀ ⟨c, hc, hcc⟩
  have hν' : ∀ x, limitNorm w c₀ A x ≤ c * rowNorm w (x ᵥ* A c) := limitNorm_le ⟨c, hc, hcc⟩
  refine ⟨N₀ * B, ⟨valuation_le_of_rowNorm_vecMul_le fun x => ?_, E * A c, ?_, ?_,
    valuation_le_of_rowNorm_vecMul_le fun x => ?_⟩, ?_⟩
  · rw [← vecMul_vecMul, ← hν]
    refine (hν' _).trans_eq ?_
    rw [vecMul_vecMul, hAc, hNM, vecMul_one]
  · rw [mul_assoc, ← mul_assoc B, hBE, one_mul, hAc, hNM]
  · rw [mul_assoc, ← mul_assoc (A c), hAc, hMN, one_mul, hEB]
  · rw [← vecMul_vecMul]
    refine (hμ _).trans_eq ?_
    rw [hν, vecMul_vecMul, hEB, vecMul_one]
  · rw [← mul_assoc, hAc, hMN, one_mul]

end Model

end Singularity
