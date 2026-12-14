/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SkewDegree
import Singularity.Charts.Proof.WeightedMatrix
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Orbit degrees and orthogonal frames

The frame lemma of the cycle exclusion in Lemma AB (item P9 of Statement C, Section 21.3 of Volume 10) works with columns over the twisted polynomial ring `K{τ}`, for a division ring `K` with its twist. A monoid `G` acts on `K{τ}` by ring maps that keep the degree, and `M : G → Mat_e(K{τ})` is a cocycle, `M (g * h) = M g * g • M h`, so the maps `Φ_g v = M g *ᵥ g • v` compose. For a submonoid `H` the orbit degree of a column is `δ(v) = sup_{g ∈ H} deg Φ_g v`. Every use of it is an upper bound, so this file works with the statement `δ(v) ≤ n`.

* `OrbitDegLE M H v n`: every `Φ_g v` with `g ∈ H` has all entries of degree at most `n`.
* Its rules: sums (`OrbitDegLE.add`, `OrbitDegLE.sum`), right factors (`OrbitDegLE.mul_right`, and `OrbitDegLE.of_mul_X_pow` for the exact rule with `τ^j`), the maps `Φ_h` with `h ∈ H` (`OrbitDegLE.colAct`), and the bound `D` on the standard columns (`orbitDegLE_single`).
* `IsOrthoFrame M H B d`: the column `k` of `B` has `δ ≤ d k`, and `δ(B *ᵥ s) ≤ n` forces `deg s_i + d i ≤ n` for every `i`; together `δ(B *ᵥ s) = max_i (d i + deg s_i)`.
* `IsOrthoFrame.isWeighted`: in an orthogonal frame every reduction `B' * M g * g • B` with `g ∈ H` is weighted by `d`.
* `deg_le_of_isWeighted_frame`: the converse, weights in one frame bound the degree of every reduction.
* `mul_updateCol_one` and `updateCol_one_mul_updateCol_one`: the column change that replaces one column, and its inverse when the pivot is a unit.
-/

namespace Singularity.Charts.BoundaryFrame

open Matrix Singularity.SkewDegree Singularity.Charts.WeightedMatrix

section ColumnChange

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Multiplying by the identity with column `j` replaced by `u` replaces column `j` by `A *ᵥ u`. -/
theorem mul_updateCol_one [NonAssocSemiring R] (A : Matrix n n R) (j : n) (u : n → R) :
    A * (1 : Matrix n n R).updateCol j u = A.updateCol j (A *ᵥ u) := by
  ext i k
  rw [mul_apply, updateCol_apply]
  split_ifs with h
  · simp [h, mulVec, dotProduct]
  · simp [h, one_apply]

theorem updateCol_one_mulVec [NonAssocSemiring R] (j : n) (u w : n → R) (i : n) :
    ((1 : Matrix n n R).updateCol j u *ᵥ w) i = u i * w j + if i = j then 0 else w i := by
  simp only [mulVec, dotProduct, updateCol_apply, one_apply, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_add_sum_compl j]
  simp only [↓reduceIte]
  congr 1
  rw [Finset.sum_congr rfl (g := fun l => if i = l then w l else 0) fun l hl => by
    simp [show ¬l = j from Finset.mem_compl.1 hl ∘ Finset.mem_singleton.2], Finset.sum_ite_eq]
  by_cases h : i = j <;> simp [h]

/-- The column change with a unit pivot is invertible, with an explicit inverse. -/
theorem updateCol_one_mul_updateCol_one [Ring R] (j : n) (u w : n → R) (huw : u j * w j = 1)
    (hw : ∀ i, i ≠ j → w i = -(u i * w j)) :
    (1 : Matrix n n R).updateCol j u * (1 : Matrix n n R).updateCol j w = 1 := by
  rw [mul_updateCol_one]
  ext i k
  rw [updateCol_apply]
  split_ifs with hk
  · rw [updateCol_one_mulVec, hk, one_apply]
    split_ifs with hi
    · rw [hi, huw, add_zero]
    · rw [hw i hi, add_neg_cancel]
  · simp [hk]

end ColumnChange

variable {K : Type*} [DivisionRing K] [MulSemiringAction (Multiplicative ℕ) K]
  {G : Type*} [Monoid G] [MulSemiringAction G (SkewPolynomial K)] {e : ℕ}

theorem smul_mulVec (g : G) (A : Matrix (Fin e) (Fin e) (SkewPolynomial K))
    (v : Fin e → SkewPolynomial K) : g • (A *ᵥ v) = (g • A) *ᵥ (g • v) := by
  ext i
  simp only [Pi.smul_apply, mulVec, dotProduct, Finset.smul_sum, smul_mul', Matrix.smul_apply]

theorem smul_matrix_mul (g : G) (A B : Matrix (Fin e) (Fin e) (SkewPolynomial K)) :
    g • (A * B) = g • A * g • B := by
  ext i k
  simp only [Matrix.smul_apply, mul_apply, Finset.smul_sum, smul_mul']

theorem smul_matrix_one (g : G) : g • (1 : Matrix (Fin e) (Fin e) (SkewPolynomial K)) = 1 := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.smul_apply, one_apply]
  split_ifs <;> simp

variable (M : G → Matrix (Fin e) (Fin e) (SkewPolynomial K))

/-- `δ(v) ≤ n`: for every `g ∈ H`, every entry of `Φ_g v = M g *ᵥ g • v` has degree at most `n`. -/
def OrbitDegLE (H : Submonoid G) (v : Fin e → SkewPolynomial K) (n : WithBot ℕ) : Prop :=
  ∀ g ∈ H, ∀ i, deg ((M g *ᵥ g • v) i) ≤ n

/-- Orthogonal frame: the columns of `B` have orbit degree at most `d`, and the orbit degree of
`B *ᵥ s` is at least `deg s_i + d i` for every `i`. -/
def IsOrthoFrame (H : Submonoid G) (B : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (d : Fin e → ℕ) :
    Prop :=
  (∀ k, OrbitDegLE M H (fun i => B i k) (d k)) ∧
    ∀ s n, OrbitDegLE M H (B *ᵥ s) n → ∀ i, deg (s i) + d i ≤ n

variable {M} {H : Submonoid G}

theorem OrbitDegLE.mono {v : Fin e → SkewPolynomial K} {n n' : WithBot ℕ}
    (hv : OrbitDegLE M H v n) (h : n ≤ n') : OrbitDegLE M H v n' :=
  fun g hg i => (hv g hg i).trans h

theorem orbitDegLE_zero (n : WithBot ℕ) : OrbitDegLE M H 0 n := by
  intro g _ i
  simp [deg_zero]

theorem OrbitDegLE.add {v w : Fin e → SkewPolynomial K} {n : WithBot ℕ} (hv : OrbitDegLE M H v n)
    (hw : OrbitDegLE M H w n) : OrbitDegLE M H (v + w) n := by
  intro g hg i
  rw [smul_add, mulVec_add, Pi.add_apply]
  exact (deg_add_le _ _).trans (max_le (hv g hg i) (hw g hg i))

theorem OrbitDegLE.sum {ι : Type*} (s : Finset ι) {v : ι → Fin e → SkewPolynomial K}
    {n : WithBot ℕ} (hv : ∀ t ∈ s, OrbitDegLE M H (v t) n) : OrbitDegLE M H (∑ t ∈ s, v t) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using orbitDegLE_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv a (Finset.mem_insert_self a s)).add (ih fun t ht => hv t (Finset.mem_insert_of_mem ht))

theorem mulVec_mul_right {S : Type*} [Semiring S] (A : Matrix (Fin e) (Fin e) S)
    (v : Fin e → S) (t : S) : (A *ᵥ fun k => v k * t) = fun i => (A *ᵥ v) i * t := by
  ext i
  simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem smul_mul_right (g : G) (v : Fin e → SkewPolynomial K) (t : SkewPolynomial K) :
    (g • fun k => v k * t) = fun k => (g • v) k * g • t := by
  ext k
  simp only [Pi.smul_apply, smul_mul']

/-- (δ3), upper bound: `δ(v t) ≤ δ(v) + deg t`. -/
theorem OrbitDegLE.mul_right (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {v : Fin e → SkewPolynomial K} {n : WithBot ℕ} (hv : OrbitDegLE M H v n) (t : SkewPolynomial K) :
    OrbitDegLE M H (fun k => v k * t) (n + deg t) := by
  intro g hg i
  rw [smul_mul_right, mulVec_mul_right]
  exact (deg_mul_le _ _).trans (add_le_add (hv g hg i) (hdeg g t).le)

theorem deg_X_pow (j : ℕ) : deg (SkewPolynomial.X ^ j : SkewPolynomial K) = j := by
  simpa [SkewPolynomial.C_1] using deg_C_mul_X_pow (one_ne_zero : (1 : K) ≠ 0) j

/-- (δ3), exact for `τ^j`: `δ(v τ^j) ≤ n + j` gives `δ(v) ≤ n`. -/
theorem OrbitDegLE.of_mul_X_pow (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {v : Fin e → SkewPolynomial K} {n : WithBot ℕ} {j : ℕ}
    (hv : OrbitDegLE M H (fun k => v k * SkewPolynomial.X ^ j) (n + j)) : OrbitDegLE M H v n := by
  intro g hg i
  have h := hv g hg i
  rw [smul_mul_right, mulVec_mul_right, deg_mul, hdeg, deg_X_pow] at h
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).1 h

/-- (δ4): `δ(Φ_h v) ≤ δ(v)` for `h ∈ H`. -/
theorem OrbitDegLE.colAct (hM : ∀ g h, M (g * h) = M g * g • M h) {v : Fin e → SkewPolynomial K}
    {n : WithBot ℕ} (hv : OrbitDegLE M H v n) {h : G} (hh : h ∈ H) :
    OrbitDegLE M H (M h *ᵥ h • v) n := by
  intro g hg i
  rw [smul_mulVec, mulVec_mulVec, smul_smul, ← hM]
  exact hv (g * h) (H.mul_mem hg hh) i

/-- (δ1): under (BD) the standard columns have orbit degree at most `D`. -/
theorem orbitDegLE_single {D : ℕ} (hBD : ∀ g ∈ H, ∀ i k, deg (M g i k) ≤ D) (k : Fin e) :
    OrbitDegLE M H (Pi.single k 1) D := by
  intro g hg i
  have : g • (Pi.single k 1 : Fin e → SkewPolynomial K) = Pi.single k 1 := by
    funext l
    simp only [Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [this, mulVec_single_one]
  exact hBD g hg i k

/-- In an orthogonal frame every reduction `S_g = B' * M g * g • B` with `g ∈ H` is weighted by
`d`: column `k` of `B * S_g` is `Φ_g b_k`, whose orbit degree is at most `d k`. -/
theorem IsOrthoFrame.isWeighted (hM : ∀ g h, M (g * h) = M g * g • M h)
    {B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)} (hB : B * B' = 1) {d : Fin e → ℕ}
    (hF : IsOrthoFrame M H B d) {g : G} (hg : g ∈ H) : IsWeighted deg d (B' * M g * g • B) := by
  intro i k
  have hBS : B * (B' * M g * g • B) = M g * g • B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  have hcol : (B *ᵥ fun l => (B' * M g * g • B) l k) = M g *ᵥ g • fun l => B l k := by
    funext l
    have := congrFun (congrFun hBS l) k
    simp only [mul_apply, Matrix.smul_apply] at this
    simpa only [mulVec, dotProduct, Pi.smul_apply, mul_apply, Matrix.smul_apply] using this
  have hv := (hF.1 k).colAct hM hg
  rw [← hcol] at hv
  exact hF.2 _ _ hv i

theorem deg_mul_apply_le {X Y : Matrix (Fin e) (Fin e) (SkewPolynomial K)} {i k : Fin e}
    {a b : WithBot ℕ} (hX : ∀ x, deg (X i x) ≤ a) (hY : ∀ y, deg (Y y k) ≤ b) :
    deg ((X * Y) i k) ≤ a + b := by
  rw [mul_apply]
  exact (deg_sum_le _ _).trans
    (Finset.sup_le fun x _ => (deg_mul_le _ _).trans (add_le_add (hX x) (hY x)))

/-- The largest degree of an entry of a matrix. -/
noncomputable def matDeg (B : Matrix (Fin e) (Fin e) (SkewPolynomial K)) : WithBot ℕ :=
  Finset.univ.sup fun x => Finset.univ.sup fun y => deg (B x y)

omit [MulSemiringAction (Multiplicative ℕ) K] in
theorem deg_le_matDeg (B : Matrix (Fin e) (Fin e) (SkewPolynomial K)) (x y : Fin e) :
    deg (B x y) ≤ matDeg B :=
  (Finset.le_sup (f := fun y => deg (B x y)) (Finset.mem_univ y)).trans
    (Finset.le_sup (f := fun x => Finset.univ.sup fun y => deg (B x y)) (Finset.mem_univ x))

/-- The converse of the frame lemma: weights at most `D` in one frame bound the degree of every
reduction of `H` by `matDeg B + D + matDeg B'`. -/
theorem deg_le_of_isWeighted_frame (hdeg : ∀ (g : G) (f : SkewPolynomial K), deg (g • f) = deg f)
    {B B' : Matrix (Fin e) (Fin e) (SkewPolynomial K)} (hB : B * B' = 1)
    {d : Fin e → ℕ} {D : ℕ} (hd : ∀ i, d i ≤ D)
    (hW : ∀ g ∈ H, IsWeighted deg d (B' * M g * g • B)) {g : G} (hg : g ∈ H) (i k : Fin e) :
    deg (M g i k) ≤ matDeg B + D + matDeg B' := by
  have hMg : M g = B * (B' * M g * g • B) * g • B' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul, Matrix.mul_assoc,
      ← smul_matrix_mul, hB, smul_matrix_one, Matrix.mul_one]
  rw [hMg]
  refine deg_mul_apply_le (fun y => deg_mul_apply_le (fun x => deg_le_matDeg B i x)
    fun x => (hW g hg).deg_le hd x y) fun y => ?_
  rw [Matrix.smul_apply, hdeg]
  exact deg_le_matDeg B' y k

end Singularity.Charts.BoundaryFrame
