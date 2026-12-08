/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Singularity.Charts.RadiusPos

/-!
# Newton's lemma in several variables

Item (H6) of Proposition 14.1.4 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`. Let `G = (G_1, …, G_m)` be polynomials in `m` variables with coefficients of absolute value at most `1`, that is with coefficients in the ring `𝒪 = {|a| ≤ 1}` of `Ω`, let `J = det(∂G_i/∂X_j)`, and let `a ∈ Ω^m` with `|a_j| ≤ 1` and `ε = max_i |G_i(a)| < |J(a)|^2`. Then there is a unique `θ ∈ Ω^m` with `G(θ) = 0` and `max_j |θ_j - a_j| < |J(a)|`, and in fact `max_j |θ_j - a_j| ≤ ε / |J(a)|`.

## Main definitions

* `vecAbs v`: the norm `max_j |v_j|` of a vector `v ∈ Ω^m`.
* `evalInt x`: the evaluation at `x ∈ Ω^m` of polynomials with coefficients in `𝒪`.
* `jacobian G`: the Jacobian matrix `(∂G_i/∂X_j)`.

## Main results

* `exists_limit_of_absVal_sub_le`: `Ω` is complete. A sequence with `|x_{n+1} - x_n| ≤ ε_n`, where `ε_n` decreases to `0`, has a limit `θ` with `|θ - x_n| ≤ ε_n`.
* `absVal_taylor_le`: Taylor's formula with a quadratic remainder, `|G(b + h) - G(b) - DG(b) h| ≤ |h|^2` for `|b|, |h| ≤ 1`.
* `exists_newton`: Proposition 14.1.4 (H6), existence and the bound `|θ - a| ≤ ε / |J(a)|`.
* `newton_unique`: Proposition 14.1.4 (H6), uniqueness.

## The proof

The proof is the book's. The Newton iterates `a_{n+1} = a_n - DG(a_n)^{-1} G(a_n)`, with `DG(a_n)^{-1} = J(a_n)^{-1} adj DG(a_n)`, keep `|J(a_n)| = |J(a)|` and have `|G(a_n)| ≤ |J(a)|^2 q^{2^n}` with `q = ε / |J(a)|^2 < 1`. They converge because `Ω` is complete, and the limit is a common zero. Two zeros `θ`, `θ'` near `a` have `|J(θ)| |θ' - θ| ≤ |θ' - θ|^2` by Taylor's formula, which forces `θ' = θ`.

## What is not proved

The second half of (H6), that `θ_j` lies in the henselization `F^h` when the coefficients of the `G_i` and the `a_j` lie in a subfield `F`, uses (H1) and the module of differentials, and is not proved here.
-/

open NNReal MvPolynomial Matrix

namespace Singularity.Monomialization

open Charts

variable {κ : Type*} [Field κ]

section Complete

/-- A series with `|f| < e^{-g}` has coefficient `0` at `g`. -/
theorem coeff_eq_zero_of_absVal_lt {f : HahnSeries ℝ κ} {g : ℝ}
    (h : absVal f < (Real.exp (-g)).toNNReal) : f.coeff g = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  rw [absVal_of_ne_zero hf, Real.toNNReal_lt_toNNReal_iff (Real.exp_pos _), Real.exp_lt_exp] at h
  exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)

/-- A series whose coefficients vanish at every `g` with `e^{-g} > ε` has `|f| ≤ ε`. -/
theorem absVal_le_of_coeff_eq_zero {f : HahnSeries ℝ κ} {ε : ℝ≥0}
    (h : ∀ g : ℝ, ε < (Real.exp (-g)).toNNReal → f.coeff g = 0) : absVal f ≤ ε := by
  by_cases hf : f = 0
  · simp [hf]
  rw [absVal_of_ne_zero hf]
  by_contra hlt
  exact hf (HahnSeries.coeff_order_eq_zero.1 (h _ (not_le.1 hlt)))

/-- `Ω` is complete: if `|x_{n+1} - x_n| ≤ ε_n` with `ε` decreasing and with infimum `0`, then there is `θ` with `|θ - x_n| ≤ ε_n` for all `n`. -/
theorem exists_limit_of_absVal_sub_le {x : ℕ → HahnSeries ℝ κ} {ε : ℕ → ℝ≥0} (hε : Antitone ε)
    (hε0 : ∀ c : ℝ≥0, 0 < c → ∃ n, ε n < c) (hx : ∀ n, absVal (x (n + 1) - x n) ≤ ε n) :
    ∃ θ : HahnSeries ℝ κ, ∀ n, absVal (θ - x n) ≤ ε n := by
  have hpos : ∀ g : ℝ, 0 < (Real.exp (-g)).toNNReal := fun g =>
    Real.toNNReal_pos.2 (Real.exp_pos _)
  have hstab : ∀ g n m, ε n < (Real.exp (-g)).toNNReal → n ≤ m → (x m).coeff g = (x n).coeff g := by
    intro g n m hn hnm
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      have h0 := coeff_eq_zero_of_absVal_lt ((hx m).trans_lt ((hε hnm).trans_lt hn))
      rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
      rw [h0, ih]
  choose N hN using fun g : ℝ => hε0 _ (hpos g)
  have hkey : ∀ g n, ε n < (Real.exp (-g)).toNNReal → (x (N g)).coeff g = (x n).coeff g :=
    fun g n hn => by
      rw [← hstab g (N g) (max (N g) n) (hN g) (le_max_left _ _),
        hstab g n (max (N g) n) hn (le_max_right _ _)]
  have hsub : ∀ B g, g ≤ B → (x (N g)).coeff g ≠ 0 → g ∈ (x (N B)).support := by
    intro B g hgB hg
    have hlt : ε (N B) < (Real.exp (-g)).toNNReal :=
      (hN B).trans_le (Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by linarith)))
    rwa [HahnSeries.mem_support, ← hkey g (N B) hlt]
  have hwf : (Function.support fun g => (x (N g)).coeff g).IsWF := by
    rw [Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    have h := (x (N (f 0))).isWF_support
    rw [Set.isWF_iff_no_descending_seq] at h
    exact h f hf fun n => hsub (f 0) (f n) (hf.antitone (Nat.zero_le n)) (hmem n)
  refine ⟨⟨fun g => (x (N g)).coeff g, hwf.isPWO⟩, fun n => absVal_le_of_coeff_eq_zero fun g hg => ?_⟩
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  exact hkey g n hg

end Complete

section Vector

variable {m : ℕ}

/-- The norm `max_j |v_j|` of a vector `v ∈ Ω^m`. -/
noncomputable def vecAbs (v : Fin m → HahnSeries ℝ κ) : ℝ≥0 :=
  Finset.univ.sup fun j => absVal (v j)

theorem absVal_le_vecAbs (v : Fin m → HahnSeries ℝ κ) (j : Fin m) : absVal (v j) ≤ vecAbs v :=
  Finset.le_sup (f := fun j => absVal (v j)) (Finset.mem_univ j)

theorem vecAbs_le_iff {v : Fin m → HahnSeries ℝ κ} {c : ℝ≥0} :
    vecAbs v ≤ c ↔ ∀ j, absVal (v j) ≤ c := by
  simp [vecAbs, Finset.sup_le_iff]

theorem vecAbs_eq_zero_iff {v : Fin m → HahnSeries ℝ κ} : vecAbs v = 0 ↔ v = 0 := by
  rw [← nonpos_iff_eq_zero, vecAbs_le_iff, funext_iff]
  simp

theorem vecAbs_add_le {v w : Fin m → HahnSeries ℝ κ} : vecAbs (v + w) ≤ max (vecAbs v) (vecAbs w) :=
  vecAbs_le_iff.2 fun j => (absVal.map_add _ _).trans
    (max_le_max (absVal_le_vecAbs v j) (absVal_le_vecAbs w j))

theorem vecAbs_neg (v : Fin m → HahnSeries ℝ κ) : vecAbs (-v) = vecAbs v := by
  simp [vecAbs]

/-- `|c v| = |c| |v|`. -/
theorem vecAbs_smul (c : HahnSeries ℝ κ) (v : Fin m → HahnSeries ℝ κ) :
    vecAbs (c • v) = absVal c * vecAbs v := by
  simp only [vecAbs, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (NNReal.mul_finset_sup _ _ _).symm

/-- `|x| ≤ max(|x - b|, |b|)`. -/
theorem vecAbs_le_max_sub (x b : Fin m → HahnSeries ℝ κ) :
    vecAbs x ≤ max (vecAbs (x - b)) (vecAbs b) := by
  conv_lhs => rw [← sub_add_cancel x b]
  exact vecAbs_add_le

/-- `|u - v| ≤ max(|u|, |v|)`. -/
theorem vecAbs_sub_le_max (u v : Fin m → HahnSeries ℝ κ) :
    vecAbs (u - v) ≤ max (vecAbs u) (vecAbs v) := by
  rw [sub_eq_add_neg, ← vecAbs_neg v]
  exact vecAbs_add_le

theorem vecAbs_sub_le {u v w : Fin m → HahnSeries ℝ κ} :
    vecAbs (u - w) ≤ max (vecAbs (u - v)) (vecAbs (v - w)) := by
  rw [show u - w = (u - v) + (v - w) by abel]
  exact vecAbs_add_le

/-- A matrix with entries of absolute value at most `1` has `|M v| ≤ |v|`. -/
theorem vecAbs_mulVec_le {M : Matrix (Fin m) (Fin m) (HahnSeries ℝ κ)}
    (hM : ∀ i j, absVal (M i j) ≤ 1) (v : Fin m → HahnSeries ℝ κ) : vecAbs (M.mulVec v) ≤ vecAbs v :=
  vecAbs_le_iff.2 fun i => by
    change absVal (∑ j, M i j * v j) ≤ _
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    exact (mul_le_mul' (hM i j) (absVal_le_vecAbs v j)).trans (by rw [one_mul])

/-- A matrix with entries of absolute value at most `1` is the image of a matrix over `𝒪`. -/
theorem exists_map_integer {M : Matrix (Fin m) (Fin m) (HahnSeries ℝ κ)}
    (hM : ∀ i j, absVal (M i j) ≤ 1) :
    ∃ M' : Matrix (Fin m) (Fin m) (absVal (κ := κ)).integer, M = (absVal (κ := κ)).integer.subtype.mapMatrix M' :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

/-- A matrix with entries of absolute value at most `1` has a determinant of absolute value at most `1`. -/
theorem absVal_det_le_one {M : Matrix (Fin m) (Fin m) (HahnSeries ℝ κ)}
    (hM : ∀ i j, absVal (M i j) ≤ 1) : absVal M.det ≤ 1 := by
  obtain ⟨M', rfl⟩ := exists_map_integer hM
  rw [← RingHom.map_det]
  exact (M'.det).2

/-- `|det M| |v| ≤ |M v|` for a matrix `M` with entries of absolute value at most `1`, since `det M • v = adj M (M v)`. -/
theorem absVal_det_mul_vecAbs_le {M : Matrix (Fin m) (Fin m) (HahnSeries ℝ κ)}
    (hM : ∀ i j, absVal (M i j) ≤ 1) (v : Fin m → HahnSeries ℝ κ) :
    absVal M.det * vecAbs v ≤ vecAbs (M *ᵥ v) := by
  have hadj : ∀ i j, absVal (M.adjugate i j) ≤ 1 := by
    obtain ⟨M', rfl⟩ := exists_map_integer hM
    intro i j
    rw [← RingHom.map_adjugate]
    exact (M'.adjugate i j).2
  calc absVal M.det * vecAbs v = vecAbs (M.det • v) := (vecAbs_smul _ _).symm
    _ = vecAbs (M.adjugate *ᵥ (M *ᵥ v)) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ ≤ vecAbs (M *ᵥ v) := vecAbs_mulVec_le hadj _

end Vector

section Polynomial

variable {m : ℕ}

/-- The evaluation at `x ∈ Ω^m` of polynomials in `m` variables with coefficients in the ring `𝒪 = {|a| ≤ 1}` of `Ω`. -/
noncomputable def evalInt (x : Fin m → HahnSeries ℝ κ) :
    MvPolynomial (Fin m) (absVal (κ := κ)).integer →+* HahnSeries ℝ κ :=
  MvPolynomial.eval₂Hom (absVal (κ := κ)).integer.subtype x

/-- A polynomial over `𝒪` takes values of absolute value at most `1` on `|x| ≤ 1`. -/
theorem absVal_evalInt_le_one {x : Fin m → HahnSeries ℝ κ} (hx : vecAbs x ≤ 1)
    (P : MvPolynomial (Fin m) (absVal (κ := κ)).integer) : absVal (evalInt x P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [evalInt, MvPolynomial.eval₂Hom_C]
    exact a.2
  | add p q hp hq =>
    rw [map_add]
    exact (absVal.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    rw [map_mul, map_mul]
    refine mul_le_one' hp ?_
    simpa [evalInt] using absVal_le_vecAbs x n |>.trans hx

/-- The linear term `Σ_j ∂P/∂X_j(b) h_j` of `P` at `b` has absolute value at most `|h|`. -/
theorem absVal_linear_le {b : Fin m → HahnSeries ℝ κ} (hb : vecAbs b ≤ 1)
    (h : Fin m → HahnSeries ℝ κ) (P : MvPolynomial (Fin m) (absVal (κ := κ)).integer) :
    absVal (∑ j, evalInt b (pderiv j P) * h j) ≤ vecAbs h :=
  absVal.map_sum_le fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' (absVal_evalInt_le_one hb _) (absVal_le_vecAbs h j)).trans_eq (one_mul _)

/-- Taylor's formula with a quadratic remainder: `|P(b + h) - P(b) - Σ_j ∂P/∂X_j(b) h_j| ≤ |h|^2` for a polynomial `P` over `𝒪` and `|b|, |h| ≤ 1`. -/
theorem absVal_taylor_le {b h : Fin m → HahnSeries ℝ κ} (hb : vecAbs b ≤ 1) (hh : vecAbs h ≤ 1)
    (P : MvPolynomial (Fin m) (absVal (κ := κ)).integer) :
    absVal (evalInt (b + h) P - evalInt b P - ∑ j, evalInt b (pderiv j P) * h j) ≤
      vecAbs h ^ 2 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalInt]
  | add p q hp hq =>
    have e : evalInt (b + h) (p + q) - evalInt b (p + q) -
          ∑ j, evalInt b (pderiv j (p + q)) * h j =
        (evalInt (b + h) p - evalInt b p - ∑ j, evalInt b (pderiv j p) * h j) +
          (evalInt (b + h) q - evalInt b q - ∑ j, evalInt b (pderiv j q) * h j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [e]
    exact (absVal.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp =>
    have hD : ∑ j, evalInt b (pderiv j (p * X n)) * h j =
        (∑ j, evalInt b (pderiv j p) * h j) * b n + evalInt b p * h n := by
      have hj : ∀ j, evalInt b (pderiv j (p * X n)) * h j =
          evalInt b (pderiv j p) * h j * b n +
            (Pi.single n (evalInt b p * h n) : Fin m → HahnSeries ℝ κ) j := by
        intro j
        rw [pderiv_mul, pderiv_X]
        by_cases hjn : j = n
        · subst hjn
          simp [evalInt]
          ring
        · simp [evalInt, hjn]
          ring
      simp only [hj, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
    have e : evalInt (b + h) (p * X n) - evalInt b (p * X n) -
          ∑ j, evalInt b (pderiv j (p * X n)) * h j =
        (evalInt (b + h) p - evalInt b p - ∑ j, evalInt b (pderiv j p) * h j) * b n +
          ((evalInt (b + h) p - evalInt b p - ∑ j, evalInt b (pderiv j p) * h j) +
            ∑ j, evalInt b (pderiv j p) * h j) * h n := by
      rw [hD, map_mul, map_mul]
      simp only [evalInt, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Pi.add_apply]
      ring
    have hh2 : vecAbs h ^ 2 ≤ vecAbs h := pow_le_of_le_one zero_le hh two_ne_zero
    rw [e]
    refine (absVal.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul' hp ((absVal_le_vecAbs b n).trans hb)).trans_eq (mul_one _)
    · refine (mul_le_mul' ((absVal.map_add _ _).trans (max_le (hp.trans hh2)
        (absVal_linear_le hb h p))) (absVal_le_vecAbs h n)).trans_eq (sq _).symm

/-- A polynomial over `𝒪` is `1`-Lipschitz on `|x| ≤ 1`: `|P(b + h) - P(b)| ≤ |h|`. -/
theorem absVal_evalInt_sub_le {b h : Fin m → HahnSeries ℝ κ} (hb : vecAbs b ≤ 1)
    (hh : vecAbs h ≤ 1) (P : MvPolynomial (Fin m) (absVal (κ := κ)).integer) :
    absVal (evalInt (b + h) P - evalInt b P) ≤ vecAbs h := by
  have e : evalInt (b + h) P - evalInt b P =
      (evalInt (b + h) P - evalInt b P - ∑ j, evalInt b (pderiv j P) * h j) +
        ∑ j, evalInt b (pderiv j P) * h j := by ring
  rw [e]
  exact (absVal.map_add _ _).trans (max_le ((absVal_taylor_le hb hh P).trans
    (pow_le_of_le_one zero_le hh two_ne_zero)) (absVal_linear_le hb h P))

end Polynomial

section Sequences

/-- `c q^n` with `q < 1` eventually drops below any `x > 0`. -/
theorem exists_mul_pow_lt (c : ℝ≥0) {q x : ℝ≥0} (hq : q < 1) (hx : 0 < x) :
    ∃ n, c * q ^ n < x := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simpa using hx⟩
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hx (pos_iff_ne_zero.2 hc)) hq
  rw [lt_div_iff₀ (pos_iff_ne_zero.2 hc)] at hn
  exact ⟨n, by rwa [mul_comm]⟩

/-- A number bounded by `c q^n` for every `n`, with `q < 1`, is `0`. -/
theorem eq_zero_of_le_mul_pow {c q x : ℝ≥0} (hq : q < 1) (h : ∀ n, x ≤ c * q ^ n) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_mul_pow_lt c hq (pos_iff_ne_zero.2 hx)
  exact absurd hn (not_lt.2 (h n))

end Sequences

section Newton

variable {m : ℕ}

/-- The values `G(x) = (G_1(x), …, G_m(x))` of a system of polynomials over `𝒪`. -/
noncomputable def evalVec (G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer)
    (x : Fin m → HahnSeries ℝ κ) : Fin m → HahnSeries ℝ κ :=
  fun i => evalInt x (G i)

/-- The Jacobian matrix `(∂G_i/∂X_j)` of a system of polynomials. -/
noncomputable def jacobian (G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) (absVal (κ := κ)).integer) :=
  Matrix.of fun i j => pderiv j (G i)

/-- The Jacobian matrix `DG(x)` at a point `x ∈ Ω^m`. -/
noncomputable def jacAt (G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer)
    (x : Fin m → HahnSeries ℝ κ) : Matrix (Fin m) (Fin m) (HahnSeries ℝ κ) :=
  (jacobian G).map (evalInt x)

variable {G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer}

theorem absVal_jacAt_le_one {x : Fin m → HahnSeries ℝ κ} (hx : vecAbs x ≤ 1) (i j : Fin m) :
    absVal (jacAt G x i j) ≤ 1 :=
  absVal_evalInt_le_one hx _

theorem det_jacAt (x : Fin m → HahnSeries ℝ κ) :
    (jacAt G x).det = evalInt x (jacobian G).det :=
  ((evalInt x).map_det _).symm

/-- Taylor's formula for the system: `|G(b + h) - G(b) - DG(b) h| ≤ |h|^2` for `|b|, |h| ≤ 1`. -/
theorem vecAbs_taylor_le {b h : Fin m → HahnSeries ℝ κ} (hb : vecAbs b ≤ 1) (hh : vecAbs h ≤ 1) :
    vecAbs (evalVec G (b + h) - evalVec G b - jacAt G b *ᵥ h) ≤ vecAbs h ^ 2 :=
  vecAbs_le_iff.2 fun i => absVal_taylor_le hb hh (G i)

/-- `|J(b + h) - J(b)| ≤ |h|` for `|b|, |h| ≤ 1`. -/
theorem absVal_det_jacAt_sub_le {b h : Fin m → HahnSeries ℝ κ} (hb : vecAbs b ≤ 1)
    (hh : vecAbs h ≤ 1) : absVal ((jacAt G (b + h)).det - (jacAt G b).det) ≤ vecAbs h := by
  rw [det_jacAt, det_jacAt]
  exact absVal_evalInt_sub_le hb hh _

/-- One Newton step `b ↦ b - DG(b)^{-1} G(b)`, with `DG(b)^{-1} = J(b)^{-1} adj DG(b)`. -/
noncomputable def newtonStep (G : Fin m → MvPolynomial (Fin m) (absVal (κ := κ)).integer)
    (b : Fin m → HahnSeries ℝ κ) : Fin m → HahnSeries ℝ κ :=
  b - (jacAt G b).det⁻¹ • ((jacAt G b).adjugate *ᵥ evalVec G b)

theorem jacAt_mulVec_newtonStep_sub {b : Fin m → HahnSeries ℝ κ} (hb : (jacAt G b).det ≠ 0) :
    jacAt G b *ᵥ (newtonStep G b - b) = -evalVec G b := by
  rw [newtonStep, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, inv_mul_cancel₀ hb, one_smul]

/-- One Newton step from `b` with `|b| ≤ 1`, `|J(b)| = δ` and `|G(b)| ≤ η < δ^2` moves by `h` with `δ |h| ≤ η`, stays in `|x| ≤ 1`, keeps `|J| = δ`, and lands at a point with `|G| ≤ |h|^2`. -/
theorem newtonStep_spec {b : Fin m → HahnSeries ℝ κ} {δ η : ℝ≥0} (hb : vecAbs b ≤ 1)
    (hJ : absVal (jacAt G b).det = δ) (hδ : 0 < δ) (hG : vecAbs (evalVec G b) ≤ η)
    (hη : η < δ ^ 2) :
    δ * vecAbs (newtonStep G b - b) ≤ η ∧ vecAbs (newtonStep G b) ≤ 1 ∧
      absVal (jacAt G (newtonStep G b)).det = δ ∧
      vecAbs (evalVec G (newtonStep G b)) ≤ vecAbs (newtonStep G b - b) ^ 2 := by
  have hdet : (jacAt G b).det ≠ 0 := by
    rw [← absVal.ne_zero_iff, hJ]
    exact hδ.ne'
  have hlin := jacAt_mulVec_newtonStep_sub hdet
  set h := newtonStep G b - b with h_def
  have hb' : newtonStep G b = b + h := by rw [h_def, add_sub_cancel]
  have h1 : δ * vecAbs h ≤ η := by
    have := absVal_det_mul_vecAbs_le (absVal_jacAt_le_one (G := G) hb) h
    rw [hJ, hlin, vecAbs_neg] at this
    exact this.trans hG
  have hδ1 : δ ≤ 1 := hJ ▸ absVal_det_le_one (absVal_jacAt_le_one (G := G) hb)
  have hhδ : vecAbs h < δ :=
    lt_of_mul_lt_mul_left (h1.trans_lt (hη.trans_eq (sq δ))) zero_le
  have hh1 : vecAbs h ≤ 1 := hhδ.le.trans hδ1
  have hbh : vecAbs (b + h) ≤ 1 := vecAbs_add_le.trans (max_le hb hh1)
  refine ⟨h1, hb' ▸ hbh, ?_, ?_⟩
  · rw [hb', ← hJ]
    exact absVal.map_eq_of_sub_lt
      ((absVal_det_jacAt_sub_le hb hh1).trans_lt (hhδ.trans_eq hJ.symm))
  · have e : evalVec G (b + h) = evalVec G (b + h) - evalVec G b - jacAt G b *ᵥ h := by
      rw [hlin, sub_neg_eq_add, sub_add_cancel]
    rw [hb', e]
    exact vecAbs_taylor_le hb hh1

/-- **Proposition 14.1.4 (H6)**, existence. If `|a| ≤ 1` and `ε = |G(a)| < |J(a)|^2`, then the Newton iterates from `a` converge to a common zero `θ` of the `G_i` with `|J(a)| |θ - a| ≤ ε`. -/
theorem exists_newton {a : Fin m → HahnSeries ℝ κ} (ha : vecAbs a ≤ 1)
    (hε : vecAbs (evalVec G a) < absVal (jacAt G a).det ^ 2) :
    ∃ θ, evalVec G θ = 0 ∧ absVal (jacAt G a).det * vecAbs (θ - a) ≤ vecAbs (evalVec G a) := by
  set δ := absVal (jacAt G a).det with hδ_def
  set ε := vecAbs (evalVec G a) with hε_def
  have hδ : 0 < δ := by
    rw [pos_iff_ne_zero]
    rintro h0
    rw [h0] at hε
    simp at hε
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ 2
  set q := ε / δ ^ 2 with hq_def
  have hq : q < 1 := (div_lt_one hδ2).2 hε
  have hqδ : q * δ ^ 2 = ε := div_mul_cancel₀ _ hδ2.ne'
  have hqn : ∀ n, q ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hq.le
  have hη : ∀ n, ε * q ^ n < δ ^ 2 := fun n =>
    (mul_le_of_le_one_right zero_le (hqn n)).trans_lt hε
  set x : ℕ → Fin m → HahnSeries ℝ κ := fun n => (newtonStep G)^[n] a with hx_def
  have hxs : ∀ n, x (n + 1) = newtonStep G (x n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hinv : ∀ n, vecAbs (x n) ≤ 1 ∧ absVal (jacAt G (x n)).det = δ ∧
      vecAbs (evalVec G (x n)) ≤ ε * q ^ n := by
    intro n
    induction n with
    | zero => exact ⟨ha, rfl, by rw [pow_zero, mul_one]; exact le_rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := newtonStep_spec ih.1 ih.2.1 hδ ih.2.2 (hη n)
      rw [hxs]
      refine ⟨h2, h3, h4.trans (le_of_mul_le_mul_left ?_ hδ2)⟩
      calc δ ^ 2 * vecAbs (newtonStep G (x n) - x n) ^ 2
          = (δ * vecAbs (newtonStep G (x n) - x n)) ^ 2 := by ring
        _ ≤ (ε * q ^ n) ^ 2 := pow_le_pow_left₀ zero_le h1 2
        _ ≤ ε * q ^ n * ε := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right zero_le (hqn n)) zero_le
        _ = δ ^ 2 * (ε * q ^ (n + 1)) := by
          rw [← hqδ]
          ring
  have hstep : ∀ n, vecAbs (x (n + 1) - x n) ≤ ε / δ * q ^ n := by
    intro n
    obtain ⟨h1, -⟩ := newtonStep_spec (hinv n).1 (hinv n).2.1 hδ (hinv n).2.2 (hη n)
    rw [hxs, div_mul_eq_mul_div, le_div_iff₀ hδ, mul_comm]
    exact h1
  have hanti : Antitone fun n => ε / δ * q ^ n := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le hij) zero_le
  choose θ hθ using fun j : Fin m => exists_limit_of_absVal_sub_le (x := fun n => x n j) hanti
    (fun c hc => exists_mul_pow_lt _ hq hc)
    (fun n => (absVal_le_vecAbs (x (n + 1) - x n) j).trans (hstep n))
  have hθn : ∀ n, vecAbs (θ - x n) ≤ ε / δ * q ^ n := fun n => vecAbs_le_iff.2 fun j => hθ j n
  have hbound : δ * vecAbs (θ - a) ≤ ε := by
    have h0 := hθn 0
    rw [pow_zero, mul_one, le_div_iff₀ hδ, mul_comm] at h0
    exact h0
  have hθa : vecAbs (θ - a) < δ :=
    lt_of_mul_lt_mul_left (hbound.trans_lt (hε.trans_eq (sq δ))) zero_le
  have hδ1 : δ ≤ 1 := absVal_det_le_one (absVal_jacAt_le_one (G := G) ha)
  have hθ1 : vecAbs θ ≤ 1 := (vecAbs_le_max_sub θ a).trans (max_le (hθa.le.trans hδ1) ha)
  refine ⟨θ, funext fun i => absVal.zero_iff.1
    (eq_zero_of_le_mul_pow (c := max (ε / δ) ε) hq fun n => ?_), hbound⟩
  have hd := absVal_evalInt_sub_le (hinv n).1
    ((vecAbs_sub_le_max θ (x n)).trans (max_le hθ1 (hinv n).1)) (G i)
  rw [add_sub_cancel] at hd
  change absVal (evalInt θ (G i)) ≤ _
  rw [← sub_add_cancel (evalInt θ (G i)) (evalInt (x n) (G i))]
  exact (absVal.map_add _ _).trans (max_le
    (hd.trans ((hθn n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)))
    (((absVal_le_vecAbs _ i).trans (hinv n).2.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)))

/-- **Proposition 14.1.4 (H6)**, uniqueness. If `|a| ≤ 1`, two common zeros `θ`, `θ'` of the `G_i` with `|θ - a|, |θ' - a| < |J(a)|` are equal. -/
theorem newton_unique {a θ θ' : Fin m → HahnSeries ℝ κ} (ha : vecAbs a ≤ 1)
    (hθ : evalVec G θ = 0) (hθ' : evalVec G θ' = 0)
    (hθa : vecAbs (θ - a) < absVal (jacAt G a).det)
    (hθ'a : vecAbs (θ' - a) < absVal (jacAt G a).det) : θ = θ' := by
  have hδ1 : absVal (jacAt G a).det ≤ 1 := absVal_det_le_one (absVal_jacAt_le_one (G := G) ha)
  have hθ1 : vecAbs θ ≤ 1 := (vecAbs_le_max_sub θ a).trans (max_le (hθa.le.trans hδ1) ha)
  have hJ : absVal (jacAt G θ).det = absVal (jacAt G a).det := by
    have := absVal_det_jacAt_sub_le (G := G) ha (hθa.le.trans hδ1)
    rw [add_sub_cancel] at this
    exact absVal.map_eq_of_sub_lt (this.trans_lt hθa)
  have hh : vecAbs (θ' - θ) < absVal (jacAt G a).det := by
    refine (vecAbs_sub_le (v := a)).trans_lt (max_lt hθ'a ?_)
    rwa [← neg_sub, vecAbs_neg]
  have hh1 : vecAbs (θ' - θ) ≤ 1 := hh.le.trans hδ1
  have ht := vecAbs_taylor_le (G := G) hθ1 hh1
  rw [add_sub_cancel, hθ', hθ, sub_self, zero_sub, vecAbs_neg] at ht
  have hl := absVal_det_mul_vecAbs_le (absVal_jacAt_le_one (G := G) hθ1) (θ' - θ)
  rw [hJ] at hl
  have h0 : vecAbs (θ' - θ) = 0 := by
    by_contra h0
    have := mul_lt_mul_of_pos_right hh (pos_iff_ne_zero.2 h0)
    rw [← sq] at this
    exact absurd this (not_lt.2 (hl.trans ht))
  rw [vecAbs_eq_zero_iff, sub_eq_zero] at h0
  exact h0.symm

/-- **Proposition 14.1.4 (H6)**. If `|a| ≤ 1` and `|G(a)| < |J(a)|^2`, there is exactly one `θ ∈ Ω^m` with `G(θ) = 0` and `|θ - a| < |J(a)|`. -/
theorem existsUnique_newton {a : Fin m → HahnSeries ℝ κ} (ha : vecAbs a ≤ 1)
    (hε : vecAbs (evalVec G a) < absVal (jacAt G a).det ^ 2) :
    ∃! θ, evalVec G θ = 0 ∧ vecAbs (θ - a) < absVal (jacAt G a).det := by
  obtain ⟨θ, hθ, hb⟩ := exists_newton ha hε
  have hθa := lt_of_mul_lt_mul_left (hb.trans_lt (hε.trans_eq (sq _))) zero_le
  exact ⟨θ, ⟨hθ, hθa⟩, fun θ' h' => (newton_unique ha hθ h'.1 hθa h'.2).symm⟩

end Newton

end Singularity.Monomialization
