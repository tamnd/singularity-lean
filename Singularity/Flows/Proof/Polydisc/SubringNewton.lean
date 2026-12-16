/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation

/-!
# Newton's method in a closed subring

This file is a step of the successive approximation (O') of the plan for Statement F (issue #1434), in the subsection "The descent on levels" of Section 19.3. Let `(P, w)` be a spherically complete valued field, `S ⊆ P` a closed subring and `β = (β_1, ..., β_j)` a family of series in `j` variables with coefficients in `S`, bounded by `B ≥ 1`, whose Jacobian determinant has constant absolute value `J` on the closed unit polydisc and a constant term with inverse in `S`. If a point `x` of `S^j` in the polydisc of radius `ρ < 1` is an approximate solution of `β(x) = y` with `y ∈ S^j`, then Newton's method converges inside `S^j` to an exact solution `z` close to `x`. No condition on `β` is needed beyond the bound on its coefficients and the constant norm of its Jacobian, so the step applies in every characteristic.

All the absolute values of points are coordinatewise: a point `z` lies in the polydisc of radius `ρ` when `w(z_m) ≤ ρ` for every `m`.

## Main results

* `Singularity.Polydisc.valueAt_mem`: the value of a bounded series with coefficients in a closed subring `S` at a point of `S^j` in the open unit polydisc lies in `S`.
* `Singularity.Polydisc.inv_mem_of_valuation_sub_lt`: if `c⁻¹ ∈ S` and `a ∈ S` is closer to `c` than `|c|`, then `a⁻¹ ∈ S`.
* `Singularity.Polydisc.valueAt_jacobian`: the value of the Jacobian determinant is the determinant of the values of the partial derivatives.
* `Singularity.Polydisc.valuation_valueAt_jacobian`: when the Jacobian has constant absolute value, so do these determinants.
* `Singularity.Polydisc.valuation_taylor_le`: the Taylor remainder of order `2`, `|f(x + h) - f(x) - ∑_l h_l ∂_l f(x)| ≤ B |h|^2`.
* `Singularity.Polydisc.valuation_valueAt_add_sub_le`: the Lipschitz bound `|f(x + h) - f(x)| ≤ B |h|` for `|h| ≤ 1`.
* `Singularity.Polydisc.exists_root_of_subring_newton`: Newton's method in a closed subring.

## Proof

The value of `f` at `x` is the limit of the finite partial sums of `∑_u a_u x^u`, which lie in `S`. The determinant of the values of the partial derivatives is the image of the Jacobian under the ring map of values on bounded series (`Singularity.Polydisc.valueRingHom`), and its distance to the constant term `D_0` of the Jacobian is at most `|D_0| r < |D_0|` at a point of the polydisc of radius `r < 1`. So it has absolute value `J = |D_0|`, and it is `D_0 (1 - g)` with `g ∈ S` and `|g| < 1`, whose inverse `D_0⁻¹ ∑_n g^n` lies in `S`, since `S` is closed. The inverse of the matrix `A` of the values of the partial derivatives is `det(A)⁻¹ adj(A)`, with entries in `S` of absolute value at most `B^j / J ≤ L`.

For the Taylor remainder, write `Q_u(x, h) = (x + h)^u - x^u - ∑_l h_l u_l x^(u - e_l)`. Then `Q_(u + e_i) = x_i Q_u + h_i ((x + h)^u - x^u)`, and induction on `u` gives `|(x + h)^u - x^u| ≤ |h|` and `|Q_u| ≤ |h|^2` on the closed unit polydisc. The remainder is the sum of the terms `a_u Q_u(x, h)`.

The Newton step `z ↦ z - A(z)⁻¹ (β(z) - y)` moves by at most `L r` when the residual is at most `r`, stays in `S^j`, and leaves the residual `B (L r)^2 ≤ r / 2` when `2 B L^2 r ≤ 1`. The steps are bounded by `L ε 2^(-k)`, so the points of the sequence lie in nested balls whose common point, given by spherical completeness, lies in `S^j` because `S` is closed, and is a root because the residuals tend to `0` and `β` is Lipschitz with constant `B` on the open unit polydisc.

## Characteristic `p`

Nothing changes in characteristic `p`. The polynomials `Q_u` have integer coefficients, every term has degree at least `2` in `h`, and integers have absolute value at most `1`, so the bound `|Q_u| ≤ |h|^2` holds over every valued field. In characteristic `p` some first order terms vanish, as in `(x + h)^p - x^p = h^p`, but the bound is only an upper bound. The partial derivatives may also vanish identically, as for `X^p`, which is why the Jacobian is assumed to have constant absolute value: for `β = (X_1^p)` the Jacobian is `0` and the hypothesis fails, while for `β = (X_1 + X_2^p, X_2)` the Jacobian is the constant `1` and the step applies.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Helpers

variable {P ι κ : Type*} [Field P] {w : Valuation P ℝ≥0}

private theorem valuation_natCast_le_one_aux (n : ℕ) : w (n : P) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w.map_add _ _).trans (max_le ih w.map_one.le)

private theorem hasValuedSum_finset_sum (s : Finset κ) {g : κ → ι → P} {y : κ → P}
    (h : ∀ k ∈ s, HasValuedSum w (g k) (y k)) :
    HasValuedSum w (fun i => ∑ k ∈ s, g k i) (∑ k ∈ s, y k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasValuedSum_of_support_subset (w := w) (g := fun _ : ι => (0 : P)) ∅
      fun _ _ => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr fun i => by
        rw [Finset.sum_insert ha]

/-- For every `C` and every `e > 0`, some `C 2^(-k)` is below `e`. -/
private theorem exists_mul_inv_two_pow_lt (C : ℝ≥0) {e : ℝ≥0} (he : 0 < e) :
    ∃ k : ℕ, C * 2⁻¹ ^ k < e := by
  by_cases hC : C = 0
  · exact ⟨0, by simp [hC, he]⟩
  have hC' : 0 < C := pos_iff_ne_zero.2 hC
  obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos he hC')
    (inv_lt_one_of_one_lt₀ one_lt_two)
  refine ⟨k, ?_⟩
  calc C * 2⁻¹ ^ k < C * (e / C) := mul_lt_mul_of_pos_left hk hC'
    _ = e := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC'.ne']

/-- An element with `w(a) ≤ C 2^(-k)` for every `k` is `0`. -/
private theorem eq_zero_of_le_mul_inv_two_pow {a : P} {C : ℝ≥0} (h : ∀ k : ℕ, w a ≤ C * 2⁻¹ ^ k) :
    a = 0 := by
  by_contra ha
  obtain ⟨k, hk⟩ := exists_mul_inv_two_pow_lt C (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha))
  exact absurd ((h k).trans_lt hk) (lt_irrefl _)

/-- The absolute value of a determinant whose entries are at most `C` is at most `C^n`. -/
private theorem valuation_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n P)
    {C : ℝ≥0} (hM : ∀ a b, w (M a b) ≤ C) : w M.det ≤ C ^ Fintype.card n := by
  have hs : ∀ (s : ℤˣ) (x : P), w (s • x) = w x := fun s x => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, Valuation.map_neg]
  rw [Matrix.det_apply]
  refine w.map_sum_le fun σ _ => ?_
  rw [hs, map_prod]
  calc ∏ i, w (M (σ i) i) ≤ ∏ _i : n, C := Finset.prod_le_prod fun i _ => hM _ _
    _ = C ^ Fintype.card n := by rw [Finset.prod_const, Finset.card_univ]

end Helpers

section Values

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A value of a series with coefficients at most `B` at a point of the closed unit polydisc is at
most `B`. -/
theorem HasValueAt.valuation_le_of_coeff_le {f : MvPowerSeries σ P} {B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) {y : P}
    (h : HasValueAt w z f y) : w y ≤ B :=
  (hasValueAt_iff_hasValuedSum.1 h).valuation_le fun u => by
    have hm := valuation_pointMonomial_le hz u
    rw [one_pow] at hm
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hm).trans (hf u)

variable [Fintype σ]

/-- A series with bounded coefficients has its value `valueAt` at every point of the open unit
polydisc. -/
theorem hasValueAt_valueAt (hsc : IsSphericallyComplete w) {f : MvPowerSeries σ P} {B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    HasValueAt w z f (valueAt w z f) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc (isUnitBounded_of_le hf) hz
  rwa [hy.valueAt_eq]

/-- **Values in a closed subring.** The value of a bounded series with coefficients in a closed
subring `S` at a point of `S^σ` in the open unit polydisc lies in `S`. -/
theorem valueAt_mem (hsc : IsSphericallyComplete w) {S : Subring P}
    (hS : IsValuedClosed w (S : Set P)) {f : MvPowerSeries σ P} (hfS : ∀ u, coeff u f ∈ S)
    (hf : IsUnitBounded w f) {z : σ → P} (hzS : ∀ i, z i ∈ S) (hz : InOpenUnitPolydisc w z) :
    valueAt w z f ∈ S := by
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf hz
  rw [hy.valueAt_eq]
  refine hS fun ε hε => ?_
  obtain ⟨T, hT⟩ := hy ε hε
  refine ⟨_, S.sum_mem fun u _ => S.mul_mem (hfS u) ?_, hT T subset_rfl⟩
  rw [Finsupp.prod]
  exact S.prod_mem fun i _ => S.pow_mem (hzS i) _

end Values

section Inverse

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **Inverses in a closed subring.** If `c⁻¹ ∈ S`, `a ∈ S` and `|a - c| < |c|`, then `a⁻¹ ∈ S`:
`a = c (1 - g)` with `g ∈ S`, `|g| < 1`, and `(1 - g)⁻¹ = ∑_n g^n` is a limit of elements of
`S`. -/
theorem inv_mem_of_valuation_sub_lt {S : Subring P} (hS : IsValuedClosed w (S : Set P))
    {a c : P} (ha : a ∈ S) (hc : c⁻¹ ∈ S) (h : w (a - c) < w c) : a⁻¹ ∈ S := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h
  have hwc : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
  set g := 1 - a * c⁻¹ with hg_def
  have hgS : g ∈ S := S.sub_mem S.one_mem (S.mul_mem ha hc)
  have hg : w g < 1 := by
    have e : g = (c - a) * c⁻¹ := by
      rw [hg_def, sub_mul, mul_inv_cancel₀ hc0]
    rw [e, map_mul, map_inv₀, Valuation.map_sub_swap, ← div_eq_mul_inv]
    exact (div_lt_one hwc).2 h
  have hg1 : w (1 - g) = 1 := Valuation.map_one_sub_of_lt w hg
  have hg10 : 1 - g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hg1
    exact zero_ne_one hg1
  have key : (1 - g)⁻¹ ∈ S := by
    refine hS fun ε hε => ?_
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hg
    refine ⟨∑ i ∈ Finset.range N, g ^ i, S.sum_mem fun i _ => S.pow_mem hgS i, ?_⟩
    have e : (1 - g)⁻¹ - ∑ i ∈ Finset.range N, g ^ i = g ^ N * (1 - g)⁻¹ := by
      calc (1 - g)⁻¹ - ∑ i ∈ Finset.range N, g ^ i =
          (1 - g)⁻¹ * (1 - (1 - g) * ∑ i ∈ Finset.range N, g ^ i) := by
            rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hg10, one_mul]
        _ = g ^ N * (1 - g)⁻¹ := by
            rw [mul_neg_geom_sum]
            ring
    rw [e, map_mul, map_inv₀, hg1, inv_one, mul_one, map_pow]
    exact hN
  have e : a⁻¹ = c⁻¹ * (1 - g)⁻¹ := by
    rw [hg_def, sub_sub_cancel, mul_inv, inv_inv, mul_comm, mul_assoc, mul_inv_cancel₀ hc0,
      mul_one]
  rw [e]
  exact S.mul_mem hc key

end Inverse

section Jacobian

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The coefficients of a partial derivative are at most the bound of the coefficients. -/
theorem valuation_coeff_pderiv_le {f : MvPowerSeries (Fin j) P} {B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) (l : Fin j) (u : Fin j →₀ ℕ) : w (coeff u (pderiv l f)) ≤ B := by
  have h1 := valuation_natCast_le_one_aux (w := w) (u l + 1)
  rw [Nat.cast_succ] at h1
  rw [coeff_pderiv, map_mul]
  exact (mul_le_of_le_one_right zero_le h1).trans (hf _)

/-- The coefficients of a partial derivative lie in every subring containing the coefficients. -/
theorem coeff_pderiv_mem {S : Subring P} {f : MvPowerSeries (Fin j) P} (hf : ∀ u, coeff u f ∈ S)
    (l : Fin j) (u : Fin j →₀ ℕ) : coeff u (pderiv l f) ∈ S := by
  rw [coeff_pderiv]
  exact S.mul_mem (hf _) (S.add_mem (natCast_mem S _) S.one_mem)

/-- The series bounded on the closed unit polydisc, a subring. -/
private def boundedSubring (w : Valuation P ℝ≥0) : Subring (MvPowerSeries (Fin j) P) :=
  gaussBounded (seminormOfValuation w (RingHom.id P)) (isNonarchimedean_seminormOfValuation w) 1
    fun _ => one_pos

/-- **Values of the Jacobian.** At a point of the open unit polydisc, the value of the Jacobian
determinant of a family with bounded coefficients is the determinant of the values of the
partial derivatives. -/
theorem valueAt_jacobian (hsc : IsSphericallyComplete w) {β : Fin j → MvPowerSeries (Fin j) P}
    {B : ℝ≥0} (hB : ∀ m u, w (coeff u (β m)) ≤ B) {z : Fin j → P}
    (hz : InOpenUnitPolydisc w z) :
    valueAt w z (jacobian β) = (Matrix.of fun a b => valueAt w z (pderiv b (β a))).det := by
  let R : Subring (MvPowerSeries (Fin j) P) := boundedSubring w
  let M : Matrix (Fin j) (Fin j) R := Matrix.of fun a b =>
    ⟨pderiv b (β a), isUnitBounded_of_le (valuation_coeff_pderiv_le (hB a) b)⟩
  have hT : ∀ b : R, IsUnitBounded w (R.subtype b) := fun b => b.2
  have h1 : jacobian β = R.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Matrix.of fun a b => valueAt w z (pderiv b (β a))) =
      (valueRingHom hsc R.subtype hT hz).mapMatrix M := by
    ext a b
    rfl
  rw [h2, ← RingHom.map_det, h1]
  rfl

/-- **Constant norm of the Jacobian.** When the Jacobian determinant has constant absolute value
on the closed unit polydisc, its value at a point of the open unit polydisc is closer to its
constant term than the absolute value of the constant term, and so has the same absolute
value. -/
theorem valuation_valueAt_jacobian_sub_lt (hsc : IsSphericallyComplete w)
    {β : Fin j → MvPowerSeries (Fin j) P} (hJ : HasConstantNorm w (jacobian β)) {z : Fin j → P}
    (hz : InOpenUnitPolydisc w z) :
    w (valueAt w z (jacobian β) - constantCoeff (jacobian β)) <
      w (constantCoeff (jacobian β)) := by
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  have hy := hasValueAt_valueAt hsc hJ.2 hz
  have hpos : 0 < w (constantCoeff (jacobian β)) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1)
  exact (hy.valuation_sub_constantCoeff_le hJ.2 hr.le hzr).trans_lt
    (mul_lt_of_lt_one_right hpos hr)

/-- When the Jacobian determinant has constant absolute value `J`, the determinant of the values
of the partial derivatives at a point of the open unit polydisc has absolute value `J`. -/
theorem valuation_valueAt_jacobian (hsc : IsSphericallyComplete w)
    {β : Fin j → MvPowerSeries (Fin j) P} {B : ℝ≥0} (hB : ∀ m u, w (coeff u (β m)) ≤ B)
    (hJ : HasConstantNorm w (jacobian β)) {z : Fin j → P} (hz : InOpenUnitPolydisc w z) :
    w (Matrix.of fun a b => valueAt w z (pderiv b (β a))).det =
      w (constantCoeff (jacobian β)) := by
  rw [← valueAt_jacobian hsc hB hz]
  exact Valuation.map_eq_of_sub_lt w (valuation_valueAt_jacobian_sub_lt hsc hJ hz)

end Jacobian

section Taylor

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The first order term `∑_l h_l u_l x^(u - e_l)` of the monomial `X^u` at `x` in the direction
`h`. -/
private def firstOrder (x h : Fin j → P) (u : Fin j →₀ ℕ) : P :=
  ∑ l, h l * ((u l : P) * pointMonomial x (u - Finsupp.single l 1))

private theorem pointMonomial_single (x : Fin j → P) (i : Fin j) :
    pointMonomial x (Finsupp.single i 1) = x i := by
  rw [pointMonomial, Finsupp.prod_single_index (by simp), pow_one]

private theorem firstOrder_add_single (x h : Fin j → P) (u : Fin j →₀ ℕ) (i : Fin j) :
    firstOrder x h (u + Finsupp.single i 1) =
      x i * firstOrder x h u + h i * pointMonomial x u := by
  have hsplit : ∀ l, (((u + Finsupp.single i 1 : Fin j →₀ ℕ) l : ℕ) : P) *
      pointMonomial x (u + Finsupp.single i 1 - Finsupp.single l 1) =
        x i * ((u l : P) * pointMonomial x (u - Finsupp.single l 1)) +
          if l = i then pointMonomial x u else 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right, Nat.cast_add,
        Nat.cast_one]
      simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos (u l) with h0 | hpos
      · rw [h0]
        simp
      · have hle : Finsupp.single l 1 ≤ u := Finsupp.single_le_iff.2 hpos
        have e : pointMonomial x u =
            pointMonomial x (u - Finsupp.single l 1) * x l := by
          rw [← pointMonomial_single x l, ← pointMonomial_add, tsub_add_cancel_of_le hle]
        rw [e]
        ring
    · have hil : (Finsupp.single i 1 : Fin j →₀ ℕ) l = 0 := Finsupp.single_eq_of_ne' (Ne.symm hl)
      rw [Finsupp.add_apply, hil, add_zero]
      simp only [hl, ↓reduceIte, add_zero]
      rcases Nat.eq_zero_or_pos (u l) with h0 | hpos
      · rw [h0]
        simp
      · have hle : Finsupp.single l 1 ≤ u := Finsupp.single_le_iff.2 hpos
        rw [← tsub_add_eq_add_tsub hle, pointMonomial_add, pointMonomial_single]
        ring
  unfold firstOrder
  calc ∑ l, h l * ((((u + Finsupp.single i 1 : Fin j →₀ ℕ) l : ℕ) : P) *
        pointMonomial x (u + Finsupp.single i 1 - Finsupp.single l 1)) =
      ∑ l, (x i * (h l * ((u l : P) * pointMonomial x (u - Finsupp.single l 1))) +
        if l = i then h l * pointMonomial x u else 0) :=
        Finset.sum_congr rfl fun l _ => by
          rw [hsplit l]
          split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]

/-- **Monomial Taylor bounds.** On the closed unit polydisc, with `|h_i| ≤ η`, the monomial `X^u`
satisfies `|(x + h)^u - x^u| ≤ η`, `|∑_l h_l u_l x^(u - e_l)| ≤ η` and
`|(x + h)^u - x^u - ∑_l h_l u_l x^(u - e_l)| ≤ η^2`. -/
private theorem monomial_taylor {x h : Fin j → P} {η : ℝ≥0} (hx : ∀ i, w (x i) ≤ 1)
    (hxh : ∀ i, w (x i + h i) ≤ 1) (hh : ∀ i, w (h i) ≤ η) (u : Fin j →₀ ℕ) :
    w (pointMonomial (x + h) u - pointMonomial x u) ≤ η ∧ w (firstOrder x h u) ≤ η ∧
      w (pointMonomial (x + h) u - pointMonomial x u - firstOrder x h u) ≤ η ^ 2 := by
  have hB1 : ∀ v, w (pointMonomial x v) ≤ 1 := fun v => by
    simpa using valuation_pointMonomial_le hx v
  suffices H : ∀ n, ∀ u : Fin j →₀ ℕ, u.degree = n →
      w (pointMonomial (x + h) u - pointMonomial x u) ≤ η ∧ w (firstOrder x h u) ≤ η ∧
        w (pointMonomial (x + h) u - pointMonomial x u - firstOrder x h u) ≤ η ^ 2 from
    H _ u rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    rw [(Finsupp.degree_eq_zero_iff u).1 hu]
    have h0 : firstOrder x h (0 : Fin j →₀ ℕ) = 0 := by simp [firstOrder]
    simp [h0, pointMonomial]
  | succ n ih =>
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hu0
    have hle : Finsupp.single i 1 ≤ u :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (by simpa using hi))
    set v := u - Finsupp.single i 1 with hv
    have huv : u = v + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hvdeg : v.degree = n := by
      have : u.degree = (v + Finsupp.single i 1).degree := by rw [← huv]
      rw [map_add, Finsupp.degree_single, hu] at this
      omega
    obtain ⟨h1, h2, h3⟩ := ih v hvdeg
    set A := pointMonomial (x + h) v
    set B := pointMonomial x v
    set D := firstOrder x h v
    have eA : pointMonomial (x + h) u = A * (x i + h i) := by
      rw [huv, pointMonomial_add, pointMonomial_single, Pi.add_apply]
    have eB : pointMonomial x u = B * x i := by
      rw [huv, pointMonomial_add, pointMonomial_single]
    have eD : firstOrder x h u = x i * D + h i * B := by
      rw [huv, firstOrder_add_single]
    have hBv : w B ≤ 1 := hB1 v
    rw [eA, eB, eD]
    refine ⟨?_, ?_, ?_⟩
    · have e : A * (x i + h i) - B * x i = (A - B) * (x i + h i) + B * h i := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' h1 (hxh i)
      · simpa using mul_le_mul' hBv (hh i)
    · refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' (hx i) h2
      · simpa using mul_le_mul' (hh i) hBv
    · have e : A * (x i + h i) - B * x i - (x i * D + h i * B) =
          x i * (A - B - D) + h i * (A - B) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · simpa using mul_le_mul' (hx i) h3
      · simpa [sq] using mul_le_mul' (hh i) h1

/-- The value of a partial derivative is the sum of the terms `a_u u_l x^(u - e_l)`. -/
private theorem hasValuedSum_pderiv (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries (Fin j) P} {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B) {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) (l : Fin j) :
    HasValuedSum w (fun u => coeff u f * ((u l : P) * pointMonomial x (u - Finsupp.single l 1)))
      (valueAt w x (pderiv l f)) := by
  have hd := hasValueAt_iff_hasValuedSum.1
    (hasValueAt_valueAt hsc (valuation_coeff_pderiv_le hf l) hx)
  refine HasValuedSum.of_comp (e := fun v => v + Finsupp.single l 1) (add_left_injective _)
    (fun u hu => ?_) (hd.congr fun v => ?_)
  · have hul : u l = 0 := by
      by_contra h0
      exact hu ⟨u - Finsupp.single l 1,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))⟩
    simp [hul]
  · simp only [Function.comp_apply, coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_same,
      add_tsub_cancel_right, Nat.cast_add, Nat.cast_one]
    ring

/-- **The Taylor remainder of order `2`.** For a series `f` with coefficients at most `B` and
points `x` and `x + h` of the open unit polydisc with `|h_i| ≤ η`,
`|f(x + h) - f(x) - ∑_l h_l ∂_l f(x)| ≤ B η^2`. This holds in every characteristic. -/
theorem valuation_taylor_le (hsc : IsSphericallyComplete w) {f : MvPowerSeries (Fin j) P}
    {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B) {x h : Fin j → P} (hx : InOpenUnitPolydisc w x)
    (hxh : InOpenUnitPolydisc w (x + h)) {η : ℝ≥0} (hh : ∀ i, w (h i) ≤ η) :
    w (valueAt w (x + h) f - valueAt w x f - ∑ l, h l * valueAt w x (pderiv l f)) ≤
      B * η ^ 2 := by
  have s1 := hasValueAt_iff_hasValuedSum.1 (hasValueAt_valueAt hsc hf hxh)
  have s2 := hasValueAt_iff_hasValuedSum.1 (hasValueAt_valueAt hsc hf hx)
  have s3 := hasValuedSum_finset_sum (w := w) Finset.univ fun l _ =>
    (hasValuedSum_pderiv hsc hf hx l).mul_left (h l)
  refine ((s1.sub s2).sub s3).valuation_le fun u => ?_
  have e : coeff u f * pointMonomial (x + h) u - coeff u f * pointMonomial x u -
      ∑ l, h l * (coeff u f * ((u l : P) * pointMonomial x (u - Finsupp.single l 1))) =
        coeff u f * (pointMonomial (x + h) u - pointMonomial x u - firstOrder x h u) := by
    rw [mul_sub, mul_sub, firstOrder, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e, map_mul]
  exact mul_le_mul' (hf u) (monomial_taylor (fun i => (hx i).le) (fun i => (hxh i).le) hh u).2.2

/-- The value of a partial derivative of a series with coefficients at most `B` at a point of
the open unit polydisc is at most `B`. -/
theorem valuation_valueAt_pderiv_le (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries (Fin j) P} {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B) {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) (l : Fin j) : w (valueAt w x (pderiv l f)) ≤ B :=
  (hasValueAt_valueAt hsc (valuation_coeff_pderiv_le hf l) hx).valuation_le_of_coeff_le
    (valuation_coeff_pderiv_le hf l) fun i => (hx i).le

/-- **Lipschitz bound.** For points `x` and `x + h` of the open unit polydisc with
`|h_i| ≤ η ≤ 1`, `|f(x + h) - f(x)| ≤ B η`. -/
theorem valuation_valueAt_add_sub_le (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries (Fin j) P} {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B) {x h : Fin j → P}
    (hx : InOpenUnitPolydisc w x) (hxh : InOpenUnitPolydisc w (x + h)) {η : ℝ≥0}
    (hh : ∀ i, w (h i) ≤ η) (hη : η ≤ 1) : w (valueAt w (x + h) f - valueAt w x f) ≤ B * η := by
  have e : valueAt w (x + h) f - valueAt w x f =
      (valueAt w (x + h) f - valueAt w x f - ∑ l, h l * valueAt w x (pderiv l f)) +
        ∑ l, h l * valueAt w x (pderiv l f) := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · refine (valuation_taylor_le hsc hf hx hxh hh).trans ?_
    exact mul_le_mul_right (by simpa [sq] using mul_le_mul' hη (le_refl η)) B
  · refine w.map_sum_le fun l _ => ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul' (valuation_valueAt_pderiv_le hsc hf hx l) (hh l)

end Taylor

section Newton

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The residual `β(z) - y`. -/
private def residual (w : Valuation P ℝ≥0) (β : Fin j → MvPowerSeries (Fin j) P) (y z : Fin j → P) :
    Fin j → P :=
  fun m => valueAt w z (β m) - y m

/-- The Newton step `z ↦ z - A(z)⁻¹ (β(z) - y)`, with `A(z)` the matrix of the values of the
partial derivatives. -/
private def newtonStep (w : Valuation P ℝ≥0) (β : Fin j → MvPowerSeries (Fin j) P)
    (y z : Fin j → P) : Fin j → P :=
  z + -Matrix.mulVec (Matrix.of fun a b => valueAt w z (pderiv b (β a)))⁻¹ (residual w β y z)

/-- One Newton step: from a point of `S^j` in the polydisc of radius `ρ < 1` with residual at most
`δ`, the step lies in `S^j`, has size at most `L δ`, and leaves a residual at most `B (L δ)^2`. -/
private theorem newtonStep_spec (hsc : IsSphericallyComplete w) {S : Subring P}
    (hS : IsValuedClosed w (S : Set P)) {β : Fin j → MvPowerSeries (Fin j) P}
    (hβS : ∀ m u, coeff u (β m) ∈ S) {B : ℝ≥0} (hB1 : 1 ≤ B) (hB : ∀ m u, w (coeff u (β m)) ≤ B)
    (hJ : HasConstantNorm w (jacobian β)) (hJS : (constantCoeff (jacobian β))⁻¹ ∈ S) {L : ℝ≥0}
    (hL : B ^ j ≤ L * w (constantCoeff (jacobian β))) {ρ : ℝ≥0} (hρ : ρ < 1) {y : Fin j → P}
    (hyS : ∀ m, y m ∈ S) {z : Fin j → P} (hzS : ∀ m, z m ∈ S) (hz : ∀ m, w (z m) ≤ ρ) {δ : ℝ≥0}
    (hδ : ∀ m, w (residual w β y z m) ≤ δ) (hLδ : L * δ ≤ ρ) :
    (∀ m, newtonStep w β y z m - z m ∈ S) ∧ (∀ m, w (newtonStep w β y z m - z m) ≤ L * δ) ∧
      ∀ m, w (residual w β y (newtonStep w β y z) m) ≤ B * (L * δ) ^ 2 := by
  have hzo : InOpenUnitPolydisc w z := fun m => (hz m).trans_lt hρ
  set A : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => valueAt w z (pderiv b (β a)) with hA
  set r := residual w β y z with hr
  set h := -Matrix.mulVec A⁻¹ r with hh
  have hstep : newtonStep w β y z = z + h := rfl
  -- the entries of `A`
  have hAS : ∀ a b, A a b ∈ S := fun a b =>
    valueAt_mem hsc hS (coeff_pderiv_mem (hβS a) b)
      (isUnitBounded_of_le (valuation_coeff_pderiv_le (hB a) b)) hzS hzo
  have hAB : ∀ a b, w (A a b) ≤ B := fun a b => valuation_valueAt_pderiv_le hsc (hB a) hzo b
  have hrS : ∀ m, r m ∈ S := fun m =>
    S.sub_mem (valueAt_mem hsc hS (hβS m) (isUnitBounded_of_le (hB m)) hzS hzo) (hyS m)
  -- the matrix over `S`
  let AS : Matrix (Fin j) (Fin j) S := Matrix.of fun a b => ⟨A a b, hAS a b⟩
  have hAS' : S.subtype.mapMatrix AS = A := by
    ext a b
    rfl
  -- the determinant
  have hdetS : A.det ∈ S := by
    rw [← hAS', ← RingHom.map_det]
    exact (AS.det).2
  have hdet : w (A.det - constantCoeff (jacobian β)) < w (constantCoeff (jacobian β)) := by
    rw [hA, ← valueAt_jacobian hsc hB hzo]
    exact valuation_valueAt_jacobian_sub_lt hsc hJ hzo
  have hwdet : w A.det = w (constantCoeff (jacobian β)) := Valuation.map_eq_of_sub_lt w hdet
  have hJpos : 0 < w (constantCoeff (jacobian β)) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1)
  have hdet0 : A.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hwdet
    exact hJpos.ne' hwdet.symm
  have hdetinv : A.det⁻¹ ∈ S := inv_mem_of_valuation_sub_lt hS hdetS hJS hdet
  -- the inverse matrix
  have hadjS : ∀ a b, A.adjugate a b ∈ S := fun a b => by
    rw [← hAS', ← RingHom.map_adjugate]
    exact (AS.adjugate a b).2
  have hadjB : ∀ a b, w (A.adjugate a b) ≤ B ^ j := fun a b => by
    rw [Matrix.adjugate_apply]
    have := valuation_det_le (w := w) (A.updateRow b (Pi.single a 1)) (C := B) fun c d => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · rw [map_one]
          exact hB1
        · rw [map_zero]
          exact zero_le
      · exact hAB c d
    simpa using this
  have hinv : ∀ a b, A⁻¹ a b = A.det⁻¹ * A.adjugate a b := fun a b => by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  have hinvS : ∀ a b, A⁻¹ a b ∈ S := fun a b => by
    rw [hinv]
    exact S.mul_mem hdetinv (hadjS a b)
  have hinvL : ∀ a b, w (A⁻¹ a b) ≤ L := fun a b => by
    rw [hinv, map_mul, map_inv₀, hwdet]
    calc (w (constantCoeff (jacobian β)))⁻¹ * w (A.adjugate a b)
        ≤ (w (constantCoeff (jacobian β)))⁻¹ * B ^ j := mul_le_mul_right (hadjB a b) _
      _ ≤ L := by
        rw [inv_mul_le_iff₀ hJpos, mul_comm]
        exact hL
  -- the step
  have hhm : ∀ m, h m = -∑ b, A⁻¹ m b * r b := fun m => by
    simp [hh, Matrix.mulVec, dotProduct]
  have hhS : ∀ m, h m ∈ S := fun m => by
    rw [hhm]
    exact S.neg_mem (S.sum_mem fun b _ => S.mul_mem (hinvS m b) (hrS b))
  have hhL : ∀ m, w (h m) ≤ L * δ := fun m => by
    rw [hhm, Valuation.map_neg]
    refine w.map_sum_le fun b _ => ?_
    rw [map_mul]
    exact mul_le_mul' (hinvL m b) (hδ b)
  have hzh : ∀ m, w ((z + h) m) ≤ ρ := fun m =>
    (w.map_add _ _).trans (max_le (hz m) ((hhL m).trans hLδ))
  have hzho : InOpenUnitPolydisc w (z + h) := fun m => (hzh m).trans_lt hρ
  have hAh : Matrix.mulVec A h = -r := by
    rw [hh, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet0), Matrix.one_mulVec]
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · rw [hstep, Pi.add_apply, add_sub_cancel_left]
    exact hhS m
  · rw [hstep, Pi.add_apply, add_sub_cancel_left]
    exact hhL m
  · have hAhm : ∑ l, h l * valueAt w z (pderiv l (β m)) = -r m := by
      have hAhm' := congrFun hAh m
      rw [Pi.neg_apply] at hAhm'
      rw [← hAhm']
      simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have e : residual w β y (newtonStep w β y z) m =
        valueAt w (z + h) (β m) - valueAt w z (β m) -
          ∑ l, h l * valueAt w z (pderiv l (β m)) := by
      rw [hAhm, hstep, residual, hr, residual]
      ring
    rw [e]
    exact valuation_taylor_le hsc (hB m) hzo hzho hhL

/-- **Newton's method in a closed subring.** Let `(P, w)` be spherically complete, `S ⊆ P` a
closed subring, and `β` a family of `j` series in `j` variables with coefficients in `S` of
absolute value at most `B ≥ 1`, whose Jacobian determinant has constant absolute value
`J = |D_0|` on the closed unit polydisc, with `D_0⁻¹ ∈ S`. Let `L` satisfy `B^j ≤ L J`. If
`x ∈ S^j` lies in the polydisc of radius `ρ < 1`, `y ∈ S^j`, and the residual `β(x) - y` is at
most `ε` in each coordinate, with `L ε ≤ ρ` and `2 B L^2 ε ≤ 1`, then there is `z ∈ S^j` in the
polydisc of radius `ρ` with `β(z) = y` and `|z_m - x_m| ≤ L ε` for every `m`. -/
theorem exists_root_of_subring_newton (hsc : IsSphericallyComplete w) {S : Subring P}
    (hS : IsValuedClosed w (S : Set P)) {β : Fin j → MvPowerSeries (Fin j) P}
    (hβS : ∀ m u, coeff u (β m) ∈ S) {B : ℝ≥0} (hB1 : 1 ≤ B) (hB : ∀ m u, w (coeff u (β m)) ≤ B)
    (hJ : HasConstantNorm w (jacobian β)) (hJS : (constantCoeff (jacobian β))⁻¹ ∈ S) {L : ℝ≥0}
    (hL : B ^ j ≤ L * w (constantCoeff (jacobian β))) {ρ ε : ℝ≥0} (hρ : ρ < 1)
    (hLε : L * ε ≤ ρ) (hε : 2 * B * L ^ 2 * ε ≤ 1) {x y : Fin j → P} (hxS : ∀ m, x m ∈ S)
    (hx : ∀ m, w (x m) ≤ ρ) (hyS : ∀ m, y m ∈ S)
    (hres : ∀ m, w (valueAt w x (β m) - y m) ≤ ε) :
    ∃ z : Fin j → P, (∀ m, z m ∈ S) ∧ (∀ m, w (z m) ≤ ρ) ∧ (∀ m, valueAt w z (β m) = y m) ∧
      ∀ m, w (z m - x m) ≤ L * ε := by
  set q : ℝ≥0 := 2⁻¹ with hq
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ one_le_two
  have hq2 : 2 * q = 1 := mul_inv_cancel₀ two_ne_zero
  let seq : ℕ → Fin j → P := fun k => (newtonStep w β y)^[k] x
  have hseq0 : seq 0 = x := rfl
  have hseqs : ∀ k, seq (k + 1) = newtonStep w β y (seq k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hδk : ∀ k, ε * q ^ k ≤ ε := fun k => mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hq1)
  -- the invariant
  have inv : ∀ k, (∀ m, seq k m ∈ S) ∧ (∀ m, w (seq k m - x m) ≤ L * ε) ∧
      ∀ m, w (residual w β y (seq k) m) ≤ ε * q ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨hxS, fun m => ?_, fun m => ?_⟩
      · simp [hseq0]
      · simpa [hseq0, residual] using hres m
    | succ k ih =>
      obtain ⟨hS1, hS2, hS3⟩ := ih
      have hzk : ∀ m, w (seq k m) ≤ ρ := fun m => by
        have e : seq k m = (seq k m - x m) + x m := by ring
        rw [e]
        exact (w.map_add _ _).trans (max_le ((hS2 m).trans hLε) (hx m))
      have hLδ : L * (ε * q ^ k) ≤ ρ := (mul_le_mul_right (hδk k) L).trans hLε
      obtain ⟨t1, t2, t3⟩ := newtonStep_spec hsc hS hβS hB1 hB hJ hJS hL hρ hyS hS1 hzk hS3 hLδ
      rw [hseqs]
      refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
      · have e : newtonStep w β y (seq k) m = (newtonStep w β y (seq k) m - seq k m) + seq k m := by
          ring
        rw [e]
        exact S.add_mem (t1 m) (hS1 m)
      · have e : newtonStep w β y (seq k) m - x m =
            (newtonStep w β y (seq k) m - seq k m) + (seq k m - x m) := by ring
        rw [e]
        exact (w.map_add _ _).trans (max_le ((t2 m).trans (mul_le_mul_right (hδk k) L)) (hS2 m))
      · refine (t3 m).trans ?_
        have e : B * (L * (ε * q ^ k)) ^ 2 = (2 * B * L ^ 2 * (ε * q ^ k)) * (ε * q ^ (k + 1)) := by
          rw [pow_succ]
          calc B * (L * (ε * q ^ k)) ^ 2 = B * (L * (ε * q ^ k)) ^ 2 * (2 * q) := by
                rw [hq2, mul_one]
            _ = _ := by ring
        rw [e]
        calc 2 * B * L ^ 2 * (ε * q ^ k) * (ε * q ^ (k + 1)) ≤ 1 * (ε * q ^ (k + 1)) :=
              mul_le_mul_left ((mul_le_mul_right (hδk k) _).trans hε) _
          _ = ε * q ^ (k + 1) := one_mul _
  -- the steps and the Cauchy bound
  have hstep : ∀ k m, w (seq (k + 1) m - seq k m) ≤ L * ε * q ^ k := fun k m => by
    obtain ⟨hS1, hS2, hS3⟩ := inv k
    have hzk : ∀ m, w (seq k m) ≤ ρ := fun m => by
      have e : seq k m = (seq k m - x m) + x m := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le ((hS2 m).trans hLε) (hx m))
    have hLδ : L * (ε * q ^ k) ≤ ρ := (mul_le_mul_right (hδk k) L).trans hLε
    obtain ⟨-, t2, -⟩ := newtonStep_spec hsc hS hβS hB1 hB hJ hJS hL hρ hyS hS1 hzk hS3 hLδ
    rw [hseqs, mul_assoc]
    exact t2 m
  have hcauchy : ∀ k d m, w (seq (k + d) m - seq k m) ≤ L * ε * q ^ k := by
    intro k d m
    induction d with
    | zero => simp
    | succ d ih =>
      have e : seq (k + (d + 1)) m - seq k m =
          (seq (k + d + 1) m - seq (k + d) m) + (seq (k + d) m - seq k m) := by
        rw [← add_assoc]
        ring
      rw [e]
      refine (w.map_add _ _).trans (max_le ((hstep (k + d) m).trans ?_) ih)
      exact mul_le_mul_right (pow_le_pow_of_le_one zero_le hq1 (Nat.le_add_right k d)) _
  -- the limit point
  have hlim : ∀ m, ∃ z : P, ∀ k, w (z - seq k m) ≤ L * ε * q ^ k := fun m => by
    obtain ⟨z, hz⟩ := hsc (Set.range fun k => (seq k m, L * ε * q ^ k)) (by
      rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
      rcases le_total k k' with hkk | hkk
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
        rw [Valuation.map_sub_swap]
        exact (hcauchy k d m).trans (le_max_left _ _)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
        exact (hcauchy k' d m).trans (le_max_right _ _))
    exact ⟨z, fun k => hz _ ⟨k, rfl⟩⟩
  choose z hz using hlim
  have hzx : ∀ m, w (z m - x m) ≤ L * ε := fun m => by simpa [hseq0] using hz m 0
  have hzρ : ∀ m, w (z m) ≤ ρ := fun m => by
    have e : z m = (z m - x m) + x m := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le ((hzx m).trans hLε) (hx m))
  have hzo : InOpenUnitPolydisc w z := fun m => (hzρ m).trans_lt hρ
  refine ⟨z, fun m => ?_, hzρ, fun m => ?_, hzx⟩
  · refine hS fun e he => ?_
    obtain ⟨k, hk⟩ := exists_mul_inv_two_pow_lt (L * ε) he
    exact ⟨seq k m, (inv k).1 m, (hz m k).trans_lt hk⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_le_mul_inv_two_pow (w := w) (C := max (B * (L * ε)) ε) fun k => ?_
    obtain ⟨hS1, hS2, hS3⟩ := inv k
    have hzk : ∀ m, w (seq k m) ≤ ρ := fun m => by
      have e : seq k m = (seq k m - x m) + x m := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le ((hS2 m).trans hLε) (hx m))
    have hko : InOpenUnitPolydisc w (seq k) := fun m => (hzk m).trans_lt hρ
    have hdiff : ∀ i, w ((z - seq k) i) ≤ L * ε * q ^ k := fun i => hz i k
    have hη : L * ε * q ^ k ≤ 1 :=
      (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hq1)).trans (hLε.trans hρ.le)
    have hzk' : seq k + (z - seq k) = z := add_sub_cancel _ _
    have hlip := valuation_valueAt_add_sub_le hsc (hB m) hko (by rwa [hzk']) hdiff hη
    rw [hzk'] at hlip
    have e : valueAt w z (β m) - y m =
        (valueAt w z (β m) - valueAt w (seq k) (β m)) + residual w β y (seq k) m := by
      rw [residual]
      ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · refine hlip.trans ?_
      rw [← mul_assoc, max_mul_of_nonneg _ _ zero_le]
      exact le_max_left _ _
    · rw [max_mul_of_nonneg _ _ zero_le]
      exact (hS3 m).trans (le_max_right _ _)

end Newton

end Polydisc

end Singularity
