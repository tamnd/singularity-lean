/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingSegment

/-!
# The fibres of the link of the coordinate cross over the skeleton

Example 7.5.6 of Volume 10 of the handbook computes the link of the coordinate cross E6, the pair `(𝔸²_k, x y)`. `Singularity/Control/CrossingSegment.lean` proves parts (2) to (4): with `a(w) = -log |x|_w`, every point `w` lies below `w_{a(w)}`, and `w = w_{a(w)}` when `a(w)` is irrational. This file proves parts (5) to (8): the point E4 is a one point fibre, and over a rational point `w_a` the fibre `F_a = {w : a(w) = a}` is large, with one open branch `B_c` for each `c ∈ kˣ`, attached to the segment at `w_a`.

Write `a = i / (i + j)` with `i, j` coprime. Choose `d, b` with `i d - j b = 1`; for `i ≥ 1` they can be taken in `ℕ`. In the coordinates `u = x^d y^{-b}`, `v = y^i x^{-j}` of the book, `x = u^i v^b` and `y = u^j v^d`. Put `v = c + w`. The ring map `x ↦ u^i (c + w)^b`, `y ↦ u^j (c + w)^d` of `k[x, y]` into `k[u, w]` (`fibreHom`), followed by the monomial seminorm with `|u| = e^{-1/(i + j)}` and `|w| = e^{-s}`, is the point of `B_c` at distance `s` from `w_a` (`fibreBranchPoint`). On the polynomial `y^i - c x^j`, which is `u^{i j} (c + w)^{j b} w`, its value is `e^{-i j / (i + j) - s}`.

* Example 7.5.6(5): E4, the monomial point with weights `(1, √2)`, normalized by `|x y| = e⁻¹`, is `w_a` for `a = √2 - 1 = 1 / (1 + √2)`, and it is the only point of the link with `|x| = e^{-(√2 - 1)}`.
* Example 7.5.6(6) and (7): for every `c ∈ kˣ` the branch `B_c = {w ∈ F_a : |y^i - c x^j|_w < e^{-i j / (i + j)}}` is open in `F_a`, does not contain `w_a`, and the branches for distinct `c` are disjoint. The branch points `w_{c, s}`, `s > 0`, lie in `B_c` and tend to `w_a` as `s → 0`, so `w_a` lies in the closure of every branch. The point `f ↦ e^{-ord_t f(c^b t^i, c^d t^j) / (i + j)}`, the end of the branch, lies in `B_c` and has `y^i - c x^j` in its kernel. For `a = 1` (`i = 1`, `j = 0`) the branch points are the points `u_s^{(c)}` of Example 7.4.6, monomial in `(x, y - c)` with weights `(1, s)`.
* Example 7.5.6(8): for `0 ≤ a ≤ 1` the fibre `F_a` is the single point `w_a` exactly when `a` is irrational.

## Main definitions

* `Singularity.planeGauss`: the Gauss seminorm on `k[x, y]` with given radii over the trivial absolute value.
* `Singularity.planeSeminormPoint`: the point of the link of `(𝔸², x y)` given by a multiplicative seminorm `v ≤ 1` on `k[x, y]` with `v(x y) = e⁻¹`.
* `Singularity.fibreParam i j`: the parameter `a = i / (i + j)`.
* `Singularity.fibreHom`: the ring map `x ↦ u^i (c + w)^b`, `y ↦ u^j (c + w)^d`.
* `Singularity.fibreBranchPoint`: the branch point `w_{c, s}` of `B_c`.
* `Singularity.fibreArcPoint`: the end `f ↦ e^{-ord_t f(c^b t^i, c^d t^j) / (i + j)}` of the branch.
* `Singularity.fibreBranchSet`: the branch `B_c`.

## Main results

* `Singularity.eq_segmentPoint_sqrt_two_sub_one`: Example 7.5.6(5), E4 is the only point with `|x| = e^{-(√2 - 1)}`.
* `Singularity.fibreBranchPoint_zero`: the branch points start at `w_a`.
* `Singularity.fibreBranchPoint_mem_fibreBranchSet`: for `s > 0` the branch point lies in `B_c`.
* `Singularity.segmentPoint_mem_closure_fibreBranchSet`: Example 7.5.6(6) and (7), `w_a` lies in the closure of `B_c`.
* `Singularity.segmentPoint_notMem_fibreBranchSet`, `Singularity.disjoint_fibreBranchSet`, `Singularity.exists_isOpen_fibreBranchSet`: `w_a ∉ B_c`, the branches are disjoint and open in the fibre.
* `Singularity.fibreArcPoint_mem_fibreBranchSet`, `Singularity.planeValue_fibreArcPoint`: the end of the branch.
* `Singularity.fibre_eq_singleton_iff_irrational`: Example 7.5.6(8).

## Choices

The book shows that `F_a` is the disjoint union of `{w_a}` and the branches `B_q`, one for each closed point `q` of `𝔾_m`, through the identification of `F_a` with the link of `(𝔸¹ × 𝔾_m, u = 0)`. Over a field that is not algebraically closed, `q` is given by an irreducible polynomial in `v` of any degree. This file treats the branches at the rational points `v = c` and does not prove that the branches cover `F_a \ {w_a}`; the tree structure of `{w_a} ∪ B_q` is not used in the book either. The closure statement is proved for `i ≥ 1`, that is `0 < a ≤ 1`; the fibre over `w_0` is its mirror image under `x ↔ y`. The non-singleton direction of (8) uses the end of a branch, which needs `i d - j b = 1` only in `ℤ` and so covers `a = 0` too.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Filter Topology

universe u

namespace Singularity

section Gauss

variable (k : Type u) [Field k]

/-- The Gauss seminorm on `k[x, y]` with radii `r` over the trivial absolute value of `k`: `|∑ c_t x^{t₀} y^{t₁}| = max {r₀^{t₀} r₁^{t₁} : c_t ≠ 0}`. -/
noncomputable def planeGauss (r : Fin 2 → ℝ) (hr : ∀ i, 0 < r i) :
    MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  open scoped Classical in
  gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) r hr

variable {k} (r : Fin 2 → ℝ) (hr : ∀ i, 0 < r i)

theorem planeGauss_eq_sup' {q : MvPolynomial (Fin 2) k} (hq : q.support.Nonempty) :
    planeGauss k r hr q = q.support.sup' hq fun t => r 0 ^ t 0 * r 1 ^ t 1 := by
  classical
  simp only [planeGauss, gaussSeminorm_one_eq_sup' _ _ hq]
  refine Finset.sup'_congr hq rfl fun t _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]

/-- A monomial `t` of `q` has `r₀^{t₀} r₁^{t₁} ≤ |q|`. -/
theorem le_planeGauss {q : MvPolynomial (Fin 2) k} {t : Fin 2 →₀ ℕ} (ht : t ∈ q.support) :
    r 0 ^ t 0 * r 1 ^ t 1 ≤ planeGauss k r hr q := by
  rw [planeGauss_eq_sup' r hr ⟨t, ht⟩]
  exact Finset.le_sup' (fun t => r 0 ^ t 0 * r 1 ^ t 1) ht

theorem planeGauss_X (i : Fin 2) : planeGauss k r hr (X i) = r i :=
  gaussSeminorm_X _ _ _ _ i

theorem isNonarchimedean_planeGauss : IsNonarchimedean (planeGauss k r hr) :=
  isNonarchimedean_gaussSeminorm _ _ _ _

theorem planeGauss_le_one (hr1 : ∀ i, r i ≤ 1) (q : MvPolynomial (Fin 2) k) :
    planeGauss k r hr q ≤ 1 := by
  classical
  refine gaussSeminorm_le_one _ _ _ _ (fun c => ?_) hr1 q
  simp only [MulRingSeminorm.apply_one]
  split_ifs <;> norm_num

theorem planeGauss_C (hr1 : ∀ i, r i ≤ 1) {c : k} (hc : c ≠ 0) : planeGauss k r hr (C c) = 1 :=
  seminorm_map_C_of_ne_zero _ (planeGauss_le_one r hr hr1) (RingHom.id _) hc

/-- The monomial `c x^{t₀} y^{t₁}` is `C c * x^{t₀} * y^{t₁}`. -/
private theorem monomial_eq_C_mul_X_pow_X_pow (t : Fin 2 →₀ ℕ) (c : k) :
    monomial t c = C c * X 0 ^ t 0 * X 1 ^ t 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

/-- Proposition 7.2.5 for the Gauss seminorm: a bounded ultrametric multiplicative seminorm `v` on `k[x, y]` with `v(x) ≤ r₀` and `v(y) ≤ r₁` is at most the Gauss seminorm with radii `r`. -/
theorem apply_le_planeGauss (v : MulRingSeminorm (MvPolynomial (Fin 2) k))
    (hna : IsNonarchimedean v) (hb : ∀ f, v f ≤ 1) (hx : v (X 0) ≤ r 0) (hy : v (X 1) ≤ r 1)
    (f : MvPolynomial (Fin 2) k) : v f ≤ planeGauss k r hr f := by
  rcases f.support.eq_empty_or_nonempty with hf | hf
  · rw [support_eq_empty.mp hf, map_zero, map_zero]
  rw [planeGauss_eq_sup' r hr hf]
  conv_lhs => rw [f.as_sum]
  refine (hna.apply_sum_le_sup hf).trans (Finset.sup'_mono_fun fun t _ => ?_)
  rw [monomial_eq_C_mul_X_pow_X_pow, map_mul, map_mul, map_pow, map_pow]
  calc v (C (f.coeff t)) * v (X 0) ^ t 0 * v (X 1) ^ t 1
      ≤ 1 * r 0 ^ t 0 * r 1 ^ t 1 :=
        mul_le_mul (mul_le_mul (hb _) (pow_le_pow_left₀ (apply_nonneg _ _) hx _)
          (pow_nonneg (apply_nonneg _ _) _) zero_le_one)
          (pow_le_pow_left₀ (apply_nonneg _ _) hy _) (pow_nonneg (apply_nonneg _ _) _)
          (mul_nonneg zero_le_one (pow_nonneg (hr 0).le _))
    _ = r 0 ^ t 0 * r 1 ^ t 1 := by rw [one_mul]

/-- The pull back of an ultrametric seminorm along a ring map is ultrametric. -/
theorem isNonarchimedean_comapSeminorm {R S : Type*} [CommRing R] [CommRing S]
    {η : MulRingSeminorm S} (hη : IsNonarchimedean η) (φ : R →+* S) :
    IsNonarchimedean (comapSeminorm η φ) := fun f g => by
  simp only [comapSeminorm_apply, map_add]
  exact hη _ _

end Gauss

section Ring

variable (k : Type u) [Field k] (i j : ℕ)

/-- The parameter `a = i / (i + j)` of a rational point of the skeleton segment. -/
noncomputable def fibreParam : ℝ :=
  i / (i + j)

/-- The radii `(e^{-1/(i + j)}, e^{-s})` of the branch point at distance `s`, for `|u|` and `|w|`. -/
noncomputable def fibreRadii (s : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-((i : ℝ) + j)⁻¹), Real.exp (-s)]

theorem fibreRadii_pos (s : ℝ) (l : Fin 2) : 0 < fibreRadii i j s l := by
  fin_cases l <;> simp [fibreRadii, Real.exp_pos]

theorem fibreRadii_le_one {s : ℝ} (hs : 0 ≤ s) (l : Fin 2) : fibreRadii i j s l ≤ 1 := by
  fin_cases l
  · simp only [fibreRadii, Fin.zero_eta, Matrix.cons_val_zero, Real.exp_le_one_iff,
      Left.neg_nonpos_iff]
    positivity
  · simp [fibreRadii, hs]

/-- The monomial seminorm of `k[u, w]` with `|u| = e^{-1/(i + j)}` and `|w| = e^{-s}`. -/
noncomputable def fibreGauss (s : ℝ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  planeGauss k (fibreRadii i j s) (fibreRadii_pos i j s)

/-- The substitution `w ↦ c + w` of `k[u, w]`. -/
noncomputable def fibreShift (c : k) : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (aeval ![X 0, C c + X 1]).toRingHom

/-- The monomial map `x ↦ u^i w^b`, `y ↦ u^j w^d` of `k[x, y]` into `k[u, w]`. -/
noncomputable def fibreMonomialHom (d b : ℕ) : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (aeval ![X 0 ^ i * X 1 ^ b, X 0 ^ j * X 1 ^ d]).toRingHom

/-- The ring map `x ↦ u^i (c + w)^b`, `y ↦ u^j (c + w)^d` of `k[x, y]` into `k[u, w]`: the coordinates `x = u^i v^b`, `y = u^j v^d` of Example 7.5.6(6), with `v = c + w`. -/
noncomputable def fibreHom (d b : ℕ) (c : k) : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (fibreShift k c).comp (fibreMonomialHom k i j d b)

/-- The exponent `(i t₀ + j t₁, b t₀ + d t₁)` of the image of the monomial `x^{t₀} y^{t₁}` under the monomial map. -/
noncomputable def fibreExp (d b : ℕ) (t : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (i * t 0 + j * t 1) + Finsupp.single 1 (b * t 0 + d * t 1)

/-- The seminorm `f ↦ |f(u^i (c + w)^b, u^j (c + w)^d)|` of the branch point at distance `s`. -/
noncomputable def fibreSeminorm (d b : ℕ) (c : k) (s : ℝ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  comapSeminorm (fibreGauss k i j s) (fibreHom k i j d b c)

variable {k i j}

theorem fibreExp_zero (d b : ℕ) (t : Fin 2 →₀ ℕ) : fibreExp i j d b t 0 = i * t 0 + j * t 1 := by
  simp [fibreExp]

theorem fibreExp_one (d b : ℕ) (t : Fin 2 →₀ ℕ) : fibreExp i j d b t 1 = b * t 0 + d * t 1 := by
  simp [fibreExp]

/-- Since `i d - j b = 1`, the exponent map is injective. -/
theorem fibreExp_injective {d b : ℕ} (hdet : i * d = j * b + 1) :
    Function.Injective (fibreExp i j d b) := by
  intro s t h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [fibreExp_zero, fibreExp_one] at h0 h1
  zify at h0 h1 hdet
  have e0 : (s 0 : ℤ) = t 0 := by
    linear_combination (d : ℤ) * h0 - (j : ℤ) * h1 - ((s 0 : ℤ) - t 0) * hdet
  have e1 : (s 1 : ℤ) = t 1 := by
    linear_combination (i : ℤ) * h1 - (b : ℤ) * h0 - ((s 1 : ℤ) - t 1) * hdet
  refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> omega

theorem fibreMonomialHom_monomial (d b : ℕ) (t : Fin 2 →₀ ℕ) (a : k) :
    fibreMonomialHom k i j d b (monomial t a) = monomial (fibreExp i j d b t) a := by
  rw [monomial_eq_C_mul_X_pow_X_pow, monomial_eq_C_mul_X_pow_X_pow, fibreExp_zero, fibreExp_one]
  simp only [fibreMonomialHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
    aeval_C, aeval_X, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The coefficient of the monomial map at the image `fibreExp t` of an exponent `t` is the coefficient at `t`: no two monomials of `f` have the same image. -/
theorem coeff_fibreMonomialHom {d b : ℕ} (hdet : i * d = j * b + 1) (f : MvPolynomial (Fin 2) k)
    (t : Fin 2 →₀ ℕ) : (fibreMonomialHom k i j d b f).coeff (fibreExp i j d b t) = f.coeff t := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  simp only [fibreMonomialHom_monomial, coeff_monomial]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'
    exact ite_eq_right_iff.mpr fun h => absurd (fibreExp_injective hdet h) ht'
  · intro ht
    rw [mem_support_iff, not_not] at ht
    simp [ht]

theorem fibreShift_X_zero (c : k) : fibreShift k c (X 0) = X 0 := by
  simp [fibreShift]

theorem fibreShift_X_one (c : k) : fibreShift k c (X 1) = C c + X 1 := by
  simp [fibreShift]

theorem fibreShift_C (c a : k) : fibreShift k c (C a) = C a := by
  simp [fibreShift, algebraMap_eq]

/-- The substitutions `w ↦ c + w` and `w ↦ -c + w` are inverse to each other. -/
theorem fibreShift_neg_comp (c : k) : (fibreShift k (-c)).comp (fibreShift k c) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
  · simp [fibreShift_C]
  · fin_cases l
    · simp [fibreShift_X_zero]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      change fibreShift k (-c) (fibreShift k c (X 1)) = X 1
      rw [fibreShift_X_one, map_add, fibreShift_C, fibreShift_X_one, C_neg]
      ring

theorem fibreHom_X_zero (d b : ℕ) (c : k) :
    fibreHom k i j d b c (X 0) = X 0 ^ i * (C c + X 1) ^ b := by
  simp [fibreHom, fibreMonomialHom, fibreShift_X_zero, fibreShift_X_one]

theorem fibreHom_X_one (d b : ℕ) (c : k) :
    fibreHom k i j d b c (X 1) = X 0 ^ j * (C c + X 1) ^ d := by
  simp [fibreHom, fibreMonomialHom, fibreShift_X_zero, fibreShift_X_one]

theorem fibreHom_C (d b : ℕ) (c a : k) : fibreHom k i j d b c (C a) = C a := by
  simp [fibreHom, fibreMonomialHom, algebraMap_eq, fibreShift_C]

/-- `y^i - c x^j = u^{i j} (c + w)^{j b} w` in the coordinates of the branch, since `d i = j b + 1`. -/
theorem fibreHom_branch {d b : ℕ} (hdet : i * d = j * b + 1) (c : k) :
    fibreHom k i j d b c (X 1 ^ i - C c * X 0 ^ j) =
      X 0 ^ (i * j) * (C c + X 1) ^ (j * b) * X 1 := by
  rw [map_sub, map_mul, map_pow, map_pow, fibreHom_X_zero, fibreHom_X_one, fibreHom_C]
  generalize hP : (C c + X 1 : MvPolynomial (Fin 2) k) = P
  have hp : P ^ (d * i) = P ^ (j * b) * P := by
    rw [mul_comm d i, hdet, pow_succ]
  linear_combination X 0 ^ (i * j) * hp - X 0 ^ (i * j) * P ^ (j * b) * hP

/-- Undoing the shift turns the branch map into the monomial map. -/
theorem fibreShift_neg_fibreHom (d b : ℕ) (c : k) (f : MvPolynomial (Fin 2) k) :
    fibreShift k (-c) (fibreHom k i j d b c f) = fibreMonomialHom k i j d b f := by
  rw [fibreHom, RingHom.comp_apply, ← RingHom.comp_apply (fibreShift k (-c)), fibreShift_neg_comp,
    RingHom.id_apply]

theorem fibreParam_nonneg : 0 ≤ fibreParam i j := by
  unfold fibreParam
  positivity

theorem fibreParam_le_one : fibreParam i j ≤ 1 := by
  unfold fibreParam
  rcases (Nat.cast_nonneg (α := ℝ) j).eq_or_lt with hj | hj
  · rw [← hj, add_zero]
    exact div_self_le_one _
  · exact div_le_one_of_le₀ (by linarith) (by positivity)

theorem one_sub_fibreParam (hij : (i : ℝ) + j ≠ 0) : 1 - fibreParam i j = j / (i + j) := by
  unfold fibreParam
  field_simp
  ring

/-- `(e^{-1/(i + j)})^p = e^{-p/(i + j)}`. -/
theorem exp_fibreStep_pow (p : ℕ) :
    Real.exp (-((i : ℝ) + j)⁻¹) ^ p = Real.exp (-(p / ((i : ℝ) + j))) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem cast_add_pos_of_det {d b : ℕ} (hdet : i * d = j * b + 1) : 0 < (i : ℝ) + j := by
  have hi : 0 < i := Nat.pos_of_ne_zero fun h => by simp [h] at hdet
  positivity

theorem cast_add_pos_of_det_int {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1) : 0 < (i : ℝ) + j := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · simp [hi, hj] at hdet
    · positivity
  · positivity

theorem fibreGauss_X_zero (s : ℝ) : fibreGauss k i j s (X 0) = Real.exp (-((i : ℝ) + j)⁻¹) :=
  planeGauss_X _ _ 0

theorem fibreGauss_X_one (s : ℝ) : fibreGauss k i j s (X 1) = Real.exp (-s) := by
  rw [fibreGauss, planeGauss_X]
  simp [fibreRadii]

theorem isNonarchimedean_fibreGauss (s : ℝ) : IsNonarchimedean (fibreGauss k i j s) :=
  isNonarchimedean_planeGauss _ _

theorem fibreGauss_le_one {s : ℝ} (hs : 0 ≤ s) (q : MvPolynomial (Fin 2) k) :
    fibreGauss k i j s q ≤ 1 :=
  planeGauss_le_one _ _ (fibreRadii_le_one i j hs) q

theorem fibreGauss_C {s : ℝ} (hs : 0 ≤ s) {a : k} (ha : a ≠ 0) : fibreGauss k i j s (C a) = 1 :=
  planeGauss_C _ _ (fibreRadii_le_one i j hs) ha

/-- `|c + w| = 1` for `c ≠ 0`. -/
theorem fibreGauss_C_add_X {s : ℝ} (hs : 0 ≤ s) {c : k} (hc : c ≠ 0) :
    fibreGauss k i j s (C c + X 1) = 1 := by
  refine le_antisymm (fibreGauss_le_one hs _) ?_
  have hmem : (0 : Fin 2 →₀ ℕ) ∈ (C c + X 1 : MvPolynomial (Fin 2) k).support := by
    rw [mem_support_iff]
    simp [coeff_zero_X, hc]
  have h := le_planeGauss (fibreRadii i j s) (fibreRadii_pos i j s) hmem
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one] at h
  exact h

/-- `|u^p (c + w)^m| = e^{-p/(i + j)}` for `c ≠ 0`. -/
theorem fibreGauss_X_pow_mul {s : ℝ} (hs : 0 ≤ s) {c : k} (hc : c ≠ 0) (p m : ℕ) :
    fibreGauss k i j s (X 0 ^ p * (C c + X 1) ^ m) = Real.exp (-(p / ((i : ℝ) + j))) := by
  rw [map_mul, map_pow, map_pow, fibreGauss_X_zero, fibreGauss_C_add_X hs hc, one_pow, mul_one,
    exp_fibreStep_pow]

theorem fibreSeminorm_apply (d b : ℕ) (c : k) (s : ℝ) (f : MvPolynomial (Fin 2) k) :
    fibreSeminorm k i j d b c s f = fibreGauss k i j s (fibreHom k i j d b c f) :=
  rfl

theorem isNonarchimedean_fibreSeminorm (d b : ℕ) (c : k) (s : ℝ) :
    IsNonarchimedean (fibreSeminorm k i j d b c s) :=
  isNonarchimedean_comapSeminorm (isNonarchimedean_fibreGauss s) _

theorem fibreSeminorm_le_one (d b : ℕ) (c : k) {s : ℝ} (hs : 0 ≤ s) (f : MvPolynomial (Fin 2) k) :
    fibreSeminorm k i j d b c s f ≤ 1 :=
  fibreGauss_le_one hs _

/-- `|x| = e^{-a}` at the branch point. -/
theorem fibreSeminorm_X_zero (d b : ℕ) {c : k} (hc : c ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    fibreSeminorm k i j d b c s (X 0) = Real.exp (-fibreParam i j) := by
  rw [fibreSeminorm_apply, fibreHom_X_zero, fibreGauss_X_pow_mul hs hc, fibreParam]

/-- `|y| = e^{-(1 - a)}` at the branch point. -/
theorem fibreSeminorm_X_one {d b : ℕ} (hdet : i * d = j * b + 1) {c : k} (hc : c ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) : fibreSeminorm k i j d b c s (X 1) = Real.exp (-(1 - fibreParam i j)) := by
  rw [fibreSeminorm_apply, fibreHom_X_one, fibreGauss_X_pow_mul hs hc,
    one_sub_fibreParam (cast_add_pos_of_det hdet).ne']

theorem fibreSeminorm_X_mul_X {d b : ℕ} (hdet : i * d = j * b + 1) {c : k} (hc : c ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) : fibreSeminorm k i j d b c s (X 0 * X 1) = Real.exp (-1) := by
  rw [map_mul, fibreSeminorm_X_zero d b hc hs, fibreSeminorm_X_one hdet hc hs, ← Real.exp_add]
  congr 1
  ring

/-- `|y^i - c x^j| = e^{-i j/(i + j) - s}` at the branch point. -/
theorem fibreSeminorm_branch {d b : ℕ} (hdet : i * d = j * b + 1) {c : k} (hc : c ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) : fibreSeminorm k i j d b c s (X 1 ^ i - C c * X 0 ^ j) =
      Real.exp (-((i : ℝ) * j / (i + j))) * Real.exp (-s) := by
  rw [fibreSeminorm_apply, fibreHom_branch hdet, map_mul, fibreGauss_X_pow_mul hs hc,
    fibreGauss_X_one]
  push_cast
  rfl

/-- For every polynomial `f`, the value of the branch point at distance `s` is continuous in `s`. -/
theorem continuous_fibreSeminorm (d b : ℕ) (c : k) (f : MvPolynomial (Fin 2) k) :
    Continuous fun s => fibreSeminorm k i j d b c s f := by
  simp only [fibreSeminorm_apply, fibreGauss]
  rcases (fibreHom k i j d b c f).support.eq_empty_or_nonempty with hq | hq
  · simp only [support_eq_empty.mp hq, map_zero]
    exact continuous_const
  · simp only [planeGauss_eq_sup' _ _ hq]
    refine Continuous.finset_sup'_apply hq fun t _ => ?_
    simp only [fibreRadii, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

/-- The branch point at distance `0` is `w_a`: its values are at most those of `w_a` by maximality, and at least, since undoing the shift `w ↦ c + w` does not increase the value and the monomial map keeps the monomials of `f` apart. -/
theorem fibreSeminorm_zero {d b : ℕ} (hdet : i * d = j * b + 1) {c : k} (hc : c ≠ 0) :
    fibreSeminorm k i j d b c 0 = segmentSeminorm k (fibreParam i j) := by
  have hpos := cast_add_pos_of_det hdet
  ext f
  refine le_antisymm (apply_le_segmentSeminorm _ _ (isNonarchimedean_fibreSeminorm d b c 0)
    (fibreSeminorm_le_one d b c le_rfl) (fibreSeminorm_X_zero d b hc le_rfl).le
    (fibreSeminorm_X_one hdet hc le_rfl).le f) ?_
  rcases f.support.eq_empty_or_nonempty with hf | hf
  · rw [support_eq_empty.mp hf, map_zero, map_zero]
  rw [segmentSeminorm_eq_sup' _ hf]
  refine Finset.sup'_le hf _ fun t ht => ?_
  -- the shifted seminorm is at most the Gauss seminorm
  have hshift : ∀ g, fibreGauss k i j 0 (fibreShift k (-c) g) ≤ fibreGauss k i j 0 g := by
    intro g
    refine apply_le_planeGauss _ _ (comapSeminorm (fibreGauss k i j 0) (fibreShift k (-c)))
      (isNonarchimedean_comapSeminorm (isNonarchimedean_fibreGauss 0) _)
      (fun _ => fibreGauss_le_one le_rfl _) ?_ ?_ g
    · rw [comapSeminorm_apply, fibreShift_X_zero]
      exact (planeGauss_X _ _ 0).le
    · rw [comapSeminorm_apply, fibreShift_X_one, fibreGauss_C_add_X le_rfl (neg_ne_zero.mpr hc)]
      simp [fibreRadii]
  have hmem : fibreExp i j d b t ∈ (fibreMonomialHom k i j d b f).support := by
    rw [mem_support_iff, coeff_fibreMonomialHom hdet]
    exact mem_support_iff.mp ht
  have hlow := le_planeGauss _ (fibreRadii_pos i j 0) hmem
  rw [← fibreShift_neg_fibreHom d b c f] at hlow
  refine le_trans (le_of_eq ?_) (hlow.trans (hshift _))
  simp only [fibreRadii, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_zero, Real.exp_zero, one_pow, mul_one, exp_fibreStep_pow, fibreExp_zero, segmentWeight]
  congr 1
  rw [one_sub_fibreParam hpos.ne', fibreParam]
  push_cast
  field_simp

variable (i j) in
/-- The parameters of the end of a branch: `x ↦ c^b t^i`, `y ↦ c^d t^j`, with `t` the first variable. -/
noncomputable def fibreArcHom (d b : ℤ) (c : kˣ) : MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  (aeval ![C ((c ^ b : kˣ) : k) * X 0 ^ i, C ((c ^ d : kˣ) : k) * X 0 ^ j]).toRingHom

variable (k i j) in
/-- The end `f ↦ e^{-ord_t f(c^b t^i, c^d t^j)/(i + j)}` of the branch `B_c`. -/
noncomputable def fibreArcSeminorm (d b : ℤ) (c : kˣ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  comapSeminorm (fibreGauss k i j 0) (fibreArcHom i j d b c)

theorem fibreArcSeminorm_apply (d b : ℤ) (c : kˣ) (f : MvPolynomial (Fin 2) k) :
    fibreArcSeminorm k i j d b c f = fibreGauss k i j 0 (fibreArcHom i j d b c f) :=
  rfl

theorem fibreArcSeminorm_le_one (d b : ℤ) (c : kˣ) (f : MvPolynomial (Fin 2) k) :
    fibreArcSeminorm k i j d b c f ≤ 1 :=
  fibreGauss_le_one le_rfl _

theorem fibreGauss_C_mul_X_pow (u : kˣ) (p : ℕ) :
    fibreGauss k i j 0 (C (u : k) * X 0 ^ p) = Real.exp (-(p / ((i : ℝ) + j))) := by
  rw [map_mul, map_pow, fibreGauss_C le_rfl u.ne_zero, fibreGauss_X_zero, one_mul,
    exp_fibreStep_pow]

theorem fibreArcSeminorm_X_zero (d b : ℤ) (c : kˣ) :
    fibreArcSeminorm k i j d b c (X 0) = Real.exp (-fibreParam i j) := by
  rw [fibreArcSeminorm_apply, fibreArcHom]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Matrix.cons_val_zero]
  rw [fibreGauss_C_mul_X_pow, fibreParam]

theorem fibreArcSeminorm_X_one (d b : ℤ) (c : kˣ) :
    fibreArcSeminorm k i j d b c (X 1) = Real.exp (-(j / ((i : ℝ) + j))) := by
  rw [fibreArcSeminorm_apply, fibreArcHom]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [fibreGauss_C_mul_X_pow]

theorem fibreArcSeminorm_X_mul_X {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1) (c : kˣ) :
    fibreArcSeminorm k i j d b c (X 0 * X 1) = Real.exp (-1) := by
  have hpos := cast_add_pos_of_det_int hdet
  rw [map_mul, fibreArcSeminorm_X_zero, fibreArcSeminorm_X_one, ← Real.exp_add, fibreParam]
  congr 1
  field_simp
  ring

/-- `y^i - c x^j` lies in the kernel of the end of the branch: `(c^d)^i = c (c^b)^j` since `d i = 1 + b j`. -/
theorem fibreArcHom_branch {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1) (c : kˣ) :
    fibreArcHom i j d b c (X 1 ^ i - C (c : k) * X 0 ^ j) = 0 := by
  have hu : (c ^ d) ^ i = c * (c ^ b) ^ j := by
    rw [← zpow_natCast, ← zpow_natCast (c ^ b), ← zpow_mul, ← zpow_mul, ← zpow_one_add]
    congr 1
    linear_combination hdet
  have hC : (C ((c ^ d : kˣ) : k) ^ i : MvPolynomial (Fin 2) k) =
      C (c : k) * C ((c ^ b : kˣ) : k) ^ j := by
    rw [← map_pow, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, hu]
  rw [fibreArcHom]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_pow, aeval_X,
    aeval_C, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination X 0 ^ (i * j) * hC

end Ring

section Link

variable {k : Type u} [Field k]

/-- A multiplicative seminorm on `k[x, y]`, as a seminorm on the ring of sections of `𝔸² = Spec k[x, y]`. -/
noncomputable def planeSeminormSection (v : MulRingSeminorm (MvPolynomial (Fin 2) k)) :
    MulRingSeminorm Γ(Spec (.of (MvPolynomial (Fin 2) k)), ⊤) where
  toFun f := v ((Scheme.ΓSpecIso _).hom.hom f)
  map_zero' := by simp
  add_le' f g := by rw [map_add]; exact map_add_le_add _ _ _
  neg' f := by rw [map_neg, map_neg_eq_map]
  map_one' := by simp
  map_mul' f g := by rw [map_mul, map_mul]

variable (k) in
/-- The point of `𝔸²^beth` given by a multiplicative seminorm `v ≤ 1` on `k[x, y]`. -/
noncomputable def planeSeminormBethPoint (v : MulRingSeminorm (MvPolynomial (Fin 2) k))
    (hv : ∀ f, v f ≤ 1) : BethPoint (Spec (.of (MvPolynomial (Fin 2) k))) :=
  BethPoint.ofSeminorm (isAffineOpen_top _) (planeSeminormSection v) fun _ => hv _

theorem planeSeminormBethPoint_sectionValue (v : MulRingSeminorm (MvPolynomial (Fin 2) k))
    (hv : ∀ f, v f ≤ 1) (q : MvPolynomial (Fin 2) k) :
    BethPoint.sectionValue ⊤ (planeSeminormBethPoint k v hv) (planeSection k q) = v q := by
  refine (BethPoint.sectionValue_of_mem (U := ⊤) (w := planeSeminormBethPoint k v hv) trivial
    _).trans ?_
  refine (BethPoint.ofSeminorm_germ (isAffineOpen_top _) (planeSeminormSection v)
    (fun _ => hv _) trivial _).trans ?_
  exact congrArg (fun g => v g)
    (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) k))) q)

variable (k) in
/-- The point of the link of `(𝔸², x y)` given by a multiplicative seminorm `v ≤ 1` on `k[x, y]` with `v(x y) = e⁻¹`. -/
noncomputable def planeSeminormPoint (v : MulRingSeminorm (MvPolynomial (Fin 2) k))
    (hv : ∀ f, v f ≤ 1) (hxy : v (X 0 * X 1) = Real.exp (-1)) :
    LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) where
  toBethPoint := planeSeminormBethPoint k v hv
  idealNorm_boundary := by
    change (planeSeminormBethPoint k v hv).idealNorm (Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {planeSection k (X 0 * X 1)})) = _
    rw [idealNorm_ofIdealTop_span_singleton, planeSeminormBethPoint_sectionValue, hxy]

theorem planeValue_planeSeminormPoint (v : MulRingSeminorm (MvPolynomial (Fin 2) k))
    (hv : ∀ f, v f ≤ 1) (hxy : v (X 0 * X 1) = Real.exp (-1)) (q : MvPolynomial (Fin 2) k) :
    planeValue (planeSeminormPoint k v hv hxy) q = v q :=
  planeSeminormBethPoint_sectionValue v hv q

/-- A family of points of the link given by seminorms is continuous when every value is (Proposition 7.3.4(1)). -/
theorem continuous_planeSeminormPoint {T : Type*} [TopologicalSpace T]
    (v : T → MulRingSeminorm (MvPolynomial (Fin 2) k)) (hv : ∀ s f, v s f ≤ 1)
    (hxy : ∀ s, v s (X 0 * X 1) = Real.exp (-1)) (hc : ∀ q, Continuous fun s => v s q) :
    Continuous fun s => planeSeminormPoint k (v s) (hv s) (hxy s) := by
  refine LinkPoint.isEmbedding_sectionValue_top.continuous_iff.mpr (continuous_pi fun f => ?_)
  simp only [Function.comp_def]
  change Continuous fun s => BethPoint.sectionValue ⊤ (planeSeminormBethPoint k (v s) (hv s)) f
  have h : ∀ s, BethPoint.sectionValue ⊤ (planeSeminormBethPoint k (v s) (hv s)) f =
      v s ((Scheme.ΓSpecIso _).hom.hom f) := fun s => by
    have := planeSeminormBethPoint_sectionValue (v s) (hv s) ((Scheme.ΓSpecIso _).hom.hom f)
    rwa [planeSection, Iso.hom_inv_id_apply] at this
  simp only [h]
  exact hc _

/-- `a(w_a) = a` for `0 ≤ a ≤ 1`. -/
theorem segmentParam_segmentPoint {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    segmentParam (segmentPoint k a) = a := by
  rw [segmentParam, planeValue_segmentPoint, segmentClamp_of_mem ha0 ha1, segmentSeminorm_X_zero,
    Real.log_exp, neg_neg]

/-- `a(w) = a` exactly when `|x|_w = e^{-a}`. -/
theorem segmentParam_eq_iff (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (a : ℝ) : segmentParam w = a ↔ planeValue w (X 0) = Real.exp (-a) := by
  rw [planeValue_X_zero_eq, Real.exp_eq_exp, neg_inj]

/-! ### E4 -/

theorem sqrt_two_sub_one_mem : 0 ≤ √2 - 1 ∧ √2 - 1 ≤ 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- Example 7.5.6(5) and Example 7.2.8 of Volume 10 of the handbook: E4, the monomial point with weights `(1, √2)` normalized by `|x y| = e⁻¹`, has weights `(1/(1 + √2), √2/(1 + √2)) = (√2 - 1, 2 - √2)`, so it is the point `w_{√2 - 1}` of the skeleton segment. -/
theorem planeValue_segmentPoint_sqrt_two_sub_one :
    planeValue (segmentPoint k (√2 - 1)) (X 0) = Real.exp (-(1 / (1 + √2))) ∧
      planeValue (segmentPoint k (√2 - 1)) (X 1) = Real.exp (-(√2 / (1 + √2))) := by
  obtain ⟨h0, h1⟩ := sqrt_two_sub_one_mem
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + √2 := by positivity
  rw [planeValue_segmentPoint, planeValue_segmentPoint, segmentClamp_of_mem h0 h1,
    segmentSeminorm_X_zero, segmentSeminorm_X_one]
  constructor <;> congr 1 <;> field_simp <;> nlinarith

/-- Example 7.5.6(5) of Volume 10 of the handbook: E4 is the only point of the link of `(𝔸², x y)` with `|x| = e^{-(√2 - 1)}`, since `√2 - 1` is irrational (Example 7.5.6(3)). -/
theorem eq_segmentPoint_sqrt_two_sub_one
    (w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k))
    (hw : planeValue w (X 0) = Real.exp (-(√2 - 1))) : w = segmentPoint k (√2 - 1) := by
  have ha : segmentParam w = √2 - 1 := (segmentParam_eq_iff w _).mpr hw
  have hirr : Irrational (segmentParam w) := by
    rw [ha]
    simpa using irrational_sqrt_two.sub_intCast 1
  rw [eq_segmentPoint_of_irrational w hirr, ha]

/-! ### The branches over a rational point -/

/-- The branch `B_c = {w : a(w) = a, |y^i - c x^j|_w < e^{-i j/(i + j)}}` of the fibre over `w_a`, `a = i/(i + j)`, at the closed point `v = c` of `𝔾_m` (Example 7.5.6(6)). -/
def fibreBranchSet (i j : ℕ) (c : k) :
    Set (LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :=
  {w | planeValue w (X 0) = Real.exp (-fibreParam i j) ∧
    planeValue w (X 1 ^ i - C c * X 0 ^ j) < Real.exp (-((i : ℝ) * j / (i + j)))}

/-- The branch `B_c` is open in the fibre `F_a = {w : a(w) = a}`. -/
theorem exists_isOpen_fibreBranchSet (i j : ℕ) (c : k) :
    ∃ U, IsOpen U ∧ fibreBranchSet i j c = {w | segmentParam w = fibreParam i j} ∩ U := by
  refine ⟨{w | planeValue w (X 1 ^ i - C c * X 0 ^ j) < Real.exp (-((i : ℝ) * j / (i + j)))},
    isOpen_lt (continuous_planeValue _) continuous_const, ?_⟩
  ext w
  simp only [fibreBranchSet, Set.mem_ofPred_eq, Set.mem_inter_iff, segmentParam_eq_iff]

/-- `w_a` does not lie on any branch: both monomials of `y^i - c x^j` have value `e^{-i j/(i + j)}` at `w_a`. -/
theorem segmentPoint_notMem_fibreBranchSet {i j : ℕ} (hij : 0 < i + j) {c : k} (hc : c ≠ 0) :
    segmentPoint k (fibreParam i j) ∉ fibreBranchSet i j c := by
  rintro ⟨-, hlt⟩
  have hpos : 0 < (i : ℝ) + j := by exact_mod_cast hij
  have hne : Finsupp.single (1 : Fin 2) i ≠ Finsupp.single 0 j := by
    rw [Ne, Finsupp.single_eq_single_iff]
    rintro (⟨h, -⟩ | ⟨h1, h2⟩)
    · exact absurd h (by decide)
    · omega
  have hmem : Finsupp.single 0 j ∈ (X 1 ^ i - C c * X 0 ^ j : MvPolynomial (Fin 2) k).support := by
    rw [mem_support_iff, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_pow,
      ite_eq_right_iff.mpr fun h => absurd h hne]
    simp [hc]
  have hle := exp_segmentWeight_le (fibreParam i j) hmem
  rw [planeValue_segmentPoint, segmentClamp_of_mem fibreParam_nonneg fibreParam_le_one] at hlt
  refine (hle.trans_lt hlt).ne (congrArg Real.exp ?_)
  simp only [segmentWeight, fibreParam, Finsupp.single_eq_same, Finsupp.single_apply]
  simp only [show ((0 : Fin 2) = 1) ↔ False by decide, ite_false, Nat.cast_zero, mul_zero,
    add_zero]
  field_simp

/-- The branches at distinct points `c ≠ c'` are disjoint: on both, `|(c' - c) x^j| = e^{-i j/(i + j)}` would be less than `e^{-i j/(i + j)}` by the ultrametric inequality. -/
theorem disjoint_fibreBranchSet {i j : ℕ} {c c' : k} (hcc : c ≠ c') :
    Disjoint (fibreBranchSet i j c) (fibreBranchSet i j c') := by
  refine Set.disjoint_left.mpr fun w h h' => ?_
  set v := planeValueSeminorm w
  have hv : ∀ q, v q = planeValue w q := planeValueSeminorm_apply w
  have hb : ∀ q, v q ≤ 1 := fun q => (hv q).trans_le (planeValue_le_one w q)
  have hval : v ((X 1 ^ i - C c * X 0 ^ j) - (X 1 ^ i - C c' * X 0 ^ j)) =
      Real.exp (-((i : ℝ) * j / (i + j))) := by
    have : (X 1 ^ i - C c * X 0 ^ j) - (X 1 ^ i - C c' * X 0 ^ j) =
        (C (c' - c) * X 0 ^ j : MvPolynomial (Fin 2) k) := by
      rw [C_sub]
      ring
    have hC := seminorm_map_C_of_ne_zero v hb (RingHom.id _) (sub_ne_zero.mpr hcc.symm)
    rw [RingHom.id_apply] at hC
    rw [this, map_mul, map_pow, hC, one_mul, hv, h.1, ← Real.exp_nat_mul, fibreParam]
    congr 1
    ring
  have hle : v ((X 1 ^ i - C c * X 0 ^ j) - (X 1 ^ i - C c' * X 0 ^ j)) ≤
      max (v (X 1 ^ i - C c * X 0 ^ j)) (v (X 1 ^ i - C c' * X 0 ^ j)) := by
    rw [sub_eq_add_neg, ← map_neg_eq_map v (X 1 ^ i - C c' * X 0 ^ j)]
    exact isNonarchimedean_planeValueSeminorm w _ _
  rw [hval, hv, hv] at hle
  exact (hle.trans_lt (max_lt h.2 h'.2)).false

variable (k) in
/-- The branch point `w_{c, s}` of `B_c` at distance `s ≥ 0` from `w_a` (`s` clamped to `[0, ∞)`): the point `f ↦ |f(u^i (c + w)^b, u^j (c + w)^d)|` with `|u| = e^{-1/(i + j)}` and `|w| = e^{-s}`, for `i d - j b = 1`. It is monomial in the parameters `(u, v - c)` with weights `(1/(i + j), s)`. -/
noncomputable def fibreBranchPoint {i j d b : ℕ} (hdet : i * d = j * b + 1) (c : kˣ) (s : ℝ) :
    LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) :=
  planeSeminormPoint k (fibreSeminorm k i j d b c (max s 0))
    (fibreSeminorm_le_one d b (c : k) (le_max_right _ _))
    (fibreSeminorm_X_mul_X hdet c.ne_zero (le_max_right _ _))

theorem planeValue_fibreBranchPoint {i j d b : ℕ} (hdet : i * d = j * b + 1) (c : kˣ) (s : ℝ)
    (q : MvPolynomial (Fin 2) k) :
    planeValue (fibreBranchPoint k hdet c s) q = fibreSeminorm k i j d b c (max s 0) q :=
  planeValue_planeSeminormPoint _ _ _ q

/-- The branch points `w_{c, s}` depend continuously on `s`. -/
theorem continuous_fibreBranchPoint {i j d b : ℕ} (hdet : i * d = j * b + 1) (c : kˣ) :
    Continuous (fibreBranchPoint k hdet c) :=
  continuous_planeSeminormPoint (fun s => fibreSeminorm k i j d b c (max s 0)) _ _
    fun q => (continuous_fibreSeminorm d b (c : k) q).comp (continuous_id.max continuous_const)

/-- The branch point at distance `0` is `w_a`. -/
theorem fibreBranchPoint_zero {i j d b : ℕ} (hdet : i * d = j * b + 1) (c : kˣ) :
    fibreBranchPoint k hdet c 0 = segmentPoint k (fibreParam i j) := by
  refine eq_of_planeValue_eq fun q => ?_
  rw [planeValue_fibreBranchPoint, planeValue_segmentPoint,
    segmentClamp_of_mem fibreParam_nonneg fibreParam_le_one, max_self,
    fibreSeminorm_zero hdet c.ne_zero]

/-- For `s > 0` the branch point `w_{c, s}` lies on the branch `B_c`: `|y^i - c x^j| = e^{-i j/(i + j) - s}`. -/
theorem fibreBranchPoint_mem_fibreBranchSet {i j d b : ℕ} (hdet : i * d = j * b + 1) (c : kˣ)
    {s : ℝ} (hs : 0 < s) : fibreBranchPoint k hdet c s ∈ fibreBranchSet i j (c : k) := by
  refine ⟨?_, ?_⟩
  · rw [planeValue_fibreBranchPoint, fibreSeminorm_X_zero d b c.ne_zero (le_max_right _ _)]
  · rw [planeValue_fibreBranchPoint, max_eq_left hs.le, fibreSeminorm_branch hdet c.ne_zero hs.le]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith))

/-- Example 7.5.6(6) and (7) of Volume 10 of the handbook, given `i d - j b = 1`: the point `w_a`, `a = i/(i + j)`, lies in the closure of every branch `B_c`, since `w_{c, s} → w_{c, 0} = w_a` as `s → 0`. -/
theorem segmentPoint_mem_closure_fibreBranchSet_of_det {i j d b : ℕ} (hdet : i * d = j * b + 1)
    (c : kˣ) : segmentPoint k (fibreParam i j) ∈ closure (fibreBranchSet i j (c : k)) := by
  rw [← fibreBranchPoint_zero hdet c]
  have ht : Tendsto (fibreBranchPoint k hdet c) (𝓝[>] 0) (𝓝 (fibreBranchPoint k hdet c 0)) :=
    ((continuous_fibreBranchPoint hdet c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht
    (eventually_nhdsWithin_of_forall fun s hs => fibreBranchPoint_mem_fibreBranchSet hdet c hs)

/-- For `i ≥ 1` coprime to `j` there are `d, b ∈ ℕ` with `i d = j b + 1`. -/
theorem exists_nat_det {i j : ℕ} (hi : 0 < i) (hij : Nat.Coprime i j) :
    ∃ d b : ℕ, i * d = j * b + 1 := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hij
  set N : ℤ := |u| + |v|
  have hu : 0 ≤ u + j * N := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : (0 : ℤ) < i := by exact_mod_cast hi
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul] at huv ⊢
      nlinarith
    · have : (1 : ℤ) ≤ j := by exact_mod_cast hj
      nlinarith [neg_abs_le u, abs_nonneg v, abs_nonneg u,
        mul_nonneg (sub_nonneg.mpr this) (add_nonneg (abs_nonneg u) (abs_nonneg v))]
  have hb : 0 ≤ -v + i * N := by
    have : (1 : ℤ) ≤ i := by exact_mod_cast hi
    nlinarith [le_abs_self v, abs_nonneg v, abs_nonneg u,
      mul_nonneg (sub_nonneg.mpr this) (add_nonneg (abs_nonneg u) (abs_nonneg v))]
  refine ⟨(u + j * N).toNat, (-v + i * N).toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hb]
  linear_combination huv

/-- Example 7.5.6(6) and (7) of Volume 10 of the handbook: for `i ≥ 1` coprime to `j`, the point `w_a`, `a = i/(i + j)`, lies in the closure of every branch `B_c`, `c ∈ kˣ`. For `a = 1` (`i = 1`, `j = 0`) the branch points are the points `u_s^{(c)}` of Example 7.4.6, monomial in `(x, y - c)` with weights `(1, s)`. -/
theorem segmentPoint_mem_closure_fibreBranchSet {i j : ℕ} (hi : 0 < i) (hij : Nat.Coprime i j)
    (c : kˣ) : segmentPoint k (fibreParam i j) ∈ closure (fibreBranchSet i j (c : k)) := by
  obtain ⟨d, b, hdet⟩ := exists_nat_det hi hij
  exact segmentPoint_mem_closure_fibreBranchSet_of_det hdet c

variable (k) in
/-- The end `f ↦ e^{-ord_t f(c^b t^i, c^d t^j)/(i + j)}` of the branch `B_c`, for `i d - j b = 1` in `ℤ`. -/
noncomputable def fibreArcPoint {i j : ℕ} {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1) (c : kˣ) :
    LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) :=
  planeSeminormPoint k (fibreArcSeminorm k i j d b c) (fibreArcSeminorm_le_one d b c)
    (fibreArcSeminorm_X_mul_X hdet c)

theorem planeValue_fibreArcPoint_apply {i j : ℕ} {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1)
    (c : kˣ) (q : MvPolynomial (Fin 2) k) :
    planeValue (fibreArcPoint k hdet c) q = fibreArcSeminorm k i j d b c q :=
  planeValue_planeSeminormPoint _ _ _ q

/-- `y^i - c x^j` lies in the kernel of the end of the branch. -/
theorem planeValue_fibreArcPoint {i j : ℕ} {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1) (c : kˣ) :
    planeValue (fibreArcPoint k hdet c) (X 1 ^ i - C (c : k) * X 0 ^ j) = 0 := by
  rw [planeValue_fibreArcPoint_apply, fibreArcSeminorm_apply, fibreArcHom_branch hdet, map_zero]

/-- The end of the branch lies on the branch `B_c`. -/
theorem fibreArcPoint_mem_fibreBranchSet {i j : ℕ} {d b : ℤ} (hdet : (i : ℤ) * d = j * b + 1)
    (c : kˣ) : fibreArcPoint k hdet c ∈ fibreBranchSet i j (c : k) := by
  refine ⟨?_, ?_⟩
  · rw [planeValue_fibreArcPoint_apply, fibreArcSeminorm_X_zero]
  · rw [planeValue_fibreArcPoint]
    exact Real.exp_pos _

/-- Example 7.5.6(8) of Volume 10 of the handbook: for `0 ≤ a ≤ 1`, the fibre `{w : a(w) = a}` of the retraction over `w_a` is the single point `w_a` exactly when `a` is irrational. For irrational `a` this is Example 7.5.6(3). For rational `a = i/(i + j)` in lowest terms, the end of a branch is a second point of the fibre: it has `y^i - x^j` in its kernel, and `w_a` does not. -/
theorem fibre_eq_singleton_iff_irrational {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) | segmentParam w = a} =
      {segmentPoint k a} ↔ Irrational a := by
  constructor
  · intro h
    by_contra hirr
    obtain ⟨q, rfl⟩ : (a : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := by
      by_contra hq
      exact hirr hq
    have hq0 : 0 ≤ q := by exact_mod_cast ha0
    have hq1 : q ≤ 1 := by exact_mod_cast ha1
    set i := q.num.toNat
    have hnum : (i : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    have hle : i ≤ q.den := by
      have : q.num ≤ q.den := Rat.num_le_denom_iff.mpr hq1
      omega
    set j := q.den - i
    have hcop : Nat.Coprime i j := by
      have hc : Nat.Coprime q.num.natAbs q.den := q.reduced
      have : q.num.natAbs = i := by omega
      rw [this] at hc
      exact (Nat.coprime_sub_self_right hle).mpr hc
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have hdet : (i : ℤ) * u = j * (-v) + 1 := by linear_combination huv
    have hparam : fibreParam i j = (q : ℝ) := by
      have hden : (i : ℝ) + j = q.den := by
        have : i + j = q.den := by omega
        exact_mod_cast this
      rw [fibreParam, hden, Rat.cast_def]
      congr 1
      exact_mod_cast hnum
    have hmem : fibreArcPoint k hdet 1 ∈ {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k)))
        (crossingIdeal k) | segmentParam w = q} := by
      rw [Set.mem_ofPred_eq, segmentParam_eq_iff, ← hparam]
      exact (fibreArcPoint_mem_fibreBranchSet hdet 1).1
    rw [h, Set.mem_singleton_iff] at hmem
    have hij : 0 < i + j := by
      have := cast_add_pos_of_det_int hdet
      exact_mod_cast this
    have hmem2 := fibreArcPoint_mem_fibreBranchSet (k := k) hdet 1
    rw [hmem, ← hparam, Units.val_one] at hmem2
    exact segmentPoint_notMem_fibreBranchSet hij one_ne_zero hmem2
  · intro ha
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      rw [eq_segmentPoint_of_irrational w (hw ▸ ha), hw]
    · rintro rfl
      exact segmentParam_segmentPoint ha0 ha1

end Link

end Singularity
