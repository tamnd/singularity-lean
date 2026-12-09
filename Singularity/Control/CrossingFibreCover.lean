/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Singularity.Control.CrossingFibre

/-!
# E6: the fibre over a rational point is `w_a` together with the branches `B_q`

Example 7.5.6(6) of Volume 10 decomposes the fibre `F_a = {w : a(w) = a}` of the link of the
coordinate cross `(𝔸², (xy))` over a rational point `a = i/(i + j)` of the open segment, with
`i, j ≥ 1` coprime, as `F_a = {w_a} ⊔ ⨆_q B_q`, with one open branch `B_q` for each closed point `q`
of `𝔾_m`. `Singularity/Control/CrossingFibre.lean` treats the branches at the rational points
`v = c`. This file treats every closed point `q`, given by a monic irreducible `g ∈ k[v]` with
`g ≠ v` of any degree `n`, and proves that the branches cover `F_a \ {w_a}`.

In the coordinates `u = x^d y^{-b}`, `v = y^i x^{-j}` of the book, `g(v) = x^{-j n} G_g(x, y)` with
`G_g = x^{j n} g(y^i/x^j)` (`Singularity.fibreForm`), and `|x^{j n}|` is constant on `F_a`. So the
branch `B_q = {w ∈ F_a : |g(v)|_w < 1}` of the book is `{w ∈ F_a : |G_g|_w < e^{-i j n/(i + j)}}`
(`Singularity.fibreBranch`). For `g = v - c` it is the branch `Singularity.fibreBranchSet` of
`Singularity/Control/CrossingFibre.lean` (`Singularity.fibreBranch_X_sub_C`).

The proof that the branches cover `F_a \ {w_a}` avoids the identification of `F_a` with the link of
`(𝔸¹ × 𝔾_m, u = 0)`. Give `x` and `y` the weights `i` and `j`. Every point `w ∈ F_a` has
`|f|_w ≤ |f|_{w_a}` for all `f` (Example 7.5.6(2)). If `w` lies on no branch, then
`|G_g|_w = e^{-i j n/(i + j)}` for every `g`,
hence for every product of such `g` and of `v`, by unique factorization in `k[v]`. Every weighted
homogeneous `f ≠ 0` of weight `m` becomes such a form `G_h` after multiplication by a monomial
`x^α y^β`, since `i` and `j` are coprime (`Singularity.exists_fibreForm_eq`); so
`|f|_w = e^{-m/(i + j)} = |f|_{w_a}`. Then `|f|_w = |f|_{w_a}` for every `f`, by the ultrametric
inequality applied to the component of `f` of least weight, and `w = w_a`.

## Main definitions

* `Singularity.fibreForm`: the form `x^{j N} h(y^i/x^j)` of a polynomial `h` of degree at most `N`.
* `Singularity.fibreBranch`: the branch `B_q` of `F_a` at the closed point `g = 0` of `𝔾_m`.

## Main results

* `Singularity.eq_segmentSeminorm_of_forall_fibreForm`: a bounded ultrametric seminorm on `k[x, y]`
  with `|x| = e^{-a}`, `|y| = e^{-(1 - a)}` and `|G_g| = e^{-i j n/(i + j)}` for every monic
  irreducible `g ≠ v` is `w_a`.
* `Singularity.setOf_segmentParam_eq_fibreParam`: Example 7.5.6(6), `F_a = {w_a} ∪ ⋃_q B_q`.
* `Singularity.segmentPoint_notMem_fibreBranch`, `Singularity.disjoint_fibreBranch`,
  `Singularity.exists_isOpen_fibreBranch`: `w_a ∉ B_q`, the branches are pairwise disjoint and open
  in `F_a`.
* `Singularity.existsUnique_mem_fibreBranch`: every point of `F_a \ {w_a}` lies on exactly one
  branch.

## Choices

The book also shows that each `B_q` is nonempty and has `w_a` in its closure, through the segment of
monomial points in the parameters `(u, g_q)`. For `q` of degree one this is
`Singularity.segmentPoint_mem_closure_fibreBranchSet`. For every closed point `q`, of any degree,
it is `Singularity.segmentPoint_mem_closure_fibreBranch` in `CrossingFibreBranch`, through a base
change to the residue field of `q`.
-/

open AlgebraicGeometry MvPolynomial

universe u

namespace Singularity

section Ring

variable (k : Type u) [Field k] (i j : ℕ)

/-- The form `G_h = x^{j N} h(y^i/x^j) = ∑ h_l y^{i l} x^{j (N - l)}` of a polynomial `h` of degree
at most `N`: the homogenization of `h` in degree `N`, with `y^i` and `x^j` substituted. -/
noncomputable def fibreForm (h : Polynomial k) (N : ℕ) : MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval ![X 1 ^ i, X 0 ^ j] (h.homogenize N)

/-- The value `e^{-i j N/(i + j)}` of the forms `G_h` of degree `N` at `w_a`. -/
noncomputable def fibreScale (N : ℕ) : ℝ :=
  Real.exp (-((i : ℝ) * j * N / (i + j)))

/-- The weights `(i, j)` of `x` and `y`. -/
def fibreWeight : Fin 2 → ℕ :=
  ![i, j]

variable {k i j}

theorem weight_fibreWeight (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (fibreWeight i j) d = d 0 * i + d 1 * j := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, fibreWeight]

theorem segmentWeight_fibreParam (hij : (i : ℝ) + j ≠ 0) (d : Fin 2 →₀ ℕ) :
    segmentWeight (fibreParam i j) d = (Finsupp.weight (fibreWeight i j) d : ℝ) / (i + j) := by
  rw [segmentWeight, one_sub_fibreParam hij, fibreParam, weight_fibreWeight]
  push_cast
  field_simp

theorem fibreScale_pos (N : ℕ) : 0 < fibreScale i j N :=
  Real.exp_pos _

theorem fibreScale_zero : fibreScale i j 0 = 1 := by
  simp [fibreScale]

theorem fibreScale_add (M N : ℕ) :
    fibreScale i j (M + N) = fibreScale i j M * fibreScale i j N := by
  rw [fibreScale, fibreScale, fibreScale, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- `|x|^p = e^{-i p/(i + j)}` at `w_a`. -/
theorem exp_fibreParam_pow (p : ℕ) :
    Real.exp (-fibreParam i j) ^ p = Real.exp (-((i : ℝ) * p / (i + j))) := by
  rw [← Real.exp_nat_mul, fibreParam]
  congr 1
  ring

/-- `|y|^q = e^{-j q/(i + j)}` at `w_a`. -/
theorem exp_one_sub_fibreParam_pow (hij : (i : ℝ) + j ≠ 0) (q : ℕ) :
    Real.exp (-(1 - fibreParam i j)) ^ q = Real.exp (-((j : ℝ) * q / (i + j))) := by
  rw [← Real.exp_nat_mul, one_sub_fibreParam hij]
  congr 1
  ring

theorem fibreForm_add (p q : Polynomial k) (N : ℕ) :
    fibreForm k i j (p + q) N = fibreForm k i j p N + fibreForm k i j q N := by
  rw [fibreForm, Polynomial.homogenize_add, map_add]
  rfl

theorem fibreForm_mul {p q : Polynomial k} {M N : ℕ} (hp : p.natDegree ≤ M) (hq : q.natDegree ≤ N) :
    fibreForm k i j (p * q) (M + N) = fibreForm k i j p M * fibreForm k i j q N := by
  rw [fibreForm, Polynomial.homogenize_mul p q hp hq, map_mul]
  rfl

theorem fibreForm_C_mul (c : k) (p : Polynomial k) (N : ℕ) :
    fibreForm k i j (Polynomial.C c * p) N = C c * fibreForm k i j p N := by
  rw [fibreForm, Polynomial.homogenize_C_mul, map_mul, MvPolynomial.aeval_C]
  rfl

theorem fibreForm_C (c : k) (N : ℕ) : fibreForm k i j (Polynomial.C c) N = C c * X 0 ^ (j * N) := by
  simp [fibreForm, Polynomial.homogenize_C, pow_mul]

theorem fibreForm_one (N : ℕ) : fibreForm k i j 1 N = X 0 ^ (j * N) := by
  simp [fibreForm, Polynomial.homogenize_one, pow_mul]

theorem fibreForm_X : fibreForm k i j Polynomial.X 1 = X 1 ^ i := by
  simp [fibreForm, Polynomial.homogenize_X one_ne_zero]

/-- `G_{v - c} = y^i - c x^j`. -/
theorem fibreForm_X_sub_C (c : k) :
    fibreForm k i j (Polynomial.X - Polynomial.C c) 1 = X 1 ^ i - C c * X 0 ^ j := by
  rw [fibreForm, Polynomial.homogenize_sub, Polynomial.homogenize_X one_ne_zero,
    Polynomial.homogenize_C]
  simp

/-- Raising the degree `N` multiplies `G_h` by a power of `x`. -/
theorem fibreForm_of_le {h : Polynomial k} {N : ℕ} (hN : h.natDegree ≤ N) :
    fibreForm k i j h N = fibreForm k i j h h.natDegree * X 0 ^ (j * (N - h.natDegree)) := by
  have e := fibreForm_mul (k := k) (i := i) (j := j) (le_refl h.natDegree)
    (Polynomial.natDegree_one.trans_le (Nat.zero_le (N - h.natDegree)))
  rw [mul_one, Nat.add_sub_cancel' hN, fibreForm_one] at e
  exact e

/-- `G_h` is weighted homogeneous of weight `i j N`. -/
theorem isWeightedHomogeneous_fibreForm (h : Polynomial k) (N : ℕ) :
    IsWeightedHomogeneous (fibreWeight i j) (fibreForm k i j h N) (i * j * N) := by
  rw [fibreForm, (h.homogenize N).as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  have hdeg : s 0 + s 1 = N := by
    simp [(Polynomial.isHomogeneous_homogenize (n := N) h).degree_eq_sum_deg_support hs,
      ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    MvPolynomial.algebraMap_eq]
  have e := (isWeightedHomogeneous_C (fibreWeight i j) ((h.homogenize N).coeff s)).mul
    ((((isWeightedHomogeneous_X k (fibreWeight i j) 1).pow i).pow (s 0)).mul
      (((isWeightedHomogeneous_X k (fibreWeight i j) 0).pow j).pow (s 1)))
  convert e using 1
  simp only [fibreWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, zero_add]
  rw [← hdeg]
  ring

/-- `G_h(1, v) = h(v^i)`. -/
theorem aeval_fibreForm {h : Polynomial k} {N : ℕ} (hN : h.natDegree ≤ N) :
    MvPolynomial.aeval ![(1 : Polynomial k), Polynomial.X] (fibreForm k i j h N) =
      Polynomial.expand k i h := by
  have e : (MvPolynomial.aeval ![(1 : Polynomial k), Polynomial.X]).comp
      (MvPolynomial.aeval ![(X 1 : MvPolynomial (Fin 2) k) ^ i, X 0 ^ j]) =
      (Polynomial.expand k i).comp (MvPolynomial.aeval ![Polynomial.X, 1]) := by
    refine MvPolynomial.algHom_ext fun t => ?_
    fin_cases t <;> simp
  rw [fibreForm, ← AlgHom.comp_apply, e, AlgHom.comp_apply, Polynomial.aeval_homogenize_X_one h hN]

theorem fibreForm_ne_zero (hi : 0 < i) {h : Polynomial k} (hh : h ≠ 0) {N : ℕ}
    (hN : h.natDegree ≤ N) : fibreForm k i j h N ≠ 0 := fun h0 => by
  have e := aeval_fibreForm (i := i) (j := j) hN
  rw [h0, map_zero, eq_comm, Polynomial.expand_eq_zero hi] at e
  exact hh e

/-- The value of `w_a` at a weighted homogeneous polynomial `f ≠ 0` of weight `m` is
`e^{-m/(i + j)}`. -/
theorem segmentSeminorm_of_isWeightedHomogeneous (hij : (i : ℝ) + j ≠ 0)
    {f : MvPolynomial (Fin 2) k} {m : ℕ} (hf : IsWeightedHomogeneous (fibreWeight i j) f m)
    (hf0 : f ≠ 0) : segmentSeminorm k (fibreParam i j) f = Real.exp (-(m / ((i : ℝ) + j))) := by
  have hne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hf0)
  have hval : ∀ d ∈ f.support,
      Real.exp (-segmentWeight (fibreParam i j) d) = Real.exp (-(m / ((i : ℝ) + j))) :=
    fun d hd => by rw [segmentWeight_fibreParam hij, hf (mem_support_iff.1 hd)]
  rw [segmentSeminorm_eq_sup' _ hne]
  obtain ⟨d, hd⟩ := hne
  exact le_antisymm (Finset.sup'_le _ _ fun d hd => (hval d hd).le)
    ((hval d hd).symm.trans_le
      (Finset.le_sup' (fun t => Real.exp (-segmentWeight (fibreParam i j) t)) hd))

theorem segmentSeminorm_le_of_isWeightedHomogeneous (hij : (i : ℝ) + j ≠ 0)
    {f : MvPolynomial (Fin 2) k} {m : ℕ} (hf : IsWeightedHomogeneous (fibreWeight i j) f m) :
    segmentSeminorm k (fibreParam i j) f ≤ Real.exp (-(m / ((i : ℝ) + j))) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [map_zero]
    exact (Real.exp_pos _).le
  · exact (segmentSeminorm_of_isWeightedHomogeneous hij hf hf0).le

/-- The value of `w_a` at `G_h` is at most `e^{-i j N/(i + j)}`, with equality for `h ≠ 0` of degree
at most `N`. -/
theorem segmentSeminorm_fibreForm_le (hij : (i : ℝ) + j ≠ 0) (h : Polynomial k) (N : ℕ) :
    segmentSeminorm k (fibreParam i j) (fibreForm k i j h N) ≤ fibreScale i j N := by
  refine (segmentSeminorm_le_of_isWeightedHomogeneous hij
    (isWeightedHomogeneous_fibreForm h N)).trans_eq ?_
  rw [fibreScale]
  push_cast
  ring_nf

theorem segmentSeminorm_fibreForm (hi : 0 < i) (h : Polynomial k) (hh : h ≠ 0) {N : ℕ}
    (hN : h.natDegree ≤ N) :
    segmentSeminorm k (fibreParam i j) (fibreForm k i j h N) = fibreScale i j N := by
  have hij : (i : ℝ) + j ≠ 0 := by positivity
  rw [segmentSeminorm_of_isWeightedHomogeneous hij (isWeightedHomogeneous_fibreForm h N)
    (fibreForm_ne_zero hi hh hN), fibreScale]
  push_cast
  ring_nf

/-- A monomial `c x^{t₀} y^{t₁}` is `C c * x^{t₀} * y^{t₁}`. -/
theorem monomial_eq_C_mul_X_zero_pow_mul (t : Fin 2 →₀ ℕ) (c : k) :
    monomial t c = C c * X 0 ^ t 0 * X 1 ^ t 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

/-- For coprime `i, j ≥ 1`, a weighted homogeneous `f ≠ 0` of weight `m` becomes a form `G_h` after
multiplication by a monomial `x^α y^β`: the exponents of `f` are congruent to each other modulo `j`
in `x` and modulo `i` in `y`. -/
theorem exists_fibreForm_eq (hi : 0 < i) (hj : 0 < j) (hcop : Nat.Coprime i j)
    {f : MvPolynomial (Fin 2) k} {m : ℕ} (hf : IsWeightedHomogeneous (fibreWeight i j) f m)
    (hf0 : f ≠ 0) : ∃ (α β N : ℕ) (h : Polynomial k), h.natDegree ≤ N ∧
      X 0 ^ α * X 1 ^ β * f = fibreForm k i j h N ∧ i * j * N = m + i * α + j * β := by
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hf0)
  have hw : ∀ d ∈ f.support, d 0 * i + d 1 * j = m := fun d hd => by
    rw [← weight_fibreWeight]
    exact hf (mem_support_iff.1 hd)
  have hcop' : IsCoprime (j : ℤ) i := Nat.isCoprime_iff_coprime.2 hcop.symm
  have hcop'' : IsCoprime (i : ℤ) j := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hwt := hw t ht
  have hdx : ∀ d ∈ f.support, j' + 1 ∣ d 0 + j' * t 0 := fun d hd => by
    have hwd := hw d hd
    have e := congrArg (Nat.cast : ℕ → ℤ) (hwd.trans hwt.symm)
    push_cast at e
    have h1 : ((j' + 1 : ℕ) : ℤ) ∣ ((d 0 : ℤ) - t 0) * ((i' + 1 : ℕ) : ℤ) :=
      ⟨(t 1 : ℤ) - d 1, by push_cast; linear_combination e⟩
    obtain ⟨c, hc⟩ := hcop'.dvd_of_dvd_mul_right h1
    refine Int.natCast_dvd_natCast.1 ⟨c + t 0, ?_⟩
    push_cast at hc ⊢
    linear_combination hc
  have hdy : ∀ d ∈ f.support, i' + 1 ∣ d 1 + i' * t 1 := fun d hd => by
    have hwd := hw d hd
    have e := congrArg (Nat.cast : ℕ → ℤ) (hwd.trans hwt.symm)
    push_cast at e
    have h1 : ((i' + 1 : ℕ) : ℤ) ∣ ((d 1 : ℤ) - t 1) * ((j' + 1 : ℕ) : ℤ) :=
      ⟨(t 0 : ℤ) - d 0, by push_cast; linear_combination e⟩
    obtain ⟨c, hc⟩ := hcop''.dvd_of_dvd_mul_right h1
    refine Int.natCast_dvd_natCast.1 ⟨c + t 1, ?_⟩
    push_cast at hc ⊢
    linear_combination hc
  set e0 : (Fin 2 →₀ ℕ) → ℕ := fun d => (d 1 + i' * t 1) / (i' + 1)
  set e1 : (Fin 2 →₀ ℕ) → ℕ := fun d => (d 0 + j' * t 0) / (j' + 1)
  have he0 : ∀ d ∈ f.support, (i' + 1) * e0 d = d 1 + i' * t 1 := fun d hd =>
    Nat.mul_div_cancel' (hdy d hd)
  have he1 : ∀ d ∈ f.support, (j' + 1) * e1 d = d 0 + j' * t 0 := fun d hd =>
    Nat.mul_div_cancel' (hdx d hd)
  have hsum : ∀ d ∈ f.support, e0 d + e1 d = t 0 + t 1 := fun d hd => by
    have hwd := hw d hd
    have h0 := he0 d hd
    have h1 := he1 d hd
    refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.succ_pos i') (Nat.succ_pos j')) ?_
    zify at h0 h1 hwd hwt ⊢
    linear_combination (↑j' + 1) * h0 + (↑i' + 1) * h1 + hwd - hwt
  set F : MvPolynomial (Fin 2) k :=
    ∑ d ∈ f.support, C (f.coeff d) * X 0 ^ e0 d * X 1 ^ e1 d
  have hF : F.IsHomogeneous (t 0 + t 1) := IsHomogeneous.sum _ _ _ fun d hd => by
    rw [← hsum d hd]
    exact (isHomogeneous_C_mul_X_pow _ _ _).mul (isHomogeneous_X_pow _ _)
  set h : Polynomial k := MvPolynomial.aeval ![Polynomial.X, 1] F
  have hh : h.homogenize (t 0 + t 1) = F := Polynomial.homogenize_eq_of_isHomogeneous hF rfl
  refine ⟨j' * t 0, i' * t 1, t 0 + t 1, h, ?_, ?_, ?_⟩
  · simp only [h, F, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      mul_one, Polynomial.algebraMap_eq]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hsum d hd; omega)
  · rw [fibreForm, hh]
    conv_lhs => rw [f.as_sum]
    simp only [F, Finset.mul_sum, map_sum, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      algebraMap_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← pow_mul, ← pow_mul, he0 d hd, he1 d hd, monomial_eq_C_mul_X_zero_pow_mul]
    ring
  · rw [← hwt]
    ring

section Seminorm

variable (v : MulRingSeminorm (MvPolynomial (Fin 2) k)) (hna : IsNonarchimedean v)
  (hb : ∀ f, v f ≤ 1)

include hna hb in
/-- A bounded ultrametric seminorm `v` with `v(x) ≤ e^{-a}` and `v(y) ≤ e^{-(1 - a)}` has
`v(G_h) ≤ e^{-i j N/(i + j)}`. -/
theorem apply_fibreForm_le (hij : (i : ℝ) + j ≠ 0) (hx : v (X 0) ≤ Real.exp (-fibreParam i j))
    (hy : v (X 1) ≤ Real.exp (-(1 - fibreParam i j))) (h : Polynomial k) (N : ℕ) :
    v (fibreForm k i j h N) ≤ fibreScale i j N :=
  (apply_le_segmentSeminorm _ v hna hb hx hy _).trans (segmentSeminorm_fibreForm_le hij h N)

variable {v}

theorem apply_X_zero_pow_mul_X_one_pow (hij : (i : ℝ) + j ≠ 0)
    (hx : v (X 0) = Real.exp (-fibreParam i j)) (hy : v (X 1) = Real.exp (-(1 - fibreParam i j)))
    (α β : ℕ) (f : MvPolynomial (Fin 2) k) :
    v (X 0 ^ α * X 1 ^ β * f) =
      Real.exp (-(((i : ℝ) * α + j * β) / (i + j))) * v f := by
  rw [map_mul, map_mul, map_pow, map_pow, hx, hy, exp_fibreParam_pow,
    exp_one_sub_fibreParam_pow hij, ← Real.exp_add]
  congr 2
  ring

include hb in
/-- Under the hypothesis on monic irreducible `g ≠ v`, `v(G_h) ≥ e^{-i j n/(i + j)}` for every
`h ≠ 0` of degree `n`, by induction on the factorization of `h`. -/
theorem fibreScale_le_apply_fibreForm (hij : (i : ℝ) + j ≠ 0)
    (hy : v (X 1) = Real.exp (-(1 - fibreParam i j)))
    (hg : ∀ g : Polynomial k, g.Monic → Irreducible g → g ≠ Polynomial.X →
      fibreScale i j g.natDegree ≤ v (fibreForm k i j g g.natDegree))
    {h : Polynomial k} (hh : h ≠ 0) :
    fibreScale i j h.natDegree ≤ v (fibreForm k i j h h.natDegree) := by
  revert hh
  refine UniqueFactorizationMonoid.induction_on_prime h (fun h0 => absurd rfl h0)
    (fun x hx _ => ?_) (fun a p ha hp ih _ => ?_)
  · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hx
    have hC := seminorm_map_C_of_ne_zero v hb (RingHom.id _) hc.ne_zero
    rw [RingHom.id_apply] at hC
    rw [Polynomial.natDegree_C, fibreScale_zero, fibreForm_C, mul_zero, pow_zero, mul_one, hC]
  · have hp0 : p ≠ 0 := hp.ne_zero
    set c := p.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
    set g := p * Polynomial.C c⁻¹
    have hgm : g.Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
    have hpg : p = Polynomial.C c * g := by
      rw [mul_comm, mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, mul_one]
    have hdeg : g.natDegree = p.natDegree := Polynomial.natDegree_mul_C (inv_ne_zero hc)
    have hgirr : Irreducible g :=
      (associated_mul_unit_right p _ (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc)))).irreducible hp.irreducible
    have hgv : fibreScale i j g.natDegree ≤ v (fibreForm k i j g g.natDegree) := by
      by_cases hgX : g = Polynomial.X
      · rw [hgX, Polynomial.natDegree_X, fibreForm_X, map_pow, hy,
          exp_one_sub_fibreParam_pow hij, fibreScale]
        apply le_of_eq
        congr 1
        push_cast
        ring
      · exact hg g hgm hgirr hgX
    have hpv : v (fibreForm k i j p p.natDegree) = v (fibreForm k i j g g.natDegree) := by
      have hC := seminorm_map_C_of_ne_zero v hb (RingHom.id _) hc
      rw [RingHom.id_apply] at hC
      conv_lhs => rw [hpg]
      rw [hdeg, ← hpg, hpg, fibreForm_C_mul, map_mul, hC, one_mul, ← hpg]
    rw [Polynomial.natDegree_mul hp0 ha, fibreForm_mul le_rfl le_rfl, map_mul, fibreScale_add,
      hpv, ← hdeg]
    exact mul_le_mul hgv (ih ha) (fibreScale_pos _).le (apply_nonneg _ _)

include hna hb in
/-- Under the hypothesis on monic irreducible `g ≠ v`, a weighted homogeneous `f ≠ 0` of weight `m`
has `v(f) = e^{-m/(i + j)}`. -/
theorem apply_of_isWeightedHomogeneous (hi : 0 < i) (hj : 0 < j) (hcop : Nat.Coprime i j)
    (hx : v (X 0) = Real.exp (-fibreParam i j)) (hy : v (X 1) = Real.exp (-(1 - fibreParam i j)))
    (hg : ∀ g : Polynomial k, g.Monic → Irreducible g → g ≠ Polynomial.X →
      fibreScale i j g.natDegree ≤ v (fibreForm k i j g g.natDegree))
    {f : MvPolynomial (Fin 2) k} {m : ℕ} (hf : IsWeightedHomogeneous (fibreWeight i j) f m)
    (hf0 : f ≠ 0) : v f = Real.exp (-(m / ((i : ℝ) + j))) := by
  have hij : (i : ℝ) + j ≠ 0 := by positivity
  refine le_antisymm ((apply_le_segmentSeminorm _ v hna hb hx.le hy.le f).trans
    (segmentSeminorm_le_of_isWeightedHomogeneous hij hf)) ?_
  obtain ⟨α, β, N, h, hN, heq, hdeg⟩ := exists_fibreForm_eq hi hj hcop hf hf0
  have hh : h ≠ 0 := by
    rintro rfl
    rw [fibreForm, Polynomial.homogenize_zero, map_zero] at heq
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero 0)) (pow_ne_zero _ (X_ne_zero 1)))
      hf0 heq
  have hlow : fibreScale i j N ≤ v (fibreForm k i j h N) := by
    rw [fibreForm_of_le hN, map_mul, map_pow, hx, exp_fibreParam_pow]
    have e : fibreScale i j N = fibreScale i j h.natDegree *
        Real.exp (-((i : ℝ) * ↑(j * (N - h.natDegree)) / (i + j))) := by
      rw [fibreScale, fibreScale, ← Real.exp_add]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub hN]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (fibreScale_le_apply_fibreForm hb hij hy hg hh)
      (Real.exp_pos _).le
  rw [← heq, apply_X_zero_pow_mul_X_one_pow hij hx hy] at hlow
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (-(((i : ℝ) * α + j * β) / (i + j))))
  refine le_trans (le_of_eq ?_) hlow
  rw [fibreScale, ← Real.exp_add]
  congr 1
  have hdeg' : ((i : ℝ) * j * N) = m + i * α + j * β := by exact_mod_cast hdeg
  rw [hdeg']
  field_simp
  ring

include hna hb in
/-- **Example 7.5.6(6)** of Volume 10, on polynomials: let `a = i/(i + j)` with `i, j ≥ 1` coprime.
A bounded ultrametric multiplicative seminorm `v` on `k[x, y]` with `v(x) = e^{-a}`,
`v(y) = e^{-(1 - a)}` and `v(G_g) = e^{-i j n/(i + j)}` for every monic irreducible `g ≠ v` of
degree `n` is `w_a`. -/
theorem eq_segmentSeminorm_of_forall_fibreForm (hi : 0 < i) (hj : 0 < j)
    (hcop : Nat.Coprime i j) (hx : v (X 0) = Real.exp (-fibreParam i j))
    (hy : v (X 1) = Real.exp (-(1 - fibreParam i j)))
    (hg : ∀ g : Polynomial k, g.Monic → Irreducible g → g ≠ Polynomial.X →
      fibreScale i j g.natDegree ≤ v (fibreForm k i j g g.natDegree)) :
    v = segmentSeminorm k (fibreParam i j) := by
  classical
  have hij : (i : ℝ) + j ≠ 0 := by positivity
  ext f
  rcases f.support.eq_empty_or_nonempty with hf | hf
  · rw [support_eq_empty.mp hf, map_zero, map_zero]
  set a := fibreParam i j
  obtain ⟨t₀, ht₀, hmax⟩ := f.support.exists_max_image (fun t => Real.exp (-segmentWeight a t)) hf
  set m := Finsupp.weight (fibreWeight i j) t₀
  set fm := weightedHomogeneousComponent (fibreWeight i j) m f
  have hfm : IsWeightedHomogeneous (fibreWeight i j) fm m :=
    weightedHomogeneousComponent_isWeightedHomogeneous m f
  have hcoeff : ∀ d, fm.coeff d =
      if Finsupp.weight (fibreWeight i j) d = m then f.coeff d else 0 :=
    fun d => coeff_weightedHomogeneousComponent m f d
  have hfm0 : fm ≠ 0 := fun h0 => by
    have := hcoeff t₀
    rw [h0, ite_eq_left rfl] at this
    exact mem_support_iff.1 ht₀ (by simpa using this.symm)
  have hwt : ∀ d, Real.exp (-segmentWeight a d) =
      Real.exp (-((Finsupp.weight (fibreWeight i j) d : ℝ) / (i + j))) := fun d => by
    rw [segmentWeight_fibreParam hij]
  have hval : segmentSeminorm k a f = Real.exp (-(m / ((i : ℝ) + j))) := by
    rw [← hwt]
    exact le_antisymm (by rw [segmentSeminorm_eq_sup' a hf]; exact Finset.sup'_le _ _ hmax)
      (exp_segmentWeight_le a ht₀)
  have hvm : v fm = Real.exp (-(m / ((i : ℝ) + j))) :=
    apply_of_isWeightedHomogeneous hna hb hi hj hcop hx hy hg hfm hfm0
  have hrest : segmentSeminorm k a (f - fm) < Real.exp (-(m / ((i : ℝ) + j))) := by
    rcases (f - fm).support.eq_empty_or_nonempty with hg' | hg'
    · rw [support_eq_empty.mp hg', map_zero]
      exact Real.exp_pos _
    rw [segmentSeminorm_eq_sup' a hg', Finset.sup'_lt_iff]
    intro d hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, hcoeff] at hd
    have hdm : Finsupp.weight (fibreWeight i j) d ≠ m := fun h =>
      hd (by rw [ite_eq_left h, sub_self])
    have hdf : d ∈ f.support := by
      rw [mem_support_iff]
      intro h0
      rw [ite_eq_right hdm, h0, sub_zero] at hd
      exact hd rfl
    refine lt_of_le_of_ne ((hmax d hdf).trans_eq (hwt t₀)) fun h => hdm ?_
    rw [hwt] at h
    have h' := neg_inj.mp (Real.exp_injective h)
    rw [div_left_inj' hij] at h'
    exact_mod_cast h'
  have hlt : v (f - fm) < v fm := by
    rw [hvm]
    exact (apply_le_segmentSeminorm a v hna hb hx.le hy.le _).trans_lt hrest
  rw [hval, ← hvm]
  calc v f = v (fm + (f - fm)) := by
        congr 1
        ring
    _ = v fm :=
        IsNonarchimedean.add_eq_left_of_lt (f_neg := fun x => map_neg_eq_map v x) (h_lt := hlt)
          (hna := hna)

end Seminorm

end Ring

section Link

variable {k : Type u} [Field k]

/-- The branch `B_q = {w ∈ F_a : |g(v)|_w < 1}` of the fibre `F_a` over `w_a`, `a = i/(i + j)`, at
the closed point `q` of `𝔾_m` given by `g ∈ k[v]` of degree `n` (Example 7.5.6(6)). Since
`g(v) = x^{-j n} G_g` and `|x^{j n}| = e^{-i j n/(i + j)}` on `F_a`, it is
`{w ∈ F_a : |G_g|_w < e^{-i j n/(i + j)}}`. -/
def fibreBranch (i j : ℕ) (g : Polynomial k) :
    Set (LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)) :=
  {w | planeValue w (X 0) = Real.exp (-fibreParam i j) ∧
    planeValue w (fibreForm k i j g g.natDegree) < fibreScale i j g.natDegree}

/-- For `g = v - c` the branch `B_q` is the branch `B_c` of `Singularity.fibreBranchSet`. -/
theorem fibreBranch_X_sub_C (i j : ℕ) (c : k) :
    fibreBranch i j (Polynomial.X - Polynomial.C c) = fibreBranchSet i j c := by
  ext w
  simp only [fibreBranch, fibreBranchSet, Polynomial.natDegree_X_sub_C, fibreForm_X_sub_C,
    fibreScale, Nat.cast_one, mul_one, Set.mem_ofPred_eq]

/-- The branch `B_q` is open in the fibre `F_a = {w : a(w) = a}`. -/
theorem exists_isOpen_fibreBranch (i j : ℕ) (g : Polynomial k) :
    ∃ U, IsOpen U ∧ fibreBranch i j g = {w | segmentParam w = fibreParam i j} ∩ U := by
  refine ⟨{w | planeValue w (fibreForm k i j g g.natDegree) < fibreScale i j g.natDegree},
    isOpen_lt (continuous_planeValue _) continuous_const, ?_⟩
  ext w
  simp only [fibreBranch, Set.mem_ofPred_eq, Set.mem_inter_iff, segmentParam_eq_iff]

/-- `w_a` lies on no branch: `|G_g|_{w_a} = e^{-i j n/(i + j)}`. -/
theorem segmentPoint_notMem_fibreBranch {i j : ℕ} (hi : 0 < i) {g : Polynomial k} (hg : g ≠ 0) :
    segmentPoint k (fibreParam i j) ∉ fibreBranch i j g := by
  rintro ⟨-, hlt⟩
  rw [planeValue_segmentPoint, segmentClamp_of_mem fibreParam_nonneg fibreParam_le_one,
    segmentSeminorm_fibreForm hi g hg le_rfl] at hlt
  exact lt_irrefl _ hlt

/-- The branches at distinct closed points `q ≠ q'` are disjoint. Write `A g + B g' = 1`; then
`x^{j N} = G_{A g} + G_{B g'}` in degree `N`, and on both branches the right side would have value
less than `e^{-i j N/(i + j)}`, the value of the left side. -/
theorem disjoint_fibreBranch {i j : ℕ} (hi : 0 < i) {g g' : Polynomial k} (hg : g.Monic)
    (hgi : Irreducible g) (hg' : g'.Monic) (hgi' : Irreducible g') (hne : g ≠ g') :
    Disjoint (fibreBranch i j g) (fibreBranch i j g') := by
  refine Set.disjoint_left.mpr fun w h h' => ?_
  have hij : (i : ℝ) + j ≠ 0 := by positivity
  set v := planeValueSeminorm w
  have hv : ∀ q, v q = planeValue w q := planeValueSeminorm_apply w
  have hb : ∀ q, v q ≤ 1 := fun q => (hv q).trans_le (planeValue_le_one w q)
  have hna := isNonarchimedean_planeValueSeminorm w
  have hparam : segmentParam w = fibreParam i j := (segmentParam_eq_iff w _).2 h.1
  have hx : v (X 0) = Real.exp (-fibreParam i j) := (hv _).trans h.1
  have hy : v (X 1) = Real.exp (-(1 - fibreParam i j)) := by
    rw [hv, planeValue_X_one_eq, hparam]
  have hcop : IsCoprime g g' := by
    refine (hgi.coprime_iff_not_dvd).2 fun hd => hne ?_
    exact Polynomial.eq_of_monic_of_associated hg hg' (hgi.associated_of_dvd hgi' hd)
  obtain ⟨A, B, hAB⟩ := hcop
  set n := g.natDegree
  set n' := g'.natDegree
  set NA := A.natDegree + B.natDegree + n'
  set NB := A.natDegree + B.natDegree + n
  have hN : NA + n = NB + n' := by omega
  have e : fibreForm k i j 1 (NA + n) =
      fibreForm k i j A NA * fibreForm k i j g n +
        fibreForm k i j B NB * fibreForm k i j g' n' := by
    rw [← hAB, fibreForm_add, fibreForm_mul (by omega) le_rfl, hN, fibreForm_mul (by omega) le_rfl]
  have hlhs : v (fibreForm k i j 1 (NA + n)) = fibreScale i j (NA + n) := by
    rw [fibreForm_one, map_pow, hx, exp_fibreParam_pow, fibreScale]
    congr 1
    push_cast
    ring
  have h1 : v (fibreForm k i j A NA * fibreForm k i j g n) < fibreScale i j (NA + n) := by
    rw [map_mul, fibreScale_add]
    refine mul_lt_mul' (apply_fibreForm_le v hna hb hij hx.le hy.le A NA) ?_ (apply_nonneg _ _)
      (fibreScale_pos _)
    rw [hv]
    exact h.2
  have h2 : v (fibreForm k i j B NB * fibreForm k i j g' n') < fibreScale i j (NA + n) := by
    rw [map_mul, hN, fibreScale_add]
    refine mul_lt_mul' (apply_fibreForm_le v hna hb hij hx.le hy.le B NB) ?_ (apply_nonneg _ _)
      (fibreScale_pos _)
    rw [hv]
    exact h'.2
  have hle := hna (fibreForm k i j A NA * fibreForm k i j g n)
    (fibreForm k i j B NB * fibreForm k i j g' n')
  rw [← e, hlhs] at hle
  exact (hle.trans_lt (max_lt h1 h2)).false

/-- **Example 7.5.6(6)** of Volume 10: let `a = i/(i + j)` with `i, j ≥ 1` coprime. If a point `w`
of the fibre `F_a` lies on no branch `B_q`, then `w = w_a`. -/
theorem eq_segmentPoint_of_forall_notMem_fibreBranch {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hcop : Nat.Coprime i j)
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)}
    (hw : segmentParam w = fibreParam i j)
    (hq : ∀ g : Polynomial k, g.Monic → Irreducible g → g ≠ Polynomial.X → w ∉ fibreBranch i j g) :
    w = segmentPoint k (fibreParam i j) := by
  set v := planeValueSeminorm w
  have hv : ∀ q, v q = planeValue w q := planeValueSeminorm_apply w
  have hx : v (X 0) = Real.exp (-fibreParam i j) := by rw [hv, planeValue_X_zero_eq, hw]
  have hy : v (X 1) = Real.exp (-(1 - fibreParam i j)) := by rw [hv, planeValue_X_one_eq, hw]
  have h := eq_segmentSeminorm_of_forall_fibreForm (isNonarchimedean_planeValueSeminorm w)
    (fun q => (hv q).trans_le (planeValue_le_one w q)) hi hj hcop hx hy
    fun g hgm hgi hgX => by
      rw [hv]
      exact not_lt.1 fun hlt => hq g hgm hgi hgX ⟨(hv _).symm.trans hx, hlt⟩
  refine eq_of_planeValue_eq fun q => ?_
  rw [planeValue_segmentPoint, segmentClamp_of_mem fibreParam_nonneg fibreParam_le_one, ← h, hv]

/-- **Example 7.5.6(6)** of Volume 10: for `a = i/(i + j)` with `i, j ≥ 1` coprime, the fibre
`F_a = {w : a(w) = a}` of the link of `(𝔸², (xy))` over `w_a` is `{w_a} ∪ ⋃_q B_q`, the union over
the closed points `q` of `𝔾_m`, given by the monic irreducible `g ∈ k[v]` with `g ≠ v`. The union is
disjoint (`Singularity.segmentPoint_notMem_fibreBranch`, `Singularity.disjoint_fibreBranch`) and
each `B_q` is open in `F_a` (`Singularity.exists_isOpen_fibreBranch`). -/
theorem setOf_segmentParam_eq_fibreParam {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hcop : Nat.Coprime i j) :
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) |
      segmentParam w = fibreParam i j} =
      insert (segmentPoint k (fibreParam i j))
        (⋃ g ∈ {g : Polynomial k | g.Monic ∧ Irreducible g ∧ g ≠ Polynomial.X},
          fibreBranch i j g) := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_iUnion, exists_prop]
  constructor
  · intro hw
    by_contra hcon
    push Not at hcon
    exact hcon.1 (eq_segmentPoint_of_forall_notMem_fibreBranch hi hj hcop hw
      fun g hgm hgi hgX => hcon.2 g ⟨hgm, hgi, hgX⟩)
  · rintro (rfl | ⟨g, -, hwg⟩)
    · exact segmentParam_segmentPoint fibreParam_nonneg fibreParam_le_one
    · exact (segmentParam_eq_iff w _).2 hwg.1

/-- **Example 7.5.6(6)** of Volume 10: every point `w ≠ w_a` of the fibre `F_a` lies on exactly one
branch `B_q`. -/
theorem existsUnique_mem_fibreBranch {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hcop : Nat.Coprime i j)
    {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k)}
    (hw : segmentParam w = fibreParam i j) (hne : w ≠ segmentPoint k (fibreParam i j)) :
    ∃! g : Polynomial k, (g.Monic ∧ Irreducible g ∧ g ≠ Polynomial.X) ∧ w ∈ fibreBranch i j g := by
  have hmem : w ∈ {w : LinkPoint (Spec (.of (MvPolynomial (Fin 2) k))) (crossingIdeal k) |
      segmentParam w = fibreParam i j} := hw
  rw [setOf_segmentParam_eq_fibreParam hi hj hcop] at hmem
  simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨g, hg, hwg⟩ := hmem.resolve_left hne
  refine ⟨g, ⟨hg, hwg⟩, fun g' ⟨hg', hwg'⟩ => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp (disjoint_fibreBranch hi hg'.1 hg'.2.1 hg.1 hg.2.1 h) hwg' hwg

end Link

end Singularity
