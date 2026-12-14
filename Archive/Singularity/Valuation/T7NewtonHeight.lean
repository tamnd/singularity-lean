/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7LeadingLine
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The height of the leading line under a Newton step (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the combinatorial and algebraic core of Section 11.40 of Volume 9 of the handbook, "The termination of the Newton process". The module `Singularity.Valuation.T7LeadingLine` has the leading line of an expansion (`exists_leadingLine`) and the lattice facts of Theorem 11.38.8 (`forall_dvd_repr_iff`, `not_dvd_repr_none`). This module uses them for the Newton step of Definition 11.38.10 and the chain step of Definition 11.40.1.

## The model of a step

A pair has a polynomial expansion `f' = ∑_{α ∈ F} u_α y ^ α`, with a finite set `F ⊆ ℤ ^ ι` of exponents outside `p ℤ ^ ι` and coefficients `u_α ≠ 0` in a field `k`. The index `o : ι` is the index of the last parameter `t`. The weight is an additive map `w : ℤ ^ ι → Γ`. The chart of the step is a basis `(β, r₀)` of `ℤ ^ ι` with `r₀` at the index `none` and `w r₀ = 0`. Each monomial is `y ^ α = x' ^ {b(α)} ζ ^ {c'(α)}`, where `b(α)` (`chartB`) and `c'(α)` (`chartC`) are the coordinates of `α` in the basis. The new element is `f₁ = ζ ^ {p N} f'`, written as a polynomial in `x'` and `t' = ζ - c`. Its column at the exponent `e` of `x'` is `∑_{b(α) = e} u_α (c + t') ^ {p N + c'(α)}` (`stepColumn`). The new weight of `x' ^ e t' ^ j` is `w(∑ e_i β_i) + j τ`, where `τ = ν(t') > 0`. A Newton step and a chain step (`chainBasis`, Lemma 11.40.2) are both of this form.

## Main definitions

* `leadingLine w F`: the exponents of smallest weight (Definition 11.38.7, part 2).
* `height o F₀`: the largest entry at `o` of the exponents in `F₀` (Section 11.40).
* `linePoly`: the polynomial `q` of the leading line (Definition 11.38.7, part 2).
* `IsDegenerate`: the leading line is degenerate (Definition 11.38.7, parts 3 and 4).
* `stepColumn`, `IsStepPoint` and `IsLeadingStepPoint`: the columns of `f₁`, the points of `f₁'`, and the points of the leading line of `f₁'`.
* `chainBasis n`: the basis `(e_1, ..., e_m, (-n, 1))` of the chain chart (Lemma 11.40.2).

## Main results

* `one_le_natDegree_linePoly` (Lemma 11.40.3, part 1): a degenerate leading line has `K = deg q ≥ 1`.
* `exists_isStepPoint_of_not_dvd` and `exists_isStepPoint_of_dvd` (Lemma 11.40.3, part 2): the exponent `(e₀, μ)` is a point of `f₁'`, where `μ` is the order of `q` at `c` (first kind) or `1` plus the order at `c` of `s q + ζ q'` (second kind). In the second kind `p ∤ μ`.
* `le_of_isLeadingStepPoint` (Lemma 11.40.3, part 2): `h₁ ≤ μ`.
* `le_height_of_isLeadingStepPoint` (Lemma 11.40.3, part 3): `h₁ ≤ h`, and `h₁ < h` if `a(r₀) ≥ 2`.
* `card_filter_add_le`, `card_filter_le` and `exists_forall_eq_one` (Corollary 11.40.4): at most `h₀` steps have `a(r₀) ≥ 2`, and in an infinite process `a(r₀) = 1` from some step on. `exists_eq_single_sub` gives `r₀ = ± (-n, 1)` with `w(n) = ν(t)` when `a(r₀) = 1`.
* `chainBasis_repr_some`, `chainBasis_repr_none`, `chartB_le_of_le` and `prod_mul_pow_eq` (Lemma 11.40.2): the chain chart has `b(α) = α_x + α_t n` and `c'(α) = α_t`, it is a monomial chart for `m = 1`, and `x ^ {α_x} t ^ {α_t} = x ^ {α_x + α_t n} ζ ^ {α_t}`.
* `eq_sum_add_mul` (Lemma 11.40.5, part 1): `t = ∑_{i < j} c_i x ^ {M_{i+1}} + x ^ {M_j} t_j`.

## The proof

Lemma 11.40.3. The exponents `α` with `b(α) = e₀` are the points of the leading line, because the kernel of `w` is `ℤ r₀`. So the column of `f₁` at `e₀` is `(X ^ {p N + s} q)(c + t')`. Its lowest power of `t'` is the order of `q` at `c` (`Polynomial.rootMultiplicity_eq_natTrailingDegree`). In the second kind the derivative of the column is `(X ^ {p N + s - 1} (s q + X q'))(c + t')`, and the coefficient of `t' ^ (μ - 1)` in the derivative is `μ` times the coefficient of `t' ^ μ` in the column. All other columns have a larger weight. So each point of the new leading line has `j ≤ μ`. The bounds `μ ≤ K` and `μ ≤ K + 1` come from the degree. The leading line has a point with `t`-exponent at least `l₀ + a K`, where `l₀` is a lower bound of the `t`-exponents on the line.

Corollary 11.40.4. The number of steps with `a ≥ 2` plus the last height is at most `h₀`, by induction.

## What is not proved

* Lemma 11.40.2 for good rings (Lemma 3.50.3) and the claim `f₁ ∉ K ^ p` are not in this module. The model takes the expansion of `f'` and the chart as data.
* The link of the model with the rings: the identity `f₁ = ∑_e x' ^ e (stepColumn e)(t')` is not proved here. The statements are about the exponents and the coefficients of the expansions.
* Corollary 11.40.4 is stated for a sequence of heights with the properties of Lemma 11.40.3. A Lean type of Newton processes is not defined.
* Lemma 11.40.5, parts 2 and 3, and Lemmas 11.40.6 to 11.40.8 use power series and the transcendence of the arc. Theorems 11.40.9 and 11.40.10 use them. They are not in Lean. So box B7 stays open.

## References

* The handbook, Volume 9, Section 11.40 (Lemmas 11.40.2, 11.40.3 and 11.40.5, Corollary 11.40.4) and Section 11.38 (Definitions 11.38.7 and 11.38.10, Theorem 11.38.8).
-/

open Polynomial Finset

namespace Singularity

namespace T7NewtonHeight

open T7LeadingLine

/-! ### The leading line and its height -/

section Defs

variable {A Γ : Type*} [LinearOrder Γ]

/-- **The leading line** (Volume 9, Definition 11.38.7, part 2, of the handbook). The leading line of a finite set `F` of exponents for a weight `w` is the set of the exponents of smallest weight. -/
def leadingLine (w : A → Γ) (F : Finset A) : Finset A :=
  F.filter fun a => ∀ b ∈ F, w a ≤ w b

theorem mem_leadingLine {w : A → Γ} {F : Finset A} {a : A} :
    a ∈ leadingLine w F ↔ a ∈ F ∧ ∀ b ∈ F, w a ≤ w b :=
  mem_filter

/-- **The height** (Volume 9, Section 11.40, before Lemma 11.40.3, of the handbook). The height of a set `F₀` of exponents is the largest entry `α_o` at the index `o` of the last parameter `t`. For the leading line of a polynomial expansion this is `h = max {α_t : α ∈ F'₀}`. -/
def height {ι : Type*} (o : ι) (F₀ : Finset (ι → ℤ)) : ℕ :=
  F₀.sup fun α => (α o).toNat

theorem le_height {ι : Type*} {o : ι} {F₀ : Finset (ι → ℤ)} {α : ι → ℤ} (hα : α ∈ F₀) {j : ℕ}
    (hj : (j : ℤ) ≤ α o) : j ≤ height o F₀ :=
  (show j ≤ (α o).toNat by omega).trans (le_sup (f := fun α : ι → ℤ => (α o).toNat) hα)

theorem lt_height {ι : Type*} {o : ι} {F₀ : Finset (ι → ℤ)} {α : ι → ℤ} (hα : α ∈ F₀) {j : ℕ}
    (hj : (j : ℤ) < α o) : j < height o F₀ :=
  (show j < (α o).toNat by omega).trans_le (le_sup (f := fun α : ι → ℤ => (α o).toNat) hα)

end Defs

/-! ### The coordinates of the chart -/

section Chart

variable {ι κ : Type*} [Fintype κ] (bs : Module.Basis (Option κ) ℤ (ι → ℤ))

/-- **The exponent `b(α)` of the chart** (Volume 9, Section 11.38, and Lemma 3.50.2). Let `(β, r₀)` be the basis `bs` of `ℤ ^ ι`, with `r₀ = bs none`. Then `b(α)` is the family of the coordinates of `α` at `β`, and `y ^ α = x' ^ {b(α)} ζ ^ {c'(α)}`. -/
def chartB (α : ι → ℤ) : κ → ℤ :=
  fun i => bs.repr α (some i)

/-- **The exponent `c'(α)` of the chart**: the coordinate of `α` at `r₀ = bs none`. -/
def chartC (α : ι → ℤ) : ℤ :=
  bs.repr α none

omit [Fintype κ] in
theorem chartB_sub (α β : ι → ℤ) : chartB bs (α - β) = chartB bs α - chartB bs β := by
  ext i
  simp [chartB]

omit [Fintype κ] in
theorem chartB_zsmul_none (n : ℤ) : chartB bs (n • bs none) = 0 := by
  ext i
  rw [chartB, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne (by simp), smul_zero]
  rfl

omit [Fintype κ] in
theorem chartC_zsmul_none (n : ℤ) : chartC bs (n • bs none) = n := by
  rw [chartC, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

omit [Fintype κ] in
/-- If `b(α) = b(β)`, then `α = β + (c'(α) - c'(β)) r₀`. So the points with the same `b` lie on one line parallel to `r₀`. -/
theorem eq_add_of_chartB_eq {α β : ι → ℤ} (h : chartB bs α = chartB bs β) :
    α = β + (chartC bs α - chartC bs β) • bs none := by
  have h1 : bs.repr (α - β) = bs.repr ((chartC bs α - chartC bs β) • bs none) := by
    ext o
    cases o with
    | none =>
      have h2 := chartC_zsmul_none bs (chartC bs α - chartC bs β)
      rw [chartC] at h2
      rw [h2, map_sub, Finsupp.sub_apply]
      rfl
    | some i =>
      have h2 := congrFun (chartB_zsmul_none bs (chartC bs α - chartC bs β)) i
      rw [chartB, Pi.zero_apply] at h2
      rw [h2, map_sub, Finsupp.sub_apply, sub_eq_zero]
      exact congrFun h i
  rw [← bs.repr.injective h1]
  abel

variable {Γ : Type*} [AddCommGroup Γ]

/-- **The weight in the chart** (Volume 9, the proof of Theorem 11.38.8). If `w r₀ = 0`, then `w(α) = w'(b(α))`, where `w'(e) = w(∑ e_i β_i)` is the weight of the monomial `x' ^ e`. -/
theorem map_eq_map_sum_chartB (w : (ι → ℤ) →+ Γ) (hr : w (bs none) = 0) (α : ι → ℤ) :
    w α = w (∑ i, chartB bs α i • bs (some i)) := by
  conv_lhs => rw [← bs.sum_repr α]
  rw [Fintype.sum_option, map_add, map_zsmul, hr, smul_zero, zero_add]
  rfl

omit [Fintype κ] in
/-- If the weight is injective on the exponents with `α_o = 0` (the values of `x` are linearly independent), then the `t`-entry of `r₀` is not `0`. So `a(r₀) ≥ 1`. -/
theorem apply_none_ne_zero {w : (ι → ℤ) →+ Γ} (hr : w (bs none) = 0) {o : ι}
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) : bs none o ≠ 0 :=
  fun h => bs.ne_zero none (hx _ h hr)

omit [Fintype κ] in
/-- **The kernel of the weight** (Volume 9, Section 11.40, the setting). If `w r₀ = 0` and `w` is injective on the exponents with `α_o = 0`, then each `α` with `w α = 0` has `b(α) = 0`. So `ker w = ℤ r₀`. -/
theorem chartB_eq_zero {w : (ι → ℤ) →+ Γ} (hr : w (bs none) = 0) {o : ι}
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) {α : ι → ℤ} (hα : w α = 0) :
    chartB bs α = 0 := by
  have hr0 := apply_none_ne_zero bs hr hx
  set d : ι → ℤ := bs none o • α - α o • bs none with hd
  have hd0 : d = 0 := hx d (by simp [hd]; ring)
    (by rw [hd, map_sub, map_zsmul, map_zsmul, hα, hr, smul_zero, smul_zero, sub_zero])
  ext i
  have h := congrArg (fun v => bs.repr v (some i)) hd0
  simp only [hd, map_sub, Finsupp.sub_apply, map_zsmul, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp), mul_zero, sub_zero] at h
  show bs.repr α (some i) = 0
  exact (mul_eq_zero.1 h).resolve_left hr0

variable [LinearOrder Γ]

omit [Fintype κ] in
/-- **The leading line is a column of the chart** (Volume 9, the proof of Theorem 11.38.8). Let `α₀` be on the leading line of `F`. A point `α ∈ F` is on the leading line if and only if `b(α) = b(α₀) = e₀`. -/
theorem mem_leadingLine_iff {w : (ι → ℤ) →+ Γ} (hr : w (bs none) = 0) {o : ι}
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) {F : Finset (ι → ℤ)} {α₀ : ι → ℤ}
    (h₀ : α₀ ∈ leadingLine w F) {α : ι → ℤ} (hα : α ∈ F) :
    α ∈ leadingLine w F ↔ chartB bs α = chartB bs α₀ := by
  obtain ⟨_, hmin₀⟩ := mem_leadingLine.1 h₀
  constructor
  · intro h
    have hw : w (α - α₀) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact le_antisymm ((mem_leadingLine.1 h).2 α₀ (mem_leadingLine.1 h₀).1) (hmin₀ α hα)
    have := chartB_eq_zero bs hr hx hw
    rwa [chartB_sub, sub_eq_zero] at this
  · intro h
    refine mem_leadingLine.2 ⟨hα, fun β hβ => ?_⟩
    rw [eq_add_of_chartB_eq bs h, map_add, map_zsmul, hr, smul_zero, add_zero]
    exact hmin₀ β hβ

theorem leadingLine_eq_filter {w : (ι → ℤ) →+ Γ} (hr : w (bs none) = 0) {o : ι}
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) {F : Finset (ι → ℤ)} {α₀ : ι → ℤ}
    (h₀ : α₀ ∈ leadingLine w F) :
    leadingLine w F = F.filter fun α => chartB bs α = chartB bs α₀ := by
  ext α
  by_cases hα : α ∈ F
  · rw [mem_leadingLine_iff bs hr hx h₀ hα, mem_filter]
    exact ⟨fun h => ⟨hα, h⟩, fun h => h.2⟩
  · simp only [mem_filter, hα, false_and, iff_false]
    exact fun h => hα (mem_leadingLine.1 h).1

end Chart

/-! ### The polynomial of the leading line and the columns of the step -/

section Poly

variable {ι κ : Type*} [Fintype κ] (bs : Module.Basis (Option κ) ℤ (ι → ℤ)) {Γ : Type*}
  [AddCommGroup Γ] [LinearOrder Γ] {k : Type*} [Field k]

/-- **The polynomial `q` of the leading line** (Volume 9, Definition 11.38.7, part 2, of the handbook). Each point `α` of the leading line `F₀` is `α₀ + k_α r₀` with `k_α = c'(α) - c'(α₀)`, and `q(ζ) = ∑_{α ∈ F₀} u_α ζ ^ {k_α}`. -/
noncomputable def linePoly (w : (ι → ℤ) →+ Γ) (F : Finset (ι → ℤ)) (u : (ι → ℤ) → k)
    (α₀ : ι → ℤ) : k[X] :=
  ∑ α ∈ leadingLine w F, C (u α) * X ^ (chartC bs α - chartC bs α₀).toNat

/-- **The degenerate leading line** (Volume 9, Definition 11.38.7, parts 3 and 4, of the handbook). Let `e₀ = b(α₀)` and `s = c'(α₀)`. The line is of the first kind if `e₀ ∉ p ℤ ^ m`, that is, `α₀ ∉ ℤ r₀ + p ℤ ^ (m + 1)` (`Singularity.T7LeadingLine.forall_dvd_repr_iff`). Then it is degenerate if `q(c) = 0`. The line is of the second kind if `e₀ ∈ p ℤ ^ m`. Then it is degenerate if `Q'(c) = 0` for `Q = ζ ^ s q`, that is, if `s q(c) + c q'(c) = 0`. -/
def IsDegenerate (p : ℕ) (w : (ι → ℤ) →+ Γ) (F : Finset (ι → ℤ)) (u : (ι → ℤ) → k)
    (α₀ : ι → ℤ) (c : k) : Prop :=
  ((¬ ∀ i, (p : ℤ) ∣ chartB bs α₀ i) → (linePoly bs w F u α₀).eval c = 0) ∧
    ((∀ i, (p : ℤ) ∣ chartB bs α₀ i) →
      (chartC bs α₀ : k) * (linePoly bs w F u α₀).eval c +
        c * (derivative (linePoly bs w F u α₀)).eval c = 0)

/-- **The column of the new element at `e`** (Volume 9, the proof of Lemma 11.40.3, part 2). The step writes `f₁ = ζ ^ {p N} f'` with `f' = ∑_{α ∈ F} u_α y ^ α` as a polynomial in `x'` and `t' = ζ - c`. Its column at the exponent `e` of `x'` is the polynomial `∑_{b(α) = e} u_α (c + t') ^ {p N + c'(α)}` in `t'`. -/
noncomputable def stepColumn (F : Finset (ι → ℤ)) (u : (ι → ℤ) → k) (p N : ℕ) (c : k)
    (e : κ → ℤ) : k[X] :=
  ∑ α ∈ F with chartB bs α = e, C (u α) * (X + C c) ^ ((p : ℤ) * N + chartC bs α).toNat

/-- **A point of `f₁'`.** The exponent `(e, j)` is a point of `f₁'` if the coefficient of `x' ^ e t' ^ j` in `f₁` is not `0` and `(e, j) ∉ p ℤ ^ (m + 1)`. -/
def IsStepPoint (F : Finset (ι → ℤ)) (u : (ι → ℤ) → k) (p N : ℕ) (c : k) (e : κ → ℤ)
    (j : ℕ) : Prop :=
  (stepColumn bs F u p N c e).coeff j ≠ 0 ∧ ¬ ((∀ i, (p : ℤ) ∣ e i) ∧ p ∣ j)

/-- **The new weight** of the monomial `x' ^ e t' ^ j`: `w'(e) + j ν(t')`, with `w'(e) = w(∑ e_i β_i)` and `τ = ν(t')`. -/
noncomputable def stepWeight (w : (ι → ℤ) →+ Γ) (τ : Γ) (e : κ → ℤ) (j : ℕ) : Γ :=
  w (∑ i, e i • bs (some i)) + j • τ

/-- **A point of the leading line of `f₁'`**: a point of `f₁'` of smallest new weight. The largest `j` of these points is the height `h₁` of Lemma 11.40.3. -/
def IsLeadingStepPoint (w : (ι → ℤ) →+ Γ) (F : Finset (ι → ℤ)) (u : (ι → ℤ) → k) (p N : ℕ)
    (c : k) (τ : Γ) (e : κ → ℤ) (j : ℕ) : Prop :=
  IsStepPoint bs F u p N c e j ∧
    ∀ e' j', IsStepPoint bs F u p N c e' j' → stepWeight bs w τ e j ≤ stepWeight bs w τ e' j'

variable {bs} {w : (ι → ℤ) →+ Γ} {o : ι} {F : Finset (ι → ℤ)} {u : (ι → ℤ) → k}
  {α₀ : ι → ℤ}

omit [Fintype κ] in
theorem coeff_linePoly (n : ℕ) :
    (linePoly bs w F u α₀).coeff n =
      ∑ α ∈ leadingLine w F, if n = (chartC bs α - chartC bs α₀).toNat then u α else 0 := by
  rw [linePoly, finsetSum_coeff]
  exact sum_congr rfl fun α _ => coeff_C_mul_X_pow _ _ _

omit [Fintype κ] in
theorem linePoly_coeff_zero (h₀ : α₀ ∈ leadingLine w F)
    (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α) (hr : w (bs none) = 0)
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) :
    (linePoly bs w F u α₀).coeff 0 = u α₀ := by
  rw [coeff_linePoly, sum_eq_single α₀]
  · simp
  · intro α hα hne
    rw [ite_eq_right_iff]
    intro h0
    have hF := (mem_leadingLine.1 hα).1
    have hb := (mem_leadingLine_iff bs hr hx h₀ hF).1 hα
    have hc : chartC bs α - chartC bs α₀ = 0 := by have := hlow α hα; omega
    exact absurd (by rw [eq_add_of_chartB_eq bs hb, hc, zero_smul, add_zero]) hne
  · exact fun h => absurd h₀ h

omit [Fintype κ] in
theorem linePoly_ne_zero (h₀ : α₀ ∈ leadingLine w F)
    (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α) (hr : w (bs none) = 0)
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) (hu : u α₀ ≠ 0) :
    linePoly bs w F u α₀ ≠ 0 := by
  intro h
  apply hu
  rw [← linePoly_coeff_zero (u := u) h₀ hlow hr hx, h, coeff_zero]

omit [Fintype κ] in
/-- The top point of the line: some `α` on the leading line has `k_α = K = deg q`. -/
theorem exists_toNat_eq_natDegree (hq : linePoly bs w F u α₀ ≠ 0) :
    ∃ α ∈ leadingLine w F, (chartC bs α - chartC bs α₀).toNat = (linePoly bs w F u α₀).natDegree
      := by
  have h := mt leadingCoeff_eq_zero.1 hq
  rw [leadingCoeff, coeff_linePoly] at h
  obtain ⟨α, hα, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨α, hα, ?_⟩
  split_ifs at hne with hk
  · exact hk.symm
  · exact absurd rfl hne

/-- **Lemma 11.40.3, part 1** (Volume 9 of the handbook). Let `α₀ ∉ p ℤ ^ (m + 1)` with `u_{α₀} ≠ 0` be the lowest point of a degenerate leading line. Then the polynomial `q` of the line has degree `K ≥ 1`. A line of one point outside `p ℤ ^ (m + 1)` is nondegenerate. -/
theorem one_le_natDegree_linePoly {p : ℕ} [Fact p.Prime] [CharP k p] {c : k}
    (h₀ : α₀ ∈ leadingLine w F) (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α)
    (hr : w (bs none) = 0) (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0)
    (hu : u α₀ ≠ 0) (hp₀ : ¬ ∀ j, (p : ℤ) ∣ α₀ j) (hdeg : IsDegenerate bs p w F u α₀ c) :
    1 ≤ (linePoly bs w F u α₀).natDegree := by
  by_contra hK
  have hq := eq_C_of_natDegree_eq_zero (show (linePoly bs w F u α₀).natDegree = 0 by omega)
  rw [linePoly_coeff_zero h₀ hlow hr hx] at hq
  by_cases hk : ∀ i, (p : ℤ) ∣ chartB bs α₀ i
  · have h := hdeg.2 hk
    rw [hq, eval_C, derivative_C, eval_zero, mul_zero, add_zero] at h
    have hs : (chartC bs α₀ : k) = 0 := (mul_eq_zero.1 h).resolve_right hu
    rw [CharP.intCast_eq_zero_iff k p] at hs
    exact not_dvd_repr_none bs p hp₀ hk hs
  · have h := hdeg.1 hk
    rw [hq, eval_C] at h
    exact hu h

/-- **The column `e₀` is the polynomial of the line** (Volume 9, the proof of Lemma 11.40.3, part 2). The column of `f₁` at `e₀ = b(α₀)` is `x' ^ {e₀} Q̃(c + t')` with `Q̃ = ζ ^ {p N + s} q`. -/
theorem stepColumn_eq_comp {p N : ℕ} {c : k} (h₀ : α₀ ∈ leadingLine w F)
    (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α) (hr : w (bs none) = 0)
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) (hN : 0 ≤ (p : ℤ) * N + chartC bs α₀) :
    stepColumn bs F u p N c (chartB bs α₀) =
      (X ^ ((p : ℤ) * N + chartC bs α₀).toNat * linePoly bs w F u α₀).comp (X + C c) := by
  rw [stepColumn, ← leadingLine_eq_filter bs hr hx h₀, linePoly, mul_comp, X_pow_comp,
    Polynomial.sum_comp, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [mul_comp, C_comp, X_pow_comp, mul_left_comm, ← pow_add]
  congr 2
  have := hlow α hα
  omega

theorem rootMultiplicity_X_pow_mul {c : k} (hc : c ≠ 0) {n : ℕ} {P : k[X]} (hP : P ≠ 0) :
    (X ^ n * P).rootMultiplicity c = P.rootMultiplicity c := by
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hP),
    rootMultiplicity_eq_zero (by simp [hc]), zero_add]

theorem rootMultiplicity_le_natDegree' (c : k) (P : k[X]) : P.rootMultiplicity c ≤ P.natDegree := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  refine (natTrailingDegree_le_natDegree _).trans ?_
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem coeff_natTrailingDegree_comp_ne_zero {c : k} {P : k[X]} (hP : P ≠ 0) :
    (P.comp (X + C c)).coeff (P.rootMultiplicity c) ≠ 0 := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  refine mt trailingCoeff_eq_zero.1 ?_
  intro h
  exact hP (comp_X_add_C_eq_zero_iff.1 h)

/-- **Lemma 11.40.3, part 2, the first kind** (Volume 9 of the handbook). Let `e₀ ∉ p ℤ ^ m`, and let `μ` be the order of `q` at `c ≠ 0`. Then `(e₀, μ)` is a point of `f₁'`, and `μ ≤ K`. -/
theorem exists_isStepPoint_of_not_dvd {p N : ℕ} {c : k} (hc : c ≠ 0)
    (h₀ : α₀ ∈ leadingLine w F) (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α)
    (hr : w (bs none) = 0) (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) (hu : u α₀ ≠ 0)
    (hN : 0 ≤ (p : ℤ) * N + chartC bs α₀) (hk : ¬ ∀ i, (p : ℤ) ∣ chartB bs α₀ i) :
    (linePoly bs w F u α₀).rootMultiplicity c ≤ (linePoly bs w F u α₀).natDegree ∧
      IsStepPoint bs F u p N c (chartB bs α₀) ((linePoly bs w F u α₀).rootMultiplicity c) := by
  have hq := linePoly_ne_zero h₀ hlow hr hx hu
  refine ⟨rootMultiplicity_le_natDegree' c _, ?_, fun h => hk h.1⟩
  rw [stepColumn_eq_comp h₀ hlow hr hx hN, ← rootMultiplicity_X_pow_mul hc hq
    (n := ((p : ℤ) * N + chartC bs α₀).toNat)]
  exact coeff_natTrailingDegree_comp_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq)

theorem natDegree_add_X_mul_derivative_le (a : k) (q : k[X]) :
    (C a * q + X * derivative q).natDegree ≤ q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt hn, mul_zero, zero_mul, add_zero]

/-- **Lemma 11.40.3, part 2, the second kind** (Volume 9 of the handbook). Let `e₀ ∈ p ℤ ^ m`, and let `R = s q + X q'`, so that `Q' = ζ ^ {s - 1} R`. Then `R ≠ 0`. Let `μ = 1 + ord_c R`. Then `p ∤ μ`, `(e₀, μ)` is a point of `f₁'`, and `μ ≤ K + 1`. -/
theorem exists_isStepPoint_of_dvd {p N : ℕ} [Fact p.Prime] [CharP k p] {c : k} (hc : c ≠ 0)
    (h₀ : α₀ ∈ leadingLine w F) (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α)
    (hr : w (bs none) = 0) (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) (hu : u α₀ ≠ 0)
    (hp₀ : ¬ ∀ j, (p : ℤ) ∣ α₀ j) (hN : 0 ≤ (p : ℤ) * N + chartC bs α₀)
    (hk : ∀ i, (p : ℤ) ∣ chartB bs α₀ i) :
    C (chartC bs α₀ : k) * linePoly bs w F u α₀ + X * derivative (linePoly bs w F u α₀) ≠ 0 ∧
      ¬ p ∣ (C (chartC bs α₀ : k) * linePoly bs w F u α₀ +
        X * derivative (linePoly bs w F u α₀)).rootMultiplicity c + 1 ∧
      (C (chartC bs α₀ : k) * linePoly bs w F u α₀ +
        X * derivative (linePoly bs w F u α₀)).rootMultiplicity c + 1 ≤
          (linePoly bs w F u α₀).natDegree + 1 ∧
      IsStepPoint bs F u p N c (chartB bs α₀) ((C (chartC bs α₀ : k) * linePoly bs w F u α₀ +
        X * derivative (linePoly bs w F u α₀)).rootMultiplicity c + 1) := by
  set q := linePoly bs w F u α₀ with hqdef
  set s := chartC bs α₀ with hsdef
  set n₀ := ((p : ℤ) * N + s).toNat with hn₀
  set R := C (s : k) * q + X * derivative q with hR
  have hs : ¬ (p : ℤ) ∣ s := not_dvd_repr_none bs p hp₀ hk
  have hn₀k : (n₀ : k) = (s : k) := by
    have : ((n₀ : ℤ) : k) = (((p : ℤ) * N + s : ℤ) : k) := by rw [hn₀, Int.toNat_of_nonneg hN]
    rw [Int.cast_natCast] at this
    rw [this, Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul,
      zero_add]
  have hsk : (s : k) ≠ 0 := by rwa [Ne, CharP.intCast_eq_zero_iff k p]
  have hn₀1 : 1 ≤ n₀ := by
    by_contra h
    have h0 : n₀ = 0 := by omega
    rw [h0, Nat.cast_zero] at hn₀k
    exact hsk hn₀k.symm
  have hR0 : R.coeff 0 = (s : k) * u α₀ := by
    rw [hR, coeff_add, coeff_C_mul, hqdef, linePoly_coeff_zero h₀ hlow hr hx]
    simp
  have hRne : R ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hR0
    exact mul_ne_zero hsk hu hR0.symm
  have hder : derivative (X ^ n₀ * q) = X ^ (n₀ - 1) * R := by
    rw [derivative_mul, derivative_X_pow, hR, ← hn₀k]
    obtain ⟨m, hm⟩ : ∃ m, n₀ = m + 1 := ⟨n₀ - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring
  have hcol := stepColumn_eq_comp (u := u) (N := N) (c := c) h₀ hlow hr hx hN
  have hdcol : derivative (stepColumn bs F u p N c (chartB bs α₀)) =
      (X ^ (n₀ - 1) * R).comp (X + C c) := by
    rw [hcol, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul,
      ← hder]
  have hne := coeff_natTrailingDegree_comp_ne_zero (c := c)
    (mul_ne_zero (pow_ne_zero (n₀ - 1) X_ne_zero) hRne)
  rw [rootMultiplicity_X_pow_mul hc hRne, ← hdcol, coeff_derivative] at hne
  have h1 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  have hle : R.rootMultiplicity c + 1 ≤ q.natDegree + 1 := by
    have := rootMultiplicity_le_natDegree' c R
    have : R.natDegree ≤ q.natDegree := natDegree_add_X_mul_derivative_le (s : k) q
    omega
  refine ⟨hRne, ?_, hle, h1, fun h => ?_⟩
  · intro hdvd
    apply h2
    exact_mod_cast (CharP.cast_eq_zero_iff k p _).2 hdvd
  · apply h2
    exact_mod_cast (CharP.cast_eq_zero_iff k p _).2 h.2

/-- Each point `(e, j)` of `f₁'` has `e = b(α)` for a point `α ∈ F`. -/
theorem exists_of_isStepPoint {p N : ℕ} {c : k} {e : κ → ℤ} {j : ℕ}
    (h : IsStepPoint bs F u p N c e j) : ∃ α ∈ F, chartB bs α = e := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  apply h.1
  rw [stepColumn, filter_false_of_mem hne, sum_empty, coeff_zero]

variable [IsOrderedAddMonoid Γ]

/-- **Lemma 11.40.3, part 2, the last claim** (Volume 9 of the handbook). If `(e₀, μ)` is a point of `f₁'` and `ν(t') = τ > 0`, then each point of the leading line of `f₁'` has `j ≤ μ`. So `h₁ ≤ μ`. -/
theorem le_of_isLeadingStepPoint {p N : ℕ} {c : k} {τ : Γ} (hτ : 0 < τ)
    (h₀ : α₀ ∈ leadingLine w F) (hr : w (bs none) = 0) {μ : ℕ}
    (hμ : IsStepPoint bs F u p N c (chartB bs α₀) μ) {e : κ → ℤ} {j : ℕ}
    (h : IsLeadingStepPoint bs w F u p N c τ e j) : j ≤ μ := by
  have hle := h.2 _ _ hμ
  obtain ⟨α, hα, rfl⟩ := exists_of_isStepPoint h.1
  rw [stepWeight, stepWeight, ← map_eq_map_sum_chartB bs w hr,
    ← map_eq_map_sum_chartB bs w hr] at hle
  have hmin := (mem_leadingLine.1 h₀).2 α hα
  have h3 : w α₀ + j • τ ≤ w α + j • τ := by gcongr
  have : w α₀ + j • τ ≤ w α₀ + μ • τ := h3.trans hle
  have h2 := le_of_add_le_add_left this
  rw [← natCast_zsmul, ← natCast_zsmul] at h2
  exact_mod_cast (zsmul_le_zsmul_iff_left hτ).1 h2

omit [Fintype κ] [IsOrderedAddMonoid Γ] in
/-- **The top point of the line** (Volume 9, Section 11.40, before Lemma 11.40.3). Let `l₀` be a lower bound of the `t`-entries `α_o` on the leading line. Then some point of the line has `α_o ≥ l₀ + a K`, where `a = a(r₀) = |r₀_o|` and `K = deg q`. So `h ≥ l + a K`. -/
theorem exists_add_mul_le (h₀ : α₀ ∈ leadingLine w F)
    (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α) (hr : w (bs none) = 0)
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) (hu : u α₀ ≠ 0) {l₀ : ℤ}
    (hl : ∀ α ∈ leadingLine w F, l₀ ≤ α o) :
    ∃ α ∈ leadingLine w F,
      l₀ + (((bs none o).natAbs * (linePoly bs w F u α₀).natDegree : ℕ) : ℤ) ≤ α o := by
  obtain ⟨α, hα, hK⟩ := exists_toNat_eq_natDegree (linePoly_ne_zero h₀ hlow hr hx hu)
  have hb := (mem_leadingLine_iff bs hr hx h₀ (mem_leadingLine.1 hα).1).1 hα
  have heq := congrFun (eq_add_of_chartB_eq bs hb) o
  have hlo := hlow α hα
  set K := (linePoly bs w F u α₀).natDegree
  have hK' : chartC bs α - chartC bs α₀ = (K : ℤ) := by omega
  rw [hK', Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
  have h1 := hl α hα
  have h2 := hl α₀ h₀
  push_cast
  rcases le_or_gt 0 (bs none o) with h | h
  · refine ⟨α, hα, ?_⟩
    rw [abs_of_nonneg h]
    linarith [mul_comm (K : ℤ) (bs none o)]
  · refine ⟨α₀, h₀, ?_⟩
    rw [abs_of_neg h]
    linarith [mul_comm (K : ℤ) (bs none o)]

/-- **Lemma 11.40.3, part 3** (Volume 9 of the handbook). Let `f' = ∑_{α ∈ F} u_α y ^ α` be a polynomial expansion with exponents outside `p ℤ ^ (m + 1)`, let `α₀` be the lowest point of its leading line, and let the line be degenerate. Let `((x', t'), f₁)` be the result of the step with the chart `(β, r₀)`, the residue `c ≠ 0` and `N` with `p N + c'(α₀) ≥ 0`, and let `ν(t') = τ > 0`. Then each point `(e, j)` of the leading line of `f₁'` has `j ≤ h`, where `h` is the height of the line of `f'`. If `a(r₀) ≥ 2`, then `j < h`. So `h₁ ≤ h`, and `h₁ < h` if `a(r₀) ≥ 2`. -/
theorem le_height_of_isLeadingStepPoint {p N : ℕ} [hp : Fact p.Prime] [CharP k p] {c : k}
    (hc : c ≠ 0) {τ : Γ} (hτ : 0 < τ) (hr : w (bs none) = 0)
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) (hF0 : ∀ α ∈ F, 0 ≤ α o)
    (hFp : ∀ α ∈ F, ¬ ∀ j, (p : ℤ) ∣ α j) (h₀ : α₀ ∈ leadingLine w F)
    (hlow : ∀ α ∈ leadingLine w F, chartC bs α₀ ≤ chartC bs α) (hu : u α₀ ≠ 0)
    (hdeg : IsDegenerate bs p w F u α₀ c) (hN : 0 ≤ (p : ℤ) * N + chartC bs α₀) {e : κ → ℤ}
    {j : ℕ} (h : IsLeadingStepPoint bs w F u p N c τ e j) :
    j ≤ height o (leadingLine w F) ∧ (2 ≤ (bs none o).natAbs → j < height o (leadingLine w F)) := by
  have hp2 := hp.out.two_le
  have h₀F := (mem_leadingLine.1 h₀).1
  have hp₀ := hFp α₀ h₀F
  have ha : 1 ≤ (bs none o).natAbs := Int.natAbs_pos.2 (apply_none_ne_zero bs hr hx)
  have hK := one_le_natDegree_linePoly h₀ hlow hr hx hu hp₀ hdeg
  have hl0 : ∀ α ∈ leadingLine w F, (0 : ℤ) ≤ α o := fun α hα => hF0 α (mem_leadingLine.1 hα).1
  set K := (linePoly bs w F u α₀).natDegree with hKdef
  set a := (bs none o).natAbs with hadef
  have haK : K ≤ a * K := Nat.le_mul_of_pos_left K ha
  have h2aK : 2 ≤ a → 2 * K ≤ a * K := fun h2 => Nat.mul_le_mul_right K h2
  by_cases hk : ∀ i, (p : ℤ) ∣ chartB bs α₀ i
  · obtain ⟨-, hpμ, hμK, hμ⟩ := exists_isStepPoint_of_dvd hc h₀ hlow hr hx hu hp₀ hN hk
    have hj := le_of_isLeadingStepPoint hτ h₀ hr hμ h
    set μ := (C (chartC bs α₀ : k) * linePoly bs w F u α₀ +
      X * derivative (linePoly bs w F u α₀)).rootMultiplicity c + 1 with hμdef
    by_cases hpa : (p : ℤ) ∣ bs none o
    · have hpa' : p ∣ a := Int.natCast_dvd.1 hpa
      have hpa2 : 2 ≤ a := hp2.trans (Nat.le_of_dvd ha hpa')
      obtain ⟨α, hα, hle⟩ := exists_add_mul_le h₀ hlow hr hx hu hl0
      have hlt : μ < a * K := by
        by_contra hge
        have h2 := h2aK hpa2
        have hK1 : K = 1 := by omega
        rw [hK1, mul_one] at hge h2
        have hμ2 : μ = a := by omega
        exact hpμ (hμ2 ▸ hpa')
      have hle' : (0 : ℤ) + ((a * K : ℕ) : ℤ) ≤ α o := hle
      have hjα : (j : ℤ) < α o := by
        have : (j : ℤ) < ((a * K : ℕ) : ℤ) := by exact_mod_cast hj.trans_lt hlt
        linarith
      exact ⟨(lt_height hα hjα).le, fun _ => lt_height hα hjα⟩
    · have hl1 : ∀ α ∈ leadingLine w F, (1 : ℤ) ≤ α o := by
        intro α hα
        have hαF := (mem_leadingLine.1 hα).1
        have hb := (mem_leadingLine_iff bs hr hx h₀ hαF).1 hα
        have hkα : ∀ i, (p : ℤ) ∣ bs.repr α (some i) := fun i => by
          have := hk i
          rwa [← hb] at this
        have hsα := not_dvd_repr_none bs p (hFp α hαF) hkα
        obtain ⟨γ, hγ⟩ := eq_repr_smul_add_of_dvd bs p hkα
        have hγo := congrFun hγ o
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hγo
        have h0 := hl0 α hα
        by_contra hlt
        have hαo : α o = 0 := by omega
        have hdvd : (p : ℤ) ∣ bs.repr α none * bs none o :=
          ⟨-γ o, by linarith⟩
        rcases (Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd hdvd with h1 | h1
        · exact hsα h1
        · exact hpa h1
      obtain ⟨α, hα, hle⟩ := exists_add_mul_le h₀ hlow hr hx hu hl1
      have hle' : (1 : ℤ) + ((a * K : ℕ) : ℤ) ≤ α o := hle
      have hj1 : (j : ℤ) ≤ 1 + ((a * K : ℕ) : ℤ) := by exact_mod_cast (show j ≤ 1 + a * K by omega)
      refine ⟨le_height hα (by linarith), fun h2 => lt_height hα ?_⟩
      have := h2aK h2
      have hj2 : (j : ℤ) < 1 + ((a * K : ℕ) : ℤ) := by exact_mod_cast (show j < 1 + a * K by omega)
      linarith
  · obtain ⟨hμK, hμ⟩ := exists_isStepPoint_of_not_dvd hc h₀ hlow hr hx hu hN hk
    have hj := le_of_isLeadingStepPoint hτ h₀ hr hμ h
    obtain ⟨α, hα, hle⟩ := exists_add_mul_le h₀ hlow hr hx hu hl0
    have hle' : (0 : ℤ) + ((a * K : ℕ) : ℤ) ≤ α o := hle
    have hj1 : (j : ℤ) ≤ ((a * K : ℕ) : ℤ) := by exact_mod_cast (show j ≤ a * K by omega)
    refine ⟨le_height hα (by linarith), fun h2 => lt_height hα ?_⟩
    have := h2aK h2
    have hj2 : (j : ℤ) < ((a * K : ℕ) : ℤ) := by exact_mod_cast (show j < a * K by omega)
    linarith

end Poly

/-! ### The number of steps with `a(r₀) ≥ 2` -/

section Count

/-- **Corollary 11.40.4, the count** (Volume 9 of the handbook). Let `h_j` be the heights of the pairs of a process and `a_j = a(r₀)` at the step `j`, with `h_{j+1} ≤ h_j`, and `h_{j+1} < h_j` if `a_j ≥ 2` (Lemma 11.40.3). Then the number of steps `j < n` with `a_j ≥ 2`, plus `h_n`, is at most `h_0`. -/
theorem card_filter_add_le {h a : ℕ → ℕ} {n : ℕ} (hle : ∀ j < n, h (j + 1) ≤ h j)
    (hlt : ∀ j < n, 2 ≤ a j → h (j + 1) < h j) :
    #{j ∈ range n | 2 ≤ a j} + h n ≤ h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun j hj => hle j (by omega)) (fun j hj => hlt j (by omega))
    have h1 := hle n (by omega)
    rw [range_add_one, filter_insert]
    by_cases ha : 2 ≤ a n
    · simp only [ha, ↓reduceIte]
      have h2 := hlt n (by omega) ha
      have h3 := card_insert_le n {j ∈ range n | 2 ≤ a j}
      omega
    · simp only [ha, ↓reduceIte]
      omega

/-- **Corollary 11.40.4** (Volume 9 of the handbook). In a process whose heights satisfy Lemma 11.40.3, at most `h_0` steps have `a(r₀) ≥ 2`. -/
theorem card_filter_le {h a : ℕ → ℕ} {n : ℕ} (hle : ∀ j < n, h (j + 1) ≤ h j)
    (hlt : ∀ j < n, 2 ≤ a j → h (j + 1) < h j) : #{j ∈ range n | 2 ≤ a j} ≤ h 0 :=
  (Nat.le_add_right _ _).trans (card_filter_add_le hle hlt)

/-- **Corollary 11.40.4, an infinite process** (Volume 9 of the handbook). If the process does not stop, then `a(r_{0,j}) = 1` for all large `j`. -/
theorem exists_forall_eq_one {h a : ℕ → ℕ} (hle : ∀ j, h (j + 1) ≤ h j)
    (hlt : ∀ j, 2 ≤ a j → h (j + 1) < h j) (ha : ∀ j, 1 ≤ a j) :
    ∃ J, ∀ j, J ≤ j → a j = 1 := by
  classical
  have hanti : Antitone h := antitone_nat_of_succ_le hle
  have hex : ∃ m, ∃ j, h j = m := ⟨h 0, 0, rfl⟩
  obtain ⟨J, hJ⟩ := Nat.find_spec hex
  have hmin : ∀ i, h J ≤ h i := fun i => by
    rw [hJ]
    exact Nat.find_min' hex ⟨i, rfl⟩
  have hc : ∀ i, J ≤ i → h i = h J := fun i hi => le_antisymm (hanti hi) (hmin i)
  refine ⟨J, fun j hj => ?_⟩
  have h1 := ha j
  by_contra hne
  have h2 := hlt j (by omega)
  rw [hc j hj, hc (j + 1) (by omega)] at h2
  exact lt_irrefl _ h2

/-- **Corollary 11.40.4, the last claim** (Volume 9 of the handbook). Let `w r₀ = 0` and `a(r₀) = 1`. Then `r₀ = ± (e_o - n)` with `n_o = 0` and `w(n) = w(e_o)`. In the notation of the handbook, `r₀ = ± (-n, 1)` and `ν(t) = w(n)`. -/
theorem exists_eq_single_sub {ι Γ : Type*} [DecidableEq ι] [AddCommGroup Γ] (w : (ι → ℤ) →+ Γ)
    {o : ι} {r : ι → ℤ} (hr : w r = 0) (ha : (r o).natAbs = 1) :
    ∃ n : ι → ℤ, n o = 0 ∧ w n = w (Pi.single o 1) ∧
      (r = Pi.single o 1 - n ∨ r = -(Pi.single o 1 - n)) := by
  rcases Int.natAbs_eq (r o) with h | h <;> rw [ha] at h
  · refine ⟨Pi.single o 1 - r, by simp [h], by rw [map_sub, hr, sub_zero], Or.inl ?_⟩
    abel
  · refine ⟨Pi.single o 1 + r, by simp [h], by rw [map_add, hr, add_zero], Or.inr ?_⟩
    abel

end Count

/-! ### The chain chart -/

section Chain

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- The shear `α ↦ (α_x + α_t n, α_t)` of `ℤ ^ (m + 1)`, with the index `none` for `t`. -/
def chainShear (n : κ → ℤ) : (Option κ → ℤ) ≃ₗ[ℤ] (Option κ → ℤ) where
  toFun α o := o.elim (α none) fun i => α (some i) + α none * n i
  invFun α o := o.elim (α none) fun i => α (some i) - α none * n i
  map_add' α β := by
    ext o
    cases o with
    | none => simp
    | some i => simp; ring
  map_smul' c α := by
    ext o
    cases o with
    | none => simp
    | some i => simp; ring
  left_inv α := by
    ext o
    cases o <;> simp
  right_inv α := by
    ext o
    cases o <;> simp

/-- **The chain chart** (Volume 9, Lemma 11.40.2, of the handbook). Let `ν(t) = w(n)`. The chain step uses the basis `(e_1, ..., e_m, r₀)` of `ℤ ^ (m + 1)` with `r₀ = (-n, 1)`, where the index `none` is the index of `t`. -/
noncomputable def chainBasis (n : κ → ℤ) : Module.Basis (Option κ) ℤ (Option κ → ℤ) :=
  (Pi.basisFun ℤ (Option κ)).map (chainShear n).symm

theorem chainBasis_none (n : κ → ℤ) :
    chainBasis n none = fun o => o.elim 1 fun i => -n i := by
  classical
  ext o
  cases o <;> simp [chainBasis, chainShear, Pi.basisFun_apply]

theorem chainBasis_some [DecidableEq κ] (n : κ → ℤ) (i : κ) :
    chainBasis n (some i) = Pi.single (some i) 1 := by
  ext o
  cases o <;> simp [chainBasis, chainShear]

/-- **Lemma 11.40.2, the exponent `b`** (Volume 9 of the handbook). In the chain chart, `b(α) = α_x + α_t n`. -/
theorem chainBasis_repr_some (n : κ → ℤ) (α : Option κ → ℤ) (i : κ) :
    (chainBasis n).repr α (some i) = α (some i) + α none * n i := by
  simp [chainBasis, chainShear]

/-- **Lemma 11.40.2, the exponent `c'`** (Volume 9 of the handbook). In the chain chart, `c'(α) = α_t`. -/
theorem chainBasis_repr_none (n : κ → ℤ) (α : Option κ → ℤ) :
    (chainBasis n).repr α none = α none := by
  simp [chainBasis, chainShear]

/-- **Lemma 11.40.2, the monomials** (Volume 9 of the handbook). If `t = x ^ n ζ`, then `x ^ {α_x} t ^ {α_t} = x ^ {α_x + α_t n} ζ ^ {α_t}`. So `f₁ ∈ k[x, ζ] = k[x, t']`. -/
theorem prod_mul_pow_eq {R : Type*} [CommMonoid R] (x : κ → R) (n : κ → ℕ) {ζ t : R}
    (ht : t = (∏ i, x i ^ n i) * ζ) (a : κ → ℕ) (d : ℕ) :
    (∏ i, x i ^ a i) * t ^ d = (∏ i, x i ^ (a i + d * n i)) * ζ ^ d := by
  rw [ht, mul_pow, ← prod_pow, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm (n i) d]

/-- **Lemma 11.40.2, the case `m = 1`** (Volume 9 of the handbook). Let `m = 1`, so that `κ` has one element, and let the weight of `β_1` be positive. If `w(α₀) ≤ w(α)`, then `b(α₀) ≤ b(α)`. So `b(α - α₀) ∈ ℕ` for each `α ∈ F'`, and each chart, also the chain chart, is a monomial chart. -/
theorem chartB_le_of_le [Unique κ] {ι Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {bs : Module.Basis (Option κ) ℤ (ι → ℤ)} {w : (ι → ℤ) →+ Γ}
    (hr : w (bs none) = 0) (hpos : 0 < w (bs (some default))) {α β : ι → ℤ}
    (h : w α ≤ w β) : chartB bs α default ≤ chartB bs β default := by
  rw [map_eq_map_sum_chartB bs w hr α, map_eq_map_sum_chartB bs w hr β, Fintype.sum_unique,
    Fintype.sum_unique, map_zsmul, map_zsmul] at h
  exact (zsmul_le_zsmul_iff_left hpos).1 h

end Chain

/-! ### The arc of a chain process -/

section Arc

variable {κ : Type*} [Fintype κ] {R : Type*} [CommRing R]

/-- **Lemma 11.40.5, part 1** (Volume 9 of the handbook). Let `t_j = x ^ {n_j} (c_j + t_{j+1})` for each `j`, and let `M_0 = 0` and `M_{j+1} = M_j + n_j`. Then `t_0 = ∑_{i < j} c_i x ^ {M_{i+1}} + x ^ {M_j} t_j` for each `j`. -/
theorem eq_sum_add_mul (x : κ → R) (n M : ℕ → κ → ℕ) (c t : ℕ → R) (hM0 : M 0 = 0)
    (hM : ∀ j, M (j + 1) = M j + n j) (ht : ∀ j, t j = (∏ i, x i ^ n j i) * (c j + t (j + 1)))
    (j : ℕ) :
    t 0 = ∑ i ∈ range j, c i * ∏ l, x l ^ M (i + 1) l + (∏ l, x l ^ M j l) * t j := by
  induction j with
  | zero => simp [hM0]
  | succ j ih =>
    rw [ih, sum_range_succ, ht j, hM j]
    simp only [Pi.add_apply, pow_add, prod_mul_distrib]
    ring

end Arc

end T7NewtonHeight

end Singularity
