/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.ExchangedState
import Singularity.Monomialization.Wild.PacketDegree

/-!
# The Taylor map along the `z_i` line

Item W10a of the plan on issue #1433: the Taylor map of the local ring of a chart along the line
of the coordinate `z_i` through the exchange point, and the Gauss norm of `T^q - a` under it.

Let `C` be a chart with coordinates `z`, `θ` an étale generator over `k[z]` with
`G(z, θ) = 0` and `|∂_Y G(z, θ)| = 1`, and `(w_0, θ_0)` a zero of `G(z_j : j ≠ i, w_0; θ_0)` with
`|w_0 - z_i| < 1` and `|θ_0 - θ| < 1`. Let `R` be the local ring of `k[z, θ]` and `B` the local
ring of `k[T, w_0, θ_0, z_j : j ≠ i]`. The Taylor map `Θ : R → B[[X]]` sends `z_j` to `z_j` for
`j ≠ i`, `z_i` to `w_0 + X` and `θ` to the Hensel root of `G(z_j, w_0 + X; Y)` above `θ_0`, and
evaluating `Θ(f)` at `X = z_i - w_0` gives back `f`.

## Main definitions

* `truncEval x f n`: the partial sum `∑_{m < n} f_m x^m` of a power series `f` at `x ∈ Ω`.
* `seriesEval x f`: the sum of `f` at `x`, for coefficients of absolute value at most `1` and
  `|x| < 1`.
* `seriesEvalHom`: the sum at `x` as a `k`-algebra map.
* `algebraicSeries S`: the power series over `S` that are algebraic over `S[X]`.

## Main results

* `absVal_truncEval_sub_seriesEval_le`: `|∑_{m < n} f_m x^m - f(x)| ≤ |x|^n`.
* `eq_zero_of_seriesEval_eq_zero`: if `x` is transcendental over `S`, a power series algebraic
  over `S[X]` that vanishes at `x` is zero.
* `exists_taylorMap`: the Taylor map `Θ : R → B[[X]]`.
* `isGaussDominant_taylorMap`: if `P = a Q` at `(z, θ)`, `P = T^q Q` at the exchange point,
  `σ = |T^q - a| < ω^2` and `ω |z_i - w_0| ≤ σ`, then `Θ(a)` has constant term `T^q` and
  `T^q - Θ(a)` has Gauss norm `σ` at the radius `|z_i - w_0|`, attained at the degree `1`.

## Choices

The Taylor map is not built from formal derivatives. A power series over `B` converges at
`x = z_i - w_0`, since the coefficients have absolute value at most `1` and `|x| < 1`, and the
sum is a ring map `B[[X]] → Ω`. It is injective on the power series algebraic over `B[X]`, as
`x` is transcendental over `B`; its image contains `z_j`, `z_i = w_0 + x` and `θ`, and it is
closed under the inverses of elements of absolute value `1`, so it contains `R`. Then `Θ` is
the inverse of the sum on this image. The transcendence of `z_i - w_0` over
`l' = k(w_0, θ_0, T, z_j : j ≠ i)` is a hypothesis; it is `transcendental_exchangedFieldIn` of
item W9 with `ϖ = 1`. The convergence is stated with the bound `|x|^n` for the error of the
`n`-th partial sum, which is stronger than the `ε`-form.

## Proof

The polynomial `h = g(z_j, w_0 + X; Y)` over `B[X]` maps to the monic polynomial `g(z; Y)`
under `X ↦ x`, which is injective on `B[X]`, so `h` is monic. Its constant term at `θ_0` is
`G(z_j, w_0; θ_0) = 0` and its derivative there has absolute value `1`, so the Henselian
property of `B[[X]]` for the ideal `(X)` gives a root `Φ` with constant term `θ_0`. The sum of
`Φ` is a root of `g(z; Y)` at distance less than `1` from `θ`, hence equal to `θ`.

For the Gauss norm, the error of the second partial sum of `Θ(a)` gives
`|T^q - a + a_1 x| ≤ |x|^2 < σ`, so `|a_1 x| = σ`, and every later term has
`|a_n x^n| ≤ |x|^2 < σ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

open scoped Polynomial

universe u

namespace Singularity.Monomialization

open Charts

section Eval

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {S : Subalgebra k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}

/-- A polynomial over `S` whose coefficients below `n` vanish has `|p(x)| ≤ |x|^n`, when
`|s| ≤ 1` on `S` and `|x| ≤ 1`. -/
theorem absVal_aeval_le_of_coeff_eq_zero (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x ≤ 1)
    {p : S[X]} {n : ℕ} (hp : ∀ j < n, p.coeff j = 0) :
    absVal (Polynomial.aeval x p) ≤ absVal x ^ n := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hj : j < n
  · rw [hp j hj, map_zero, map_zero, zero_mul]
    exact zero_le
  · calc absVal (algebraMap S (HahnSeries ℝ κ) (p.coeff j)) * absVal x ^ j
        ≤ 1 * absVal x ^ j := mul_le_mul_of_nonneg_right (hS _ (p.coeff j).2) zero_le
      _ = absVal x ^ j := one_mul _
      _ ≤ absVal x ^ n := pow_le_pow_of_le_one zero_le hx (not_lt.1 hj)

/-- The partial sum `∑_{m < n} f_m x^m` of a power series `f` over `S` at `x ∈ Ω`. -/
noncomputable def truncEval (x : HahnSeries ℝ κ) (f : PowerSeries S) (n : ℕ) :
    HahnSeries ℝ κ :=
  Polynomial.aeval x (PowerSeries.trunc n f)

theorem truncEval_eq_sum (x : HahnSeries ℝ κ) (f : PowerSeries S) (n : ℕ) :
    truncEval x f n =
      ∑ m ∈ Finset.range n, (↑(PowerSeries.coeff m f) : HahnSeries ℝ κ) * x ^ m := by
  rcases n with _ | n
  · have h0 : PowerSeries.trunc 0 f = 0 :=
      Polynomial.ext fun m => by simp
    simp [truncEval, h0]
  · rw [truncEval, Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt f n)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.1 hm), Algebra.smul_def]
    rfl

theorem truncEval_one (x : HahnSeries ℝ κ) (f : PowerSeries S) :
    truncEval x f 1 = ((PowerSeries.constantCoeff f : S) : HahnSeries ℝ κ) := by
  simp [truncEval_eq_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem absVal_truncEval_le_one (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x ≤ 1)
    (f : PowerSeries S) (n : ℕ) : absVal (truncEval x f n) ≤ 1 := by
  have h := absVal_aeval_le_of_coeff_eq_zero hS hx (p := PowerSeries.trunc n f) (n := 0)
    fun j hj => absurd hj (Nat.not_lt_zero j)
  rw [pow_zero] at h
  exact h

/-- `|∑_{m < n'} f_m x^m - ∑_{m < n} f_m x^m| ≤ |x|^n` for `n ≤ n'`. -/
theorem absVal_truncEval_sub_le (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x ≤ 1)
    (f : PowerSeries S) {n n' : ℕ} (h : n ≤ n') :
    absVal (truncEval x f n' - truncEval x f n) ≤ absVal x ^ n := by
  rw [truncEval, truncEval, ← map_sub]
  refine absVal_aeval_le_of_coeff_eq_zero hS hx fun j hj => ?_
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hj,
    ite_eq_left (hj.trans_le h), sub_self]

/-- A power series over `S` has a sum at `x` with error at most `|x|^n` after `n` terms. -/
theorem exists_seriesEval (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (f : PowerSeries S) :
    ∃ y, ∀ n, absVal (truncEval x f n - y) ≤ absVal x ^ n := by
  obtain ⟨y, hy⟩ := exists_limit_absVal (truncEval x f) fun ε hε => by
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hx
    refine ⟨N, fun i j hi hj => ?_⟩
    rcases le_total i j with hij | hij
    · rw [Valuation.map_sub_swap]
      exact (absVal_truncEval_sub_le hS hx.le f hij).trans_lt
        ((pow_le_pow_of_le_one zero_le hx.le hi).trans_lt hN)
    · exact (absVal_truncEval_sub_le hS hx.le f hij).trans_lt
        ((pow_le_pow_of_le_one zero_le hx.le hj).trans_lt hN)
  refine ⟨y, fun n => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, hN⟩ := hy _ (zero_le.trans_lt hlt)
  have h1 := absVal_truncEval_sub_le hS hx.le f (le_max_left n N)
  have h2 := hN (max n N) (le_max_right n N)
  rw [Valuation.map_sub_swap] at h1
  have h3 := Valuation.map_add absVal (truncEval x f n - truncEval x f (max n N))
    (truncEval x f (max n N) - y)
  rw [sub_add_sub_cancel] at h3
  exact absurd h3 (not_le.2 (max_lt (h1.trans_lt hlt) h2))

/-- The sum `f(x) = ∑_m f_m x^m` of a power series over `S` at `x`. It is meaningful when
`|s| ≤ 1` on `S` and `|x| < 1`. -/
noncomputable def seriesEval (x : HahnSeries ℝ κ) (f : PowerSeries S) : HahnSeries ℝ κ :=
  Classical.epsilon fun y => ∀ n, absVal (truncEval x f n - y) ≤ absVal x ^ n

/-- `|∑_{m < n} f_m x^m - f(x)| ≤ |x|^n`. -/
theorem absVal_truncEval_sub_seriesEval_le (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (f : PowerSeries S) (n : ℕ) :
    absVal (truncEval x f n - seriesEval x f) ≤ absVal x ^ n :=
  Classical.epsilon_spec (exists_seriesEval hS hx f) n

theorem eq_zero_of_forall_absVal_le_pow (hx : absVal x < 1) {a : HahnSeries ℝ κ}
    (h : ∀ n, absVal a ≤ absVal x ^ n) : a = 0 := by
  by_contra ha
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ((Valuation.pos_iff _).2 ha) hx
  exact (h n).not_gt hn

/-- The sum is the only element approximated by the partial sums with errors `|x|^n`. -/
theorem seriesEval_eq (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1) {f : PowerSeries S}
    {y : HahnSeries ℝ κ} (h : ∀ n, absVal (truncEval x f n - y) ≤ absVal x ^ n) :
    seriesEval x f = y := by
  refine sub_eq_zero.1 (eq_zero_of_forall_absVal_le_pow hx fun n => ?_)
  rw [show seriesEval x f - y = (truncEval x f n - y) - (truncEval x f n - seriesEval x f) by
    ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (h n) (absVal_truncEval_sub_seriesEval_le hS hx f n))

theorem absVal_seriesEval_le_one (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (f : PowerSeries S) : absVal (seriesEval x f) ≤ 1 := by
  rw [show seriesEval x f = truncEval x f 0 - (truncEval x f 0 - seriesEval x f) by ring]
  refine (Valuation.map_sub _ _ _).trans (max_le (absVal_truncEval_le_one hS hx.le f 0) ?_)
  simpa using absVal_truncEval_sub_seriesEval_le hS hx f 0

/-- `|f(x) - f_0| ≤ |x|`. -/
theorem absVal_seriesEval_sub_constantCoeff_le (hS : ∀ s ∈ S, absVal s ≤ 1)
    (hx : absVal x < 1) (f : PowerSeries S) :
    absVal (seriesEval x f - ((PowerSeries.constantCoeff f : S) : HahnSeries ℝ κ)) ≤
      absVal x := by
  have h := absVal_truncEval_sub_seriesEval_le hS hx f 1
  rwa [truncEval_one, pow_one, Valuation.map_sub_swap] at h

/-- A polynomial is summed by evaluation. -/
theorem seriesEval_coe (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1) (p : S[X]) :
    seriesEval x (p : PowerSeries S) = Polynomial.aeval x p :=
  seriesEval_eq hS hx fun n => by
    rw [truncEval, ← map_sub]
    exact absVal_aeval_le_of_coeff_eq_zero hS hx.le fun j hj => by
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hj, Polynomial.coeff_coe,
        sub_self]

theorem seriesEval_add (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (f g : PowerSeries S) : seriesEval x (f + g) = seriesEval x f + seriesEval x g :=
  seriesEval_eq hS hx fun n => by
    have h : truncEval x (f + g) n - (seriesEval x f + seriesEval x g) =
        (truncEval x f n - seriesEval x f) + (truncEval x g n - seriesEval x g) := by
      rw [truncEval, truncEval, truncEval, map_add, map_add]
      ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (absVal_truncEval_sub_seriesEval_le hS hx f n)
      (absVal_truncEval_sub_seriesEval_le hS hx g n))

theorem seriesEval_mul (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (f g : PowerSeries S) : seriesEval x (f * g) = seriesEval x f * seriesEval x g :=
  seriesEval_eq hS hx fun n => by
    have h1 : absVal (truncEval x (f * g) n - truncEval x f n * truncEval x g n) ≤
        absVal x ^ n := by
      rw [truncEval, truncEval, truncEval, ← map_mul, ← map_sub]
      refine absVal_aeval_le_of_coeff_eq_zero hS hx.le fun j hj => ?_
      rw [← PowerSeries.trunc_trunc_mul_trunc, Polynomial.coeff_sub, PowerSeries.coeff_trunc,
        ite_eq_left hj, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
    have h2 : absVal (truncEval x f n * truncEval x g n - seriesEval x f * seriesEval x g) ≤
        absVal x ^ n := by
      rw [show truncEval x f n * truncEval x g n - seriesEval x f * seriesEval x g =
        truncEval x f n * (truncEval x g n - seriesEval x g) +
          (truncEval x f n - seriesEval x f) * seriesEval x g by ring]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
      · exact (mul_le_of_le_one_left' (absVal_truncEval_le_one hS hx.le f n)).trans
          (absVal_truncEval_sub_seriesEval_le hS hx g n)
      · exact (mul_le_of_le_one_right' (absVal_seriesEval_le_one hS hx g)).trans
          (absVal_truncEval_sub_seriesEval_le hS hx f n)
    rw [show truncEval x (f * g) n - seriesEval x f * seriesEval x g =
      (truncEval x (f * g) n - truncEval x f n * truncEval x g n) +
        (truncEval x f n * truncEval x g n - seriesEval x f * seriesEval x g) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le h1 h2)

/-- The sum at `x` as a `k`-algebra map `S[[X]] → Ω`, for `|s| ≤ 1` on `S` and `|x| < 1`. -/
noncomputable def seriesEvalHom (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1) :
    PowerSeries S →ₐ[k] HahnSeries ℝ κ where
  toFun := seriesEval x
  map_one' := by rw [← Polynomial.coe_one, seriesEval_coe hS hx, map_one]
  map_mul' := seriesEval_mul hS hx
  map_zero' := by rw [← Polynomial.coe_zero, seriesEval_coe hS hx, map_zero]
  map_add' := seriesEval_add hS hx
  commutes' c := by
    rw [PowerSeries.algebraMap_apply, ← Polynomial.coe_C, seriesEval_coe hS hx,
      Polynomial.aeval_C]
    rfl

theorem seriesEvalHom_apply (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (f : PowerSeries S) : seriesEvalHom hS hx f = seriesEval x f :=
  rfl

theorem algebraMap_polynomial_powerSeries (q : S[X]) :
    algebraMap S[X] (PowerSeries S) q = (q : PowerSeries S) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

/-- If `x` is transcendental over `S`, a power series algebraic over `S[X]` with sum `0` at `x`
is zero: the kernel of the sum meets `S[X]` in `0`. -/
theorem eq_zero_of_seriesEval_eq_zero (hS : ∀ s ∈ S, absVal s ≤ 1) (hx : absVal x < 1)
    (ht : Transcendental S x) {f : PowerSeries S} (hf : IsAlgebraic S[X] f)
    (h0 : seriesEval x f = 0) : f = 0 := by
  by_contra hne
  have hmem : f ∈ RingHom.ker (seriesEvalHom hS hx) := h0
  obtain ⟨q, hq, hq0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.under_ne_bot_of_algebraic_mem hne hmem hf)
  have hq' : seriesEval x (algebraMap S[X] (PowerSeries S) q) = 0 := hq
  rw [algebraMap_polynomial_powerSeries, seriesEval_coe hS hx] at hq'
  exact hq0 (transcendental_iff_injective.1 ht (hq'.trans (map_zero _).symm))

variable (S) in
/-- The power series over `S` that are algebraic over `S[X]`, as a `k`-subalgebra. -/
noncomputable def algebraicSeries : Subalgebra k (PowerSeries S) :=
  { (Subalgebra.algebraicClosure S[X] (PowerSeries S)).toSubsemiring with
    algebraMap_mem' := fun c => by
      show IsAlgebraic S[X] (algebraMap k (PowerSeries S) c)
      rw [PowerSeries.algebraMap_apply, ← Polynomial.coe_C, ← algebraMap_polynomial_powerSeries]
      exact isAlgebraic_algebraMap (R := S[X]) _ }

theorem mem_algebraicSeries {f : PowerSeries S} :
    f ∈ algebraicSeries S ↔ IsAlgebraic S[X] f :=
  Iff.rfl

end Eval

section Taylor

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {C : Chart k κ}
  [DecidableEq C.Idx] {i : C.Idx} {θ w₀ θ₀ T : HahnSeries ℝ κ}

omit [DecidableEq C.Idx] in
/-- The generators `T, w_0, θ_0, z_j` of `B` have absolute value at most `1`, hence so has every
element of `k[T, w_0, θ_0, z_j : j ≠ i]`. -/
theorem absVal_le_one_of_mem_taylorBase (hz : ∀ j, absVal (C.coord j) ≤ 1)
    (hθ : absVal θ ≤ 1) (hT : absVal T ≤ 1) (hw : absVal (w₀ - C.coord i) < 1)
    (hθ₀ : absVal (θ₀ - θ) < 1) :
    ∀ s ∈ Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ), absVal s ≤ 1 := by
  have hle : ∀ {a b : HahnSeries ℝ κ}, absVal (a - b) < 1 → absVal b ≤ 1 → absVal a ≤ 1 :=
    fun {a b} h hb => by
      rw [show a = (a - b) + b by ring]
      exact (Valuation.map_add _ _ _).trans (max_le h.le hb)
  intro s hs
  refine absVal_le_one_of_mem_adjoin ?_ hs
  rintro s ((rfl | rfl | rfl) | ⟨j, -, rfl⟩)
  exacts [hT, hle hw (hz i), hle hθ₀ hθ, hz j]

/-- **The Taylor map along the `z_i` line.** Let `G = polyOption g` with `g(z; Y)` monic,
`G(z, θ) = 0`, `|∂_Y G(z, θ)| = 1`, and `G(z_j, w_0; θ_0) = 0` with `|w_0 - z_i| < 1` and
`|θ_0 - θ| < 1`, all of `z, θ, T` of absolute value at most `1`, and `z_i - w_0` transcendental
over `l' = k(w_0, θ_0, T, z_j : j ≠ i)`. Then there is a `k`-algebra map `Θ : R → B[[X]]` from
the local ring of `k[z, θ]` to power series over the local ring of `k[T, w_0, θ_0, z_j : j ≠ i]`
with `Θ(z_j) = z_j` for `j ≠ i`, `Θ(z_i) = w_0 + X`, `Θ(θ)` of constant term `θ_0`, and
`|∑_{m < n} Θ(f)_m (z_i - w_0)^m - f| ≤ |z_i - w_0|^n` for every `f ∈ R` and `n`. -/
theorem exists_taylorMap (hz : ∀ j, absVal (C.coord j) ≤ 1) (hθ : absVal θ ≤ 1)
    (hT : absVal T ≤ 1) {G : MvPolynomial (Option C.Idx) k}
    (hG : MvPolynomial.aeval (etalePoint C θ) G = 0)
    (hGY : absVal (MvPolynomial.aeval (etalePoint C θ) (MvPolynomial.pderiv none G)) = 1)
    (hg : ∃ g : Polynomial (MvPolynomial C.Idx k), G = polyOption g ∧
      (g.map (MvPolynomial.aeval C.coord).toRingHom).Monic)
    (hG₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) G = 0)
    (hw : absVal (w₀ - C.coord i) < 1) (hθ₀ : absVal (θ₀ - θ) < 1)
    (hx : Transcendental (exchangedFieldIn C T i w₀ θ₀) (C.coord i - w₀)) :
    ∃ Θ : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) →ₐ[k]
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
      (∀ j, j ≠ i → ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord j → (b : HahnSeries ℝ κ) = C.coord j →
          Θ f = PowerSeries.C b) ∧
      (∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord i → (b : HahnSeries ℝ κ) = w₀ →
          Θ f = PowerSeries.C b + PowerSeries.X) ∧
      (∀ f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))),
        (f : HahnSeries ℝ κ) = θ →
          ((PowerSeries.constantCoeff (Θ f) : localRing (Algebra.adjoin k
            ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ) = θ₀) ∧
      ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))) (n : ℕ),
        absVal (∑ m ∈ Finset.range n, (↑(PowerSeries.coeff m (Θ f)) : HahnSeries ℝ κ) *
          (C.coord i - w₀) ^ m - (f : HahnSeries ℝ κ)) ≤ absVal (C.coord i - w₀) ^ n := by
  classical
  obtain ⟨g, rfl, hmon⟩ := hg
  have hA := absVal_le_one_of_mem_taylorBase hz hθ hT hw hθ₀
  have hle : ∀ {a b : HahnSeries ℝ κ}, absVal (a - b) < 1 → absVal b ≤ 1 → absVal a ≤ 1 :=
    fun {a b} h hb => by
      rw [show a = (a - b) + b by ring]
      exact (Valuation.map_add _ _ _).trans (max_le h.le hb)
  have hw1 : absVal w₀ ≤ 1 := hle hw (hz i)
  have hθ₀1 : absVal θ₀ ≤ 1 := hle hθ₀ hθ
  have hpt : exchangePt i (etalePoint C θ) ![w₀, θ₀] none = θ₀ := rfl
  have hup0 : Function.update C.coord i (w₀ + 0) =
      exchangePt i (etalePoint C θ) ![w₀, θ₀] ∘ some := by
    funext j
    by_cases h : j = i <;> simp [exchangePt, etalePoint, h]
  -- the derivative of `G` at the exchange point has absolute value `1`
  have hdpt : absVal (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀])
      (MvPolynomial.pderiv none (polyOption g))) = 1 := by
    refine absVal_eq_one_of_absVal_sub_lt_one (absVal_aeval_sub_aeval_lt_one ?_ ?_ ?_ _) hGY
    · rintro (_ | j)
      · exact hθ₀1
      · by_cases h : j = i <;> simp [exchangePt, etalePoint, h, hw1, hz]
    · rintro (_ | j)
      exacts [hθ, hz j]
    · rintro (_ | j)
      · exact hθ₀
      · by_cases h : j = i
        · simpa [exchangePt, etalePoint, h] using hw
        · simp [exchangePt, etalePoint, h]
  set R := localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) with hRdef
  set B := localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) with hBdef
  have hS : ∀ s ∈ B, absVal s ≤ 1 := fun s hs => absVal_le_one_of_mem_localRing hA hs
  have hmemB : ∀ s ∈ ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ : Set (HahnSeries ℝ κ)), s ∈ B :=
    fun s hs => mem_localRing_of_mem (Algebra.subset_adjoin hs)
  have hwB : w₀ ∈ B := hmemB _ (Or.inl (Or.inr (Or.inl rfl)))
  have hθ₀B : θ₀ ∈ B := hmemB _ (Or.inl (Or.inr (Or.inr rfl)))
  have hzB : ∀ j, j ≠ i → C.coord j ∈ B := fun j hj => hmemB _ (Or.inr ⟨j, hj, rfl⟩)
  -- `B ⊆ l'`, so `x = z_i - w_0` is transcendental over `B`
  have hBl : B ≤ (exchangedFieldIn C T i w₀ θ₀).toSubalgebra := by
    have hgen : Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ) ≤
        (exchangedFieldIn C T i w₀ θ₀).toSubalgebra := by
      refine Algebra.adjoin_le fun s hs => ?_
      show s ∈ exchangedFieldIn C T i w₀ θ₀
      rw [exchangedFieldIn_eq]
      refine IntermediateField.subset_adjoin k _ ?_
      rcases hs with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
    rintro f ⟨a, ha, s, hs, -, rfl⟩
    show a / s ∈ exchangedFieldIn C T i w₀ θ₀
    exact div_mem (hgen ha) (hgen hs)
  set x := C.coord i - w₀ with hxdef
  have hx1 : absVal x < 1 := by
    rw [hxdef, Valuation.map_sub_swap]
    exact hw
  have ht : Transcendental B x := Transcendental.of_tower_top_of_subalgebra_le hBl hx
  set ev := seriesEvalHom hS hx1 with hev
  set D := algebraicSeries B with hD
  have hevC : ∀ p : B[X], ev (algebraMap B[X] (PowerSeries B) p) = Polynomial.aeval x p :=
    fun p => by
      rw [seriesEvalHom_apply, algebraMap_polynomial_powerSeries]
      exact seriesEval_coe hS hx1 p
  have hinj : ∀ F ∈ D, ∀ F' ∈ D, ev F = ev F' → F = F' := fun F hF F' hF' h =>
    sub_eq_zero.1 (eq_zero_of_seriesEval_eq_zero hS hx1 ht (D.sub_mem hF hF')
      (by rw [← seriesEvalHom_apply hS hx1, map_sub, ← hev, h, sub_self]))
  have halg : ∀ p : B[X], algebraMap B[X] (PowerSeries B) p ∈ D :=
    fun p => mem_algebraicSeries.2 (isAlgebraic_algebraMap p)
  have hCD : ∀ b : B, PowerSeries.C b ∈ D := fun b => by
    have := halg (Polynomial.C b)
    rwa [algebraMap_polynomial_powerSeries, Polynomial.coe_C] at this
  have hevCb : ∀ b : B, ev (PowerSeries.C b) = b := fun b => by
    have := hevC (Polynomial.C b)
    rwa [algebraMap_polynomial_powerSeries, Polynomial.coe_C, Polynomial.aeval_C] at this
  have hXD : ∀ b : B, PowerSeries.C b + PowerSeries.X ∈ D := fun b => by
    have := halg (Polynomial.C b + Polynomial.X)
    rwa [algebraMap_polynomial_powerSeries, Polynomial.coe_add, Polynomial.coe_C,
      Polynomial.coe_X] at this
  have hevX0 : ev PowerSeries.X = x := by
    have := hevC Polynomial.X
    rwa [algebraMap_polynomial_powerSeries, Polynomial.coe_X, Polynomial.aeval_X] at this
  have hevX : ∀ b : B, ev (PowerSeries.C b + PowerSeries.X) = b + x := fun b => by
    rw [map_add, hevCb, hevX0]
  -- the substitution `z_j ↦ z_j`, `z_i ↦ w_0 + X`
  let y : C.Idx → B[X] := fun j =>
    if h : j = i then Polynomial.C ⟨w₀, hwB⟩ + Polynomial.X else Polynomial.C ⟨C.coord j, hzB j h⟩
  have hF0 : ∀ (t : HahnSeries ℝ κ) (p : MvPolynomial C.Idx k),
      Polynomial.aeval t (MvPolynomial.aeval y p) =
        MvPolynomial.aeval (Function.update C.coord i (w₀ + t)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      exact ((Polynomial.aeval t).restrictScalars k).commutes c
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X, hp]
      congr 1
      by_cases h : j = i
      · simp [y, h]
      · simp [y, h]
  have hupx : Function.update C.coord i (w₀ + x) = C.coord := by
    rw [show w₀ + x = C.coord i by rw [hxdef]; ring]
    exact Function.update_eq_self i C.coord
  -- the polynomial `h = g(z_j, w_0 + X; Y)` over `B[X]` is monic
  set h : Polynomial B[X] := g.map (MvPolynomial.aeval y).toRingHom with hhdef
  have hmapx : h.map (Polynomial.aeval x).toRingHom =
      g.map (MvPolynomial.aeval C.coord).toRingHom := by
    rw [hhdef, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun p => ?_
    exact (hF0 x p).trans (congrArg (fun u => MvPolynomial.aeval u p) hupx)
  have hinjx : Function.Injective (Polynomial.aeval x : B[X] →ₐ[B] _).toRingHom :=
    transcendental_iff_injective.1 ht
  have hhm : h.Monic := Polynomial.monic_of_injective hinjx (hmapx ▸ hmon)
  -- the constant terms at `θ_0` are values at the exchange point
  have hcc : ∀ g' : Polynomial (MvPolynomial C.Idx k),
      ((PowerSeries.constantCoeff (((g'.map (MvPolynomial.aeval y).toRingHom).map
        (algebraMap B[X] (PowerSeries B))).eval (PowerSeries.C ⟨θ₀, hθ₀B⟩)) : B) :
          HahnSeries ℝ κ) =
        (g'.map (MvPolynomial.aeval
          (exchangePt i (etalePoint C θ) ![w₀, θ₀] ∘ some)).toRingHom).eval θ₀ := by
    intro g'
    have hφ : (B.val.toRingHom.comp PowerSeries.constantCoeff).comp
        ((algebraMap B[X] (PowerSeries B)).comp (MvPolynomial.aeval (R := k) y).toRingHom) =
          (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀] ∘ some)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show ((PowerSeries.constantCoeff (algebraMap B[X] (PowerSeries B)
        (MvPolynomial.aeval y p)) : B) : HahnSeries ℝ κ) = _
      rw [algebraMap_polynomial_powerSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        Polynomial.coeff_coe, ← hup0]
      show _ = MvPolynomial.aeval (Function.update C.coord i (w₀ + 0)) p
      rw [← hF0, Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      rfl
    show (B.val.toRingHom.comp PowerSeries.constantCoeff) _ = _
    rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.hom_eval₂, hφ, Polynomial.eval_map]
    simp
  have hev0 : (h.map (algebraMap B[X] (PowerSeries B))).eval (PowerSeries.C ⟨θ₀, hθ₀B⟩) ∈
      Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have h1 := aeval_polyOption (exchangePt i (etalePoint C θ) ![w₀, θ₀]) g
    rw [hpt] at h1
    exact Subtype.ext ((hcc g).trans (h1.symm.trans hG₀))
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((h.map (algebraMap B[X] (PowerSeries B))).derivative.eval
        (PowerSeries.C ⟨θ₀, hθ₀B⟩))) := by
    refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 ((isUnit_localRing_iff hA).2 ?_))
    have h1 := aeval_polyOption (exchangePt i (etalePoint C θ) ![w₀, θ₀])
      (Polynomial.derivative g)
    rw [hpt, ← pderiv_none_polyOption] at h1
    rw [Polynomial.derivative_map, hhdef, Polynomial.derivative_map, hcc, ← h1]
    exact hdpt
  -- the Hensel root `Φ`
  obtain ⟨Φ, hΦroot, hΦ⟩ := HenselianRing.is_henselian (h.map (algebraMap B[X] (PowerSeries B)))
    (hhm.map _) (PowerSeries.C ⟨θ₀, hθ₀B⟩) hev0 hunit
  have hΦ0 : PowerSeries.constantCoeff Φ = ⟨θ₀, hθ₀B⟩ := by
    have h1 := PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 hΦ)
    rwa [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h1
  have hΦD : Φ ∈ D := mem_algebraicSeries.2
    ⟨h, hhm.ne_zero, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hΦroot⟩
  have hevΦ : ev Φ = θ := by
    have hroot : (g.map (MvPolynomial.aeval C.coord).toRingHom).eval (ev Φ) = 0 := by
      have h1 := Polynomial.eval₂_hom (p := h.map (algebraMap B[X] (PowerSeries B)))
        (ev : PowerSeries B →+* HahnSeries ℝ κ) Φ
      rw [← Polynomial.eval_map, Polynomial.map_map,
        show (ev : PowerSeries B →+* HahnSeries ℝ κ).comp (algebraMap B[X] (PowerSeries B)) =
          (Polynomial.aeval x).toRingHom from RingHom.ext hevC, hmapx] at h1
      rw [show ev Φ = (ev : PowerSeries B →+* HahnSeries ℝ κ) Φ from rfl, h1,
        show (h.map (algebraMap B[X] (PowerSeries B))).eval Φ = 0 from hΦroot, map_zero]
    have hcoef : ∀ m, absVal ((g.map (MvPolynomial.aeval C.coord).toRingHom).coeff m) ≤ 1 :=
      fun m => by
        rw [Polynomial.coeff_map]
        have hm : MvPolynomial.aeval C.coord (g.coeff m) ∈
            Algebra.adjoin k (Set.range C.coord) := by
          rw [Algebra.adjoin_range_eq_range_aeval]
          exact ⟨_, rfl⟩
        exact absVal_le_one_of_mem_adjoin (S := Set.range C.coord)
          (by rintro _ ⟨j, rfl⟩; exact hz j) hm
    have hθroot : (g.map (MvPolynomial.aeval C.coord).toRingHom).eval θ = 0 := by
      rw [← hG, aeval_polyOption]
      rfl
    have hθd : absVal ((g.map (MvPolynomial.aeval C.coord).toRingHom).derivative.eval θ) = 1 := by
      rw [← hGY, pderiv_none_polyOption, aeval_polyOption, Polynomial.derivative_map]
      rfl
    have hclose : absVal (ev Φ - θ) < 1 := by
      have h1 := absVal_seriesEval_sub_constantCoeff_le hS hx1 Φ
      rw [hΦ0] at h1
      rw [show ev Φ - θ = (ev Φ - θ₀) + (θ₀ - θ) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt (h1.trans_lt hx1) hθ₀)
    exact eq_of_eval_eq_zero_of_absVal_sub_lt_one hcoef hθ hθroot hθd hroot hclose
  -- the image of `D` contains `R`
  set evD : D →ₐ[k] HahnSeries ℝ κ := ev.comp D.val with hevD
  have hinjD : Function.Injective evD := fun a b hab => Subtype.ext (hinj _ a.2 _ b.2 hab)
  have hR : R ≤ evD.range := by
    have hgen : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ evD.range := by
      refine Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨⟨⟨Φ, hΦD⟩, hevΦ⟩,
        Set.range_subset_iff.2 fun j => ?_⟩)
      by_cases hj : j = i
      · refine ⟨⟨_, hXD ⟨w₀, hwB⟩⟩, (hevX _).trans ?_⟩
        rw [hj]
        show w₀ + x = C.coord i
        rw [hxdef]
        ring
      · exact ⟨⟨_, hCD ⟨C.coord j, hzB j hj⟩⟩, hevCb _⟩
    rintro f ⟨a, ha, s, hs, hs1, rfl⟩
    obtain ⟨α, hα⟩ := hgen ha
    obtain ⟨β, hβ⟩ := hgen hs
    have hcβ : absVal ((PowerSeries.constantCoeff (β : PowerSeries B) : B) :
        HahnSeries ℝ κ) = 1 := by
      refine absVal_eq_one_of_absVal_sub_lt_one ?_ ((congrArg absVal hβ).trans hs1)
      rw [Valuation.map_sub_swap]
      exact (absVal_seriesEval_sub_constantCoeff_le hS hx1 β).trans_lt hx1
    have hu : IsUnit (β : PowerSeries B) :=
      PowerSeries.isUnit_iff_constantCoeff.2 ((isUnit_localRing_iff hA).2 hcβ)
    let _inst := hu.invertible
    have hβinv : ⅟(β : PowerSeries B) ∈ D :=
      mem_algebraicSeries.2 (IsAlgebraic.invOf (mem_algebraicSeries.1 β.2))
    refine ⟨α * ⟨_, hβinv⟩, ?_⟩
    have h1 : ev (⅟(β : PowerSeries B)) * s = 1 := by
      rw [← hβ]
      show ev _ * ev β = 1
      rw [← map_mul, invOf_mul_self, map_one]
    rw [map_mul, hα, div_eq_mul_inv]
    exact congrArg _ (eq_inv_of_mul_eq_one_left h1)
  -- the Taylor map is the inverse of the sum on the image of `D`
  let e := AlgEquiv.ofInjective evD hinjD
  let Θ : R →ₐ[k] PowerSeries B := D.val.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hR))
  have hΘD : ∀ f, Θ f ∈ D := fun f => (e.symm (Subalgebra.inclusion hR f)).2
  have hΘev : ∀ f, ev (Θ f) = f := fun f => by
    have h1 := AlgEquiv.ofInjective_apply evD hinjD (e.symm (Subalgebra.inclusion hR f))
    rw [AlgEquiv.apply_symm_apply] at h1
    exact h1.symm
  have huniq : ∀ f : R, ∀ F ∈ D, ev F = f → Θ f = F := fun f F hF h1 =>
    hinj _ (hΘD f) _ hF ((hΘev f).trans h1.symm)
  refine ⟨Θ, fun j _ f b hf hb => huniq f _ (hCD b) ((hevCb b).trans (hb.trans hf.symm)),
    fun f b hf hb => huniq f _ (hXD b) ?_, fun f hf => ?_, fun f n => ?_⟩
  · rw [hevX, hb, hf, hxdef]
    ring
  · rw [huniq f Φ hΦD (hevΦ.trans hf.symm), hΦ0]
  · rw [← truncEval_eq_sum, ← hΘev f]
    exact absVal_truncEval_sub_seriesEval_le hS hx1 (Θ f) n

/-- **The Gauss norm of `T^q - Θ(a)`.** Let `Θ` be a Taylor map as in `exists_taylorMap`, and let
`a ∈ R` with `P(z, θ) = a Q(z, θ)`, `P = T^q Q` at the exchange point with `|Q| = 1` there,
`σ = |T^q - a|` with `0 < σ < ω^2` and `ω |z_i - w_0| ≤ σ`. Then `Θ(a)` has constant term `T^q`,
and `T^q - Θ(a)` has Gauss norm `σ` at the radius `|z_i - w_0|`, attained at the degree `1`. -/
theorem isGaussDominant_taylorMap (hz : ∀ j, absVal (C.coord j) ≤ 1) (hθ : absVal θ ≤ 1)
    (hT : absVal T ≤ 1) (hw : absVal (w₀ - C.coord i) < 1) (hθ₀ : absVal (θ₀ - θ) < 1)
    (Θ : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) →ₐ[k]
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))))
    (hΘj : ∀ j, j ≠ i → ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord j → (b : HahnSeries ℝ κ) = C.coord j →
          Θ f = PowerSeries.C b)
    (hΘi : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
        (b : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))),
        (f : HahnSeries ℝ κ) = C.coord i → (b : HahnSeries ℝ κ) = w₀ →
          Θ f = PowerSeries.C b + PowerSeries.X)
    (hΘθ : ∀ f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))),
        (f : HahnSeries ℝ κ) = θ →
          ((PowerSeries.constantCoeff (Θ f) : localRing (Algebra.adjoin k
            ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) : HahnSeries ℝ κ) = θ₀)
    (hΘ : ∀ (f : localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))) (n : ℕ),
        absVal (∑ m ∈ Finset.range n, (↑(PowerSeries.coeff m (Θ f)) : HahnSeries ℝ κ) *
          (C.coord i - w₀) ^ m - (f : HahnSeries ℝ κ)) ≤ absVal (C.coord i - w₀) ^ n)
    (a : localRing (Algebra.adjoin k (insert θ (Set.range C.coord))))
    {P Q : MvPolynomial (Option C.Idx) k} {q : ℕ} {ω : ℝ≥0}
    (hPQ : MvPolynomial.aeval (etalePoint C θ) P =
      (a : HahnSeries ℝ κ) * MvPolynomial.aeval (etalePoint C θ) Q)
    (hPQ₀ : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) P =
      T ^ q * MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q)
    (hQ₀ : absVal (MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q) = 1)
    (t : localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)))
    (ht : (t : HahnSeries ℝ κ) = T ^ q)
    (hσ : absVal (T ^ q - (a : HahnSeries ℝ κ)) < ω ^ 2)
    (hσ0 : 0 < absVal (T ^ q - (a : HahnSeries ℝ κ)))
    (hb : ω * absVal (C.coord i - w₀) ≤ absVal (T ^ q - (a : HahnSeries ℝ κ))) :
    PowerSeries.constantCoeff (Θ a) = t ∧
      IsGaussDominant (Valuation.comap
          (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))).val.toRingHom absVal)
        (absVal (C.coord i - w₀)) (PowerSeries.C t - Θ a)
        (absVal (T ^ q - (a : HahnSeries ℝ κ))) 1 := by
  classical
  have hA := absVal_le_one_of_mem_taylorBase hz hθ hT hw hθ₀
  have hS : ∀ s ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)),
      absVal s ≤ 1 := fun s hs => absVal_le_one_of_mem_localRing hA hs
  have hmemB : ∀ s ∈ ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ : Set (HahnSeries ℝ κ)),
      s ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    fun s hs => mem_localRing_of_mem (Algebra.subset_adjoin hs)
  have hwB := hmemB w₀ (Or.inl (Or.inr (Or.inl rfl)))
  have hzB : ∀ j, j ≠ i →
      C.coord j ∈ localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    fun j hj => hmemB _ (Or.inr ⟨j, hj, rfl⟩)
  -- the constant term of `Θ` is the value at the exchange point
  have hmemR : ∀ o,
      etalePoint C θ o ∈ localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := by
    rintro (_ | j)
    · exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    · exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  let yR : Option C.Idx → localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) :=
    fun o => ⟨etalePoint C θ o, hmemR o⟩
  have hyR : ∀ p, (↑(MvPolynomial.aeval yR p) : HahnSeries ℝ κ) =
      MvPolynomial.aeval (etalePoint C θ) p := fun p =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval (f := yR)
      (localRing (Algebra.adjoin k (insert θ (Set.range C.coord)))).val) p
  let cc : PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) →ₐ[k]
      localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ)) :=
    { (PowerSeries.constantCoeff :
        PowerSeries (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) →+*
          localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))) with
      commutes' := fun c => by
        rw [PowerSeries.algebraMap_apply]
        exact PowerSeries.constantCoeff_C _ }
  let ψ := (localRing (Algebra.adjoin k ({T, w₀, θ₀} ∪ C.coord '' {i}ᶜ))).val.comp (cc.comp Θ)
  have hfun : (fun o => ψ (yR o)) = exchangePt i (etalePoint C θ) ![w₀, θ₀] := by
    funext o
    rcases o with _ | j
    · exact hΘθ _ rfl
    · by_cases hj : j = i
      · show (↑(PowerSeries.constantCoeff (Θ (yR (some j)))) : HahnSeries ℝ κ) = _
        rw [hΘi (yR (some j)) ⟨w₀, hwB⟩ (by rw [hj]; rfl) rfl, map_add,
          PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
        simp [exchangePt, hj]
      · show (↑(PowerSeries.constantCoeff (Θ (yR (some j)))) : HahnSeries ℝ κ) = _
        rw [hΘj j hj (yR (some j)) ⟨C.coord j, hzB j hj⟩ rfl rfl, PowerSeries.constantCoeff_C]
        simp [exchangePt, etalePoint, hj]
  have hψ : ∀ p, ψ (MvPolynomial.aeval yR p) =
      MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hfun]
  have hQ0 : MvPolynomial.aeval (exchangePt i (etalePoint C θ) ![w₀, θ₀]) Q ≠ 0 :=
    fun h0 => by simp [h0] at hQ₀
  have hPQR : MvPolynomial.aeval yR P = a * MvPolynomial.aeval yR Q :=
    Subtype.ext (by rw [hyR, MulMemClass.coe_mul, hyR]; exact hPQ)
  have hcc : (↑(PowerSeries.constantCoeff (Θ a)) : HahnSeries ℝ κ) = T ^ q := by
    have h1 := congrArg ψ hPQR
    rw [map_mul, hψ, hψ, hPQ₀] at h1
    exact (mul_right_cancel₀ hQ0 h1).symm
  -- the Gauss norm
  set x := C.coord i - w₀ with hxdef
  have hx1 : absVal x < 1 := by
    rw [hxdef, Valuation.map_sub_swap]
    exact hw
  set σ := absVal (T ^ q - (a : HahnSeries ℝ κ)) with hσdef
  have hx2 : absVal x ^ 2 < σ := by
    have h1 : (ω * absVal x) ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ zero_le hb 2
    have h2 : σ ^ 2 < σ * ω ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_left hσ hσ0
    rw [mul_pow] at h1
    have h3 : ω ^ 2 * absVal x ^ 2 < ω ^ 2 * σ := by
      rw [mul_comm (ω ^ 2) σ]
      exact h1.trans_lt h2
    exact lt_of_mul_lt_mul_left h3 zero_le
  have hlin : absVal (↑(PowerSeries.coeff 1 (Θ a)) : HahnSeries ℝ κ) * absVal x = σ := by
    have h2 := hΘ a 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hcc] at h2
    rw [← map_mul, ← Valuation.map_neg]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [show -((↑(PowerSeries.coeff 1 (Θ a)) : HahnSeries ℝ κ) * x) -
        (T ^ q - (a : HahnSeries ℝ κ)) =
        -(T ^ q + (↑(PowerSeries.coeff 1 (Θ a)) : HahnSeries ℝ κ) * x - a) by ring,
      Valuation.map_neg]
    exact h2.trans_lt hx2
  have hconst : PowerSeries.constantCoeff (Θ a) = t := Subtype.ext (hcc.trans ht.symm)
  have hf0 : PowerSeries.coeff 0 (PowerSeries.C t - Θ a) = 0 := by
    rw [map_sub, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst,
      sub_self]
  have hfn : ∀ n, n ≠ 0 → PowerSeries.coeff n (PowerSeries.C t - Θ a) =
      -PowerSeries.coeff n (Θ a) := fun n hn => by
    rw [map_sub, PowerSeries.coeff_C, ite_eq_right hn, zero_sub]
  have hv : ∀ n, absVal (↑(PowerSeries.coeff n (PowerSeries.C t - Θ a)) : HahnSeries ℝ κ) ≤ 1 :=
    fun n => hS _ (PowerSeries.coeff n (PowerSeries.C t - Θ a)).2
  have heq : absVal (↑(PowerSeries.coeff 1 (PowerSeries.C t - Θ a)) : HahnSeries ℝ κ) *
      absVal x ^ 1 = σ := by
    rw [hfn 1 one_ne_zero, pow_one, NegMemClass.coe_neg, Valuation.map_neg]
    exact hlin
  have hlt : ∀ n, 1 < n →
      absVal (↑(PowerSeries.coeff n (PowerSeries.C t - Θ a)) : HahnSeries ℝ κ) *
        absVal x ^ n < σ := fun n hn =>
    calc _ ≤ 1 * absVal x ^ n := mul_le_mul_of_nonneg_right (hv n) zero_le
      _ ≤ absVal x ^ 2 := by
        rw [one_mul]
        exact pow_le_pow_of_le_one zero_le hx1.le hn
      _ < σ := hx2
  refine ⟨hconst, hσ0, heq, fun n => ?_, hlt⟩
  rcases Nat.lt_trichotomy n 1 with hn | rfl | hn
  · rw [Nat.lt_one_iff.1 hn, hf0]
    simp
  · exact heq.le
  · exact (hlt n hn).le

end Taylor

end Singularity.Monomialization
