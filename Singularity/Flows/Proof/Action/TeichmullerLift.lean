/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.RestrictedLiftDefs
import Singularity.Flows.Terminal.TeichmullerSection

/-!
# The Teichmüller lift along an orthonormal `p`-basis

This file is item F37L-4 of the plan for Statement F (issue #1434): it proves
`Singularity.Arc.ExistsTeichmullerLift p` of `Proof/Action/RestrictedLiftDefs.lean`. Let `(P, w)`
be a spherically complete field of characteristic `p`, `N` a closed subfield, `B ⊆ N` a subring
with an orthonormal `p`-basis `z`, and `φ₁ : P → P[[X]]` a map that is a ring map up to
restricted series bounded by `ε < 1` on the unit ball of `B`. The limit of the Teichmüller
iteration of `φ₁`, scaled off the unit ball, is a ring map within `ε` of `φ₁`.

* Restricted series. The series with coefficients in `N` bounded by `c` that tend to `0`
  (`Singularity.Arc.IsRestrictedSeriesLE`) are closed under sums, products and powers, with the
  bound of a product the product of the bounds. A sequence of such series whose consecutive
  differences are bounded by `ε^(n + 1)` has a limit at the same rate
  (`Singularity.Arc.exists_lim_of_restrictedSeriesLE`): the coefficients converge by spherical
  completeness, and the limits lie in `N` since `N` is closed. A series bounded by every
  `ε^(n + 1)` is `0`.
* Coordinates. Every `y ∈ B` is `∑_I z^I c_I^p` with `c_I ∈ B`, and orthonormality makes the
  `c_I` unique (`Singularity.Arc.coeffs`). They lie in the unit ball when `y` does.
* The step. For `ψ : P → P[[X]]`, the step is `y ↦ ∑_I zs^I ψ(c_I)^p`
  (`Singularity.Arc.liftStep`). Since `(a - b)^p = a^p - b^p` in characteristic `p`, the step
  maps a difference bounded by `δ` on the unit ball to one bounded by `δ^p`. The step moves `φ₁`
  by at most `ε`, from the approximate additivity and multiplicativity of `φ₁` and the closeness
  of `φ₁(z_i)` and `zs_i`. So the iterates `φ_n` (`Singularity.Arc.liftIter`) satisfy
  `|φ_(n + 1) - φ_n| ≤ ε^(n + 1)` and have a limit `Φ` on the unit ball, a fixed point of the
  step within `ε` of `φ₁`.
* The ring map. Every defect of `Φ` (additivity, multiplicativity, the constant term, the value
  at `1`, and the values on `P₀`) is bounded by `ε`, and a bound `δ` improves to `δ^p` by
  writing the arguments in coordinates: for products, `z^I z^J = (z^C)^p z^K` with the digits `K`
  and the carries `C` of `I + J`. So the defects vanish. Off the unit ball,
  `Ψ(y) = C t Φ(t⁻¹ y)` for `t ∈ P₀` with `|y| ≤ |t|` (`Singularity.Arc.scaledLimit`) does not
  depend on `t`, since `Φ` is multiplicative and constant on `P₀`, and `Ψ` is the ring map.

## Main definitions

* `Singularity.Arc.coeffs`: the coordinates `c_I` of an element of `B`.
* `Singularity.Arc.liftStep` and `Singularity.Arc.liftIter`: the Teichmüller step and its
  iterates.
* `Singularity.Arc.LiftData`: the hypotheses of `Singularity.Arc.ExistsTeichmullerLift p`.
* `Singularity.Arc.scaledLimit`: the limit scaled off the unit ball.

## Main results

* `Singularity.Arc.IsRestrictedSeriesLE.mul`: a product of restricted series is restricted.
* `Singularity.Arc.exists_lim_of_restrictedSeriesLE`: the limit of a sequence of restricted
  series.
* `Singularity.Arc.LiftData.liftIter_succ_sub`: `|φ_(n + 1) - φ_n| ≤ ε^(n + 1)`.
* `Singularity.Arc.LiftData.exists_isLiftLimit`: the iterates have a limit `Φ`.
* `Singularity.Arc.LiftData.limit_fix` and `limit_repr`: `Φ(∑_I z^I d_I^p) = ∑_I zs^I Φ(d_I)^p`.
* `Singularity.Arc.LiftData.limit_add`, `limit_mul`, `limit_coeff_zero` and `limit_eq_C`: `Φ`
  is a ring map on the unit ball with constant term the identity, and `C` on `P₀`.
* `Singularity.Arc.existsTeichmullerLift`: the Teichmüller lift.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Filter Topology

noncomputable section

namespace Singularity

namespace Arc

open Polydisc T3RationalComplete

section Restricted

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {N : Subfield P} {c d : ℝ≥0}
  {f g : PowerSeries P}

/-- A sequence of values that is eventually below every positive bound tends to `0`. -/
theorem tendsto_zero_of_eventually_le {a : ℕ → ℝ≥0}
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ m in atTop, a m ≤ δ) : Tendsto a atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => absurd hb (not_lt.2 zero_le), fun δ hδ => ?_⟩
  exact (h (δ / 2) (half_pos hδ)).mono fun m hm => hm.trans_lt (half_lt_self hδ)

/-- A sequence of values below a sequence that tends to `0` tends to `0`. -/
theorem tendsto_zero_of_le {a b : ℕ → ℝ≥0} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ m, a m ≤ b m) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le) h

theorem div_add_one_mul_le (δ d : ℝ≥0) : δ / (d + 1) * d ≤ δ :=
  (mul_le_mul' le_rfl le_self_add).trans (div_mul_cancel₀ δ (by positivity)).le

/-- The rate of the iteration: `(ε^(n + 1))^p ≤ ε^(n + 2)` for `ε ≤ 1` and `p ≥ 2`. -/
theorem pow_succ_pow_le {ε : ℝ≥0} (hε : ε ≤ 1) {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (ε ^ (n + 1)) ^ p ≤ ε ^ (n + 1 + 1) := by
  rw [← pow_mul]
  exact pow_le_pow_of_le_one zero_le hε (by nlinarith)

namespace IsRestrictedSeriesLE

theorem mono (hf : IsRestrictedSeriesLE w N c f) (h : c ≤ d) : IsRestrictedSeriesLE w N d f :=
  ⟨fun m => ⟨(hf.1 m).1, (hf.1 m).2.trans h⟩, hf.2⟩

theorem zero : IsRestrictedSeriesLE w N c 0 :=
  ⟨fun m => by simp, by simp only [map_zero]; exact tendsto_const_nhds⟩

theorem add (hf : IsRestrictedSeriesLE w N c f) (hg : IsRestrictedSeriesLE w N c g) :
    IsRestrictedSeriesLE w N c (f + g) := by
  refine ⟨fun m => ?_, tendsto_zero_of_le (b := fun m => max (w (coeff m f)) (w (coeff m g)))
    (by simpa only [max_self] using hf.2.max hg.2) fun m => ?_⟩
  · rw [map_add]
    exact ⟨N.add_mem (hf.1 m).1 (hg.1 m).1, (w.map_add _ _).trans (max_le (hf.1 m).2 (hg.1 m).2)⟩
  · rw [map_add]
    exact w.map_add _ _

theorem neg (hf : IsRestrictedSeriesLE w N c f) : IsRestrictedSeriesLE w N c (-f) := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [map_neg, Valuation.map_neg]
    exact ⟨N.neg_mem (hf.1 m).1, (hf.1 m).2⟩
  · simpa only [map_neg, Valuation.map_neg] using hf.2

theorem sub (hf : IsRestrictedSeriesLE w N c f) (hg : IsRestrictedSeriesLE w N c g) :
    IsRestrictedSeriesLE w N c (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- **A product of restricted series is restricted**, with the product of the bounds. A
coefficient of index `m ≥ M₁ + M₂` of `f g` is a sum of products `f_i g_j` with `i ≥ M₁` or
`j ≥ M₂`. -/
theorem mul (hf : IsRestrictedSeriesLE w N c f) (hg : IsRestrictedSeriesLE w N d g) :
    IsRestrictedSeriesLE w N (c * d) (f * g) := by
  refine ⟨fun m => ?_, tendsto_zero_of_eventually_le fun δ hδ => ?_⟩
  · rw [coeff_mul]
    refine ⟨N.sum_mem fun x _ => N.mul_mem (hf.1 _).1 (hg.1 _).1, w.map_sum_le fun x _ => ?_⟩
    rw [map_mul]
    exact mul_le_mul' (hf.1 _).2 (hg.1 _).2
  have h₁ : ∀ᶠ m in atTop, w (coeff m f) ≤ δ / (d + 1) :=
    hf.2.eventually (Iic_mem_nhds (div_pos hδ (by positivity)))
  have h₂ : ∀ᶠ m in atTop, w (coeff m g) ≤ δ / (c + 1) :=
    hg.2.eventually (Iic_mem_nhds (div_pos hδ (by positivity)))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 h₁
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 h₂
  refine eventually_atTop.2 ⟨M₁ + M₂, fun m hm => ?_⟩
  rw [coeff_mul]
  refine w.map_sum_le fun x hx => ?_
  replace hx : x.1 + x.2 = m := by simpa using hx
  rw [map_mul]
  rcases le_or_gt M₁ x.1 with h | h
  · exact (mul_le_mul' (hM₁ _ h) (hg.1 _).2).trans (div_add_one_mul_le δ d)
  · refine (mul_le_mul' (hf.1 _).2 (hM₂ _ (by omega))).trans ?_
    rw [mul_comm]
    exact div_add_one_mul_le δ c

theorem C_mem {a : P} (ha : a ∈ N) (h : w a ≤ c) : IsRestrictedSeriesLE w N c (C a) := by
  refine ⟨fun m => ?_, tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun m hm => ?_⟩)⟩
  · rw [coeff_C]
    split_ifs
    · exact ⟨ha, h⟩
    · simp
  · simp [coeff_C, show m ≠ 0 by omega]

theorem one : IsRestrictedSeriesLE w N 1 (1 : PowerSeries P) := by
  simpa only [map_one] using C_mem (w := w) (c := 1) N.one_mem (by simp)

theorem pow (hf : IsRestrictedSeriesLE w N c f) (n : ℕ) :
    IsRestrictedSeriesLE w N (c ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

theorem mul_one_le (hf : IsRestrictedSeriesLE w N 1 f) (hg : IsRestrictedSeriesLE w N 1 g) :
    IsRestrictedSeriesLE w N 1 (f * g) := by
  simpa using hf.mul hg

theorem pow_one_le (hf : IsRestrictedSeriesLE w N 1 f) (n : ℕ) :
    IsRestrictedSeriesLE w N 1 (f ^ n) := by
  simpa using hf.pow n

theorem sum {α : Type*} (t : Finset α) {F : α → PowerSeries P}
    (h : ∀ a ∈ t, IsRestrictedSeriesLE w N c (F a)) :
    IsRestrictedSeriesLE w N c (∑ a ∈ t, F a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod {α : Type*} (t : Finset α) {F : α → PowerSeries P}
    (h : ∀ a ∈ t, IsRestrictedSeriesLE w N 1 (F a)) :
    IsRestrictedSeriesLE w N 1 (∏ a ∈ t, F a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a t)).mul_one_le
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A product of close series of norm at most `1` is close: `ab - a'b' = a(b - b') + (a - a')b'`.
-/
theorem mul_sub_mul {a a' b b' : PowerSeries P} (ha : IsRestrictedSeriesLE w N 1 a)
    (hb' : IsRestrictedSeriesLE w N 1 b') (h₁ : IsRestrictedSeriesLE w N c (a - a'))
    (h₂ : IsRestrictedSeriesLE w N c (b - b')) :
    IsRestrictedSeriesLE w N c (a * b - a' * b') := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  have k₁ : IsRestrictedSeriesLE w N c (a * (b - b')) := by simpa using ha.mul h₂
  have k₂ : IsRestrictedSeriesLE w N c ((a - a') * b') := by simpa using h₁.mul hb'
  rw [e]
  exact k₁.add k₂

theorem prod_sub_prod {α : Type*} (t : Finset α) {F G : α → PowerSeries P}
    (hF : ∀ a ∈ t, IsRestrictedSeriesLE w N 1 (F a))
    (hG : ∀ a ∈ t, IsRestrictedSeriesLE w N 1 (G a))
    (h : ∀ a ∈ t, IsRestrictedSeriesLE w N c (F a - G a)) :
    IsRestrictedSeriesLE w N c (∏ a ∈ t, F a - ∏ a ∈ t, G a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_sub_mul (hF a (Finset.mem_insert_self a t))
      (prod t fun b hb => hG b (Finset.mem_insert_of_mem hb)) (h a (Finset.mem_insert_self a t))
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
        (fun b hb => hG b (Finset.mem_insert_of_mem hb))
        (fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem pow_sub_pow {a b : PowerSeries P} (ha : IsRestrictedSeriesLE w N 1 a)
    (hb : IsRestrictedSeriesLE w N 1 b) (h : IsRestrictedSeriesLE w N c (a - b)) (n : ℕ) :
    IsRestrictedSeriesLE w N c (a ^ n - b ^ n) := by
  simpa using prod_sub_prod (Finset.range n) (F := fun _ => a) (G := fun _ => b)
    (fun _ _ => ha) (fun _ _ => hb) (fun _ _ => h)

/-- A sum `∑_a m_a F_a^p` with `|m_a| ≤ 1` and `|F_a| ≤ δ` is bounded by `δ^p`. -/
theorem sum_mul_pow {α : Type*} [Fintype α] (p : ℕ) {m F : α → PowerSeries P} {δ : ℝ≥0}
    (hm : ∀ a, IsRestrictedSeriesLE w N 1 (m a)) (hF : ∀ a, IsRestrictedSeriesLE w N δ (F a)) :
    IsRestrictedSeriesLE w N (δ ^ p) (∑ a, m a * F a ^ p) :=
  sum _ fun a _ => by simpa only [one_mul] using (hm a).mul ((hF a).pow p)

end IsRestrictedSeriesLE

open IsRestrictedSeriesLE

/-- **A limit of restricted series.** If `(P, w)` is spherically complete, `N` is closed, the
series `f n` are restricted with coefficients in `N` bounded by `1`, and `f (n + 1) - f n` is
bounded by `ε^(n + 1)` with `ε < 1`, then there is a series `F` with `F - f n` bounded by
`ε^(n + 1)`. -/
theorem exists_lim_of_restrictedSeriesLE (hv : IsSphericallyComplete w)
    (hN : IsValuedClosed w (N : Set P)) {ε : ℝ≥0} (hε : ε < 1) {f : ℕ → PowerSeries P}
    (hf : ∀ n, IsRestrictedSeriesLE w N 1 (f n))
    (hd : ∀ n, IsRestrictedSeriesLE w N (ε ^ (n + 1)) (f (n + 1) - f n)) :
    ∃ F, ∀ n, IsRestrictedSeriesLE w N (ε ^ (n + 1)) (F - f n) := by
  have hr : Antitone fun n : ℕ => ε ^ (n + 1) := fun m n hmn =>
    pow_le_pow_of_le_one zero_le hε.le (by omega)
  have hx : ∀ m, ∃ x, ∀ n, w (x - coeff m (f n)) ≤ ε ^ (n + 1) := fun m =>
    hv.exists_forall_of_seq (fun n => coeff m (f n)) _ hr fun n => by
      rw [← map_sub]
      exact ((hd n).1 m).2
  choose x hx using hx
  have ht : Tendsto (fun n : ℕ => ε ^ (n + 1)) atTop (𝓝 0) :=
    (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hε).comp (tendsto_add_atTop_nat 1)
  have hxN : ∀ m, x m ∈ N := fun m => hN (show ∀ δ : ℝ≥0, 0 < δ → ∃ y ∈ (N : Set P),
      w (x m - y) < δ from fun δ hδ => by
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    exact ⟨_, ((hf n).1 m).1, (hx m n).trans_lt hn⟩)
  refine ⟨mk x, fun n => ⟨fun m => ?_, tendsto_zero_of_eventually_le fun δ hδ => ?_⟩⟩
  · rw [map_sub, coeff_mk]
    exact ⟨N.sub_mem (hxN m) ((hf n).1 m).1, hx m n⟩
  obtain ⟨k, hk⟩ := (ht.eventually (Iic_mem_nhds hδ)).exists
  refine (((hf k).sub (hf n)).2.eventually (Iic_mem_nhds hδ)).mono fun m hm => ?_
  have e : coeff m (mk x - f n) = (x m - coeff m (f k)) + coeff m (f k - f n) := by
    rw [map_sub, map_sub, coeff_mk]
    ring
  rw [e]
  exact (w.map_add _ _).trans (max_le ((hx m k).trans hk) hm)

/-- A series bounded by `ε^(n + 1)` for every `n`, with `ε < 1`, is `0`. -/
theorem eq_zero_of_forall_restrictedSeriesLE {ε : ℝ≥0} (hε : ε < 1)
    (h : ∀ n, IsRestrictedSeriesLE w N (ε ^ (n + 1)) f) : f = 0 := by
  ext m
  rw [map_zero]
  refine (Valuation.zero_iff w).1 (eq_zero_of_le_geometric (C := ε) hε fun n => ?_)
  rw [← pow_succ']
  exact ((h n).1 m).2

/-- **A defect that improves to its `p`-th power vanishes.** If the series `E x` for `x ∈ T` are
bounded by `ε < 1`, and a bound `δ` for all of them gives the bound `δ^p`, then they are `0`. -/
theorem eq_zero_of_restrictedSeriesLE_pow {α : Type*} {T : Set α} {E : α → PowerSeries P}
    {ε : ℝ≥0} (hε : ε < 1) {p : ℕ} (hp : 2 ≤ p)
    (h₀ : ∀ x ∈ T, IsRestrictedSeriesLE w N ε (E x))
    (h : ∀ δ : ℝ≥0, (∀ x ∈ T, IsRestrictedSeriesLE w N δ (E x)) →
      ∀ x ∈ T, IsRestrictedSeriesLE w N (δ ^ p) (E x)) {x : α} (hx : x ∈ T) : E x = 0 := by
  have key : ∀ n : ℕ, ∀ x ∈ T, IsRestrictedSeriesLE w N (ε ^ (n + 1)) (E x) := by
    intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih => exact fun x hx => (h _ ih x hx).mono (pow_succ_pow_le hε.le hp n)
  exact eq_zero_of_forall_restrictedSeriesLE hε fun n => key n x hx

end Restricted

section Ball

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {B : Subring P}

theorem ball_sum {α : Type*} (t : Finset α) {a : α → P} (ha : ∀ j ∈ t, a j ∈ B ∧ w (a j) ≤ 1) :
    (∑ j ∈ t, a j) ∈ B ∧ w (∑ j ∈ t, a j) ≤ 1 :=
  ⟨B.sum_mem fun j hj => (ha j hj).1, w.map_sum_le fun j hj => (ha j hj).2⟩

theorem ball_prod {α : Type*} (t : Finset α) {a : α → P} (ha : ∀ j ∈ t, a j ∈ B ∧ w (a j) ≤ 1) :
    (∏ j ∈ t, a j) ∈ B ∧ w (∏ j ∈ t, a j) ≤ 1 :=
  ⟨B.prod_mem fun j hj => (ha j hj).1, by
    rw [map_prod]
    exact Finset.prod_le_one fun j hj => (ha j hj).2⟩

theorem ball_mul {a b : P} (ha : a ∈ B ∧ w a ≤ 1) (hb : b ∈ B ∧ w b ≤ 1) :
    a * b ∈ B ∧ w (a * b) ≤ 1 :=
  ⟨B.mul_mem ha.1 hb.1, by
    rw [map_mul]
    exact mul_le_one' ha.2 hb.2⟩

theorem ball_pow {a : P} (ha : a ∈ B ∧ w a ≤ 1) (n : ℕ) : a ^ n ∈ B ∧ w (a ^ n) ≤ 1 :=
  ⟨B.pow_mem ha.1 n, by
    rw [map_pow]
    exact pow_le_one' ha.2 n⟩

end Ball

section Coeffs

variable {p : ℕ} {P : Type*} [Field P] {w : Valuation P ℝ≥0}
  {B : Subring P} {s : ℕ} {z : Fin s → P}

open Classical in
variable (p B z) in
/-- **The coordinates along a `p`-basis.** Coefficients `c_I ∈ B` with `y = ∑_I z^I c_I^p`, when
they exist, and `0` otherwise. -/
def coeffs (y : P) : (Fin s → Fin p) → P :=
  if h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B) ∧ y = ∑ I, pmon p z I * c I ^ p then h.choose
  else 0

theorem sum_pmon_sub [Fact p.Prime] [CharP P p] (c d : (Fin s → Fin p) → P) :
    ∑ I, pmon p z I * (c I - d I) ^ p =
      ∑ I, pmon p z I * c I ^ p - ∑ I, pmon p z I * d I ^ p := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [sub_pow_char, mul_sub]

theorem sum_pmon_add [Fact p.Prime] [CharP P p] (c d : (Fin s → Fin p) → P) :
    ∑ I, pmon p z I * (c I + d I) ^ p =
      ∑ I, pmon p z I * c I ^ p + ∑ I, pmon p z I * d I ^ p := by
  rw [← Finset.sum_add_distrib]
  simp_rw [add_pow_char, mul_add]

namespace IsOrthonormalPBasisOf

variable (hz : IsOrthonormalPBasisOf w p B z)
include hz

theorem mon_mem (γ : Fin s → ℕ) : mon z γ ∈ B ∧ w (mon z γ) ≤ 1 :=
  ball_prod Finset.univ fun i _ => ball_pow (hz.1 i) _

theorem pmon_mem (I : Fin s → Fin p) : pmon p z I ∈ B ∧ w (pmon p z I) ≤ 1 :=
  hz.mon_mem _

theorem pow_le (c : (Fin s → Fin p) → P) (hc : ∀ I, c I ∈ B) (J : Fin s → Fin p) :
    w (c J) ^ p ≤ w (∑ I, pmon p z I * c I ^ p) :=
  hz.2.2 c hc J

theorem sum_mem {c : (Fin s → Fin p) → P} (hc : ∀ I, c I ∈ B) :
    ∑ I, pmon p z I * c I ^ p ∈ B :=
  B.sum_mem fun I _ => B.mul_mem (hz.pmon_mem I).1 (B.pow_mem (hc I) p)

/-- **The coordinates are unique.** -/
theorem eq_of_sum_eq [hp : Fact p.Prime] [CharP P p] {c d : (Fin s → Fin p) → P} (hc : ∀ I, c I ∈ B)
    (hd : ∀ I, d I ∈ B) (h : ∑ I, pmon p z I * c I ^ p = ∑ I, pmon p z I * d I ^ p) : c = d := by
  funext J
  have k := hz.pow_le (fun I => c I - d I) (fun I => B.sub_mem (hc I) (hd I)) J
  rw [sum_pmon_sub, h, sub_self, map_zero] at k
  exact sub_eq_zero.1 ((Valuation.zero_iff w).1
    ((pow_eq_zero_iff hp.out.ne_zero).1 (le_zero_iff.1 k)))

theorem coeffs_spec {y : P} (hy : y ∈ B) :
    (∀ I, coeffs p B z y I ∈ B) ∧ y = ∑ I, pmon p z I * coeffs p B z y I ^ p := by
  have h : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B) ∧ y = ∑ I, pmon p z I * c I ^ p :=
    hz.2.1 y hy
  rw [coeffs, dite_eq_left h]
  exact h.choose_spec

theorem coeffs_eq [Fact p.Prime] [CharP P p] {y : P} {d : (Fin s → Fin p) → P} (hd : ∀ I, d I ∈ B)
    (hy : y = ∑ I, pmon p z I * d I ^ p) : coeffs p B z y = d := by
  have hyB : y ∈ B := hy ▸ hz.sum_mem hd
  exact hz.eq_of_sum_eq (hz.coeffs_spec hyB).1 hd ((hz.coeffs_spec hyB).2.symm.trans hy)

/-- The coordinates of an element of the unit ball lie in the unit ball. -/
theorem coeffs_mem [hp : Fact p.Prime] {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) (I : Fin s → Fin p) :
    coeffs p B z y I ∈ B ∧ w (coeffs p B z y I) ≤ 1 := by
  obtain ⟨hc, e⟩ := hz.coeffs_spec hy
  refine ⟨hc I, (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 ?_⟩
  exact (hz.pow_le _ hc I).trans (e ▸ hy1)

end IsOrthonormalPBasisOf

variable (p B z) in
/-- **The Teichmüller step** `ψ ↦ (y ↦ ∑_I zs^I ψ(c_I)^p)` for the coordinates `c_I` of `y`. -/
def liftStep (zs : Fin s → PowerSeries P) (ψ : P → PowerSeries P) (y : P) : PowerSeries P :=
  ∑ I, pmon p zs I * ψ (coeffs p B z y I) ^ p

variable (p B z) in
/-- The iterates of the Teichmüller step from `φ₁`. -/
def liftIter (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) : ℕ → P → PowerSeries P
  | 0 => φ₁
  | n + 1 => liftStep p B z zs (liftIter zs φ₁ n)

theorem liftIter_zero (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) :
    liftIter p B z zs φ₁ 0 = φ₁ :=
  rfl

theorem liftIter_succ (zs : Fin s → PowerSeries P) (φ₁ : P → PowerSeries P) (n : ℕ) :
    liftIter p B z zs φ₁ (n + 1) = liftStep p B z zs (liftIter p B z zs φ₁ n) :=
  rfl

variable (p B z) in
/-- **A limit of the iterates** on the unit ball, at the rate `ε^(n + 1)`. -/
def IsLiftLimit (w : Valuation P ℝ≥0) (N : Subfield P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (ε : ℝ≥0) (Φ : P → PowerSeries P) : Prop :=
  ∀ y ∈ B, w y ≤ 1 → ∀ n,
    IsRestrictedSeriesLE w N (ε ^ (n + 1)) (Φ y - liftIter p B z zs φ₁ n y)

end Coeffs

/-- Power series over a field of characteristic `p` have characteristic `p`. -/
theorem charP_powerSeries {P : Type*} [Field P] (p : ℕ) [CharP P p] :
    CharP (PowerSeries P) p :=
  charP_of_injective_ringHom (C : P →+* PowerSeries P).injective p

attribute [local instance] charP_powerSeries

/-- **The hypotheses of `Singularity.Arc.ExistsTeichmullerLift p`**, apart from spherical
completeness. -/
structure LiftData (p : ℕ) {P : Type*} [Field P] (w : Valuation P ℝ≥0) (P₀ N : Subfield P)
    (B : Subring P) {s : ℕ} (z : Fin s → P) (zs : Fin s → PowerSeries P)
    (φ₁ : P → PowerSeries P) (ε : ℝ≥0) : Prop where
  perfect : IsPerfectFullValueGroup w p P₀
  le_B : P₀.toSubring ≤ B
  le_N : B ≤ N.toSubring
  closed : IsValuedClosed w (N : Set P)
  basis : IsOrthonormalPBasisOf w p B z
  lt_one : ε < 1
  phi_ball : ∀ y ∈ B, w y ≤ 1 → IsRestrictedSeriesLE w N 1 (φ₁ y) ∧ w (coeff 0 (φ₁ y) - y) ≤ ε
  phi_hom : ∀ y ∈ B, ∀ y' ∈ B, w y ≤ 1 → w y' ≤ 1 →
    IsRestrictedSeriesLE w N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧
      IsRestrictedSeriesLE w N ε (φ₁ (y * y') - φ₁ y * φ₁ y')
  phi_C : ∀ c ∈ P₀, w c ≤ 1 → IsRestrictedSeriesLE w N ε (φ₁ c - C c)
  zs_spec : ∀ i, IsRestrictedSeriesLE w N 1 (zs i) ∧ coeff 0 (zs i) = z i ∧
    IsRestrictedSeriesLE w N ε (φ₁ (z i) - zs i)

namespace LiftData

open IsRestrictedSeriesLE IsOrthonormalPBasisOf

variable {p : ℕ} {P : Type*} [Field P] {w : Valuation P ℝ≥0}
  {P₀ N : Subfield P} {B : Subring P} {s : ℕ} {z : Fin s → P} {zs : Fin s → PowerSeries P}
  {φ₁ : P → PowerSeries P} {ε : ℝ≥0} (hD : LiftData p w P₀ N B z zs φ₁ ε)
include hD

theorem phi_le {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) : IsRestrictedSeriesLE w N 1 (φ₁ y) :=
  (hD.phi_ball y hy hy1).1

theorem phi_zero : IsRestrictedSeriesLE w N ε (φ₁ 0) := by
  simpa using hD.phi_C 0 P₀.zero_mem (by simp)

theorem phi_one : IsRestrictedSeriesLE w N ε (φ₁ 1 - 1) := by
  simpa using hD.phi_C 1 P₀.one_mem (by simp)

/-- `φ₁` is additive on finite sums of the unit ball, up to `ε`. -/
theorem phi_sum {α : Type*} (t : Finset α) {a : α → P} (ha : ∀ j ∈ t, a j ∈ B ∧ w (a j) ≤ 1) :
    IsRestrictedSeriesLE w N ε (φ₁ (∑ j ∈ t, a j) - ∑ j ∈ t, φ₁ (a j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hD.phi_zero
  | insert j t hj ih =>
    have hj' := ha j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, a i ∈ B ∧ w (a i) ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS := ball_sum t ht
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have e : φ₁ (a j + ∑ i ∈ t, a i) - (φ₁ (a j) + ∑ i ∈ t, φ₁ (a i)) =
        (φ₁ (a j + ∑ i ∈ t, a i) - φ₁ (a j) - φ₁ (∑ i ∈ t, a i)) +
          (φ₁ (∑ i ∈ t, a i) - ∑ i ∈ t, φ₁ (a i)) := by ring
    rw [e]
    exact (hD.phi_hom _ hj'.1 _ hS.1 hj'.2 hS.2).1.add (ih ht)

/-- `φ₁` is multiplicative on finite products of the unit ball, up to `ε`. -/
theorem phi_prod {α : Type*} (t : Finset α) {a : α → P} (ha : ∀ j ∈ t, a j ∈ B ∧ w (a j) ≤ 1) :
    IsRestrictedSeriesLE w N ε (φ₁ (∏ j ∈ t, a j) - ∏ j ∈ t, φ₁ (a j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hD.phi_one
  | insert j t hj ih =>
    have hj' := ha j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, a i ∈ B ∧ w (a i) ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS := ball_prod t ht
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : φ₁ (a j * ∏ i ∈ t, a i) - φ₁ (a j) * ∏ i ∈ t, φ₁ (a i) =
        (φ₁ (a j * ∏ i ∈ t, a i) - φ₁ (a j) * φ₁ (∏ i ∈ t, a i)) +
          φ₁ (a j) * (φ₁ (∏ i ∈ t, a i) - ∏ i ∈ t, φ₁ (a i)) := by ring
    have k : IsRestrictedSeriesLE w N ε
        (φ₁ (a j) * (φ₁ (∏ i ∈ t, a i) - ∏ i ∈ t, φ₁ (a i))) := by
      simpa using (hD.phi_le hj'.1 hj'.2).mul (ih ht)
    rw [e]
    exact (hD.phi_hom _ hj'.1 _ hS.1 hj'.2 hS.2).2.add k

theorem phi_pow {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) (n : ℕ) :
    IsRestrictedSeriesLE w N ε (φ₁ (y ^ n) - φ₁ y ^ n) := by
  simpa using hD.phi_prod (Finset.range n) (a := fun _ => y) fun _ _ => ⟨hy, hy1⟩

theorem zs_le (i : Fin s) : IsRestrictedSeriesLE w N 1 (zs i) :=
  (hD.zs_spec i).1

theorem mon_zs_le (γ : Fin s → ℕ) : IsRestrictedSeriesLE w N 1 (mon zs γ) :=
  prod _ fun i _ => (hD.zs_le i).pow_one_le _

theorem pmon_zs_le (I : Fin s → Fin p) : IsRestrictedSeriesLE w N 1 (pmon p zs I) :=
  hD.mon_zs_le _

/-- `φ₁(z^γ)` is within `ε` of `zs^γ`. -/
theorem phi_mon (γ : Fin s → ℕ) : IsRestrictedSeriesLE w N ε (φ₁ (mon z γ) - mon zs γ) := by
  have hb := hD.basis
  have h₁ := hD.phi_prod Finset.univ (a := fun i => z i ^ γ i) fun i _ => ball_pow (hb.1 i) _
  have h₂ : IsRestrictedSeriesLE w N ε (∏ i, φ₁ (z i ^ γ i) - ∏ i, zs i ^ γ i) := by
    refine prod_sub_prod _ (fun i _ => hD.phi_le (ball_pow (hb.1 i) _).1 (ball_pow (hb.1 i) _).2)
      (fun i _ => (hD.zs_le i).pow_one_le _) fun i _ => ?_
    have e : φ₁ (z i ^ γ i) - zs i ^ γ i =
        (φ₁ (z i ^ γ i) - φ₁ (z i) ^ γ i) + (φ₁ (z i) ^ γ i - zs i ^ γ i) := by ring
    rw [e]
    exact (hD.phi_pow (hb.1 i).1 (hb.1 i).2 _).add
      (pow_sub_pow (hD.phi_le (hb.1 i).1 (hb.1 i).2) (hD.zs_le i) (hD.zs_spec i).2.2 _)
  have e : φ₁ (mon z γ) - mon zs γ = (φ₁ (∏ i, z i ^ γ i) - ∏ i, φ₁ (z i ^ γ i)) +
      (∏ i, φ₁ (z i ^ γ i) - ∏ i, zs i ^ γ i) := by
    simp only [mon]
    ring
  rw [e]
  exact h₁.add h₂

variable [hp : Fact p.Prime]

/-- The step maps a function of norm at most `1` on the unit ball to one. -/
theorem liftStep_le {ψ : P → PowerSeries P}
    (h : ∀ x ∈ B, w x ≤ 1 → IsRestrictedSeriesLE w N 1 (ψ x)) {y : P} (hy : y ∈ B)
    (hy1 : w y ≤ 1) : IsRestrictedSeriesLE w N 1 (liftStep p B z zs ψ y) := by
  have k := sum_mul_pow p (m := pmon p zs) (F := fun I => ψ (coeffs p B z y I)) hD.pmon_zs_le
    fun I => h _ (hD.basis.coeffs_mem hy hy1 I).1 (hD.basis.coeffs_mem hy hy1 I).2
  rw [one_pow] at k
  exact k

/-- **The step contracts**: a difference bounded by `δ` on the unit ball gives one bounded by
`δ^p`, since `(a - b)^p = a^p - b^p`. -/
theorem liftStep_sub [CharP P p] {ψ ψ' : P → PowerSeries P} {δ : ℝ≥0}
    (h : ∀ x ∈ B, w x ≤ 1 → IsRestrictedSeriesLE w N δ (ψ x - ψ' x)) {y : P} (hy : y ∈ B)
    (hy1 : w y ≤ 1) :
    IsRestrictedSeriesLE w N (δ ^ p) (liftStep p B z zs ψ y - liftStep p B z zs ψ' y) := by
  have e : liftStep p B z zs ψ y - liftStep p B z zs ψ' y =
      ∑ I, pmon p zs I * (ψ (coeffs p B z y I) - ψ' (coeffs p B z y I)) ^ p := by
    simp only [liftStep, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact sum_mul_pow p hD.pmon_zs_le fun I =>
    h _ (hD.basis.coeffs_mem hy hy1 I).1 (hD.basis.coeffs_mem hy hy1 I).2

/-- **The step moves `φ₁` by at most `ε`** on the unit ball. -/
theorem liftStep_sub_self {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) :
    IsRestrictedSeriesLE w N ε (liftStep p B z zs φ₁ y - φ₁ y) := by
  have hb := hD.basis
  have key : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B ∧ w (c I) ≤ 1) →
      y = ∑ I, pmon p z I * c I ^ p →
      IsRestrictedSeriesLE w N ε (∑ I, pmon p zs I * φ₁ (c I) ^ p - φ₁ y) := by
    intro c hc hrepr
    subst hrepr
    have ht : ∀ I ∈ Finset.univ, pmon p z I * c I ^ p ∈ B ∧ w (pmon p z I * c I ^ p) ≤ 1 :=
      fun I _ => ball_mul (hb.pmon_mem I) (ball_pow (hc I) p)
    have e : ∑ I, pmon p zs I * φ₁ (c I) ^ p - φ₁ (∑ I, pmon p z I * c I ^ p) =
        ∑ I, (pmon p zs I * φ₁ (c I) ^ p - φ₁ (pmon p z I * c I ^ p)) +
          -(φ₁ (∑ I, pmon p z I * c I ^ p) - ∑ I, φ₁ (pmon p z I * c I ^ p)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [e]
    refine (sum _ fun I _ => ?_).add (hD.phi_sum Finset.univ ht).neg
    have e' : pmon p zs I * φ₁ (c I) ^ p - φ₁ (pmon p z I * c I ^ p) =
        -((φ₁ (pmon p z I * c I ^ p) - φ₁ (pmon p z I) * φ₁ (c I ^ p)) +
          (φ₁ (pmon p z I) * φ₁ (c I ^ p) - pmon p zs I * φ₁ (c I) ^ p)) := by ring
    rw [e']
    have hm := hb.pmon_mem I
    have hcp := ball_pow (hc I) p
    exact ((hD.phi_hom _ hm.1 _ hcp.1 hm.2 hcp.2).2.add (mul_sub_mul (hD.phi_le hm.1 hm.2)
      ((hD.phi_le (hc I).1 (hc I).2).pow_one_le p) (hD.phi_mon _)
      (hD.phi_pow (hc I).1 (hc I).2 p))).neg
  exact key _ (hb.coeffs_mem hy hy1) (hb.coeffs_spec hy).2

theorem liftIter_le (n : ℕ) {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) :
    IsRestrictedSeriesLE w N 1 (liftIter p B z zs φ₁ n y) := by
  induction n generalizing y with
  | zero => exact hD.phi_le hy hy1
  | succ n ih => exact hD.liftStep_le (fun x hx hx1 => ih hx hx1) hy hy1

/-- **The iterates form a Cauchy sequence**: `|φ_(n + 1) - φ_n| ≤ ε^(n + 1)` on the unit ball. -/
theorem liftIter_succ_sub [CharP P p] (n : ℕ) {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) :
    IsRestrictedSeriesLE w N (ε ^ (n + 1))
      (liftIter p B z zs φ₁ (n + 1) y - liftIter p B z zs φ₁ n y) := by
  induction n generalizing y with
  | zero =>
    rw [zero_add, pow_one]
    exact hD.liftStep_sub_self hy hy1
  | succ n ih =>
    exact (hD.liftStep_sub (fun x hx hx1 => ih hx hx1) hy hy1).mono
      (pow_succ_pow_le hD.lt_one.le hp.out.two_le n)

/-- **The iterates converge** in a spherically complete field. -/
theorem exists_isLiftLimit [CharP P p] (hv : IsSphericallyComplete w) :
    ∃ Φ, IsLiftLimit p B z w N zs φ₁ ε Φ := by
  have h : ∀ y, ∃ F : PowerSeries P, y ∈ B → w y ≤ 1 → ∀ n,
      IsRestrictedSeriesLE w N (ε ^ (n + 1)) (F - liftIter p B z zs φ₁ n y) := by
    intro y
    by_cases hy : y ∈ B ∧ w y ≤ 1
    · obtain ⟨F, hF⟩ := exists_lim_of_restrictedSeriesLE hv hD.closed hD.lt_one
        (fun n => hD.liftIter_le n hy.1 hy.2) fun n => hD.liftIter_succ_sub n hy.1 hy.2
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hy⟩
  choose Φ hΦ using h
  exact ⟨Φ, hΦ⟩

section Limit

variable {Φ : P → PowerSeries P} (hΦ : IsLiftLimit p B z w N zs φ₁ ε Φ)
include hΦ

omit hp hD in
theorem limit_sub {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) :
    IsRestrictedSeriesLE w N ε (Φ y - φ₁ y) := by
  have h := hΦ y hy hy1 0
  rwa [liftIter_zero, zero_add, pow_one] at h

omit hp in
theorem limit_le {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) : IsRestrictedSeriesLE w N 1 (Φ y) := by
  have e : Φ y = (Φ y - φ₁ y) + φ₁ y := by ring
  rw [e]
  exact ((limit_sub hΦ hy hy1).mono hD.lt_one.le).add (hD.phi_le hy hy1)

variable [CharP P p]

/-- **The limit is a fixed point of the step.** -/
theorem limit_fix {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) : liftStep p B z zs Φ y = Φ y := by
  refine sub_eq_zero.1
    (eq_zero_of_forall_restrictedSeriesLE (w := w) (N := N) hD.lt_one fun n => ?_)
  have e : liftStep p B z zs Φ y - Φ y =
      (liftStep p B z zs Φ y - liftStep p B z zs (liftIter p B z zs φ₁ n) y) +
        -(Φ y - liftIter p B z zs φ₁ (n + 1) y) := by
    rw [liftIter_succ]
    ring
  have hε := hD.lt_one.le
  have hle : ε ^ (n + 1 + 1) ≤ ε ^ (n + 1) := pow_le_pow_of_le_one zero_le hε (by omega)
  rw [e]
  exact (((hD.liftStep_sub (fun x hx hx1 => hΦ x hx hx1 n) hy hy1).mono
    (pow_succ_pow_le hε hp.out.two_le n)).mono hle).add ((hΦ y hy hy1 (n + 1)).neg.mono hle)

/-- **The limit along any coordinates**: `Φ(∑_I z^I d_I^p) = ∑_I zs^I Φ(d_I)^p` on the unit ball.
-/
theorem limit_repr {y : P} {d : (Fin s → Fin p) → P} (hd : ∀ I, d I ∈ B)
    (hy : y = ∑ I, pmon p z I * d I ^ p) (hy1 : w y ≤ 1) :
    Φ y = ∑ I, pmon p zs I * Φ (d I) ^ p := by
  have hyB : y ∈ B := hy ▸ hD.basis.sum_mem hd
  rw [← hD.limit_fix hΦ hyB hy1, liftStep, hD.basis.coeffs_eq hd hy]

end Limit

end LiftData

section Digits

variable {p : ℕ} {s : ℕ}

/-- The digits `modP (I + J)` of the sum of two exponents. -/
def sumDigits [Fact p.Prime] (q : (Fin s → Fin p) × (Fin s → Fin p)) : Fin s → Fin p :=
  modP (pexp q.1 + pexp q.2)

/-- The carries `divP (I + J)` of the sum of two exponents. -/
def sumCarries (q : (Fin s → Fin p) × (Fin s → Fin p)) : Fin s → ℕ :=
  divP p (pexp q.1 + pexp q.2)

theorem sumCarries_lt [Fact p.Prime] (q : (Fin s → Fin p) × (Fin s → Fin p)) (i : Fin s) :
    sumCarries q i < p :=
  TeichmullerSection.divP_pexp_add_lt q.1 q.2 i

/-- **A product of two expansions** `(∑_I ζ^I a_I^p)(∑_J ζ^J b_J^p)` is
`∑_(I, J) ζ^K (ζ^C a_I b_J)^p` with the digits `K` and the carries `C` of `I + J`. -/
theorem sum_mul_sum_pmon [Fact p.Prime] {R : Type*} [CommRing R] (ζ : Fin s → R)
    (a b : (Fin s → Fin p) → R) :
    (∑ I, pmon p ζ I * a I ^ p) * (∑ J, pmon p ζ J * b J ^ p) =
      ∑ q, pmon p ζ (sumDigits q) * (mon ζ (sumCarries q) * (a q.1 * b q.2)) ^ p := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  simp only [sumDigits, sumCarries, mul_pow]
  linear_combination (a I ^ p * b J ^ p) * TeichmullerSection.pmon_mul_pmon ζ I J

end Digits

open Classical in
/-- **The scaled limit** `y ↦ C t Φ(t⁻¹ y)` for a nonzero `t ∈ P₀` with `|y| ≤ |t|`, and `0` when
there is no such `t`. -/
def scaledLimit {P : Type*} [Field P] (w : Valuation P ℝ≥0) (P₀ : Subfield P)
    (Φ : P → PowerSeries P) (y : P) : PowerSeries P :=
  if h : ∃ t ∈ P₀, t ≠ 0 ∧ w y ≤ w t then C h.choose * Φ (h.choose⁻¹ * y) else 0

namespace LiftData

open IsRestrictedSeriesLE IsOrthonormalPBasisOf

variable {p : ℕ} {P : Type*} [Field P] {w : Valuation P ℝ≥0}
  {P₀ N : Subfield P} {B : Subring P} {s : ℕ} {z : Fin s → P} {zs : Fin s → PowerSeries P}
  {φ₁ : P → PowerSeries P} {ε : ℝ≥0} (hD : LiftData p w P₀ N B z zs φ₁ ε)
include hD

theorem constantCoeff_pmon_zs (I : Fin s → Fin p) : constantCoeff (pmon p zs I) = pmon p z I := by
  simp only [pmon, mon, map_prod, map_pow, ← coeff_zero_eq_constantCoeff_apply,
    fun i => (hD.zs_spec i).2.1]

/-- There is a nonzero `t ∈ P₀` with `|t| ≥ max(r, 1)`. -/
theorem exists_scale (r : ℝ≥0) : ∃ t ∈ P₀, t ≠ 0 ∧ r ≤ w t := by
  obtain ⟨t, ht, e⟩ := hD.perfect.2 (max r 1)
  refine ⟨t, ht, fun h => ?_, e ▸ le_max_left _ _⟩
  rw [h, map_zero] at e
  exact absurd (e ▸ le_max_right r 1 : (1 : ℝ≥0) ≤ 0) (by simp)

theorem scale_mem {t y : P} (ht : t ∈ P₀) (ht0 : t ≠ 0) (hy : y ∈ B) (hyt : w y ≤ w t) :
    t⁻¹ * y ∈ B ∧ w (t⁻¹ * y) ≤ 1 :=
  ⟨B.mul_mem (hD.le_B (P₀.inv_mem ht)) hy, by
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ht0))).2 hyt⟩

variable [hp : Fact p.Prime] [CharP P p] {Φ : P → PowerSeries P}
  (hΦ : IsLiftLimit p B z w N zs φ₁ ε Φ)
include hΦ

/-- **The limit is additive** on the unit ball: the defect at `(y, y')` is
`∑_I zs^I D(c_I, c'_I)^p` for the coordinates `c` and `c'` of `y` and `y'`. -/
theorem limit_add {y y' : P} (hy : y ∈ B) (hy' : y' ∈ B) (hy1 : w y ≤ 1) (hy1' : w y' ≤ 1) :
    Φ (y + y') = Φ y + Φ y' := by
  have hb := hD.basis
  have key := eq_zero_of_restrictedSeriesLE_pow (w := w) (N := N)
    (T := {x : P × P | (x.1 ∈ B ∧ w x.1 ≤ 1) ∧ x.2 ∈ B ∧ w x.2 ≤ 1})
    (E := fun x => Φ (x.1 + x.2) - Φ x.1 - Φ x.2) hD.lt_one hp.out.two_le ?_ ?_
    (x := (y, y')) ⟨⟨hy, hy1⟩, hy', hy1'⟩
  · rw [sub_sub, sub_eq_zero] at key
    exact key
  · rintro ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
    have h₁₂ : x₁ + x₂ ∈ B ∧ w (x₁ + x₂) ≤ 1 :=
      ⟨B.add_mem h₁.1 h₂.1, (w.map_add _ _).trans (max_le h₁.2 h₂.2)⟩
    have e : Φ (x₁ + x₂) - Φ x₁ - Φ x₂ = (Φ (x₁ + x₂) - φ₁ (x₁ + x₂)) - (Φ x₁ - φ₁ x₁) -
        (Φ x₂ - φ₁ x₂) + (φ₁ (x₁ + x₂) - φ₁ x₁ - φ₁ x₂) := by ring
    dsimp only
    rw [e]
    exact (((limit_sub hΦ h₁₂.1 h₁₂.2).sub (limit_sub hΦ h₁.1 h₁.2)).sub
      (limit_sub hΦ h₂.1 h₂.2)).add (hD.phi_hom _ h₁.1 _ h₂.1 h₁.2 h₂.2).1
  · rintro δ hδ ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
    have ha := hb.coeffs_mem h₁.1 h₁.2
    have hb' := hb.coeffs_mem h₂.1 h₂.2
    have ea := (hb.coeffs_spec h₁.1).2
    have eb := (hb.coeffs_spec h₂.1).2
    generalize coeffs p B z x₁ = a at ha ea
    generalize coeffs p B z x₂ = b at hb' eb
    have hab : ∀ I, a I + b I ∈ B := fun I => B.add_mem (ha I).1 (hb' I).1
    have eab : x₁ + x₂ = ∑ I, pmon p z I * (a I + b I) ^ p := by rw [sum_pmon_add, ← ea, ← eb]
    have h₁₂ : w (x₁ + x₂) ≤ 1 := (w.map_add _ _).trans (max_le h₁.2 h₂.2)
    dsimp only
    rw [hD.limit_repr hΦ hab eab h₁₂, hD.limit_repr hΦ (fun I => (ha I).1) ea h₁.2,
      hD.limit_repr hΦ (fun I => (hb' I).1) eb h₂.2, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    have e : ∀ I, pmon p zs I * Φ (a I + b I) ^ p - pmon p zs I * Φ (a I) ^ p -
        pmon p zs I * Φ (b I) ^ p = pmon p zs I * (Φ (a I + b I) - Φ (a I) - Φ (b I)) ^ p :=
      fun I => by rw [sub_pow_char, sub_pow_char]; ring
    simp only [e]
    exact sum_mul_pow p hD.pmon_zs_le fun I => hδ (a I, b I) ⟨ha I, hb' I⟩

theorem limit_zero : Φ 0 = 0 := by
  have h := hD.limit_add hΦ B.zero_mem B.zero_mem (by simp) (by simp)
  rw [add_zero] at h
  linear_combination -h

theorem limit_sum {α : Type*} (t : Finset α) {a : α → P}
    (ha : ∀ j ∈ t, a j ∈ B ∧ w (a j) ≤ 1) : Φ (∑ j ∈ t, a j) = ∑ j ∈ t, Φ (a j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hD.limit_zero hΦ
  | insert j t hj ih =>
    have hj' := ha j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, a i ∈ B ∧ w (a i) ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS := ball_sum t ht
    rw [Finset.sum_insert hj, Finset.sum_insert hj, hD.limit_add hΦ hj'.1 hS.1 hj'.2 hS.2, ih ht]

/-- `Φ(z^K t^p) = zs^K Φ(t)^p` on the unit ball. -/
theorem limit_single {t : P} (ht : t ∈ B) (ht1 : w t ≤ 1) (K : Fin s → Fin p) :
    Φ (pmon p z K * t ^ p) = pmon p zs K * Φ t ^ p := by
  have hb := hD.basis
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hd : ∀ I, (if I = K then t else 0) ∈ B := fun I => by
    split_ifs
    · exact ht
    · exact B.zero_mem
  have hrepr : pmon p z K * t ^ p = ∑ I, pmon p z I * (if I = K then t else 0) ^ p := by
    rw [Fintype.sum_eq_single K fun I hI => by simp [hI, zero_pow hp0], ite_eq_left rfl]
  rw [hD.limit_repr hΦ hd hrepr (ball_mul (hb.pmon_mem K) (ball_pow ⟨ht, ht1⟩ p)).2,
    Fintype.sum_eq_single K fun I hI => by simp [hI, hD.limit_zero hΦ, zero_pow hp0],
    ite_eq_left rfl]

/-- `Φ(1) = 1`: since `Φ(1) = Φ(1)^p`, the defect `Φ(1) - 1` is its own `p`-th power. -/
theorem limit_one : Φ 1 = 1 := by
  have h₁ : Φ 1 = Φ 1 ^ p := by
    have h := hD.limit_single hΦ B.one_mem (by simp) (modP 0)
    simpa only [pmon_modP_zero, one_pow, one_mul] using h
  refine sub_eq_zero.1 (eq_zero_of_restrictedSeriesLE_pow (w := w) (N := N) (T := Set.univ)
    (E := fun _ : Unit => Φ 1 - 1) hD.lt_one hp.out.two_le (fun _ _ => ?_)
    (fun δ hδ _ _ => ?_) (Set.mem_univ ()))
  · have e : Φ 1 - 1 = (Φ 1 - φ₁ 1) + (φ₁ 1 - 1) := by ring
    rw [e]
    exact (limit_sub hΦ B.one_mem (by simp)).add hD.phi_one
  · have e : Φ 1 - 1 = (Φ 1 - 1) ^ p := by rw [sub_pow_char, one_pow, ← h₁]
    rw [e]
    exact (hδ () trivial).pow p

theorem limit_pmon (K : Fin s → Fin p) : Φ (pmon p z K) = pmon p zs K := by
  have h := hD.limit_single hΦ B.one_mem (by simp) K
  rwa [one_pow, mul_one, hD.limit_one hΦ, one_pow, mul_one] at h

theorem limit_mon {γ : Fin s → ℕ} (hγ : ∀ i, γ i < p) : Φ (mon z γ) = mon zs γ := by
  rw [TeichmullerSection.mon_eq_pmon_modP z hγ, TeichmullerSection.mon_eq_pmon_modP zs hγ,
    hD.limit_pmon hΦ]

/-- **The limit is multiplicative** on the unit ball. With the coordinates `a` and `b` of `y`
and `y'`, the defect `E(y, y')` is `∑_(I, J) zs^K (E(z^C, a_I b_J) + zs^C E(a_I, b_J))^p` for the
digits `K` and carries `C` of `I + J`. -/
theorem limit_mul {y y' : P} (hy : y ∈ B) (hy' : y' ∈ B) (hy1 : w y ≤ 1) (hy1' : w y' ≤ 1) :
    Φ (y * y') = Φ y * Φ y' := by
  have hb := hD.basis
  have key := eq_zero_of_restrictedSeriesLE_pow (w := w) (N := N)
    (T := {x : P × P | (x.1 ∈ B ∧ w x.1 ≤ 1) ∧ x.2 ∈ B ∧ w x.2 ≤ 1})
    (E := fun x => Φ (x.1 * x.2) - Φ x.1 * Φ x.2) hD.lt_one hp.out.two_le ?_ ?_
    (x := (y, y')) ⟨⟨hy, hy1⟩, hy', hy1'⟩
  · exact sub_eq_zero.1 key
  · rintro ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
    have h₁₂ := ball_mul h₁ h₂
    have e : Φ (x₁ * x₂) - Φ x₁ * Φ x₂ = (Φ (x₁ * x₂) - φ₁ (x₁ * x₂)) +
        (φ₁ (x₁ * x₂) - φ₁ x₁ * φ₁ x₂) + (φ₁ x₁ * φ₁ x₂ - Φ x₁ * Φ x₂) := by ring
    have k : IsRestrictedSeriesLE w N ε (φ₁ x₁ * φ₁ x₂ - Φ x₁ * Φ x₂) :=
      mul_sub_mul (hD.phi_le h₁.1 h₁.2) (hD.limit_le hΦ h₂.1 h₂.2)
        (by simpa using (limit_sub hΦ h₁.1 h₁.2).neg)
        (by simpa using (limit_sub hΦ h₂.1 h₂.2).neg)
    dsimp only
    rw [e]
    exact ((limit_sub hΦ h₁₂.1 h₁₂.2).add (hD.phi_hom _ h₁.1 _ h₂.1 h₁.2 h₂.2).2).add k
  · rintro δ hδ ⟨x₁, x₂⟩ ⟨h₁, h₂⟩
    have ha := hb.coeffs_mem h₁.1 h₁.2
    have hb' := hb.coeffs_mem h₂.1 h₂.2
    have ea : x₁ = ∑ I, pmon p z I * coeffs p B z x₁ I ^ p := (hb.coeffs_spec h₁.1).2
    have eb : x₂ = ∑ I, pmon p z I * coeffs p B z x₂ I ^ p := (hb.coeffs_spec h₂.1).2
    generalize coeffs p B z x₁ = a at ha ea
    generalize coeffs p B z x₂ = b at hb' eb
    have hab : ∀ q : (Fin s → Fin p) × (Fin s → Fin p),
        mon z (sumCarries q) * (a q.1 * b q.2) ∈ B ∧
          w (mon z (sumCarries q) * (a q.1 * b q.2)) ≤ 1 :=
      fun q => ball_mul (hb.mon_mem _) (ball_mul (ha q.1) (hb' q.2))
    have e₁₂ : x₁ * x₂ =
        ∑ q, pmon p z (sumDigits q) * (mon z (sumCarries q) * (a q.1 * b q.2)) ^ p := by
      rw [ea, eb, sum_mul_sum_pmon]
    have hE : Φ (x₁ * x₂) - Φ x₁ * Φ x₂ = ∑ q, pmon p zs (sumDigits q) *
        (Φ (mon z (sumCarries q) * (a q.1 * b q.2)) -
          mon zs (sumCarries q) * (Φ (a q.1) * Φ (b q.2))) ^ p := by
      rw [e₁₂, hD.limit_sum hΦ _ fun q _ => ball_mul (hb.pmon_mem _) (ball_pow (hab q) p),
        hD.limit_repr hΦ (fun I => (ha I).1) ea h₁.2,
        hD.limit_repr hΦ (fun I => (hb' I).1) eb h₂.2, sum_mul_sum_pmon zs,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hD.limit_single hΦ (hab q).1 (hab q).2, sub_pow_char, mul_sub]
    dsimp only
    rw [hE]
    refine sum_mul_pow p (fun q => hD.pmon_zs_le _) fun q => ?_
    have e : Φ (mon z (sumCarries q) * (a q.1 * b q.2)) -
        mon zs (sumCarries q) * (Φ (a q.1) * Φ (b q.2)) =
        (Φ (mon z (sumCarries q) * (a q.1 * b q.2)) -
          Φ (mon z (sumCarries q)) * Φ (a q.1 * b q.2)) +
          mon zs (sumCarries q) * (Φ (a q.1 * b q.2) - Φ (a q.1) * Φ (b q.2)) := by
      rw [hD.limit_mon hΦ (sumCarries_lt q)]
      ring
    rw [e]
    have k : IsRestrictedSeriesLE w N δ
        (mon zs (sumCarries q) * (Φ (a q.1 * b q.2) - Φ (a q.1) * Φ (b q.2))) := by
      simpa using (hD.mon_zs_le _).mul (hδ (a q.1, b q.2) ⟨ha _, hb' _⟩)
    exact (hδ (mon z (sumCarries q), a q.1 * b q.2) ⟨hb.mon_mem _, ball_mul (ha _) (hb' _)⟩).add k

/-- **The constant term of the limit** is the identity on the unit ball: the defect
`d(y) = Φ(y)_0 - y` is `∑_I z^I d(c_I)^p`. -/
theorem limit_coeff_zero {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) : coeff 0 (Φ y) = y := by
  have hb := hD.basis
  have key := eq_zero_of_restrictedSeriesLE_pow (w := w) (N := N) (T := {x : P | x ∈ B ∧ w x ≤ 1})
    (E := fun x => C (coeff 0 (Φ x) - x)) hD.lt_one hp.out.two_le ?_ ?_ (x := y) ⟨hy, hy1⟩
  · simpa [sub_eq_zero] using congrArg (coeff 0) key
  · rintro x ⟨hx, hx1⟩
    have e : coeff 0 (Φ x) - x = coeff 0 (Φ x - φ₁ x) + (coeff 0 (φ₁ x) - x) := by
      rw [map_sub]
      ring
    have k := limit_sub hΦ hx hx1
    refine C_mem ?_ ?_
    · rw [e]
      exact N.add_mem ((k.1 0).1) (N.sub_mem ((hD.phi_le hx hx1).1 0).1 (hD.le_N hx))
    · rw [e]
      exact (w.map_add _ _).trans (max_le (k.1 0).2 (hD.phi_ball x hx hx1).2)
  · rintro δ hδ x ⟨hx, hx1⟩
    have hc := hb.coeffs_mem hx hx1
    have ec := (hb.coeffs_spec hx).2
    generalize coeffs p B z x = c at hc ec
    have hΦx := hD.limit_repr hΦ (fun I => (hc I).1) ec hx1
    have e₁ : coeff 0 (Φ x) - x = ∑ I, pmon p z I * (coeff 0 (Φ (c I)) - c I) ^ p := by
      rw [sum_pmon_sub, ← ec, hΦx, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hD.constantCoeff_pmon_zs,
        ← coeff_zero_eq_constantCoeff_apply]
    have e₂ : C (coeff 0 (Φ x) - x) =
        ∑ I, C (pmon p z I) * C (coeff 0 (Φ (c I)) - c I) ^ p := by
      rw [e₁, map_sum]
      simp only [map_mul, map_pow]
    rw [e₂]
    exact sum_mul_pow p (fun I => C_mem (hD.le_N (hb.pmon_mem I).1) (hb.pmon_mem I).2)
      fun I => hδ (c I) (hc I)

/-- **The limit is constant on the perfect field** `P₀`: for `t ∈ P₀` with a `p`-th root `t'`,
`Φ(t) - t = (Φ(t') - t')^p`. -/
theorem limit_eq_C {t : P} (ht : t ∈ P₀) (ht1 : w t ≤ 1) : Φ t = C t := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have key := eq_zero_of_restrictedSeriesLE_pow (w := w) (N := N)
    (T := {x : P | x ∈ P₀ ∧ w x ≤ 1})
    (E := fun x => Φ x - C x) hD.lt_one hp.out.two_le ?_ ?_ (x := t) ⟨ht, ht1⟩
  · exact sub_eq_zero.1 key
  · rintro x ⟨hx, hx1⟩
    have e : Φ x - C x = (Φ x - φ₁ x) + (φ₁ x - C x) := by ring
    rw [e]
    exact (limit_sub hΦ (hD.le_B hx) hx1).add (hD.phi_C x hx hx1)
  · rintro δ hδ x ⟨hx, hx1⟩
    obtain ⟨x', hx', rfl⟩ := hD.perfect.1 x hx
    have hx1' : w x' ≤ 1 := by
      rw [map_pow] at hx1
      exact (pow_le_one_iff_of_nonneg zero_le hp0).1 hx1
    have h := hD.limit_single hΦ (hD.le_B hx') hx1' (modP 0)
    simp only [pmon_modP_zero, one_mul] at h
    have e : Φ (x' ^ p) - C (x' ^ p) = (Φ x' - C x') ^ p := by
      rw [h, sub_pow_char, map_pow]
    rw [e]
    exact (hδ x' ⟨hx', hx1'⟩).pow p

/-- The scaling `C t Φ(t⁻¹ y)` does not depend on `t`. -/
theorem C_mul_limit_eq {t t' y : P} (ht : t ∈ P₀) (ht0 : t ≠ 0) (ht' : t' ∈ P₀) (ht0' : t' ≠ 0)
    (hy : y ∈ B) (hyt : w y ≤ w t) (hyt' : w y ≤ w t') :
    C t * Φ (t⁻¹ * y) = C t' * Φ (t'⁻¹ * y) := by
  wlog h : w t' ≤ w t generalizing t t'
  · exact (this ht' ht0' ht ht0 hyt' hyt (le_of_not_ge h)).symm
  have hu : t⁻¹ * t' ∈ P₀ := P₀.mul_mem (P₀.inv_mem ht) ht'
  have hu1 : w (t⁻¹ * t') ≤ 1 := (hD.scale_mem ht ht0 (hD.le_B ht') h).2
  have hs := hD.scale_mem ht' ht0' hy hyt'
  have e : t⁻¹ * y = (t⁻¹ * t') * (t'⁻¹ * y) := by field_simp
  rw [e, hD.limit_mul hΦ (hD.le_B hu) hs.1 hu1 hs.2, hD.limit_eq_C hΦ hu hu1, ← mul_assoc,
    ← map_mul]
  congr 2
  field_simp

theorem scaledLimit_eq {t y : P} (ht : t ∈ P₀) (ht0 : t ≠ 0) (hy : y ∈ B) (hyt : w y ≤ w t) :
    scaledLimit w P₀ Φ y = C t * Φ (t⁻¹ * y) := by
  have h : ∃ t ∈ P₀, t ≠ 0 ∧ w y ≤ w t := ⟨t, ht, ht0, hyt⟩
  rw [scaledLimit, dite_eq_left h]
  exact hD.C_mul_limit_eq hΦ h.choose_spec.1 h.choose_spec.2.1 ht ht0 hy h.choose_spec.2.2 hyt

/-- The scaled limit agrees with the limit on the unit ball. -/
theorem scaledLimit_of_le_one {y : P} (hy : y ∈ B) (hy1 : w y ≤ 1) :
    scaledLimit w P₀ Φ y = Φ y := by
  rw [hD.scaledLimit_eq hΦ P₀.one_mem one_ne_zero hy (by rwa [map_one]), map_one, inv_one,
    one_mul, one_mul]

theorem scaledLimit_zero : scaledLimit w P₀ Φ 0 = 0 := by
  rw [hD.scaledLimit_of_le_one hΦ B.zero_mem (by simp), hD.limit_zero hΦ]

theorem scaledLimit_one : scaledLimit w P₀ Φ 1 = 1 := by
  rw [hD.scaledLimit_of_le_one hΦ B.one_mem (by simp), hD.limit_one hΦ]

theorem scaledLimit_add {y y' : P} (hy : y ∈ B) (hy' : y' ∈ B) :
    scaledLimit w P₀ Φ (y + y') = scaledLimit w P₀ Φ y + scaledLimit w P₀ Φ y' := by
  obtain ⟨t, ht, ht0, hle⟩ := hD.exists_scale (max (w y) (w y'))
  have hyt := (le_max_left _ _).trans hle
  have hyt' := (le_max_right _ _).trans hle
  have h₁ := hD.scale_mem ht ht0 hy hyt
  have h₂ := hD.scale_mem ht ht0 hy' hyt'
  rw [hD.scaledLimit_eq hΦ ht ht0 (B.add_mem hy hy') ((w.map_add _ _).trans hle),
    hD.scaledLimit_eq hΦ ht ht0 hy hyt, hD.scaledLimit_eq hΦ ht ht0 hy' hyt', mul_add t⁻¹,
    hD.limit_add hΦ h₁.1 h₂.1 h₁.2 h₂.2, mul_add]

theorem scaledLimit_mul {y y' : P} (hy : y ∈ B) (hy' : y' ∈ B) :
    scaledLimit w P₀ Φ (y * y') = scaledLimit w P₀ Φ y * scaledLimit w P₀ Φ y' := by
  obtain ⟨t, ht, ht0, hle⟩ := hD.exists_scale (max (w y) (w y'))
  have hyt := (le_max_left _ _).trans hle
  have hyt' := (le_max_right _ _).trans hle
  have h₁ := hD.scale_mem ht ht0 hy hyt
  have h₂ := hD.scale_mem ht ht0 hy' hyt'
  have e : (t * t)⁻¹ * (y * y') = (t⁻¹ * y) * (t⁻¹ * y') := by
    rw [mul_inv]
    ring
  have hyy : w (y * y') ≤ w (t * t) := by
    rw [map_mul, map_mul]
    exact mul_le_mul' hyt hyt'
  rw [hD.scaledLimit_eq hΦ (P₀.mul_mem ht ht) (mul_ne_zero ht0 ht0) (B.mul_mem hy hy') hyy,
    hD.scaledLimit_eq hΦ ht ht0 hy hyt, hD.scaledLimit_eq hΦ ht ht0 hy' hyt', e,
    hD.limit_mul hΦ h₁.1 h₂.1 h₁.2 h₂.2, map_mul]
  ring

/-- **The bound** `|Ψ(y)| ≤ |y|`: for `y ≠ 0` take `t ∈ P₀` with `|t| = |y|`. -/
theorem scaledLimit_le {y : P} (hy : y ∈ B) :
    IsRestrictedSeriesLE w N (w y) (scaledLimit w P₀ Φ y) := by
  by_cases hy0 : y = 0
  · rw [hy0, hD.scaledLimit_zero hΦ]
    exact IsRestrictedSeriesLE.zero
  obtain ⟨t, ht, e⟩ := hD.perfect.2 (w y)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at e
    exact hy0 e
  have hs := hD.scale_mem ht ht0 hy e.ge
  have k : IsRestrictedSeriesLE w N (w t * 1) (C t * Φ (t⁻¹ * y)) :=
    (C_mem (hD.le_N (hD.le_B ht)) le_rfl).mul (hD.limit_le hΦ hs.1 hs.2)
  rw [mul_one, e] at k
  rw [hD.scaledLimit_eq hΦ ht ht0 hy e.ge]
  exact k

theorem scaledLimit_coeff_zero {y : P} (hy : y ∈ B) : coeff 0 (scaledLimit w P₀ Φ y) = y := by
  obtain ⟨t, ht, ht0, hle⟩ := hD.exists_scale (w y)
  have hs := hD.scale_mem ht ht0 hy hle
  rw [hD.scaledLimit_eq hΦ ht ht0 hy hle, coeff_C_mul, hD.limit_coeff_zero hΦ hs.1 hs.2,
    mul_inv_cancel_left₀ ht0]

end LiftData

universe u

/-- **The Teichmüller lift** (item F37L-4 of the plan for Statement F): on a subring with an
orthonormal `p`-basis, a map into restricted series that is a ring map up to `ε < 1` and close to
the constants on a perfect field onto all values is within `ε` of a ring map with restricted
images bounded by `|y|` and constant terms `y`. -/
theorem existsTeichmullerLift (p : ℕ) [Fact p.Prime] : ExistsTeichmullerLift.{u} p := by
  intro P _ _ w hv P₀ N B s z zs φ₁ ε hperf hB hN hcl hz hε hball hhom hC hzs
  have hD : LiftData p w P₀ N B z zs φ₁ ε := ⟨hperf, hB, hN, hcl, hz, hε, hball, hhom, hC, hzs⟩
  obtain ⟨Φ, hΦ⟩ := hD.exists_isLiftLimit hv
  refine ⟨{ toFun := fun y => scaledLimit w P₀ Φ y
            map_one' := hD.scaledLimit_one hΦ
            map_mul' := fun y y' => hD.scaledLimit_mul hΦ y.2 y'.2
            map_zero' := hD.scaledLimit_zero hΦ
            map_add' := fun y y' => hD.scaledLimit_add hΦ y.2 y'.2 },
    fun y => ⟨hD.scaledLimit_le hΦ y.2, hD.scaledLimit_coeff_zero hΦ y.2⟩, fun y hy1 => ?_⟩
  change IsRestrictedSeriesLE w N ε (scaledLimit w P₀ Φ y - φ₁ y)
  rw [hD.scaledLimit_of_le_one hΦ y.2 hy1]
  exact LiftData.limit_sub hΦ y.2 hy1

end Arc

end Singularity
