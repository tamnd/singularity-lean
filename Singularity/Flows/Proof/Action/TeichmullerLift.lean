/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.RestrictedLiftDefs
import Singularity.Flows.Terminal.TeichmullerSection

/-!
# The Teichmüller lift along an orthonormal `p`-basis: the iteration

This file is part 1 of item F37L-4 of the plan for Statement F (issue #1434), towards
`Singularity.Arc.ExistsTeichmullerLift p` of `Proof/Action/RestrictedLiftDefs.lean`. Let `(P, w)`
be a spherically complete field of characteristic `p`, `N` a closed subfield, `B ⊆ N` a subring
with an orthonormal `p`-basis `z`, and `φ₁ : P → P[[X]]` a map that is a ring map up to
restricted series bounded by `ε < 1` on the unit ball of `B`. This file builds the limit of the
Teichmüller iteration of `φ₁`.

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

## Main definitions

* `Singularity.Arc.coeffs`: the coordinates `c_I` of an element of `B`.
* `Singularity.Arc.liftStep` and `Singularity.Arc.liftIter`: the Teichmüller step and its
  iterates.
* `Singularity.Arc.LiftData`: the hypotheses of `Singularity.Arc.ExistsTeichmullerLift p`.

## Main results

* `Singularity.Arc.IsRestrictedSeriesLE.mul`: a product of restricted series is restricted.
* `Singularity.Arc.exists_lim_of_restrictedSeriesLE`: the limit of a sequence of restricted
  series.
* `Singularity.Arc.LiftData.liftIter_succ_sub`: `|φ_(n + 1) - φ_n| ≤ ε^(n + 1)`.
* `Singularity.Arc.LiftData.exists_isLiftLimit`: the iterates have a limit `Φ`.
* `Singularity.Arc.LiftData.limit_fix` and `limit_repr`: `Φ(∑_I z^I d_I^p) = ∑_I zs^I Φ(d_I)^p`.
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
  refine sub_eq_zero.1 (eq_zero_of_forall_restrictedSeriesLE (w := w) (N := N) hD.lt_one fun n => ?_)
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

end Arc

end Singularity
