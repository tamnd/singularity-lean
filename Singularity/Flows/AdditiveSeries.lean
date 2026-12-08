/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Order.Lattice
import Singularity.Charts.HahnComplete

/-!
# Additive power series

Definition 5.4.3 of Volume 10 of the handbook. Let `Ω̂ = κ((t^ℝ))` with the absolute value `|f| = exp(-ord f)` (`Singularity.Charts.absVal`). An additive power series over `Ω̂` is a formal series `S = ∑_{i ≥ 0} a_i T^{p^i}`, given here by its coefficients `a : ℕ → Ω̂`. It converges on the closed disc `D(0, r)` if `|a_i| r^{p^i} → 0`, and on the open disc `D^-(0, R)` if it converges on `D(0, r)` for every `r < R`. Its radius function is `ρ_S(r) = max_i |a_i| r^{p^i}`.

The remarks after the definition are proved as well. If `S` converges on `D(0, r)`, the maximum defining `ρ_S(r)` exists, and for `|z| ≤ r` the series `S(z) = ∑_i a_i z^{p^i}` converges in `Ω̂`. If `κ` has characteristic `p`, then `S(z + w) = S(z) + S(w)` and `|S(z)| ≤ ρ_S(|z|)`. A `p`-polynomial converges on every disc.

## Main definitions

* `Singularity.AdditiveSeries.ConvergesOn p a r`: `S` converges on `D(0, r)`.
* `Singularity.AdditiveSeries.ConvergesOnOpen p a R`: `S` converges on `D^-(0, R)`.
* `Singularity.AdditiveSeries.radius p a r`: the radius function `ρ_S(r)`.
* `Singularity.AdditiveSeries.HasValue p a z x`: the partial sums `∑_{i < n} a_i z^{p^i}` tend to `x`.
* `Singularity.AdditiveSeries.eval p a z`: the value `S(z)`.

## Main results

* `Singularity.AdditiveSeries.ConvergesOn.exists_radius_eq`: the maximum defining `ρ_S(r)` is attained.
* `Singularity.AdditiveSeries.convergesOn_coeff_pow`: a `p`-polynomial converges on every disc.
* `Singularity.AdditiveSeries.ConvergesOn.hasValue_eval`: for `|z| ≤ r` the series `S(z)` converges, by Theorem 5.1.5(b).
* `Singularity.AdditiveSeries.ConvergesOn.eval_add`: `S(z + w) = S(z) + S(w)`.
* `Singularity.AdditiveSeries.ConvergesOn.absVal_eval_le`: `|S(z)| ≤ ρ_S(|z|)`.
* `Singularity.AdditiveSeries.ConvergesOn.radius_lt`: if `a_0 ≠ 0`, then `ρ_S` is strictly increasing.
* `Singularity.AdditiveSeries.ConvergesOn.radius_rpow_mul_rpow_le`: `log ρ_S` is a convex function of `log r`.
* `Singularity.AdditiveSeries.ConvergesOn.exists_radius_eq_sup`: away from `0`, `ρ_S` is a maximum of finitely many terms, so `log ρ_S` is piecewise linear in `log r`.
* `Singularity.AdditiveSeries.ConvergesOn.continuousOn_radius`: if `a_0 ≠ 0`, then `ρ_S` is continuous on `(0, r]`.

## The proof

For `|z| ≤ r` the terms satisfy `|a_i z^{p^i}| ≤ |a_i| r^{p^i} → 0`, so the partial sums form a Cauchy sequence by the ultrametric inequality, and they have a limit by Theorem 5.1.5(b) (`Singularity.Charts.exists_limit_absVal`). The partial sums are `p`-polynomials, additive since `(z + w)^{p^i} = z^{p^i} + w^{p^i}`, and the limit is unique. The terms tend to `0`, so only finitely many of them exceed a given positive term, and the largest of these is the maximum.
-/

open HahnSeries NNReal Filter Topology Singularity.Charts

namespace Singularity.AdditiveSeries

variable {κ : Type*} [Field κ] (p : ℕ)

/-- **Definition 5.4.3.** The additive power series `S = ∑_i a_i T^{p^i}` converges on the closed disc `D(0, r)` if `|a_i| r^{p^i} → 0`. -/
def ConvergesOn (a : ℕ → HahnSeries ℝ κ) (r : ℝ≥0) : Prop :=
  Tendsto (fun i => absVal (a i) * r ^ p ^ i) atTop (𝓝 0)

/-- **Definition 5.4.3.** The additive power series `S` converges on the open disc `D^-(0, R)` if it converges on `D(0, r)` for every `r < R`. -/
def ConvergesOnOpen (a : ℕ → HahnSeries ℝ κ) (R : ℝ≥0) : Prop :=
  ∀ r < R, ConvergesOn p a r

/-- **Definition 5.4.3.** The radius function `ρ_S(r) = max_i |a_i| r^{p^i}`. It is defined as a supremum, which is a maximum when `S` converges on `D(0, r)` (`Singularity.AdditiveSeries.ConvergesOn.exists_radius_eq`). -/
noncomputable def radius (a : ℕ → HahnSeries ℝ κ) (r : ℝ≥0) : ℝ≥0 :=
  ⨆ i, absVal (a i) * r ^ p ^ i

/-- The partial sum `∑_{i < n} a_i z^{p^i}` of `S(z)`. -/
noncomputable def partialSum (a : ℕ → HahnSeries ℝ κ) (z : HahnSeries ℝ κ) (n : ℕ) :
    HahnSeries ℝ κ :=
  ∑ i ∈ Finset.range n, a i * z ^ p ^ i

/-- The series `S(z) = ∑_i a_i z^{p^i}` converges to `x`: its partial sums tend to `x`. -/
def HasValue (a : ℕ → HahnSeries ℝ κ) (z x : HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → absVal (partialSum p a z n - x) < ε

open scoped Classical in
/-- The value `S(z)` of the additive power series at `z`, the limit of the partial sums when it exists, and `0` otherwise. -/
noncomputable def eval (a : ℕ → HahnSeries ℝ κ) (z : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  if h : ∃ x, HasValue p a z x then h.choose else 0

variable {p} {a : ℕ → HahnSeries ℝ κ} {r : ℝ≥0}

/-- If `S` converges on `D(0, r)`, then it converges on `D(0, s)` for `s ≤ r`. -/
theorem ConvergesOn.mono (h : ConvergesOn p a r) {s : ℝ≥0} (hs : s ≤ r) : ConvergesOn p a s :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => by dsimp only; gcongr

/-- If `S` converges on `D(0, r)`, then one of the terms `|a_i| r^{p^i}` is the largest. -/
theorem ConvergesOn.exists_forall_le (h : ConvergesOn p a r) :
    ∃ i₀, ∀ i, absVal (a i) * r ^ p ^ i ≤ absVal (a i₀) * r ^ p ^ i₀ := by
  set f : ℕ → ℝ≥0 := fun i => absVal (a i) * r ^ p ^ i
  by_cases h0 : ∀ i, f i = 0
  · exact ⟨0, fun i => (h0 i).le.trans zero_le⟩
  obtain ⟨j, hj⟩ := not_forall.1 h0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hj)))
  obtain ⟨i₀, -, hi₀⟩ := (Finset.range (N + j + 1)).exists_max_image f
    ⟨j, Finset.mem_range.2 (by omega)⟩
  refine ⟨i₀, fun i => ?_⟩
  by_cases hi : i < N + j + 1
  · exact hi₀ i (Finset.mem_range.2 hi)
  · exact (hN i (by omega)).le.trans (hi₀ j (Finset.mem_range.2 (by omega)))

/-- **Definition 5.4.3.** If `S` converges on `D(0, r)`, then the maximum `ρ_S(r) = max_i |a_i| r^{p^i}` exists. -/
theorem ConvergesOn.exists_radius_eq (h : ConvergesOn p a r) :
    ∃ i, radius p a r = absVal (a i) * r ^ p ^ i := by
  obtain ⟨i₀, hi₀⟩ := h.exists_forall_le
  exact ⟨i₀, le_antisymm (ciSup_le hi₀) (le_ciSup ⟨_, Set.forall_mem_range.2 hi₀⟩ i₀)⟩

/-- If `S` converges on `D(0, r)`, then `|a_i| r^{p^i} ≤ ρ_S(r)` for every `i`. -/
theorem ConvergesOn.le_radius (h : ConvergesOn p a r) (i : ℕ) :
    absVal (a i) * r ^ p ^ i ≤ radius p a r := by
  obtain ⟨i₀, hi₀⟩ := h.exists_forall_le
  exact le_ciSup ⟨_, Set.forall_mem_range.2 hi₀⟩ i

/-- **Definition 5.4.3.** A `p`-polynomial `A = ∑_i a_i T^{p^i}` converges on every disc `D(0, r)`: its terms vanish for `p^i > deg A`. So `ρ_A(r)` is defined for all `r`. -/
theorem convergesOn_coeff_pow [hp : Fact p.Prime] (A : Polynomial (HahnSeries ℝ κ)) (r : ℝ≥0) :
    ConvergesOn p (fun i => A.coeff (p ^ i)) r := by
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨A.natDegree, fun i hi => ?_⟩)
  show (0 : ℝ≥0) = absVal (A.coeff (p ^ i)) * r ^ p ^ i
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hi.trans_lt (Nat.lt_pow_self hp.out.one_lt)),
    map_zero, zero_mul]

/-- The limit of the partial sums is unique. -/
theorem HasValue.unique {z x y : HahnSeries ℝ κ} (hx : HasValue p a z x) (hy : HasValue p a z y) :
    x = y := by
  by_contra hxy
  have hpos : 0 < absVal (x - y) := (Valuation.pos_iff _).2 (sub_ne_zero.2 hxy)
  obtain ⟨N, hN⟩ := hx _ hpos
  obtain ⟨N', hN'⟩ := hy _ hpos
  have key := Valuation.map_sub absVal (partialSum p a z (max N N') - y)
    (partialSum p a z (max N N') - x)
  rw [sub_sub_sub_cancel_left] at key
  exact lt_irrefl _ (key.trans_lt (max_lt (hN' _ (le_max_right _ _)) (hN _ (le_max_left _ _))))

/-- If `S` converges on `D(0, r)` and `|z| ≤ r`, then the series `S(z) = ∑_i a_i z^{p^i}` converges in `Ω̂`. Its partial sums form a Cauchy sequence, which has a limit by Theorem 5.1.5(b). -/
theorem ConvergesOn.exists_hasValue (h : ConvergesOn p a r) {z : HahnSeries ℝ κ}
    (hz : absVal z ≤ r) : ∃ x, HasValue p a z x := by
  refine exists_limit_absVal _ fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  refine ⟨N, fun i j hi hj => ?_⟩
  wlog hji : j ≤ i generalizing i j
  · rw [Valuation.map_sub_swap]
    exact this j i hj hi (le_of_not_ge hji)
  rw [partialSum, partialSum, ← Finset.sum_Ico_eq_sub _ hji]
  refine Valuation.map_sum_lt _ hε.ne' fun k hk => ?_
  rw [map_mul, map_pow]
  calc absVal (a k) * absVal z ^ p ^ k ≤ absVal (a k) * r ^ p ^ k := by gcongr
    _ < ε := hN k (hj.trans (Finset.mem_Ico.1 hk).1)

/-- If `S` converges on `D(0, r)` and `|z| ≤ r`, then `S(z)` is the limit of the partial sums. -/
theorem ConvergesOn.hasValue_eval (h : ConvergesOn p a r) {z : HahnSeries ℝ κ}
    (hz : absVal z ≤ r) : HasValue p a z (eval p a z) := by
  unfold eval
  split_ifs with hex
  · exact hex.choose_spec
  · exact absurd (h.exists_hasValue hz) hex

/-- **Definition 5.4.3, additivity.** If `κ` has characteristic `p` and `S` converges on `D(0, r)`, then `S(z + w) = S(z) + S(w)` for `z, w ∈ D(0, r)`. The partial sums are `p`-polynomials. -/
theorem ConvergesOn.eval_add [Fact p.Prime] [CharP κ p] (h : ConvergesOn p a r)
    {z w : HahnSeries ℝ κ} (hz : absVal z ≤ r) (hw : absVal w ≤ r) :
    eval p a (z + w) = eval p a z + eval p a w := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  refine (h.hasValue_eval ((Valuation.map_add _ _ _).trans (max_le hz hw))).unique
    fun ε hε => ?_
  obtain ⟨N, hN⟩ := h.hasValue_eval hz ε hε
  obtain ⟨N', hN'⟩ := h.hasValue_eval hw ε hε
  refine ⟨max N N', fun n hn => ?_⟩
  have hs : partialSum p a (z + w) n = partialSum p a z n + partialSum p a w n := by
    simp only [partialSum, add_pow_char_pow, mul_add, Finset.sum_add_distrib]
  rw [hs, add_sub_add_comm]
  exact (Valuation.map_add _ _ _).trans_lt
    (max_lt (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn)))

/-- **Definition 5.4.3, the bound by the radius function.** If `S` converges on `D(0, r)` and `|z| ≤ r`, then `|S(z)| ≤ ρ_S(|z|)`. -/
theorem ConvergesOn.absVal_eval_le (h : ConvergesOn p a r) {z : HahnSeries ℝ κ}
    (hz : absVal z ≤ r) : absVal (eval p a z) ≤ radius p a (absVal z) := by
  have hs : ∀ n, absVal (partialSum p a z n) ≤ radius p a (absVal z) := fun n =>
    Valuation.map_sum_le _ fun i _ => by
      rw [map_mul, map_pow]
      exact (h.mono hz).le_radius i
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨N, hN⟩ := h.hasValue_eval hz _ (zero_le.trans_lt hlt)
  have key := Valuation.map_sub absVal (partialSum p a z N) (partialSum p a z N - eval p a z)
  rw [sub_sub_cancel] at key
  exact lt_irrefl _ (key.trans_lt (max_lt ((hs N).trans_lt hlt) (hN N le_rfl)))

/-! ### The radius function -/

/-- If `S` converges on `D(0, r)` and `s ≤ s' ≤ r`, then `ρ_S(s) ≤ ρ_S(s')`. -/
theorem ConvergesOn.radius_mono (h : ConvergesOn p a r) {s s' : ℝ≥0} (hs : s ≤ s')
    (hs' : s' ≤ r) : radius p a s ≤ radius p a s' := by
  obtain ⟨i, hi⟩ := (h.mono (hs.trans hs')).exists_radius_eq
  rw [hi]
  calc absVal (a i) * s ^ p ^ i ≤ absVal (a i) * s' ^ p ^ i := by gcongr
    _ ≤ radius p a s' := (h.mono hs').le_radius i

/-- **Definition 5.4.3.** If `a_0 ≠ 0` and `S` converges on `D(0, r)`, then `ρ_S` is strictly increasing on `[0, r]`. -/
theorem ConvergesOn.radius_lt [hp : Fact p.Prime] (h : ConvergesOn p a r) (ha : a 0 ≠ 0)
    {s s' : ℝ≥0} (hs : s < s') (hs' : s' ≤ r) : radius p a s < radius p a s' := by
  have h' := h.mono hs'
  obtain ⟨i, hi⟩ := (h'.mono hs.le).exists_radius_eq
  rw [hi]
  by_cases hai : a i = 0
  · rw [hai, map_zero, zero_mul]
    refine lt_of_lt_of_le ?_ (h'.le_radius 0)
    rw [pow_zero, pow_one]
    exact mul_pos ((Valuation.pos_iff _).2 ha) (zero_le.trans_lt hs)
  · calc absVal (a i) * s ^ p ^ i < absVal (a i) * s' ^ p ^ i :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hs zero_le (pow_ne_zero _ hp.out.ne_zero))
            ((Valuation.pos_iff _).2 hai)
      _ ≤ radius p a s' := h'.le_radius i

/-- **Definition 5.4.3, convexity.** The function `log ρ_S(r)` is a convex function of `log r`: if `S` converges on `D(0, r)` and on `D(0, s)` and `0 ≤ θ ≤ 1`, then `ρ_S(r^{1 - θ} s^θ) ≤ ρ_S(r)^{1 - θ} ρ_S(s)^θ`. Each term `log(|a_i| r^{p^i})` is a linear function of `log r`, and a supremum of linear functions is convex. -/
theorem ConvergesOn.radius_rpow_mul_rpow_le (hr : ConvergesOn p a r) {s : ℝ≥0}
    (hs : ConvergesOn p a s) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    radius p a (r ^ (1 - θ) * s ^ θ) ≤ radius p a r ^ (1 - θ) * radius p a s ^ θ := by
  refine ciSup_le fun i => ?_
  have key : absVal (a i) * (r ^ (1 - θ) * s ^ θ) ^ p ^ i =
      (absVal (a i) * r ^ p ^ i) ^ (1 - θ) * (absVal (a i) * s ^ p ^ i) ^ θ := by
    rw [NNReal.mul_rpow, NNReal.mul_rpow, mul_mul_mul_comm, ← NNReal.rpow_add' (by simp),
      sub_add_cancel, NNReal.rpow_one, mul_pow, ← NNReal.rpow_natCast_mul,
      ← NNReal.rpow_natCast_mul, ← NNReal.rpow_mul_natCast, ← NNReal.rpow_mul_natCast,
      mul_comm (1 - θ), mul_comm θ]
  rw [key]
  exact mul_le_mul' (NNReal.rpow_le_rpow (hr.le_radius i) (by linarith))
    (NNReal.rpow_le_rpow (hs.le_radius i) h0)

/-- **Definition 5.4.3, piecewise linearity.** Let `a_0 ≠ 0`, let `S` converge on `D(0, r)` and let `s₀ > 0`. Then there is `M` with `ρ_S(s) = max_{i ≤ M} |a_i| s^{p^i}` for all `s ∈ [s₀, r]`: only finitely many `i` have `|a_i| r^{p^i} ≥ |a_0| s₀`, and the other terms are smaller than `|a_0| s`. So on `[s₀, r]` the function `log ρ_S` is the maximum of finitely many linear functions of `log s`, with slopes `p^i`. -/
theorem ConvergesOn.exists_radius_eq_sup (h : ConvergesOn p a r) (ha : a 0 ≠ 0) {s₀ : ℝ≥0}
    (hs₀ : 0 < s₀) : ∃ M, ∀ s ∈ Set.Icc s₀ r,
      radius p a s = (Finset.range (M + 1)).sup fun i => absVal (a i) * s ^ p ^ i := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (mul_pos ((Valuation.pos_iff _).2 ha) hs₀)))
  refine ⟨M, fun s hs => le_antisymm (ciSup_le fun i => ?_)
    (Finset.sup_le fun i _ => (h.mono hs.2).le_radius i)⟩
  set f : ℕ → ℝ≥0 := fun i => absVal (a i) * s ^ p ^ i
  by_cases hi : i < M + 1
  · exact Finset.le_sup (f := f) (Finset.mem_range.2 hi)
  refine le_trans ?_ (Finset.le_sup (f := f) (Finset.mem_range.2 (Nat.succ_pos M)))
  calc absVal (a i) * s ^ p ^ i ≤ absVal (a i) * r ^ p ^ i := by gcongr; exact hs.2
    _ ≤ absVal (a 0) * s₀ := (hM i (by omega)).le
    _ ≤ f 0 := by
      simp only [f, pow_zero, pow_one]
      gcongr
      exact hs.1

/-- **Definition 5.4.3, continuity.** If `a_0 ≠ 0` and `S` converges on `D(0, r)`, then `ρ_S` is continuous on `(0, r]`. Near each `s > 0` it is a maximum of finitely many continuous functions (`Singularity.AdditiveSeries.ConvergesOn.exists_radius_eq_sup`). -/
theorem ConvergesOn.continuousOn_radius (h : ConvergesOn p a r) (ha : a 0 ≠ 0) :
    ContinuousOn (radius p a) (Set.Ioc 0 r) := by
  intro s hs
  obtain ⟨M, hM⟩ := h.exists_radius_eq_sup ha (half_pos hs.1)
  have hc : ContinuousOn (radius p a) (Set.Icc (s / 2) r) :=
    (Continuous.continuousOn (Continuous.finset_sup_apply
      (f := fun i (t : ℝ≥0) => absVal (a i) * t ^ p ^ i)
      fun i _ => continuous_const.mul (continuous_id.pow _))).congr hM
  refine (hc s ⟨half_le_self_iff.2 zero_le, hs.2⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Set.Ioi (s / 2), isOpen_Ioi, half_lt_self hs.1, ?_⟩)
  exact fun t ht => ⟨le_of_lt ht.1, ht.2.2⟩

/-- If `a_0 ≠ 0`, `S` converges on `D(0, r)`, `r > 0` and `x < ρ_S(r)`, then `x < ρ_S(s)` for some `0 < s < r`, by the continuity of `ρ_S`. -/
theorem ConvergesOn.exists_lt_radius (h : ConvergesOn p a r) (ha : a 0 ≠ 0) (hr : 0 < r)
    {x : ℝ≥0} (hx : x < radius p a r) : ∃ s, 0 < s ∧ s < r ∧ x < radius p a s := by
  have : (𝓝[Set.Ioo 0 r] r).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo hr.ne]; exact ⟨zero_le, le_rfl⟩)
  have hcont : ContinuousWithinAt (radius p a) (Set.Ioo 0 r) r :=
    (h.continuousOn_radius ha r ⟨hr, le_rfl⟩).mono Set.Ioo_subset_Ioc_self
  obtain ⟨s, hs, hs'⟩ := ((hcont.eventually (lt_mem_nhds hx)).and self_mem_nhdsWithin).exists
  exact ⟨s, hs'.1, hs'.2, hs⟩

end Singularity.AdditiveSeries
