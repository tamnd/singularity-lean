/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ModelLarge
import Singularity.Charts.Proof.FormalFlow

/-!
# Formal flows realized on a ball

Section 21.3, Part 1 of Volume 10 turns a formal flow `α : L → L⟦X⟧` into embeddings of `L` into `Ω` by evaluating its parameter. For `b ∈ Ω` put
`Q_b(f) = Σ_e coeff_e α(f) b^e`.
Below the radius the series converges, and `Q_b` is an isometric `k`-embedding that moves every element by less than its size. This file proves this, and builds from `Q_b` an isometric automorphism of the model when `b` is a Gauss element over `L`.

**The ball.** The realization is made at the points `b` with `|b| ≤ ρ`, for a fixed `ρ` with `ρ ≤ cap` and `ρ < r`, where `r` is the radius of Definition 18.3.2 (`Charts.FormalFlow.hsRadius`, before the cut at the cap). This is `Charts.FormalFlow.IsBallRadius`. Every `ρ` below the radius `min(cap, r)` qualifies, and so does `ρ = cap` when `cap < r`. Nothing is claimed at `|b| = r`: there the series need not converge. For the translation `ξ ↦ ξ + nX` and `f = 1/(ξ - s)` with `s ∈ k`, the point `b = (s - ξ)/n` of the sphere of radius `|ξ - s|/|n|` would have to send `ξ - s` to `0`.

## Main definitions and results

* `Charts.FormalFlow.realize`: the realization `Q_b(f) = Σ_e coeff_e α(f) b^e`, as a sum of a summable family of Hahn series, and `0` when the terms do not tend to `0`.
* `Charts.FormalFlow.IsBallRadius`: `ρ ≤ cap` and `ρ < r`. It holds below the radius (`Charts.FormalFlow.isBallRadius_of_lt_radius`) and at the cap when `cap < r` (`Charts.FormalFlow.isBallRadius_cap`).
* `Charts.FormalFlow.realizeAlgHom`, `Charts.FormalFlow.realize_algHom`: for `|b| ≤ ρ`, `Q_b` is a `k`-algebra map `L → Ω`.
* `Charts.FormalFlow.absVal_realize`: `Q_b` is isometric, `|Q_b(f)| = |f|`.
* `Charts.FormalFlow.absVal_realize_sub_le`: `|Q_b(f) - f| ≤ (ρ / radius) |f|`, and `Charts.FormalFlow.absVal_realize_sub_le_of_isNormNonincreasingAt` with any `t ≥ ρ` at which the flow is norm-nonincreasing in place of the radius.
* `Charts.FormalFlow.exists_flow_realize`: in the model, for `b` a Gauss element of radius `ρ > 0` over `L` and `trdeg_k L ≤ ℵ₀`, `Q_b` extends to an isometric automorphism of `Ω` that fixes `k` and `b`.

## The proof

The terms `coeff_e α(f) b^e` have absolute value at most `|f| (ρ/t)^e`, where `t > ρ` is a radius at which the flow is norm-nonincreasing (`Charts.FormalFlow.IsBallRadius.exists_lt`). So they tend to `0`. A sequence of Hahn series whose absolute values tend to `0` is a summable family (`Charts.AbsValTendsToZero.family`): below each exponent `δ` only finitely many terms have a nonzero coefficient. The sum of the family is bounded by the largest term (`Charts.absVal_hsum_le`).

Additivity of `Q_b` is additivity of the sum. Multiplicativity is the Cauchy product: the family of products `(i, j) ↦ coeff_i α(f) b^i coeff_j α(g) b^j` has the product of the two sums as its sum (`HahnSeries.SummableFamily.hsum_mul`), and summing it along the antidiagonals gives the family of `fg` (`Charts.hsum_eq_of_antidiagonal`). The terms with `e ≥ 1` bound `|Q_b(f) - f|`. Then `|Q_b(f)| ≤ |f|` for all `f`, and `Q_b(f) Q_b(f⁻¹) = 1` gives equality.

For the automorphism, Proposition 20.2.4(c) (`Charts.exists_isIsometric_of_isGaussTuple`) asks that `b` is a Gauss element over `Q_b(L)`: `|Σ_d Q_b(P_d) b^d| = max_d |P_d| ρ^d` for every polynomial `P` over `L`. The sum differs from `P(b)` by `Σ_d (Q_b(P_d) - P_d) b^d`, of absolute value at most `(ρ/t) max_d |P_d| ρ^d`, which is smaller, and `|P(b)| = max_d |P_d| ρ^d` since `b` is Gauss over `L`.

## The choices

The book states isometry for `b` a Gauss element of radius `ρ`. The proof above needs only `|b| ≤ ρ`, so `Charts.FormalFlow.absVal_realize` asks only that. The realization is defined for every `b`, as `0` where the terms do not tend to `0`, so that it is a function `L → Ω` without hypotheses; the results hold under `|b| ≤ ρ` and `Charts.FormalFlow.IsBallRadius ρ`.

Not in this file: the group law of the family (part (d) of item SC6 of the plan), that `Q_b` maps the henselization of `L(b)` onto itself (part (e), needed for `Charts.IsGenericFlow`), realization at `|b| = r` (item SC17), and uniqueness of realizations among bounded algebraic series.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal ENNReal Cardinal

universe u

namespace Singularity.Charts

section Summable

variable {κ : Type*} [Field κ]

/-- The absolute values of the terms of the sequence `a` of Hahn series tend to `0`. -/
def AbsValTendsToZero (a : ℕ → HahnSeries ℝ κ) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ e, N ≤ e → absVal (a e) < ε

variable {a : ℕ → HahnSeries ℝ κ}

/-- A sequence bounded by a geometric sequence `C q^e` with `q < 1` tends to `0`. -/
theorem absValTendsToZero_of_le {C q : ℝ≥0} (hq : q < 1) (h : ∀ e, absVal (a e) ≤ C * q ^ e) :
    AbsValTendsToZero a := by
  intro ε hε
  rcases eq_or_ne C 0 with rfl | hC
  · exact ⟨0, fun e _ => (h e).trans_lt (by simpa using hε)⟩
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 hC)) hq
  refine ⟨N, fun e he => (h e).trans_lt ?_⟩
  calc C * q ^ e ≤ C * q ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le he) zero_le
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hN (pos_iff_ne_zero.2 hC)
    _ = ε := mul_div_cancel₀ ε hC

/-- If the terms tend to `0`, then for every `δ` the terms from some index on have no coefficient at exponents `γ ≤ δ`. -/
theorem AbsValTendsToZero.eventually_coeff_eq_zero (h : AbsValTendsToZero a) (δ : ℝ) :
    ∃ N : ℕ, ∀ e, N ≤ e → ∀ γ ≤ δ, (a e).coeff γ = 0 := by
  obtain ⟨N, hN⟩ := h _ (absVal_single_pos (κ := κ) δ)
  refine ⟨N, fun e he γ hγ => ?_⟩
  have := coeff_eq_of_absVal_sub_lt (f := a e) (g := 0) (by simpa using hN e he) hγ
  simpa using this

/-- A sequence of Hahn series whose absolute values tend to `0` is a summable family. -/
noncomputable def AbsValTendsToZero.family (h : AbsValTendsToZero a) :
    HahnSeries.SummableFamily ℝ κ ℕ where
  toFun := a
  isPWO_iUnion_support' := by
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    obtain ⟨N, hN⟩ := h.eventually_coeff_eq_zero (f 0)
    by_cases hle : ∃ n, f 0 ≤ f (n + 1)
    · obtain ⟨n, hn⟩ := hle
      exact ⟨0, n + 1, n.succ_pos, hn⟩
    push Not at hle
    have hU : (⋃ e ∈ Finset.range N, (a e).support).IsPWO :=
      (Finset.isPWO_bUnion _).2 fun e _ => (a e).isPWO_support
    have hmem : ∀ n, f (n + 1) ∈ ⋃ e ∈ Finset.range N, (a e).support := by
      intro n
      obtain ⟨e, he⟩ := Set.mem_iUnion.1 (hf (n + 1))
      refine Set.mem_biUnion (Finset.mem_range.2 ?_) he
      by_contra hNe
      exact he (hN e (not_lt.1 hNe) _ (hle n).le)
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt] at hU
    obtain ⟨m, n, hmn, h'⟩ := hU _ hmem
    exact ⟨m + 1, n + 1, Nat.succ_lt_succ hmn, h'⟩
  finite_co_support' g := by
    obtain ⟨N, hN⟩ := h.eventually_coeff_eq_zero g
    refine (Set.finite_lt_nat N).subset fun e he => ?_
    by_contra hNe
    exact he (hN e (not_lt.1 hNe) g le_rfl)

@[simp]
theorem AbsValTendsToZero.family_apply (h : AbsValTendsToZero a) (e : ℕ) : h.family e = a e :=
  rfl

/-- The sum of a summable family is at most its largest term. -/
theorem absVal_hsum_le {α : Type*} (s : HahnSeries.SummableFamily ℝ κ α) {M : ℝ≥0}
    (h : ∀ i, absVal (s i) ≤ M) : absVal s.hsum ≤ M := by
  by_cases h0 : s.hsum = 0
  · rw [h0, map_zero]
    exact zero_le
  have hmem : s.hsum.order ∈ s.hsum.support := mt HahnSeries.coeff_order_eq_zero.1 h0
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (HahnSeries.SummableFamily.support_hsum_subset hmem)
  refine le_trans (absVal_le_iff.2 ?_) (h i)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
  exact HahnSeries.orderTop_le_of_coeff_ne_zero hi

/-- The Cauchy product of summable families: a family `t` on `A` (for example `ℕ`, or the multi-indices) whose terms are the sums of a family `s` on `A × A` along the antidiagonals has the same sum as `s`. -/
theorem hsum_eq_of_antidiagonal {A : Type*} [AddMonoid A] [Finset.HasAntidiagonal A]
    (s : HahnSeries.SummableFamily ℝ κ (A × A))
    (t : HahnSeries.SummableFamily ℝ κ A) (h : ∀ e, t e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p) :
    t.hsum = s.hsum := by
  classical
  ext γ
  set S := (s.finite_co_support' γ).toFinset
  set T := S.image fun p => p.1 + p.2
  have hdisj : (T : Set A).PairwiseDisjoint Finset.HasAntidiagonal.antidiagonal := by
    intro e _ e' _ hee'
    refine Finset.disjoint_left.2 fun p hp hp' => hee' ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    rw [← hp, hp']
  have hs : {p | (s p).coeff γ ≠ 0} ⊆ ↑(T.biUnion Finset.HasAntidiagonal.antidiagonal) := by
    intro p hp
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    exact ⟨p.1 + p.2, Finset.mem_image.2 ⟨p, (Set.Finite.mem_toFinset _).2 hp, rfl⟩,
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩
  have ht : {e | (t e).coeff γ ≠ 0} ⊆ ↑T := by
    intro e he
    simp only [Set.mem_ofPred_eq, h e, HahnSeries.coeff_sum] at he
    obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact Finset.mem_image.2 ⟨p, (Set.Finite.mem_toFinset _).2 hp0, Finset.HasAntidiagonal.mem_antidiagonal.1 hp⟩
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset ht,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hs, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h e, HahnSeries.coeff_sum]

end Summable

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

namespace FormalFlow

variable (F : FormalFlow L)

/-- The terms `coeff_e α(f) b^e` of the realization of the formal flow at `b`. -/
noncomputable def realizeTerm (b : HahnSeries ℝ κ) (f : L) (e : ℕ) : HahnSeries ℝ κ :=
  ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * b ^ e

open Classical in
/-- The realization of the formal flow at `b` (Section 21.3, Part 1): `Q_b(f) = Σ_e coeff_e α(f) b^e`, the sum of the summable family of its terms when their absolute values tend to `0`, and `0` otherwise. -/
noncomputable def realize (b : HahnSeries ℝ κ) (f : L) : HahnSeries ℝ κ :=
  if h : AbsValTendsToZero (F.realizeTerm b f) then h.family.hsum else 0

variable {F}

theorem realize_eq {b : HahnSeries ℝ κ} {f : L} (h : AbsValTendsToZero (F.realizeTerm b f)) :
    F.realize b f = h.family.hsum :=
  dite_eq_left h

variable (F)

/-- `ρ` is the radius of a ball on which the formal flow is realized: `ρ ≤ cap` and `ρ < r`, where `r` is the radius of Definition 18.3.2 (`Charts.FormalFlow.hsRadius`). The union of these balls is the open ball of radius `min(cap, r)`, together with the closed ball of radius `cap` when `cap < r`. -/
def IsBallRadius (ρ : ℝ≥0) : Prop :=
  ρ ≤ F.cap ∧ (ρ : ℝ≥0∞) < F.hsRadius

variable {F}

/-- Every `ρ` below the radius `min(cap, r)` is the radius of a ball of realization. -/
theorem isBallRadius_of_lt_radius {ρ : ℝ≥0} (h : ρ < F.radius) : F.IsBallRadius ρ := by
  refine ⟨h.le.trans F.radius_le_cap, ?_⟩
  have h' := ENNReal.coe_lt_coe.2 h
  rw [coe_radius] at h'
  exact h'.trans_le (min_le_right _ _)

/-- When `cap < r`, the cap is the radius of a ball of realization. -/
theorem isBallRadius_cap (h : (F.cap : ℝ≥0∞) < F.hsRadius) : F.IsBallRadius F.cap :=
  ⟨le_rfl, h⟩

/-- The radius of a ball of realization is at most the radius of the flow. -/
theorem IsBallRadius.le_radius {ρ : ℝ≥0} (h : F.IsBallRadius ρ) : ρ ≤ F.radius := by
  rw [← ENNReal.coe_le_coe, coe_radius]
  exact le_min (ENNReal.coe_le_coe.2 h.1) h.2.le

/-- Above the radius `ρ` of a ball of realization there is a `t > ρ` at which the flow is norm-nonincreasing. The cap does not bound `t`. -/
theorem IsBallRadius.exists_lt {ρ : ℝ≥0} (h : F.IsBallRadius ρ) :
    ∃ t : ℝ≥0, ρ < t ∧ IsNormNonincreasingAt L F.toAlgHom t := by
  obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h.2
  have ht : ρ < t := ENNReal.coe_lt_coe.1 h1
  exact ⟨t, ht, (F.isIsometricAt_iff t).1
    (HasseSchmidtMap.isIsometricAt_of_le_radius (zero_le.trans_lt ht) h2.le)⟩

variable (F)

/-- Norm-nonincreasing at `t`, for the coefficients of `α(f)` with `f ∈ L`: `|coeff_e α(f)| t^e ≤ |f|`. -/
theorem absVal_coeff_mul_le {t : ℝ≥0} (ht : IsNormNonincreasingAt L F.toAlgHom t) (f : L)
    (e : ℕ) : absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * t ^ e ≤
      absVal (f : HahnSeries ℝ κ) := by
  have := ht f e
  simpa only [seriesCoeff, ofAmbient_coe] using this

/-- The terms of the realization at `b` with `|b| ≤ ρ ≤ t`, for a flow norm-nonincreasing at `t`: `|coeff_e α(f) b^e| ≤ |f| (ρ/t)^e`. -/
theorem absVal_realizeTerm_le {b : HahnSeries ℝ κ} {ρ t : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρt : ρ ≤ t) (ht : IsNormNonincreasingAt L F.toAlgHom t) (f : L) (e : ℕ) :
    absVal (F.realizeTerm b f e) ≤ absVal (f : HahnSeries ℝ κ) * (ρ / t) ^ e := by
  have hc := F.absVal_coeff_mul_le ht f e
  rw [realizeTerm, map_mul, map_pow]
  rcases eq_or_ne t 0 with rfl | ht0
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa using hc
    · have : absVal b = 0 := le_antisymm (hb.trans hρt) zero_le
      rw [this, zero_pow he.ne', mul_zero]
      exact zero_le
  · calc _ ≤ absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * ρ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hb e) zero_le
      _ = absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) * t ^ e *
          (ρ / t) ^ e := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ ht0]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc zero_le

/-- On a ball of realization the terms of the realization tend to `0`. -/
theorem absValTendsToZero_realizeTerm {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) (f : L) : AbsValTendsToZero (F.realizeTerm b f) := by
  obtain ⟨t, hρt, ht⟩ := hρ.exists_lt
  exact absValTendsToZero_of_le ((div_lt_one (zero_le.trans_lt hρt)).2 hρt)
    (F.absVal_realizeTerm_le hb hρt.le ht f)

/-- The term of index `0` of the realization is `f`. -/
theorem realizeTerm_zero (b : HahnSeries ℝ κ) (f : L) : F.realizeTerm b f 0 = f := by
  rw [realizeTerm, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    F.constantCoeff_eq]

/-- An element fixed by the flow is fixed by its realizations: if `α(f) = f`, then `Q_b(f) = f`. -/
theorem realize_of_map_eq_C (b : HahnSeries ℝ κ) {f : L}
    (hf : F.toAlgHom f = PowerSeries.C f) : F.realize b f = f := by
  classical
  have hterm : F.realizeTerm b f = Pi.single 0 (f : HahnSeries ℝ κ) := by
    funext e
    rcases eq_or_ne e 0 with rfl | he
    · rw [realizeTerm_zero, Pi.single_eq_same]
    · rw [realizeTerm, hf, PowerSeries.coeff_C, ite_eq_right he, Pi.single_eq_of_ne he]
      simp
  have h : AbsValTendsToZero (F.realizeTerm b f) := fun ε hε =>
    ⟨1, fun e he => by
      rw [hterm, Pi.single_eq_of_ne (by omega), map_zero]
      exact hε⟩
  rw [realize_eq h, ← HahnSeries.SummableFamily.hsum_single (0 : ℕ) (f : HahnSeries ℝ κ)]
  congr 1
  ext e : 1
  rw [AbsValTendsToZero.family_apply, hterm, HahnSeries.SummableFamily.single_toFun]

/-- Realizations fix `0`. -/
theorem realize_zero (b : HahnSeries ℝ κ) : F.realize b 0 = 0 := by
  rw [F.realize_of_map_eq_C b (by rw [map_zero, map_zero]), ZeroMemClass.coe_zero]

/-- Realizations fix `1`. -/
theorem realize_one (b : HahnSeries ℝ κ) : F.realize b 1 = 1 := by
  rw [F.realize_of_map_eq_C b (by rw [map_one, map_one]), OneMemClass.coe_one]

/-- Realizations fix `k`. -/
theorem realize_algebraMap (b : HahnSeries ℝ κ) (c : k) :
    F.realize b (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c := by
  rw [F.realize_of_map_eq_C b (by rw [AlgHom.commutes, PowerSeries.algebraMap_apply])]
  rfl

/-- Realizations fix the law constant. -/
theorem realize_lawConst (b : HahnSeries ℝ κ) : F.realize b F.lawConst = F.lawConst :=
  F.realize_of_map_eq_C b F.map_lawConst

/-- Realization is additive on a ball of realization. -/
theorem realize_add {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ) (hρ : F.IsBallRadius ρ)
    (f g : L) : F.realize b (f + g) = F.realize b f + F.realize b g := by
  have hf := F.absValTendsToZero_realizeTerm hb hρ f
  have hg := F.absValTendsToZero_realizeTerm hb hρ g
  have hfg := F.absValTendsToZero_realizeTerm hb hρ (f + g)
  rw [realize_eq hf, realize_eq hg, realize_eq hfg, ← HahnSeries.SummableFamily.hsum_add]
  congr 1
  ext e : 1
  simp only [AbsValTendsToZero.family_apply, HahnSeries.SummableFamily.add_apply, realizeTerm,
    map_add, AddMemClass.coe_add, add_mul]

/-- The terms of the realization of a product are the sums of products of terms along the antidiagonals. -/
theorem realizeTerm_mul (b : HahnSeries ℝ κ) (f g : L) (e : ℕ) :
    F.realizeTerm b (f * g) e =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F.realizeTerm b f p.1 * F.realizeTerm b g p.2 := by
  rw [realizeTerm, map_mul, PowerSeries.coeff_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, realizeTerm, realizeTerm, MulMemClass.coe_mul, pow_add]
  ring

/-- Realization is multiplicative on a ball of realization: the Cauchy product. -/
theorem realize_mul {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ) (hρ : F.IsBallRadius ρ)
    (f g : L) : F.realize b (f * g) = F.realize b f * F.realize b g := by
  have hf := F.absValTendsToZero_realizeTerm hb hρ f
  have hg := F.absValTendsToZero_realizeTerm hb hρ g
  have hfg := F.absValTendsToZero_realizeTerm hb hρ (f * g)
  rw [realize_eq hf, realize_eq hg, realize_eq hfg, ← HahnSeries.SummableFamily.hsum_mul]
  refine hsum_eq_of_antidiagonal _ _ fun e => ?_
  rw [AbsValTendsToZero.family_apply, F.realizeTerm_mul]
  rfl

/-- **Section 21.3, Part 1, the realization is an embedding** (Volume 10). For `|b| ≤ ρ` on a ball of realization, `Q_b` is a `k`-algebra map `L → Ω`. -/
noncomputable def realizeAlgHom {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) : L →ₐ[k] HahnSeries ℝ κ where
  toFun := F.realize b
  map_one' := F.realize_one b
  map_mul' := F.realize_mul hb hρ
  map_zero' := F.realize_zero b
  map_add' := F.realize_add hb hρ
  commutes' := F.realize_algebraMap b

@[simp]
theorem coe_realizeAlgHom {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) : ⇑(F.realizeAlgHom hb hρ) = F.realize b :=
  rfl

/-- **Section 21.3, Part 1, (a)** (Volume 10). Let `α` be a formal flow of `L`, `ρ` with `ρ ≤ cap` and `ρ < r`, and `|b| ≤ ρ`. Then the realization `Q_b(f) = Σ_e coeff_e α(f) b^e` is a `k`-algebra map `L → Ω`. -/
theorem realize_algHom {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) : ∃ Q : L →ₐ[k] HahnSeries ℝ κ, ⇑Q = F.realize b :=
  ⟨F.realizeAlgHom hb hρ, rfl⟩

/-- `Q_b(f) - f` is the sum of the terms of index `e ≥ 1`, and is bounded by `|f| (ρ/t)` for a flow norm-nonincreasing at `t ≥ ρ`. -/
theorem absVal_realize_sub_le_of_isNormNonincreasingAt {b : HahnSeries ℝ κ} {ρ t : ℝ≥0}
    (hb : absVal b ≤ ρ) (hρ : F.IsBallRadius ρ) (hρt : ρ ≤ t)
    (ht : IsNormNonincreasingAt L F.toAlgHom t) (f : L) :
    absVal (F.realize b f - (f : HahnSeries ℝ κ)) ≤ ρ / t * absVal (f : HahnSeries ℝ κ) := by
  classical
  have hf := F.absValTendsToZero_realizeTerm hb hρ f
  have hsub : F.realize b f - (f : HahnSeries ℝ κ) =
      (hf.family - HahnSeries.SummableFamily.single 0 (f : HahnSeries ℝ κ)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, realize_eq hf]
  rw [hsub]
  refine absVal_hsum_le _ fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, realizeTerm_zero, sub_self, map_zero]
    exact zero_le
  · rw [Pi.single_eq_of_ne he, sub_zero, mul_comm]
    refine (F.absVal_realizeTerm_le hb hρt ht f e).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    exact pow_le_of_le_one zero_le (div_le_one_of_le₀ hρt zero_le) he

/-- **Section 21.3, Part 1, (b), the bound** (Volume 10). For `|b| ≤ ρ` on a ball of realization, `|Q_b(f) - f| ≤ (ρ / radius) |f|`. -/
theorem absVal_realize_sub_le {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) (f : L) :
    absVal (F.realize b f - (f : HahnSeries ℝ κ)) ≤ ρ / F.radius * absVal (f : HahnSeries ℝ κ) :=
  F.absVal_realize_sub_le_of_isNormNonincreasingAt hb hρ hρ.le_radius
    F.isNormNonincreasingAt_radius f

/-- The realization does not increase absolute values: `|Q_b(f)| ≤ |f|`. -/
theorem absVal_realize_le {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) (f : L) : absVal (F.realize b f) ≤ absVal (f : HahnSeries ℝ κ) := by
  obtain ⟨t, hρt, ht⟩ := hρ.exists_lt
  have h := F.absVal_realize_sub_le_of_isNormNonincreasingAt hb hρ hρt.le ht f
  have hq : ρ / t ≤ 1 := div_le_one_of_le₀ hρt.le zero_le
  calc absVal (F.realize b f) = absVal (F.realize b f - (f : HahnSeries ℝ κ) + (f : HahnSeries ℝ κ)) := by
        rw [sub_add_cancel]
    _ ≤ max (absVal (F.realize b f - (f : HahnSeries ℝ κ))) (absVal (f : HahnSeries ℝ κ)) :=
        Valuation.map_add _ _ _
    _ ≤ absVal (f : HahnSeries ℝ κ) :=
        max_le (h.trans (mul_le_of_le_one_left zero_le hq)) le_rfl

/-- **Section 21.3, Part 1, (b), isometry** (Volume 10). For `|b| ≤ ρ` on a ball of realization, `Q_b` is isometric: `|Q_b(f)| = |f|`. The book takes `b` a Gauss element of radius `ρ`; the proof uses only `|b| ≤ ρ`. -/
theorem absVal_realize {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hb : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) (f : L) : absVal (F.realize b f) = absVal (f : HahnSeries ℝ κ) := by
  refine le_antisymm (F.absVal_realize_le hb hρ f) ?_
  rcases eq_or_ne f 0 with rfl | hf
  · rw [ZeroMemClass.coe_zero, map_zero]
    exact zero_le
  set Q := F.realizeAlgHom hb hρ
  have h1 : absVal (Q f) * absVal (Q f⁻¹) = 1 := by
    rw [← map_mul, ← map_mul Q, mul_inv_cancel₀ hf, map_one, map_one]
  have h2 : absVal (Q f⁻¹) ≤ (absVal (f : HahnSeries ℝ κ))⁻¹ := by
    have := F.absVal_realize_le hb hρ f⁻¹
    rwa [IntermediateField.coe_inv, map_inv₀] at this
  have hf0 : absVal (f : HahnSeries ℝ κ) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact_mod_cast hf
  calc absVal (f : HahnSeries ℝ κ) = absVal (f : HahnSeries ℝ κ) * (absVal (Q f) * absVal (Q f⁻¹)) := by
        rw [h1, mul_one]
    _ ≤ absVal (f : HahnSeries ℝ κ) * (absVal (Q f) * (absVal (f : HahnSeries ℝ κ))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 zero_le) zero_le
    _ = absVal (F.realize b f) := by
        rw [mul_comm (absVal (Q f)), ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
        rfl

/-- A Gauss element `b` of radius `ρ` over `L` stays Gauss over the image `Q_b(L)`, for `0 < ρ` on a ball of realization: `|Σ_d Q_b(P_d) b^d| = max_d |P_d| ρ^d` for every polynomial `P` over `L`. -/
theorem absVal_eval₂_realize {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hbρ : absVal b ≤ ρ)
    (hρ : F.IsBallRadius ρ) (hb : IsGaussTuple L ![b] ![ρ]) (P : MvPolynomial (Fin 1) L) :
    absVal (MvPolynomial.eval₂ (F.realizeAlgHom hbρ hρ).toRingHom ![b] P) =
      gaussNorm P ![ρ] := by
  classical
  set Q := F.realizeAlgHom hbρ hρ
  obtain ⟨t, hρt, ht⟩ := hρ.exists_lt
  have hq : ρ / t < 1 := (div_lt_one (zero_le.trans_lt hρt)).2 hρt
  have hP : absVal (MvPolynomial.aeval ![b] P) = gaussNorm P ![ρ] := hb P
  have hdiff : absVal (MvPolynomial.eval₂ Q.toRingHom ![b] P - MvPolynomial.aeval ![b] P) ≤
      ρ / t * gaussNorm P ![ρ] := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
      ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le _ fun d hd => ?_
    rw [← sub_mul, map_mul, map_prod]
    have hQ : absVal (Q.toRingHom (P.coeff d) - algebraMap L (HahnSeries ℝ κ) (P.coeff d)) ≤
        ρ / t * absVal ((P.coeff d : L) : HahnSeries ℝ κ) :=
      F.absVal_realize_sub_le_of_isNormNonincreasingAt hbρ hρ hρt.le ht _
    have hprod : ∏ i ∈ d.support, absVal (![b] i ^ d i) ≤ d.prod fun i e => ![ρ] i ^ e := by
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le) fun i _ => ?_
      rw [map_pow]
      refine pow_le_pow_left₀ zero_le ?_ _
      rw [Subsingleton.elim i 0]
      exact hbρ
    calc _ ≤ ρ / t * absVal ((P.coeff d : L) : HahnSeries ℝ κ) *
          d.prod fun i e => ![ρ] i ^ e := mul_le_mul' hQ hprod
      _ = ρ / t * (absVal ((P.coeff d : L) : HahnSeries ℝ κ) * d.prod fun i e => ![ρ] i ^ e) :=
          mul_assoc _ _ _
      _ ≤ ρ / t * gaussNorm P ![ρ] :=
          mul_le_mul_of_nonneg_left (coeff_mul_le_gaussNorm P ![ρ] d) zero_le
  have hsplit : MvPolynomial.eval₂ Q.toRingHom ![b] P =
      MvPolynomial.aeval ![b] P +
        (MvPolynomial.eval₂ Q.toRingHom ![b] P - MvPolynomial.aeval ![b] P) := by ring
  rcases eq_or_ne (gaussNorm P ![ρ]) 0 with h0 | h0
  · rw [h0, mul_zero] at hdiff
    rw [h0, hsplit]
    exact le_antisymm ((Valuation.map_add _ _ _).trans (max_le (hP.trans h0).le hdiff)) zero_le
  · rw [hsplit, Valuation.map_add_eq_of_lt_left, hP]
    rw [hP]
    exact hdiff.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hq)

/-- **Section 21.3, Part 1, (c)** (Volume 10). Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`, so that the model is large. Let `α` be a formal flow of a subfield `L` with `trdeg_k L ≤ ℵ₀`, `ρ > 0` with `ρ ≤ cap` and `ρ < r`, and `b` a Gauss element of radius `ρ` over `L`. Then there is an isometric automorphism `g` of `Ω` that fixes `k`, agrees with the realization `Q_b` on `L`, and fixes `b`. -/
theorem exists_flow_realize {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    {b : HahnSeries ℝ κ} {ρ : ℝ≥0} (hρ0 : 0 < ρ) (hρ : F.IsBallRadius ρ)
    (hb : IsGaussTuple L ![b] ![ρ]) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ FixesGround k g ∧
      (∀ f : L, g f = F.realize b f) ∧ g b = b := by
  have hbρ : absVal b ≤ ρ := by simpa using (hb.absVal_eq 0).le
  obtain ⟨j, hj, hjL, hjb⟩ := exists_isIsometric_of_isGaussTuple h0 h1 hL hb
    (by intro i; fin_cases i; exact hρ0) (F.absVal_eval₂_realize hbρ hρ hb)
  refine ⟨j, hj, fun c => ?_, fun f => hjL f, by simpa using hjb 0⟩
  have := hjL (algebraMap k L c)
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_realizeAlgHom, realize_algebraMap] at this
  exact this

end FormalFlow

end Singularity.Charts
