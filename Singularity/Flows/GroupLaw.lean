/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Singularity.Flows.Radius
import Singularity.Flows.Taylor
import Singularity.Flows.Twist

/-!
# The axioms of an approximate flow as a group law

This file proves Proposition 18.3.6 and Lemma 18.3.7 of Volume 10. Let `v` be a rank one valuation of a field `K`, written multiplicatively, and `θ` a Hasse-Schmidt map of `K` with `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, which holds under (F1) at `Λ`. Gauss norms are Mathlib's `PowerSeries.gaussNorm` in one variable and `MvPowerSeries.gaussNorm` with both weights `Λ` in the two variables `s` and `t`.

(a) `‖θ(g)‖_Λ = |g|`, and the coefficientwise extension `K[[s]] → K[[s, t]]` of `θ` keeps the Gauss norm of every series. A series `h` has finite norm exactly when its image has, and then the norms agree; when the norm is infinite, Mathlib's `gaussNorm` gives the value `0` on both sides, so the equality holds for all `h`.

(b) Under (F1) and (F4), `‖θ(g) - g‖_Λ < |g|` for `g ≠ 0`.

(c) Condition (F2) holds with the constant `c₀` if and only if `‖θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)‖_Λ ≤ c₀ |g|` for all `g`.

Lemma 18.3.7 says that the error does not accumulate under composition. For `Φ_j(g) = θ^{(t_1)} ∘ ⋯ ∘ θ^{(t_j)}(g)` in `j` variables, `‖Φ_j(g) - θ^{(t_1 + ⋯ + t_j)}(g)‖_Λ ≤ c₀ |g|`. It is proved coefficient by coefficient: the coefficient of `t_1^{m_1} ⋯ t_j^{m_j}` in the difference is `θ_{m_1} ⋯ θ_{m_j} g` minus the multinomial coefficient of `m_1, ..., m_j` times `θ_{m_1 + ⋯ + m_j} g`, and the induction on `j` uses (F2) once per step. In one variable the coefficient of `t^m` in the `k`-fold composite `θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g)` is `k^m θ_m g` up to the same error. In characteristic `p` the factor `p^m` vanishes for `m ≥ 1`, so the `p`-fold composite satisfies `‖θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g) - g‖_Λ ≤ c₀ |g|`.

## Main definitions

* `Singularity.HasseSchmidtMap.groupLawDefect θ g`: the series `θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)` in `K[[s, t]]`, where `θ^{(t)}` is applied coefficientwise to `θ^{(s)}(g)`.
* `Singularity.HasseSchmidtMap.iterCoeff θ ms g`: the coefficient `θ_{m_1} ⋯ θ_{m_j} g` of `Φ_j(g)` for the list `ms = [m_1, ..., m_j]`.
* `Singularity.HasseSchmidtMap.iterate θ k g`: the `k`-fold composite `θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g)` in `K[[t]]`, with coefficients `Singularity.HasseSchmidtMap.iterateCoeff`.

## Main results

* `Singularity.HasseSchmidtMap.coeff_groupLawDefect`: the coefficient of `s^l t^m` in it is `θ_m θ_l g - binom(m + l, l) θ_{m+l} g`.
* `Singularity.HasseSchmidtMap.IsIsometricAt.gaussNorm_eq`: Proposition 18.3.6(a), `‖θ(g)‖_Λ = |g|`.
* `Singularity.HasseSchmidtMap.IsIsometricAt.gaussNorm_extendCoeffwise`: Proposition 18.3.6(a), `‖θ(h)‖_Λ = ‖h‖_Λ` for `h` in `K[[s]]` of finite norm.
* `Singularity.HasseSchmidtMap.IsIsometricAt.hasGaussNorm_extendCoeffwise_iff` and `Singularity.HasseSchmidtMap.IsIsometricAt.gaussNorm_extendCoeffwise_eq`: Proposition 18.3.6(a) for every `h` in `K[[s]]`, of finite or infinite norm.
* `Singularity.HasseSchmidtMap.gaussNorm_sub_C_lt`: Proposition 18.3.6(b).
* `Singularity.HasseSchmidtMap.IsIsometricAt.approxFlow_groupLaw_iff`: Proposition 18.3.6(c).
* `Singularity.HasseSchmidtMap.IsIsometricAt.approxFlow_iterate`: Lemma 18.3.7 in `j` variables.
* `Singularity.HasseSchmidtMap.IsIsometricAt.iterateCoeff_sub_le`: Lemma 18.3.7 for the `k`-fold composite in one variable.
* `Singularity.HasseSchmidtMap.IsIsometricAt.gaussNorm_iterate_sub_C_le` and `Singularity.IsApproximateFlow.gaussNorm_iterate_sub_C_le`: Lemma 18.3.7 for the `p`-fold composite.
-/

open NNReal Filter Topology

namespace Singularity

/-- The weight `n.prod (fun _ e => c^e)` of the exponent `n` in two variables of the same weight `c` is `c^{n_t + n_s}`. -/
theorem prod_pow_eq_pow_add (n : Unit ⊕ Unit →₀ ℕ) (c : ℝ) :
    n.prod (fun _ e => c ^ e) = c ^ (n (Sum.inr ()) + n (Sum.inl ())) := by
  simp [Finsupp.prod_pow, Fintype.prod_sum_type, pow_add, mul_comm]

namespace HasseSchmidtMap

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} (θ : HasseSchmidtMap K) {Λ : ℝ≥0}

/-- The series `θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)` in `K[[s, t]]`, with `s = X (inl ())` and `t = X (inr ())`: `θ^{(t)}` applied coefficientwise to `θ^{(s)}(g)`, minus `θ(g)` at `s + t`. It vanishes for all `g` exactly when `θ` is iterative (`HasseSchmidtMap.isIterative_iff`). -/
noncomputable def groupLawDefect (g : K) : MvPowerSeries (Unit ⊕ Unit) K :=
  extendCoeffwise θ.toRingHom (θ.toRingHom g) -
    MvPowerSeries.subst (fun _ => (MvPowerSeries.X (Sum.inl ()) + MvPowerSeries.X (Sum.inr ()) :
      MvPowerSeries (Unit ⊕ Unit) K)) (θ.toRingHom g)

/-- The coefficient of `s^l t^m` in `θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)` is `θ_m θ_l g - binom(m + l, l) θ_{m+l} g`. -/
theorem coeff_groupLawDefect (g : K) (n : Unit ⊕ Unit →₀ ℕ) :
    MvPowerSeries.coeff n (θ.groupLawDefect g) =
      θ.coeff (n (Sum.inr ())) (θ.coeff (n (Sum.inl ())) g) -
        ((n (Sum.inr ()) + n (Sum.inl ())).choose (n (Sum.inl ())) : K) *
          θ.coeff (n (Sum.inr ()) + n (Sum.inl ())) g := by
  conv_lhs => rw [eq_sumSplit_symm n]
  rw [groupLawDefect, map_sub, θ.coeff_extendCoeffwise_apply, coeff_subst_inl_add_inr,
    add_comm (n (Sum.inl ())), Nat.choose_symm_add]
  rfl

/-- The coefficient of `s^l t^m` in the coefficientwise extension of `θ` to `K[[s]]` is `θ_m(h_l)`. -/
theorem coeff_extendCoeffwise_eq (f : PowerSeries K) (n : Unit ⊕ Unit →₀ ℕ) :
    MvPowerSeries.coeff n (extendCoeffwise θ.toRingHom f) =
      θ.coeff (n (Sum.inr ())) (PowerSeries.coeff (n (Sum.inl ())) f) := by
  conv_lhs => rw [eq_sumSplit_symm n]
  rw [coeff_extendCoeffwise, AddEquiv.apply_symm_apply]
  rfl

variable {θ}

/-- Proposition 18.3.6(a): if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then `θ(g)` has finite Gauss norm. -/
theorem IsIsometricAt.hasGaussNorm (h : θ.IsIsometricAt v Λ) (g : K) :
    PowerSeries.HasGaussNorm (fun a => (v a : ℝ)) Λ (θ.toRingHom g) := by
  refine ⟨v g, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact_mod_cast h g m

/-- Proposition 18.3.6(a): if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then `‖θ(g)‖_Λ = |g|`, so `θ` is an isometry of `K` into the series of finite Gauss norm. -/
theorem IsIsometricAt.gaussNorm_eq (h : θ.IsIsometricAt v Λ) (g : K) :
    PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ (θ.toRingHom g) = v g := by
  rw [PowerSeries.gaussNorm_eq]
  refine le_antisymm (ciSup_le fun m => by exact_mod_cast h g m) ?_
  refine le_ciSup_of_le (h.hasGaussNorm g) 0 ?_
  rw [pow_zero, mul_one, ← θ.coeff_apply, θ.coeff_zero_apply]

/-- Proposition 18.3.6(a): if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then the coefficientwise extension `K[[s]] → K[[s, t]]` of `θ` keeps the Gauss norm, `‖θ(h)‖_Λ = ‖h‖_Λ`, for `h` of finite norm. -/
theorem IsIsometricAt.gaussNorm_extendCoeffwise (h : θ.IsIsometricAt v Λ) {f : PowerSeries K}
    (hf : PowerSeries.HasGaussNorm (fun a => (v a : ℝ)) Λ f) :
    MvPowerSeries.HasGaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ))
        (extendCoeffwise θ.toRingHom f) ∧
      MvPowerSeries.gaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ))
        (extendCoeffwise θ.toRingHom f) = PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ f := by
  have hterm : ∀ n : Unit ⊕ Unit →₀ ℕ,
      (v (MvPowerSeries.coeff n (extendCoeffwise θ.toRingHom f)) : ℝ) *
          n.prod (fun _ e => (Λ : ℝ) ^ e) ≤ PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ f := by
    intro n
    rw [coeff_extendCoeffwise_eq, prod_pow_eq_pow_add]
    have h1 : v (θ.coeff (n (Sum.inr ())) (PowerSeries.coeff (n (Sum.inl ())) f)) *
        Λ ^ (n (Sum.inr ()) + n (Sum.inl ())) ≤
          v (PowerSeries.coeff (n (Sum.inl ())) f) * Λ ^ n (Sum.inl ()) := by
      rw [pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h _ _) zero_le
    refine le_trans ?_ (PowerSeries.le_gaussNorm _ _ _ hf (n (Sum.inl ())))
    exact_mod_cast h1
  have hbdd : MvPowerSeries.HasGaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ))
      (extendCoeffwise θ.toRingHom f) := ⟨_, by rintro _ ⟨n, rfl⟩; exact hterm n⟩
  refine ⟨hbdd, le_antisymm (ciSup_le hterm) ?_⟩
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun i => ?_
  have := MvPowerSeries.le_gaussNorm _ _ _ hbdd (Finsupp.single (Sum.inl ()) i)
  simpa [coeff_extendCoeffwise_eq, prod_pow_eq_pow_add, θ.coeff_zero_apply] using this

/-- Proposition 18.3.6(a): if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then the coefficientwise extension of `θ` to `K[[s]]` has finite Gauss norm at `h` exactly when `h` has. The coefficient of `s^l t^0` in `θ(h)` is `h_l`, so a bound for `θ(h)` bounds `h`. -/
theorem IsIsometricAt.hasGaussNorm_extendCoeffwise_iff (h : θ.IsIsometricAt v Λ)
    (f : PowerSeries K) :
    MvPowerSeries.HasGaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ))
        (extendCoeffwise θ.toRingHom f) ↔
      PowerSeries.HasGaussNorm (fun a => (v a : ℝ)) Λ f := by
  refine ⟨fun ⟨B, hB⟩ => ⟨B, ?_⟩, fun hf => (h.gaussNorm_extendCoeffwise hf).1⟩
  rintro _ ⟨i, rfl⟩
  have := hB ⟨Finsupp.single (Sum.inl ()) i, rfl⟩
  simpa [coeff_extendCoeffwise_eq, prod_pow_eq_pow_add, θ.coeff_zero_apply] using this

/-- Proposition 18.3.6(a) for all `h`: if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then the coefficientwise extension `K[[s]] → K[[s, t]]` of `θ` keeps the Gauss norm, `‖θ(h)‖_Λ = ‖h‖_Λ`. For `h` of infinite norm both sides are infinite by `Singularity.HasseSchmidtMap.IsIsometricAt.hasGaussNorm_extendCoeffwise_iff`, and both are the value `0` that Mathlib's `gaussNorm` takes for an unbounded series. -/
theorem IsIsometricAt.gaussNorm_extendCoeffwise_eq (h : θ.IsIsometricAt v Λ) (f : PowerSeries K) :
    MvPowerSeries.gaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ))
        (extendCoeffwise θ.toRingHom f) = PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ f := by
  by_cases hf : PowerSeries.HasGaussNorm (fun a => (v a : ℝ)) Λ f
  · exact (h.gaussNorm_extendCoeffwise hf).2
  · have hf' := mt (h.hasGaussNorm_extendCoeffwise_iff f).1 hf
    rw [PowerSeries.gaussNorm_eq, Real.iSup_of_not_bddAbove hf]
    exact Real.iSup_of_not_bddAbove hf'

/-- Proposition 18.3.6(b): under (F1) and (F4) at `Λ`, `‖θ(g) - g‖_Λ < |g|` for `g ≠ 0`. -/
theorem gaussNorm_sub_C_lt
    (hlt : ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (θ.coeff m g) * Λ ^ m < v g) {g : K}
    (htend : Tendsto (fun m : ℕ => v (θ.coeff m g) * Λ ^ m) atTop (𝓝 0)) (hg : g ≠ 0) :
    PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ (θ.toRingHom g - PowerSeries.C g) < v g := by
  set a : ℕ → ℝ≥0 := fun m => v (PowerSeries.coeff m (θ.toRingHom g - PowerSeries.C g)) * Λ ^ m
  have hpos : 0 < v g := v.pos_iff.2 hg
  have ha : ∀ m, a m ≤ v (θ.coeff m g) * Λ ^ m ∧ a m < v g := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [a, map_sub, PowerSeries.coeff_C, ite_true, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← θ.coeff_apply, θ.coeff_zero_apply,
        sub_self, v.map_zero, zero_mul]
      exact ⟨zero_le, hpos⟩
    · have he : a m = v (θ.coeff m g) * Λ ^ m := by
        simp only [a, map_sub, PowerSeries.coeff_C, hm.ne', ite_false, sub_zero, θ.coeff_apply]
      rw [he]
      exact ⟨le_rfl, hlt g hg m hm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds (half_pos hpos)))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.range (N + 1)) a ⟨0, by simp⟩
  have hB : max (a i) (v g / 2) < v g := max_lt (ha i).2 (half_lt_self hpos)
  have hle : ∀ m, a m ≤ max (a i) (v g / 2) := by
    intro m
    rcases le_or_gt m N with hm | hm
    · exact le_max_of_le_left (hi m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))
    · exact le_max_of_le_right ((ha m).1.trans (hN m hm.le).le)
  rw [PowerSeries.gaussNorm_eq]
  refine lt_of_le_of_lt (ciSup_le fun m => ?_) (show ((max (a i) (v g / 2) : ℝ≥0) : ℝ) < v g
    by exact_mod_cast hB)
  exact_mod_cast hle m

/-- Under `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, each term of (F2) is at most `|g|`. -/
theorem IsIsometricAt.almostAdditive_le (h : θ.IsIsometricAt v Λ) (g : K) (l m : ℕ) :
    v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) * Λ ^ (m + l) ≤
      v g := by
  refine (valuation_sub_mul_le v _ _ _).trans (max_le ?_ ?_)
  · calc v (θ.coeff m (θ.coeff l g)) * Λ ^ (m + l)
        = v (θ.coeff m (θ.coeff l g)) * Λ ^ m * Λ ^ l := by rw [pow_add, mul_assoc]
      _ ≤ v (θ.coeff l g) * Λ ^ l := mul_le_mul_of_nonneg_right (h _ m) zero_le
      _ ≤ v g := h g l
  · rw [v.map_mul, mul_assoc]
    exact (mul_le_of_le_one_left' (valuation_natCast_le_one v _)).trans (h g (m + l))

/-- If `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then `θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)` has finite Gauss norm. -/
theorem IsIsometricAt.hasGaussNorm_groupLawDefect (h : θ.IsIsometricAt v Λ) (g : K) :
    MvPowerSeries.HasGaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ)) (θ.groupLawDefect g) := by
  refine ⟨v g, ?_⟩
  rintro _ ⟨n, rfl⟩
  simp only [coeff_groupLawDefect, prod_pow_eq_pow_add]
  exact_mod_cast h.almostAdditive_le g _ _

/-- Proposition 18.3.6(c): if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, then (F2) holds with the constant `c₀` if and only if `‖θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)‖_Λ ≤ c₀ |g|` for all `g`, the norm taken in the two variables `s` and `t`. -/
theorem IsIsometricAt.approxFlow_groupLaw_iff (h : θ.IsIsometricAt v Λ) (c₀ : ℝ≥0) :
    (∀ (g : K) (l m : ℕ),
      v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) *
        Λ ^ (m + l) ≤ c₀ * v g) ↔
      ∀ g : K, MvPowerSeries.gaussNorm (fun a => (v a : ℝ)) (fun _ => (Λ : ℝ))
        (θ.groupLawDefect g) ≤ c₀ * v g := by
  refine ⟨fun hc g => ciSup_le fun n => ?_, fun hc g l m => ?_⟩
  · simp only [coeff_groupLawDefect, prod_pow_eq_pow_add]
    exact_mod_cast hc g _ _
  · let n : Unit ⊕ Unit →₀ ℕ := Finsupp.single (Sum.inl ()) l + Finsupp.single (Sum.inr ()) m
    have e1 : n (Sum.inl ()) = l := by simp [n]
    have e2 : n (Sum.inr ()) = m := by simp [n]
    have hle := (MvPowerSeries.le_gaussNorm _ _ _ (h.hasGaussNorm_groupLawDefect g) n).trans (hc g)
    simp only [coeff_groupLawDefect, prod_pow_eq_pow_add, e1, e2] at hle
    exact_mod_cast hle

variable (θ)

/-- The coefficient `θ_{m_1} θ_{m_2} ⋯ θ_{m_j} g` of `t_1^{m_1} ⋯ t_j^{m_j}` in `Φ_j(g) = θ^{(t_1)} ∘ ⋯ ∘ θ^{(t_j)}(g)`, for the list `[m_1, ..., m_j]`. Here `θ^{(t_j)}` is applied first and each later map coefficientwise. -/
noncomputable def iterCoeff (ms : List ℕ) (g : K) : K :=
  ms.foldr (fun m x => θ.coeff m x) g

/-- The coefficient of `t^m` in the `k`-fold composite `θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g)`, each later map applied coefficientwise. The composite of no maps is `g`, and the coefficient of `t^m` in `∑_b θ(h_b) t^b` is `∑_{a + b = m} θ_a(h_b)`. -/
noncomputable def iterateCoeff : ℕ → ℕ → K → K
  | 0, m, g => if m = 0 then g else 0
  | k + 1, m, g => ∑ x ∈ Finset.antidiagonal m, θ.coeff x.1 (iterateCoeff k x.2 g)

/-- The `k`-fold composite `θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g)` in `K[[t]]`, each later map applied coefficientwise. -/
noncomputable def iterate (k : ℕ) (g : K) : PowerSeries K :=
  PowerSeries.mk fun m => θ.iterateCoeff k m g

theorem iterateCoeff_zero_right (k : ℕ) (g : K) : θ.iterateCoeff k 0 g = g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterateCoeff, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ih]
    exact θ.coeff_zero_apply g

variable {θ}

/-- Lemma 18.3.7: if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, and (F2) holds with the constant `c₀`, then `‖Φ_j(g) - θ^{(t_1 + ⋯ + t_j)}(g)‖_Λ ≤ c₀ |g|` in `j` variables, coefficient by coefficient. The coefficient of `t_1^{m_1} ⋯ t_j^{m_j}` in `θ^{(t_1 + ⋯ + t_j)}(g)` is the multinomial coefficient of `m_1, ..., m_j` times `θ_{m_1 + ⋯ + m_j} g`. -/
theorem IsIsometricAt.approxFlow_iterate (h : θ.IsIsometricAt v Λ) {c₀ : ℝ≥0}
    (hc : ∀ (g : K) (l m : ℕ),
      v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) *
        Λ ^ (m + l) ≤ c₀ * v g) (ms : List ℕ) (g : K) :
    v (θ.iterCoeff ms g - (ms.multinomial : K) * θ.coeff ms.sum g) * Λ ^ ms.sum ≤ c₀ * v g := by
  induction ms generalizing g with
  | nil => simp [iterCoeff, List.multinomial, Finsupp.multinomial, θ.coeff_zero_apply]
  | cons m ms ih =>
    have hch : (m + ms.sum).choose m = (m + ms.sum).choose ms.sum := Nat.choose_symm_add
    have hM : θ.coeff m ((ms.multinomial : K) * θ.coeff ms.sum g) =
        ms.multinomial * θ.coeff m (θ.coeff ms.sum g) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    have he : θ.iterCoeff (m :: ms) g - ((m :: ms).multinomial : K) * θ.coeff (m :: ms).sum g =
        (ms.multinomial : K) * (θ.coeff m (θ.coeff ms.sum g) -
          ((m + ms.sum).choose ms.sum : K) * θ.coeff (m + ms.sum) g) +
          θ.coeff m (θ.iterCoeff ms g - (ms.multinomial : K) * θ.coeff ms.sum g) := by
      rw [List.multinomial_cons, List.sum_cons, hch, map_sub, hM]
      simp only [iterCoeff, List.foldr_cons]
      push_cast
      ring
    rw [he, List.sum_cons]
    refine (valuation_add_mul_le v _ _ _).trans (max_le ?_ ?_)
    · rw [v.map_mul, mul_assoc]
      exact (mul_le_of_le_one_left' (valuation_natCast_le_one v _)).trans (hc g ms.sum m)
    · calc v (θ.coeff m (θ.iterCoeff ms g - (ms.multinomial : K) * θ.coeff ms.sum g)) *
            Λ ^ (m + ms.sum)
          = v (θ.coeff m (θ.iterCoeff ms g - (ms.multinomial : K) * θ.coeff ms.sum g)) *
            Λ ^ m * Λ ^ ms.sum := by rw [pow_add, mul_assoc]
        _ ≤ v (θ.iterCoeff ms g - (ms.multinomial : K) * θ.coeff ms.sum g) * Λ ^ ms.sum :=
          mul_le_mul_of_nonneg_right (h _ m) zero_le
        _ ≤ c₀ * v g := ih g

/-- Lemma 18.3.7 in one variable: if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, and (F2) holds with the constant `c₀`, then the coefficient of `t^m` in the `k`-fold composite `θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g)` is `k^m θ_m g` up to an error `e` with `|e| Λ^m ≤ c₀ |g|`. -/
theorem IsIsometricAt.iterateCoeff_sub_le (h : θ.IsIsometricAt v Λ) {c₀ : ℝ≥0}
    (hc : ∀ (g : K) (l m : ℕ),
      v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) *
        Λ ^ (m + l) ≤ c₀ * v g) (k m : ℕ) (g : K) :
    v (θ.iterateCoeff k m g - (k : K) ^ m * θ.coeff m g) * Λ ^ m ≤ c₀ * v g := by
  induction k generalizing m g with
  | zero =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [iterateCoeff, θ.coeff_zero_apply]
    · simp [iterateCoeff, hm.ne']
  | succ k ih =>
    have hsum : ((k + 1 : ℕ) : K) ^ m =
        ∑ x ∈ Finset.antidiagonal m, (k : K) ^ x.2 * ((x.1 + x.2).choose x.2 : K) := by
      rw [Nat.cast_succ, add_comm, (Commute.all _ _).add_pow']
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [hx, Nat.choose_symm_of_eq_add hx.symm, one_pow, one_mul, nsmul_eq_mul, mul_comm]
    have he : θ.iterateCoeff (k + 1) m g - ((k + 1 : ℕ) : K) ^ m * θ.coeff m g =
        ∑ x ∈ Finset.antidiagonal m, ((k : K) ^ x.2 * (θ.coeff x.1 (θ.coeff x.2 g) -
          ((x.1 + x.2).choose x.2 : K) * θ.coeff (x.1 + x.2) g) +
          θ.coeff x.1 (θ.iterateCoeff k x.2 g - (k : K) ^ x.2 * θ.coeff x.2 g)) := by
      rw [iterateCoeff, hsum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      have hM : θ.coeff x.1 ((k : K) ^ x.2 * θ.coeff x.2 g) =
          (k : K) ^ x.2 * θ.coeff x.1 (θ.coeff x.2 g) := by
        rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [map_sub, hM, hx]
      ring
    rw [he]
    rcases eq_zero_or_pos (Λ ^ m) with h0 | hpos
    · rw [h0, mul_zero]
      exact zero_le
    rw [← le_div_iff₀ hpos]
    refine v.map_sum_le fun x hx => (le_div_iff₀ hpos).2 ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [← hx]
    refine (valuation_add_mul_le v _ _ _).trans (max_le ?_ ?_)
    · rw [v.map_mul, mul_assoc, v.map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le (valuation_natCast_le_one v k))).trans
        (hc g x.2 x.1)
    · calc v (θ.coeff x.1 (θ.iterateCoeff k x.2 g - (k : K) ^ x.2 * θ.coeff x.2 g)) *
            Λ ^ (x.1 + x.2)
          = v (θ.coeff x.1 (θ.iterateCoeff k x.2 g - (k : K) ^ x.2 * θ.coeff x.2 g)) *
            Λ ^ x.1 * Λ ^ x.2 := by rw [pow_add, mul_assoc]
        _ ≤ v (θ.iterateCoeff k x.2 g - (k : K) ^ x.2 * θ.coeff x.2 g) * Λ ^ x.2 :=
          mul_le_mul_of_nonneg_right (h _ x.1) zero_le
        _ ≤ c₀ * v g := ih x.2 g

/-- Lemma 18.3.7, the `p`-fold composite: in characteristic `p`, if `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, and (F2) holds with the constant `c₀`, then `‖θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g) - g‖_Λ ≤ c₀ |g|` for the `p`-fold composite. -/
theorem IsIsometricAt.gaussNorm_iterate_sub_C_le (p : ℕ) [CharP K p] (h : θ.IsIsometricAt v Λ)
    {c₀ : ℝ≥0} (hc : ∀ (g : K) (l m : ℕ),
      v (θ.coeff m (θ.coeff l g) - ((m + l).choose l : K) * θ.coeff (m + l) g) *
        Λ ^ (m + l) ≤ c₀ * v g) (g : K) :
    PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ (θ.iterate p g - PowerSeries.C g) ≤
      c₀ * v g := by
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [iterate, map_sub, PowerSeries.coeff_mk, iterateCoeff_zero_right,
      PowerSeries.coeff_C, ite_true, sub_self, v.map_zero, NNReal.coe_zero, zero_mul]
    positivity
  · have hle := h.iterateCoeff_sub_le hc p m g
    rw [CharP.cast_eq_zero, zero_pow hm.ne', zero_mul, sub_zero] at hle
    simp only [iterate, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C, hm.ne', ite_false,
      sub_zero]
    exact_mod_cast hle

end HasseSchmidtMap

section ApproximateFlow

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {Λ : ℝ≥0}

/-- An approximate flow of radius `Λ` satisfies `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`. -/
theorem IsApproximateFlow.isIsometricAt (h : IsApproximateFlow v θ Λ) :
    h.toHasseSchmidtMap.IsIsometricAt v Λ := by
  intro g m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one, HasseSchmidtMap.coeff_zero_apply]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (h.lt g hg m hm).le

/-- Lemma 18.3.7 for an approximate flow of radius `Λ` in characteristic `p`: there is `c₀ < 1` with `‖θ^{(t)} ∘ ⋯ ∘ θ^{(t)}(g) - g‖_Λ ≤ c₀ |g|` for the `p`-fold composite and all `g`. -/
theorem IsApproximateFlow.gaussNorm_iterate_sub_C_le (p : ℕ) [CharP K p]
    (h : IsApproximateFlow v θ Λ) :
    ∃ c₀ : ℝ≥0, c₀ < 1 ∧ ∀ g : K, PowerSeries.gaussNorm (fun a => (v a : ℝ)) Λ
      (h.toHasseSchmidtMap.iterate p g - PowerSeries.C g) ≤ c₀ * v g := by
  obtain ⟨c₀, hc₀, hc⟩ := h.almostAdditive
  exact ⟨c₀, hc₀, h.isIsometricAt.gaussNorm_iterate_sub_C_le p hc⟩

end ApproximateFlow

end Singularity
