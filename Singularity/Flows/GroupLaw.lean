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

This file proves Proposition 18.3.6 of Volume 10. Let `v` be a rank one valuation of a field `K`, written multiplicatively, and `θ` a Hasse-Schmidt map of `K` with `|θ_m g| Λ^m ≤ |g|` for all `g` and `m`, which holds under (F1) at `Λ`. Gauss norms are Mathlib's `PowerSeries.gaussNorm` in one variable and `MvPowerSeries.gaussNorm` with both weights `Λ` in the two variables `s` and `t`.

(a) `‖θ(g)‖_Λ = |g|`, and the coefficientwise extension `K[[s]] → K[[s, t]]` of `θ` keeps the Gauss norm of a series of finite norm.

(b) Under (F1) and (F4), `‖θ(g) - g‖_Λ < |g|` for `g ≠ 0`.

(c) Condition (F2) holds with the constant `c₀` if and only if `‖θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)‖_Λ ≤ c₀ |g|` for all `g`.

## Main definitions

* `Singularity.HasseSchmidtMap.groupLawDefect θ g`: the series `θ^{(s)} θ^{(t)}(g) - θ^{(s+t)}(g)` in `K[[s, t]]`, where `θ^{(t)}` is applied coefficientwise to `θ^{(s)}(g)`.

## Main results

* `Singularity.HasseSchmidtMap.coeff_groupLawDefect`: the coefficient of `s^l t^m` in it is `θ_m θ_l g - binom(m + l, l) θ_{m+l} g`.
* `Singularity.HasseSchmidtMap.IsIsometricAt.gaussNorm_eq`: Proposition 18.3.6(a), `‖θ(g)‖_Λ = |g|`.
* `Singularity.HasseSchmidtMap.IsIsometricAt.gaussNorm_extendCoeffwise`: Proposition 18.3.6(a), `‖θ(h)‖_Λ = ‖h‖_Λ` for `h` in `K[[s]]` of finite norm.
* `Singularity.HasseSchmidtMap.gaussNorm_sub_C_lt`: Proposition 18.3.6(b).
* `Singularity.HasseSchmidtMap.IsIsometricAt.approxFlow_groupLaw_iff`: Proposition 18.3.6(c).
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

end HasseSchmidtMap

end Singularity
