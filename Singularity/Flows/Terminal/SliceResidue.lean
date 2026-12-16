/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Flows.Terminal.Localization
import Singularity.Flows.Terminal.Weierstrass

/-!
# The residue field of the slice of a Weierstrass divisor

Let `θ : K →+* K⟦X⟧` be a convergent stable family at radius `ρ` on a `k`-subalgebra `A` of a field `K` (`Singularity.IsConvergentStableFamily`), and let `W` be a Weierstrass divisor in `A` (`Singularity.IsWeierstrassDivisor`). This file builds the field of the slice `W = 0`, valued at the point where the slice meets the flow disc: the quotient seminorm `|g|_W = inf_x ‖θ(g - W x)‖_ρ` on `A`, its kernel `I`, which is a maximal ideal of `A`, and the valuation of the field `A / I`. It also shrinks the radius so that `I` is contracted. This is item T6a of the passage from Statement F to Statement T (Question 25.2.2 of Volume 10).

## Main definitions

* `Singularity.sliceNorm v θ ρ A W g`: the quotient seminorm `|g|_W = inf_{x ∈ A} ‖θ(g - W x)‖_ρ`.
* `Singularity.IsConvergentStableFamily.sliceIdeal`: the ideal `I` of `A` where `|·|_W` vanishes, the closure of `W A`.
* `Singularity.IsConvergentStableFamily.sliceValuation`: the valuation of `A / I` induced by `|·|_W`.

## Main results

* `Singularity.familyGaussNorm_mul`: the Gauss norm of a convergent family is multiplicative.
* `Singularity.IsConvergentStableFamily.absVal_le_familyGaussNorm_add_mul`: for `γ` of index zero and `x ∈ A`, `|γ| ≤ ‖θ(γ + W x)‖_r` at every radius `r ≤ ρ` with `|W| < ‖θ(W)‖_r`.
* `Singularity.IsConvergentStableFamily.exists_isIndexZero_add_mul`: an element of `A` outside `I` is `γ + W x` with `γ` of index zero.
* `Singularity.IsConvergentStableFamily.sliceNorm_mul`: `|·|_W` is multiplicative on `A`.
* `Singularity.IsConvergentStableFamily.sliceIdeal_isMaximal`: `I` is a maximal ideal, so `A / I` is a field.
* `Singularity.IsConvergentStableFamily.exists_contracting_radius`: there are `ρ' < ρ` and `ϑ < 1` with `|W| < ‖θ(W)‖_ρ'` and `‖θ(g)‖_ρ' ≤ ϑ ‖θ(g)‖_ρ` for `g ∈ I`.

## The proof

The Gauss lemma holds because the largest index at which each factor attains its Gauss norm gives a single dominant product. If `γ` has index zero and `‖θ(W x)‖_r ≥ |γ|`, then `|W x| < ‖θ(W)‖_r ‖θ(x)‖_r = ‖θ(W x)‖_r`, so the Gauss norm of `W x` is attained at a positive index, where the term of `γ` is smaller than `|γ|`; hence `‖θ(γ + W x)‖_r ≥ |γ|`, and `|γ + W x|_W = |γ|`. Weierstrass division with `ε = |g|_W / 2` writes every `g ∉ I` as `γ + W x` with `γ` of index zero, which gives multiplicativity (a product of elements of index zero has index zero), and maximality of `I` (`γ` is a unit of `A`). For the radius, take `λ < 1` with `λ^q > |W| / ‖θ(W)‖_ρ`, where `q` is the dominant index of `W`, and `ρ' = λ ρ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries Filter Topology NNReal

namespace Singularity

section GaussLemma

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : K →+* K⟦X⟧}

/-- The terms of a family converging at `ρ` tend to `0` at every smaller radius. -/
theorem tendsto_flowTerm_of_le {g : K} {r ρ : ℝ≥0} (hr : r ≤ ρ)
    (hg : Tendsto (fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => v (coeff m (θ g)) * r ^ m) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => bot_le) fun m =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hr m) zero_le

/-- The Gauss norm decreases with the radius. -/
theorem familyGaussNorm_mono {g : K} {r ρ : ℝ≥0} (hr : r ≤ ρ)
    (hg : BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m)) :
    familyGaussNorm v θ r g ≤ familyGaussNorm v θ ρ g :=
  familyGaussNorm_le fun m =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hr m) zero_le).trans (le_familyGaussNorm hg m)

/-- An element of index zero at `ρ` has index zero at every smaller radius. -/
theorem IsIndexZero.mono {g : K} {r ρ : ℝ≥0} (hr : r ≤ ρ) (hg : IsIndexZero v θ ρ g) :
    IsIndexZero v θ r g :=
  ⟨hg.1, fun m hm => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le hr m) zero_le).trans_lt (hg.2 m hm)⟩

/-- A convergent element of positive Gauss norm attains it at a largest index. -/
theorem exists_last_eq_familyGaussNorm {g : K} {r : ℝ≥0}
    (hg : Tendsto (fun m : ℕ => v (coeff m (θ g)) * r ^ m) atTop (𝓝 0))
    (hpos : 0 < familyGaussNorm v θ r g) :
    ∃ i : ℕ, v (coeff i (θ g)) * r ^ i = familyGaussNorm v θ r g ∧
      ∀ m, i < m → v (coeff m (θ g)) * r ^ m < familyGaussNorm v θ r g := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hpos))
  obtain ⟨m₀, hm₀⟩ := exists_eq_familyGaussNorm hg
  have hb := hg.bddAbove_range
  have hm₀N : m₀ ≤ N := by
    by_contra h
    exact (hN m₀ (not_le.1 h).le).ne hm₀
  let P : ℕ → Prop := fun m => familyGaussNorm v θ r g ≤ v (coeff m (θ g)) * r ^ m
  refine ⟨Nat.findGreatest P N,
    le_antisymm (le_familyGaussNorm hb _) (Nat.findGreatest_spec (P := P) hm₀N hm₀.ge),
    fun m hm => ?_⟩
  rcases le_or_gt m N with h | h
  · exact not_le.1 (Nat.findGreatest_is_greatest hm h)
  · exact hN m h.le

/-- The Gauss lemma: the Gauss norm of a family converging at `r` is multiplicative. -/
theorem familyGaussNorm_mul {g h : K} {r : ℝ≥0}
    (hg : Tendsto (fun m : ℕ => v (coeff m (θ g)) * r ^ m) atTop (𝓝 0))
    (hh : Tendsto (fun m : ℕ => v (coeff m (θ h)) * r ^ m) atTop (𝓝 0)) :
    familyGaussNorm v θ r (g * h) = familyGaussNorm v θ r g * familyGaussNorm v θ r h := by
  classical
  refine le_antisymm (familyGaussNorm_mul_le hg.bddAbove_range hh.bddAbove_range) ?_
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ familyGaussNorm v θ r g) with hg0 | hgpos
  · rw [← hg0, bot_eq_zero, zero_mul]
    exact bot_le
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ familyGaussNorm v θ r h) with hh0 | hhpos
  · rw [← hh0, bot_eq_zero, mul_zero]
    exact bot_le
  rw [bot_eq_zero] at hgpos hhpos
  obtain ⟨i, hi, hi'⟩ := exists_last_eq_familyGaussNorm hg hgpos
  obtain ⟨j, hj, hj'⟩ := exists_last_eq_familyGaussNorm hh hhpos
  have hgh : BddAbove (Set.range fun m : ℕ => v (coeff m (θ (g * h))) * r ^ m) :=
    ⟨_, Set.forall_mem_range.2 (le_familyGaussNorm_mul_familyGaussNorm hg.bddAbove_range
      hh.bddAbove_range)⟩
  refine le_trans ?_ (le_familyGaussNorm hgh (i + j))
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hmain : v (coeff i (θ g) * coeff j (θ h)) * r ^ (i + j) =
      familyGaussNorm v θ r g * familyGaussNorm v θ r h := by
    rw [map_mul, pow_add, ← hi, ← hj]
    ring
  have hpos : 0 < v (coeff i (θ g) * coeff j (θ h)) := pos_iff_ne_zero.2 fun h0 => by
    rw [h0, zero_mul] at hmain
    exact (mul_pos hgpos hhpos).ne hmain
  rw [map_mul θ, coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hrest : v (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j),
      coeff x.1 (θ g) * coeff x.2 (θ h)) < v (coeff i (θ g) * coeff j (θ h)) := by
    refine Valuation.map_sum_lt _ hpos.ne' fun x hx => ?_
    obtain ⟨hxne, hx⟩ := Finset.mem_erase.1 hx
    have hxs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine lt_of_mul_lt_mul_right (a := r ^ (i + j)) ?_ zero_le
    rw [hmain, map_mul, ← hxs, pow_add]
    have hbg := le_familyGaussNorm hg.bddAbove_range x.1
    have hbh := le_familyGaussNorm hh.bddAbove_range x.2
    calc v (coeff x.1 (θ g)) * v (coeff x.2 (θ h)) * (r ^ x.1 * r ^ x.2)
        = (v (coeff x.1 (θ g)) * r ^ x.1) * (v (coeff x.2 (θ h)) * r ^ x.2) := by ring
      _ < _ := by
        rcases lt_trichotomy x.1 i with h1 | h1 | h1
        · have h2 : j < x.2 := by omega
          calc _ ≤ familyGaussNorm v θ r g * (v (coeff x.2 (θ h)) * r ^ x.2) :=
                mul_le_mul_of_nonneg_right hbg zero_le
            _ < _ := mul_lt_mul_of_pos_left (hj' _ h2) hgpos
        · exact absurd (Prod.ext h1 (by show x.2 = j; omega)) hxne
        · calc _ ≤ (v (coeff x.1 (θ g)) * r ^ x.1) * familyGaussNorm v θ r h :=
                mul_le_mul_of_nonneg_left hbh zero_le
            _ < _ := mul_lt_mul_of_pos_right (hi' _ h1) hhpos
  rw [Valuation.map_add_eq_of_lt_left _ hrest, hmain]

end GaussLemma

section Slice

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (θ : K →+* K⟦X⟧) (ρ : ℝ≥0)
variable {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K) (W : K)

/-- The quotient seminorm `|g|_W = inf_{x ∈ A} ‖θ(g - W x)‖_ρ` of the slice `W = 0`. -/
noncomputable def sliceNorm (g : K) : ℝ≥0 :=
  ⨅ x : A, familyGaussNorm v θ ρ (g - W * x)

variable {v θ ρ A W}

theorem sliceNorm_le {g x : K} (hx : x ∈ A) :
    sliceNorm v θ ρ A W g ≤ familyGaussNorm v θ ρ (g - W * x) :=
  ciInf_le (OrderBot.bddBelow _) (⟨x, hx⟩ : A)

theorem le_sliceNorm {g : K} {C : ℝ≥0} (h : ∀ x ∈ A, C ≤ familyGaussNorm v θ ρ (g - W * x)) :
    C ≤ sliceNorm v θ ρ A W g :=
  le_ciInf fun x => h x x.2

theorem sliceNorm_le_familyGaussNorm (g : K) :
    sliceNorm v θ ρ A W g ≤ familyGaussNorm v θ ρ g := by
  simpa using sliceNorm_le (g := g) (W := W) (zero_mem A)

theorem sliceNorm_mul_self {y : K} (hy : y ∈ A) : sliceNorm v θ ρ A W (W * y) = 0 :=
  le_antisymm (by simpa [familyGaussNorm_zero] using sliceNorm_le (g := W * y) (W := W) hy) bot_le

theorem sliceNorm_zero : sliceNorm v θ ρ A W 0 = 0 := by
  simpa using sliceNorm_mul_self (W := W) (zero_mem A)

/-- If `s ≤ max (a x) (b y)` for all `x` and `y`, then `s` is at most the larger infimum. -/
private theorem le_max_iInf {ι κ : Type*} [Nonempty ι] [Nonempty κ] {s : ℝ≥0} {a : ι → ℝ≥0}
    {b : κ → ℝ≥0} (h : ∀ x y, s ≤ max (a x) (b y)) : s ≤ max (⨅ x, a x) (⨅ y, b y) := by
  by_contra H
  push Not at H
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_left _ _) H)
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt (lt_of_le_of_lt (le_max_right _ _) H)
  exact (h x y).not_gt (max_lt hx hy)

end Slice

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : K →+* K⟦X⟧} {ρ : ℝ≥0}
variable {k : Type*} [Field k] [Algebra k K] {A : Subalgebra k K} {c : ℝ≥0} {W : K}

namespace IsConvergentStableFamily

variable (hS : IsConvergentStableFamily v θ ρ A c)
include hS

theorem bddAbove {g : K} (hg : g ∈ A) :
    BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) :=
  (hS.tendsto g hg).bddAbove_range

theorem tendsto_of_le {g : K} (hg : g ∈ A) {r : ℝ≥0} (hr : r ≤ ρ) :
    Tendsto (fun m : ℕ => v (coeff m (θ g)) * r ^ m) atTop (𝓝 0) :=
  tendsto_flowTerm_of_le hr (hS.tendsto g hg)

theorem absVal_le_familyGaussNorm {g : K} (hg : g ∈ A) {r : ℝ≥0} (hr : r ≤ ρ) :
    v g ≤ familyGaussNorm v θ r g :=
  le_familyGaussNorm_self (hS.constantCoeff_eq g) (hS.tendsto_of_le hg hr).bddAbove_range

/-- The quotient seminorm is ultrametric on `A`. -/
theorem sliceNorm_add_le (hWA : W ∈ A) {g h : K} (hg : g ∈ A) (hh : h ∈ A) :
    sliceNorm v θ ρ A W (g + h) ≤ max (sliceNorm v θ ρ A W g) (sliceNorm v θ ρ A W h) := by
  show _ ≤ max (⨅ x : A, familyGaussNorm v θ ρ (g - W * x))
    (⨅ y : A, familyGaussNorm v θ ρ (h - W * y))
  refine le_max_iInf fun x y => ?_
  have hx : g - W * (x : K) ∈ A := sub_mem hg (mul_mem hWA x.2)
  have hy : h - W * (y : K) ∈ A := sub_mem hh (mul_mem hWA y.2)
  calc sliceNorm v θ ρ A W (g + h) ≤ familyGaussNorm v θ ρ (g + h - W * ((x : K) + y)) :=
        sliceNorm_le (add_mem x.2 y.2)
    _ = familyGaussNorm v θ ρ ((g - W * x) + (h - W * y)) := by congr 1; ring
    _ ≤ _ := familyGaussNorm_add_le (hS.bddAbove hx) (hS.bddAbove hy)

/-- `|g h|_W ≤ |g|_W ‖θ(h)‖_ρ` on `A`. -/
theorem sliceNorm_mul_le (hWA : W ∈ A) {g h : K} (hg : g ∈ A) (hh : h ∈ A) :
    sliceNorm v θ ρ A W (g * h) ≤ sliceNorm v θ ρ A W g * familyGaussNorm v θ ρ h := by
  show _ ≤ (⨅ x : A, familyGaussNorm v θ ρ (g - W * x)) * _
  rw [NNReal.iInf_mul]
  refine le_ciInf fun x => ?_
  have hx : g - W * (x : K) ∈ A := sub_mem hg (mul_mem hWA x.2)
  calc sliceNorm v θ ρ A W (g * h) ≤ familyGaussNorm v θ ρ (g * h - W * (x * h)) :=
        sliceNorm_le (mul_mem x.2 hh)
    _ = familyGaussNorm v θ ρ ((g - W * x) * h) := by congr 1; ring
    _ ≤ _ := familyGaussNorm_mul_le (hS.bddAbove hx) (hS.bddAbove hh)

/-- **The slice keeps the values of index zero.** For `γ` of index zero and `x ∈ A`, `|γ| ≤ ‖θ(γ + W x)‖_r` at every radius `r ≤ ρ` with `|W| < ‖θ(W)‖_r`. -/
theorem absVal_le_familyGaussNorm_add_mul (hWA : W ∈ A) {γ x : K} (hγ : IsIndexZero v θ ρ γ)
    (hγA : γ ∈ A) (hx : x ∈ A) {r : ℝ≥0} (hr : r ≤ ρ)
    (hWr : v W < familyGaussNorm v θ r W) :
    v γ ≤ familyGaussNorm v θ r (γ + W * x) := by
  have hWx : W * x ∈ A := mul_mem hWA hx
  have hsum : γ + W * x ∈ A := add_mem hγA hWx
  by_cases hlt : familyGaussNorm v θ r (W * x) < v γ
  · have hv : v (W * x) < v γ := (hS.absVal_le_familyGaussNorm hWx hr).trans_lt hlt
    rw [← Valuation.map_add_eq_of_lt_left _ hv]
    exact hS.absVal_le_familyGaussNorm hsum hr
  push Not at hlt
  have hγpos : 0 < v γ := (Valuation.pos_iff _).2 hγ.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero, familyGaussNorm_zero] at hlt
    exact hγpos.not_ge hlt
  have hvx : 0 < v x := (Valuation.pos_iff _).2 hx0
  have hgauss : familyGaussNorm v θ r (W * x) = familyGaussNorm v θ r W * familyGaussNorm v θ r x :=
    familyGaussNorm_mul (hS.tendsto_of_le hWA hr) (hS.tendsto_of_le hx hr)
  have hsmall : v (W * x) < familyGaussNorm v θ r (W * x) := by
    rw [map_mul, hgauss]
    calc v W * v x < familyGaussNorm v θ r W * v x := mul_lt_mul_of_pos_right hWr hvx
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS.absVal_le_familyGaussNorm hx hr) zero_le
  obtain ⟨m, hm⟩ := exists_eq_familyGaussNorm (hS.tendsto_of_le hWx hr)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hS.constantCoeff_eq] at hm
    exact hsmall.ne hm
  have hγm : v (coeff m (θ γ)) * r ^ m < v (coeff m (θ (W * x))) * r ^ m := by
    rw [hm]
    exact ((hγ.mono hr).2 m (Nat.pos_of_ne_zero hm0)).trans_le hlt
  have hγm' := lt_of_mul_lt_mul_right hγm bot_le
  calc v γ ≤ familyGaussNorm v θ r (W * x) := hlt
    _ = v (coeff m (θ (γ + W * x))) * r ^ m := by
        rw [map_add, map_add, Valuation.map_add_eq_of_lt_right _ hγm', hm]
    _ ≤ _ := le_familyGaussNorm (hS.tendsto_of_le hsum hr).bddAbove_range m

/-- A Weierstrass divisor satisfies `|W| < ‖θ(W)‖_ρ`. -/
theorem absVal_lt_familyGaussNorm (hW : IsWeierstrassDivisor v θ ρ A W) :
    v W < familyGaussNorm v θ ρ W := by
  obtain ⟨q, hq, hdom⟩ := hW.2.1
  have hdom' : ∀ m, m ≠ q → flowTerm v θ ρ W m < flowTerm v θ ρ W q := fun m hm => hdom m hm
  rw [familyGaussNorm_eq_of_dominant hdom', flowTerm_def]
  have := hdom 0 hq.ne
  rwa [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hS.constantCoeff_eq] at this

/-- For `γ` of index zero and `x ∈ A`, `|γ + W x|_W = |γ|`. -/
theorem sliceNorm_add_mul (hW : IsWeierstrassDivisor v θ ρ A W) {γ x : K}
    (hγ : IsIndexZero v θ ρ γ) (hγA : γ ∈ A) (hx : x ∈ A) :
    sliceNorm v θ ρ A W (γ + W * x) = v γ := by
  refine le_antisymm ?_ (le_sliceNorm fun z hz => ?_)
  · calc sliceNorm v θ ρ A W (γ + W * x) ≤ familyGaussNorm v θ ρ (γ + W * x - W * x) :=
          sliceNorm_le hx
      _ = v γ := by rw [add_sub_cancel_right, hγ.familyGaussNorm_eq (hS.constantCoeff_eq γ)]
  · have : γ + W * x - W * z = γ + W * (x - z) := by ring
    rw [this]
    exact hS.absVal_le_familyGaussNorm_add_mul hW.1 hγ hγA (sub_mem hx hz) le_rfl
      (hS.absVal_lt_familyGaussNorm hW)

/-- For `γ` of index zero, `|γ|_W = |γ|`. -/
theorem sliceNorm_of_isIndexZero (hW : IsWeierstrassDivisor v θ ρ A W) {γ : K}
    (hγ : IsIndexZero v θ ρ γ) (hγA : γ ∈ A) : sliceNorm v θ ρ A W γ = v γ := by
  simpa using hS.sliceNorm_add_mul hW hγ hγA (zero_mem A)

omit hS in
/-- **Normal form on the slice.** An element of `A` with `|g|_W ≠ 0` is `γ + W x` with `γ ∈ A` of index zero and `x ∈ A`. -/
theorem exists_isIndexZero_add_mul (hW : IsWeierstrassDivisor v θ ρ A W) {g : K} (hg : g ∈ A)
    (h : sliceNorm v θ ρ A W g ≠ 0) :
    ∃ γ ∈ A, IsIndexZero v θ ρ γ ∧ ∃ x ∈ A, g = γ + W * x := by
  have hpos : 0 < sliceNorm v θ ρ A W g := pos_iff_ne_zero.2 h
  obtain ⟨x, hx, -, hdiv⟩ := hW.2.2 g hg (sliceNorm v θ ρ A W g / 2) (half_pos hpos)
  rcases hdiv with hsmall | hzero
  · exact absurd ((sliceNorm_le hx).trans hsmall) (not_le.2 (half_lt_self hpos))
  · exact ⟨g - W * x, sub_mem hg (mul_mem hW.1 hx), hzero, x, hx, (sub_add_cancel _ _).symm⟩

theorem sliceNorm_one (hW : IsWeierstrassDivisor v θ ρ A W) : sliceNorm v θ ρ A W 1 = 1 := by
  rw [hS.sliceNorm_of_isIndexZero hW isIndexZero_one (one_mem A), map_one]

/-- The quotient seminorm is multiplicative on `A`. -/
theorem sliceNorm_mul (hW : IsWeierstrassDivisor v θ ρ A W) {g h : K} (hg : g ∈ A)
    (hh : h ∈ A) :
    sliceNorm v θ ρ A W (g * h) = sliceNorm v θ ρ A W g * sliceNorm v θ ρ A W h := by
  by_cases hg0 : sliceNorm v θ ρ A W g = 0
  · rw [hg0, zero_mul]
    exact le_antisymm ((hS.sliceNorm_mul_le hW.1 hg hh).trans (by rw [hg0, zero_mul])) bot_le
  by_cases hh0 : sliceNorm v θ ρ A W h = 0
  · rw [hh0, mul_zero, mul_comm]
    exact le_antisymm ((hS.sliceNorm_mul_le hW.1 hh hg).trans (by rw [hh0, zero_mul])) bot_le
  obtain ⟨γ, hγA, hγ, x, hx, rfl⟩ := exists_isIndexZero_add_mul hW hg hg0
  obtain ⟨γ', hγA', hγ', y, hy, rfl⟩ := exists_isIndexZero_add_mul hW hh hh0
  have : (γ + W * x) * (γ' + W * y) = γ * γ' + W * (γ * y + x * γ' + W * x * y) := by ring
  rw [this, hS.sliceNorm_add_mul hW (hγ.mul hS.constantCoeff_eq hγ') (mul_mem hγA hγA')
    (add_mem (add_mem (mul_mem hγA hy) (mul_mem hx hγA')) (mul_mem (mul_mem hW.1 hx) hy)),
    hS.sliceNorm_add_mul hW hγ hγA hx, hS.sliceNorm_add_mul hW hγ' hγA' hy, map_mul]

/-- **The slice norm is at most the Gauss norm.** `|g|_W ≤ ‖θ(g)‖_r` at every radius `r ≤ ρ` with `|W| < ‖θ(W)‖_r`. -/
theorem sliceNorm_le_familyGaussNorm_of_le (hW : IsWeierstrassDivisor v θ ρ A W) {g : K}
    (hg : g ∈ A) {r : ℝ≥0} (hr : r ≤ ρ) (hWr : v W < familyGaussNorm v θ r W) :
    sliceNorm v θ ρ A W g ≤ familyGaussNorm v θ r g := by
  by_cases h0 : sliceNorm v θ ρ A W g = 0
  · rw [h0]
    exact bot_le
  obtain ⟨γ, hγA, hγ, x, hx, rfl⟩ := exists_isIndexZero_add_mul hW hg h0
  rw [hS.sliceNorm_add_mul hW hγ hγA hx]
  exact hS.absVal_le_familyGaussNorm_add_mul hW.1 hγ hγA hx hr hWr

/-- Elements at `|·|_W`-distance `0` have the same quotient seminorm. -/
theorem sliceNorm_eq_of_sub (hWA : W ∈ A) {g h : K} (hg : g ∈ A) (hh : h ∈ A)
    (hgh : sliceNorm v θ ρ A W (g - h) = 0) :
    sliceNorm v θ ρ A W g = sliceNorm v θ ρ A W h := by
  have h1 := hS.sliceNorm_add_le hWA hh (sub_mem hg hh)
  have h2 := hS.sliceNorm_add_le hWA hg (neg_mem (sub_mem hg hh))
  have hneg : sliceNorm v θ ρ A W (-(g - h)) = 0 := by
    simpa [hgh] using (hS.sliceNorm_mul_le hWA (sub_mem hg hh) (neg_mem (one_mem A)) :
      sliceNorm v θ ρ A W ((g - h) * -1) ≤ _)
  rw [hgh, max_eq_left zero_le, add_sub_cancel] at h1
  rw [hneg, max_eq_left zero_le] at h2
  simp only [neg_sub, add_sub_cancel] at h2
  exact le_antisymm h1 h2

/-- The ideal `I` of `A` where the quotient seminorm `|·|_W` vanishes: the closure of `W A`. -/
noncomputable def sliceIdeal (hW : IsWeierstrassDivisor v θ ρ A W) : Ideal A where
  carrier := {g | sliceNorm v θ ρ A W (g : K) = 0}
  add_mem' {g h} hg hh := by
    show sliceNorm v θ ρ A W ((g : K) + h) = 0
    have := hS.sliceNorm_add_le hW.1 g.2 h.2
    have hg' : sliceNorm v θ ρ A W (g : K) = 0 := hg
    have hh' : sliceNorm v θ ρ A W (h : K) = 0 := hh
    rw [hg', hh', max_self] at this
    exact le_antisymm this bot_le
  zero_mem' := by
    show sliceNorm v θ ρ A W 0 = 0
    exact sliceNorm_zero
  smul_mem' a g hg := by
    show sliceNorm v θ ρ A W ((a : K) * g) = 0
    have := hS.sliceNorm_mul_le hW.1 g.2 a.2
    have hg' : sliceNorm v θ ρ A W (g : K) = 0 := hg
    rw [hg', zero_mul] at this
    rw [mul_comm]
    exact le_antisymm this bot_le

theorem mem_sliceIdeal (hW : IsWeierstrassDivisor v θ ρ A W) {g : A} :
    g ∈ hS.sliceIdeal hW ↔ sliceNorm v θ ρ A W (g : K) = 0 :=
  Iff.rfl

/-- **The slice is a field.** The ideal `I` of the slice is maximal, so `A / I` is a field. -/
theorem sliceIdeal_isMaximal (hW : IsWeierstrassDivisor v θ ρ A W) :
    (hS.sliceIdeal hW).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J g hIJ hg hgJ => ?_⟩
  · rw [mem_sliceIdeal, Subalgebra.coe_one, hS.sliceNorm_one hW] at h
    exact one_ne_zero h
  obtain ⟨γ, hγA, hγ, x, hx, hgx⟩ := exists_isIndexZero_add_mul hW g.2 hg
  have hinv : γ⁻¹ ∈ A := hS.inv_mem γ hγA hγ
  have hWx : (⟨W * x * γ⁻¹, mul_mem (mul_mem hW.1 hx) hinv⟩ : A) ∈ hS.sliceIdeal hW := by
    rw [mem_sliceIdeal]
    show sliceNorm v θ ρ A W (W * x * γ⁻¹) = 0
    rw [mul_assoc]
    exact sliceNorm_mul_self (mul_mem hx hinv)
  have h1 : (1 : A) = g * ⟨γ⁻¹, hinv⟩ - ⟨W * x * γ⁻¹, mul_mem (mul_mem hW.1 hx) hinv⟩ := by
    apply Subtype.ext
    show (1 : K) = (g : K) * γ⁻¹ - W * x * γ⁻¹
    rw [hgx, add_mul, mul_inv_cancel₀ hγ.1]
    ring
  rw [h1]
  exact J.sub_mem (J.mul_mem_right _ hgJ) (hIJ hWx)

/-- The quotient seminorm only depends on the class modulo `I`. -/
theorem sliceNorm_eq_of_mk_eq (hW : IsWeierstrassDivisor v θ ρ A W) {g h : A}
    (hgh : Ideal.Quotient.mk (hS.sliceIdeal hW) g = Ideal.Quotient.mk (hS.sliceIdeal hW) h) :
    sliceNorm v θ ρ A W (g : K) = sliceNorm v θ ρ A W (h : K) := by
  rw [Ideal.Quotient.eq, mem_sliceIdeal, Subalgebra.coe_sub] at hgh
  exact hS.sliceNorm_eq_of_sub hW.1 g.2 h.2 hgh

/-- The valuation `|·|_W` of the field `A / I` of the slice. -/
noncomputable def sliceValuation (hW : IsWeierstrassDivisor v θ ρ A W) :
    Valuation (A ⧸ hS.sliceIdeal hW) ℝ≥0 where
  toFun z := sliceNorm v θ ρ A W ((Quotient.out z : A) : K)
  map_zero' := (hS.sliceNorm_eq_of_mk_eq hW (g := Quotient.out (0 : A ⧸ hS.sliceIdeal hW)) (h := 0)
    (by rw [Ideal.Quotient.mk_out, map_zero])).trans sliceNorm_zero
  map_one' := (hS.sliceNorm_eq_of_mk_eq hW (g := Quotient.out (1 : A ⧸ hS.sliceIdeal hW)) (h := 1)
    (by rw [Ideal.Quotient.mk_out, map_one])).trans (hS.sliceNorm_one hW)
  map_mul' z w := (hS.sliceNorm_eq_of_mk_eq hW (g := Quotient.out (z * w))
    (h := Quotient.out z * Quotient.out w) (by simp only [Ideal.Quotient.mk_out, map_mul])).trans
    (hS.sliceNorm_mul hW (Quotient.out z).2 (Quotient.out w).2)
  map_add_le_max' z w := (hS.sliceNorm_eq_of_mk_eq hW (g := Quotient.out (z + w))
    (h := Quotient.out z + Quotient.out w) (by simp only [Ideal.Quotient.mk_out, map_add])).trans_le
    (hS.sliceNorm_add_le hW.1 (Quotient.out z).2 (Quotient.out w).2)

theorem sliceValuation_mk (hW : IsWeierstrassDivisor v θ ρ A W) (g : A) :
    hS.sliceValuation hW (Ideal.Quotient.mk _ g) = sliceNorm v θ ρ A W (g : K) :=
  hS.sliceNorm_eq_of_mk_eq hW (Ideal.Quotient.mk_out _)

/-- **A contracting radius.** A smaller radius `ρ' < ρ` and `ϑ < 1` with `|W| < ‖θ(W)‖_ρ'` and `‖θ(g)‖_ρ' ≤ ϑ ‖θ(g)‖_ρ` for every `g` in the ideal `I` of the slice. Shrinking the disc contracts the ideal of the slice. -/
theorem exists_contracting_radius (hW : IsWeierstrassDivisor v θ ρ A W) :
    ∃ ρ' ϑ : ℝ≥0, 0 < ρ' ∧ ρ' < ρ ∧ ϑ < 1 ∧ v W < familyGaussNorm v θ ρ' W ∧
      ∀ g ∈ A, sliceNorm v θ ρ A W g = 0 →
        familyGaussNorm v θ ρ' g ≤ ϑ * familyGaussNorm v θ ρ g := by
  obtain ⟨q, hq, hdom⟩ := hW.2.1
  set N := familyGaussNorm v θ ρ W with hN
  have hdom' : ∀ m, m ≠ q → flowTerm v θ ρ W m < flowTerm v θ ρ W q := fun m hm => hdom m hm
  have hNq : N = v (coeff q (θ W)) * ρ ^ q := by
    rw [hN, familyGaussNorm_eq_of_dominant hdom', flowTerm_def]
  have hWN : v W < N := hS.absVal_lt_familyGaussNorm hW
  have hNpos : 0 < N := zero_le.trans_lt hWN
  set t₀ := v W / N with ht₀
  have ht₀N : t₀ * N = v W := div_mul_cancel₀ _ hNpos.ne'
  have ht₀1 : t₀ < 1 := (div_lt_one hNpos).2 hWN
  obtain ⟨s, hs, hs1⟩ := exists_between ht₀1
  set lam : ℝ≥0 := s ^ ((q : ℝ)⁻¹) with hlam
  have hlamq : lam ^ q = s := NNReal.rpow_inv_natCast_pow s hq.ne'
  have hlam1 : lam < 1 := by
    by_contra h
    have h1 := one_le_pow₀ (n := q) (not_lt.1 h)
    rw [hlamq] at h1
    exact absurd h1 (not_le.2 hs1)
  have hlam0 : 0 < lam := pos_iff_ne_zero.2 fun h0 => by
    rw [h0, zero_pow hq.ne'] at hlamq
    exact (zero_le.trans_lt hs).ne hlamq
  refine ⟨lam * ρ, max t₀ lam, mul_pos hlam0 hS.pos, mul_lt_of_lt_one_left hS.pos hlam1,
    max_lt ht₀1 hlam1, ?_, ?_⟩
  · calc v W = t₀ * N := ht₀N.symm
      _ < lam ^ q * N := by rw [hlamq]; exact mul_lt_mul_of_pos_right hs hNpos
      _ = v (coeff q (θ W)) * (lam * ρ) ^ q := by rw [hNq, mul_pow]; ring
      _ ≤ _ := le_familyGaussNorm (hS.tendsto_of_le hW.1
          (mul_le_of_le_one_left bot_le hlam1.le)).bddAbove_range q
  have hρ' : lam * ρ ≤ ρ := mul_le_of_le_one_left bot_le hlam1.le
  have hWρ' : familyGaussNorm v θ (lam * ρ) W ≤ max t₀ lam * N := by
    refine familyGaussNorm_le fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hS.constantCoeff_eq, ← ht₀N]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
    · calc v (coeff m (θ W)) * (lam * ρ) ^ m = lam ^ m * (v (coeff m (θ W)) * ρ ^ m) := by
            rw [mul_pow]; ring
        _ ≤ lam * N := mul_le_mul' (pow_le_of_le_one bot_le hlam1.le hm.ne')
            (le_familyGaussNorm (hS.bddAbove hW.1) m)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  intro g hg hg0
  set ϑ := max t₀ lam
  have hϑ1 : ϑ ≤ 1 := (max_lt ht₀1 hlam1).le
  have key : ∀ ε : ℝ≥0, 0 < ε →
      familyGaussNorm v θ (lam * ρ) g ≤ max ε (ϑ * familyGaussNorm v θ ρ g) := by
    intro ε hε
    have hlt : sliceNorm v θ ρ A W g < ε := by rw [hg0]; exact hε
    obtain ⟨⟨x, hx⟩, hxε⟩ := exists_lt_of_ciInf_lt hlt
    have hgx : g - W * x ∈ A := sub_mem hg (mul_mem hW.1 hx)
    have hWx : W * x ∈ A := mul_mem hW.1 hx
    have h1 : familyGaussNorm v θ (lam * ρ) (g - W * x) ≤ ε :=
      (familyGaussNorm_mono hρ' (hS.bddAbove hgx)).trans hxε.le
    have h2 : familyGaussNorm v θ ρ (W * x) ≤ max (familyGaussNorm v θ ρ g) ε := by
      have : W * x = g + -(g - W * x) := by ring
      rw [this]
      refine (familyGaussNorm_add_le (hS.bddAbove hg) (hS.bddAbove (neg_mem hgx))).trans
        (max_le_max le_rfl ?_)
      have hneg : familyGaussNorm v θ ρ (-(g - W * x)) = familyGaussNorm v θ ρ (g - W * x) := by
        simp only [familyGaussNorm, map_neg, Valuation.map_neg]
      rw [hneg]
      exact hxε.le
    have h3 : familyGaussNorm v θ (lam * ρ) (W * x) ≤ ϑ * familyGaussNorm v θ ρ (W * x) := by
      rw [familyGaussNorm_mul (hS.tendsto_of_le hW.1 hρ') (hS.tendsto_of_le hx hρ'),
        familyGaussNorm_mul (hS.tendsto W hW.1) (hS.tendsto x hx), ← mul_assoc]
      exact mul_le_mul' hWρ' (familyGaussNorm_mono hρ' (hS.bddAbove hx))
    calc familyGaussNorm v θ (lam * ρ) g
        = familyGaussNorm v θ (lam * ρ) ((g - W * x) + W * x) := by rw [sub_add_cancel]
      _ ≤ max (familyGaussNorm v θ (lam * ρ) (g - W * x))
          (familyGaussNorm v θ (lam * ρ) (W * x)) :=
          familyGaussNorm_add_le (hS.tendsto_of_le hgx hρ').bddAbove_range
            (hS.tendsto_of_le hWx hρ').bddAbove_range
      _ ≤ max ε (ϑ * familyGaussNorm v θ ρ g) := by
          refine max_le (h1.trans (le_max_left _ _)) (h3.trans ((mul_le_mul_of_nonneg_left h2 zero_le).trans ?_))
          rw [mul_max_of_nonneg _ _ zero_le]
          exact max_le (le_max_right _ _)
            ((mul_le_of_le_one_left zero_le hϑ1).trans (le_max_left _ _))
  by_contra H
  push Not at H
  obtain ⟨ε, hε1, hε2⟩ := exists_between H
  have := key ε (zero_le.trans_lt hε1)
  rw [max_eq_left hε1.le] at this
  exact (this.trans_lt hε2).false

end IsConvergentStableFamily

end Singularity
