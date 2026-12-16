/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Singularity.Flows.Terminal.StableFamily
import Singularity.Valuation.TaylorDominantIndex

/-!
# The Weierstrass divisor of a convergent stable family

Let `θ : K →+* K⟦X⟧` be a convergent stable family at radius `ρ` on a `k`-subalgebra `A` of a field `K` of characteristic `p`, with constant `c < 1` (`Singularity.IsConvergentStableFamily`), and write `θ_m g` for the coefficient of `X^m` in `θ g`. This file proves that `A` has a Weierstrass divisor: an element `W ∈ A` whose series `θ(W) = Σ θ_m(W) T^m` has a single dominant term at `ρ`, of index `q > 0`, and by which each `g ∈ A` can be divided up to a remainder of arbitrarily small Gauss norm or of index zero. This is item T5 of the passage from Statement F to Statement T (Question 25.2.2 of Volume 10).

## Main definitions

* `Singularity.IsWeierstrassDivisor v θ ρ A W`: `W` is a Weierstrass divisor in `A` at radius `ρ`.

## Main results

* `Singularity.IsConvergentStableFamily.exists_dominant`: each `g ≠ 0` in `A` has a single dominant term, and its size is the Gauss norm.
* `Singularity.IsConvergentStableFamily.exists_pow_dominant`: the least positive index `q` of a single dominant term of an element of `A` is a power of `p`.
* `Singularity.IsConvergentStableFamily.exists_mul_near_X_pow`: for `W` with a single dominant term of index `q`, there is `α ∈ A` with `θ(Wα)` close to `T^q`.
* `Singularity.IsConvergentStableFamily.exists_isWeierstrassDivisor`: `A` has a Weierstrass divisor.

## The proof

The terms `|θ_m g| ρ^m` of `g ∈ A` tend to `0`, so the largest one is reached, and it is reached at one index only because `ρ` is generic for `v`. For `g` with dominant index `i` and `l ≤ i` with `C(i, l)` a unit, the near coaction rule `θ_m θ_l ≈ C(m + l, l) θ_(m+l)` shows that `θ_l(g)` has dominant index `i - l`. Take `q > 0` least among the dominant indices of the elements of `A`, which exist since some element of `A` does not have index zero. If `q = p^a r` with `r > 1` prime to `p`, then `C(q, p^a) ≡ r` is a unit by Lucas' theorem, so `θ_(p^a)(W)` has dominant index `q - p^a`, against the minimality of `q`.

Then `θ_q(W)` has index zero, so it has an inverse `α ∈ A`, and `θ(Wα) = T^q + E` with `‖E‖_ρ ≤ ϑ ρ^q` for some `ϑ < 1`. Division by `W` is the reduction of the terms of index at least `q`: for `M ≥ 1`, Lucas' theorem gives `C(r + qM, qM) ≡ 1` for `r < q`, so subtracting `θ_(qM)(h) (Wα)^M` from `h` makes the terms of indices `qM` to `qM + q - 1` small, and a descending induction on `M` makes all the terms of index at least `q` small. If the terms of index below `q` of `g` are small as well, the remainder has Gauss norm at most `max(c, ϑ, 1/2) ‖θ(g)‖_ρ`. Otherwise the largest term of index below `q` stays the largest term of the remainder, and by the minimality of `q` the remainder has index zero. Iterating gives the remainder of Gauss norm at most `ε`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries Filter Topology NNReal

namespace Singularity

section Series

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (ρ : ℝ≥0)

/-- The size `|f_n| ρ^n` of the term of index `n` of a power series `f` at radius `ρ`. -/
noncomputable def seriesTerm (f : K⟦X⟧) (n : ℕ) : ℝ≥0 :=
  v (PowerSeries.coeff n f) * ρ ^ n

variable {v ρ}

theorem seriesTerm_zero_left (n : ℕ) : seriesTerm v ρ 0 n = 0 := by
  simp [seriesTerm]

theorem seriesTerm_add_le (f g : K⟦X⟧) (n : ℕ) :
    seriesTerm v ρ (f + g) n ≤ max (seriesTerm v ρ f n) (seriesTerm v ρ g n) := by
  simp only [seriesTerm, map_add]
  rcases le_max_iff.mp (v.map_add (PowerSeries.coeff n f) (PowerSeries.coeff n g)) with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem seriesTerm_sub_le (f g : K⟦X⟧) (n : ℕ) :
    seriesTerm v ρ (f - g) n ≤ max (seriesTerm v ρ f n) (seriesTerm v ρ g n) := by
  simp only [seriesTerm, map_sub]
  rcases le_max_iff.mp (v.map_sub (PowerSeries.coeff n f) (PowerSeries.coeff n g)) with h | h
  · exact le_max_of_le_left (by gcongr)
  · exact le_max_of_le_right (by gcongr)

theorem seriesTerm_X_pow (q n : ℕ) :
    seriesTerm v ρ (X ^ q : K⟦X⟧) n = if n = q then ρ ^ q else 0 := by
  simp only [seriesTerm, PowerSeries.coeff_X_pow]
  split_ifs with h
  · rw [h, map_one, one_mul]
  · rw [map_zero, zero_mul]

theorem seriesTerm_X_pow_le (q n : ℕ) : seriesTerm v ρ (X ^ q : K⟦X⟧) n ≤ ρ ^ q := by
  rw [seriesTerm_X_pow]
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- The ultrametric bound for a product: if the terms of `f` are at most `a` and those of `g` at most `b`, the terms of `fg` are at most `ab`. -/
theorem seriesTerm_mul_le {f g : K⟦X⟧} {a b : ℝ≥0} (hf : ∀ r, seriesTerm v ρ f r ≤ a)
    (hg : ∀ r, seriesTerm v ρ g r ≤ b) (n : ℕ) : seriesTerm v ρ (f * g) n ≤ a * b := by
  rw [seriesTerm, PowerSeries.coeff_mul]
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      v (PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) * ρ ^ n ≤ a * b := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul, ← hx, pow_add]
    calc v (PowerSeries.coeff x.1 f) * v (PowerSeries.coeff x.2 g) * (ρ ^ x.1 * ρ ^ x.2)
        = seriesTerm v ρ f x.1 * seriesTerm v ρ g x.2 := by simp only [seriesTerm]; ring
      _ ≤ a * b := mul_le_mul' (hf _) (hg _)
  rcases eq_zero_or_pos (ρ ^ n) with h0 | hpos
  · rw [h0, mul_zero]
    exact zero_le
  · rw [← le_div_iff₀ hpos]
    exact v.map_sum_le fun x hx => (le_div_iff₀ hpos).mpr (key x hx)

/-- If `F` is close to `T^q` at radius `ρ`, then `F^M` is as close to `T^(qM)`. -/
theorem seriesTerm_pow_sub_X_pow_le {F : K⟦X⟧} {q : ℕ} {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hF : ∀ n, seriesTerm v ρ (F - X ^ q) n ≤ ϑ * ρ ^ q) (M n : ℕ) :
    seriesTerm v ρ (F ^ M - X ^ (q * M)) n ≤ ϑ * ρ ^ (q * M) := by
  induction M generalizing n with
  | zero => simp [seriesTerm_zero_left]
  | succ M ih =>
    have hFM : ∀ r, seriesTerm v ρ (F ^ M) r ≤ ρ ^ (q * M) := by
      intro r
      have e : F ^ M = (F ^ M - X ^ (q * M)) + X ^ (q * M) := by ring
      rw [e]
      exact (seriesTerm_add_le _ _ r).trans
        (max_le ((ih r).trans (mul_le_of_le_one_left (zero_le) hϑ)) (seriesTerm_X_pow_le _ _))
    have e : F ^ (M + 1) - X ^ (q * (M + 1)) =
        F ^ M * (F - X ^ q) + X ^ q * (F ^ M - X ^ (q * M)) := by ring
    rw [e]
    refine (seriesTerm_add_le _ _ n).trans (max_le ?_ ?_)
    · calc _ ≤ ρ ^ (q * M) * (ϑ * ρ ^ q) := seriesTerm_mul_le hFM hF n
        _ = ϑ * ρ ^ (q * (M + 1)) := by ring
    · calc _ ≤ ρ ^ q * (ϑ * ρ ^ (q * M)) := seriesTerm_mul_le (seriesTerm_X_pow_le q) ih n
        _ = ϑ * ρ ^ (q * (M + 1)) := by ring

/-- The product of two series with single dominant terms, of indices `i` and `j`, has the single dominant term of index `i + j`: every other contribution is strictly smaller. -/
theorem seriesTerm_mul_sub_lt {f g : K⟦X⟧} {i j : ℕ} (hρ : 0 < ρ)
    (hf : ∀ m, m ≠ i → seriesTerm v ρ f m < seriesTerm v ρ f i)
    (hg : ∀ m, m ≠ j → seriesTerm v ρ g m < seriesTerm v ρ g j)
    (hfi : 0 < seriesTerm v ρ f i) (hgj : 0 < seriesTerm v ρ g j) (n : ℕ) :
    v (PowerSeries.coeff n (f * g) -
        if n = i + j then PowerSeries.coeff i f * PowerSeries.coeff j g else 0) * ρ ^ n <
      seriesTerm v ρ f i * seriesTerm v ρ g j := by
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  have hP : 0 < seriesTerm v ρ f i * seriesTerm v ρ g j := mul_pos hfi hgj
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, x ≠ (i, j) →
      v (PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) <
        seriesTerm v ρ f i * seriesTerm v ρ g j / ρ ^ n := by
    intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [lt_div_iff₀ hρn, map_mul, ← hx, pow_add]
    have e : v (PowerSeries.coeff x.1 f) * v (PowerSeries.coeff x.2 g) * (ρ ^ x.1 * ρ ^ x.2) =
        seriesTerm v ρ f x.1 * seriesTerm v ρ g x.2 := by
      simp only [seriesTerm]; ring
    rw [e]
    by_cases h1 : x.1 = i
    · have h2 : x.2 ≠ j := fun h2 => hne (Prod.ext h1 h2)
      rw [h1]
      exact mul_lt_mul_of_pos_left (hg _ h2) hfi
    · have h2 : seriesTerm v ρ g x.2 ≤ seriesTerm v ρ g j := by
        by_cases h2 : x.2 = j
        · rw [h2]
        · exact (hg _ h2).le
      calc seriesTerm v ρ f x.1 * seriesTerm v ρ g x.2
          ≤ seriesTerm v ρ f x.1 * seriesTerm v ρ g j := by gcongr
        _ < _ := mul_lt_mul_of_pos_right (hf _ h1) hgj
  rw [← lt_div_iff₀ hρn, PowerSeries.coeff_mul]
  split_ifs with hn
  · have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp [hn]
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [add_sub_cancel_left]
    exact v.map_sum_lt (div_pos hP hρn).ne' fun x hx =>
      hterm x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  · rw [sub_zero]
    refine v.map_sum_lt (div_pos hP hρn).ne' fun x hx => hterm x hx fun h => hn ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal, h] at hx
    exact hx.symm

/-- A sequence of terms below `C` that tends to `0` is bounded by some `β < C`. -/
theorem exists_lt_forall_le_of_tendsto {u : ℕ → ℝ≥0} {C : ℝ≥0} (hC : 0 < C)
    (hu : ∀ n, u n < C) (ht : Tendsto u atTop (𝓝 0)) : ∃ β < C, ∀ n, u n ≤ β := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hC)))
  refine ⟨max (C / 2) ((Finset.range N).sup u), max_lt (half_lt_self_iff.mpr hC) ?_, fun n => ?_⟩
  · exact (Finset.sup_lt_iff (by simpa using hC)).mpr fun n _ => hu n
  · by_cases hn : n < N
    · exact le_max_of_le_right (Finset.le_sup (Finset.mem_range.mpr hn))
    · exact le_max_of_le_left (hN n (not_lt.mp hn)).le

end Series

section Family

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (θ : K →+* K⟦X⟧) (ρ : ℝ≥0)

/-- The size `|θ_n g| ρ^n` of the term of index `n` of the series of `g` under the flow `θ`. -/
noncomputable def flowTerm (g : K) (n : ℕ) : ℝ≥0 :=
  seriesTerm v ρ (θ g) n

/-- The element `W` is a Weierstrass divisor in the `k`-subalgebra `A` at radius `ρ`: `W ∈ A`, the series of `W` has a single dominant term, of some index `q > 0`, and every `g ∈ A` is divisible by `W` up to a small remainder or a remainder of index zero: for each `ε > 0` there is `x ∈ A` with `‖θ(Wx)‖_ρ ≤ ‖θ(g)‖_ρ` and either `‖θ(g - Wx)‖_ρ ≤ ε` or `g - Wx` of index zero. -/
def IsWeierstrassDivisor {k : Type*} [Field k] [Algebra k K] (A : Subalgebra k K) (W : K) :
    Prop :=
  W ∈ A ∧
    (∃ q : ℕ, 0 < q ∧ ∀ m : ℕ, m ≠ q → v (coeff m (θ W)) * ρ ^ m < v (coeff q (θ W)) * ρ ^ q) ∧
    ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A,
      familyGaussNorm v θ ρ (W * x) ≤ familyGaussNorm v θ ρ g ∧
        (familyGaussNorm v θ ρ (g - W * x) ≤ ε ∨ IsIndexZero v θ ρ (g - W * x))

variable {v θ ρ}

theorem flowTerm_def (g : K) (n : ℕ) : flowTerm v θ ρ g n = v (coeff n (θ g)) * ρ ^ n := rfl

theorem flowTerm_zero (h0 : ∀ g : K, constantCoeff (θ g) = g) (g : K) :
    flowTerm v θ ρ g 0 = v g := by
  rw [flowTerm_def, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, h0]

theorem flowTerm_zero_left (n : ℕ) : flowTerm v θ ρ 0 n = 0 := by
  rw [flowTerm, map_zero, seriesTerm_zero_left]

theorem flowTerm_add_le (g h : K) (n : ℕ) :
    flowTerm v θ ρ (g + h) n ≤ max (flowTerm v θ ρ g n) (flowTerm v θ ρ h n) := by
  simpa only [flowTerm, map_add] using seriesTerm_add_le (θ g) (θ h) n

theorem flowTerm_sub_le (g h : K) (n : ℕ) :
    flowTerm v θ ρ (g - h) n ≤ max (flowTerm v θ ρ g n) (flowTerm v θ ρ h n) := by
  simpa only [flowTerm, map_sub] using seriesTerm_sub_le (θ g) (θ h) n

theorem flowTerm_le_max_sub (g h : K) (n : ℕ) :
    flowTerm v θ ρ h n ≤ max (flowTerm v θ ρ g n) (flowTerm v θ ρ (g - h) n) := by
  have e : h = g - (g - h) := by ring
  conv_lhs => rw [e]
  exact flowTerm_sub_le _ _ _

theorem familyGaussNorm_zero : familyGaussNorm v θ ρ 0 = 0 := by
  simp [familyGaussNorm]

theorem familyGaussNorm_le_of_flowTerm_le {g : K} {B : ℝ≥0} (h : ∀ n, flowTerm v θ ρ g n ≤ B) :
    familyGaussNorm v θ ρ g ≤ B :=
  ciSup_le h

/-- If `g` has a single dominant term of index `0`, it has index zero. -/
theorem isIndexZero_of_dominant (h0 : ∀ g : K, constantCoeff (θ g) = g) {g : K} (hg0 : g ≠ 0)
    (h : ∀ m, m ≠ 0 → flowTerm v θ ρ g m < flowTerm v θ ρ g 0) : IsIndexZero v θ ρ g :=
  ⟨hg0, fun m hm => by
    have := h m hm.ne'
    rwa [flowTerm_zero h0, flowTerm_def] at this⟩

/-- The Gauss norm of a series with a single dominant term is the size of that term. -/
theorem familyGaussNorm_eq_of_dominant {g : K} {i : ℕ}
    (hi : ∀ m, m ≠ i → flowTerm v θ ρ g m < flowTerm v θ ρ g i) :
    familyGaussNorm v θ ρ g = flowTerm v θ ρ g i := by
  have hall : ∀ m, flowTerm v θ ρ g m ≤ flowTerm v θ ρ g i := fun m => by
    by_cases h : m = i
    · rw [h]
    · exact (hi m h).le
  exact le_antisymm (familyGaussNorm_le_of_flowTerm_le hall) (le_ciSup ⟨_, by rintro _ ⟨m, rfl⟩; exact hall m⟩ i)

/-- In characteristic `p` a non-zero integer has absolute value `1`. -/
theorem valuation_natCast_eq_one_of_ne_zero (p : ℕ) [hp : Fact p.Prime] [CharP K p] {n : ℕ}
    (hn : (n : K) ≠ 0) : v (n : K) = 1 := by
  have hfr : (n : K) ^ p = n := by
    have := map_natCast (frobenius K p) n
    rwa [frobenius_def] at this
  refine le_antisymm (valuation_natCast_le_one v n) (not_lt.mp fun hlt => ?_)
  have := pow_lt_self_of_lt_one₀ (v.pos_iff.mpr hn) hlt hp.out.one_lt
  rw [← map_pow, hfr] at this
  exact lt_irrefl _ this

/-- Lucas' theorem for `C(p^a r, p^a)`: it is congruent to `r` modulo `p`. -/
theorem choose_prime_pow_mul_modEq (p : ℕ) [hp : Fact p.Prime] (a r : ℕ) :
    (p ^ a * r).choose (p ^ a) ≡ r [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', mul_assoc, Nat.mul_mod_right, Nat.mul_mod_right,
      Nat.mul_div_cancel_left _ hp.out.pos, Nat.mul_div_cancel_left _ hp.out.pos, Nat.choose_self,
      one_mul]
    exact ih

/-- Lucas' theorem for `C(p^a M + r, p^a M)` with `r < p^a`: it is `1` in characteristic `p`. -/
theorem natCast_choose_pow_mul_add_eq_one (p : ℕ) [hp : Fact p.Prime] [CharP K p] {a M r : ℕ}
    (hr : r < p ^ a) : (((p ^ a * M + r).choose (p ^ a * M) : ℕ) : K) = 1 := by
  have hl : ∀ e n : ℕ, n.choose (n % p ^ e) ≡ 1 [MOD p] := by
    intro e n
    induction e generalizing n with
    | zero => rw [pow_zero, Nat.mod_one, Nat.choose_zero_right]
    | succ e ih =>
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n)
        (k := n % p ^ (e + 1))
      rw [pow_succ', Nat.mod_mod_of_dvd n (dvd_mul_right p _), Nat.mod_mul_right_div_self,
        Nat.choose_self, one_mul] at h
      rw [pow_succ']
      exact h.trans (ih (n / p))
  have h := hl a (p ^ a * M + r)
  have hmod : (p ^ a * M + r) % p ^ a = r := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [hmod, ← Nat.choose_symm_add] at h
  rw [← Nat.mod_add_div ((p ^ a * M + r).choose (p ^ a * M)) p, Nat.cast_add, Nat.cast_mul,
    CharP.cast_eq_zero K p, zero_mul, add_zero, show _ % p = 1 % p from h,
    Nat.mod_eq_of_lt hp.out.one_lt, Nat.cast_one]

variable {k : Type*} [Field k] [Algebra k K] {A : Subalgebra k K} {c : ℝ≥0}

namespace IsConvergentStableFamily

variable (hS : IsConvergentStableFamily v θ ρ A c)
include hS

theorem flowTerm_le_familyGaussNorm {g : K} (hg : g ∈ A) (n : ℕ) : flowTerm v θ ρ g n ≤ familyGaussNorm v θ ρ g :=
  le_ciSup (hS.tendsto g hg).bddAbove_range n

/-- The near coaction rule in `ℝ≥0`. -/
theorem almostIterative_le {g : K} (hg : g ∈ A) (l m : ℕ) :
    v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) * ρ ^ (m + l) ≤
      c * familyGaussNorm v θ ρ g :=
  hS.almostAdditive g hg l m

/-- The terms of `θ_l(g)` are bounded by those of `g` and the defect of the coaction. -/
theorem flowTerm_coeff_mul_pow_le {g : K} (hg : g ∈ A) (l m : ℕ) :
    flowTerm v θ ρ (coeff l (θ g)) m * ρ ^ l ≤
      max (flowTerm v θ ρ g (m + l)) (c * familyGaussNorm v θ ρ g) := by
  have he := hS.almostIterative_le hg l m
  have hsplit : coeff m (θ (coeff l (θ g))) =
      (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) +
        ((m + l).choose l : K) * coeff (m + l) (θ g) := by ring
  rw [flowTerm_def (coeff l (θ g)) m, mul_assoc, ← pow_add, hsplit]
  rcases le_max_iff.mp (v.map_add (coeff m (θ (coeff l (θ g))) -
      ((m + l).choose l : K) * coeff (m + l) (θ g)) (((m + l).choose l : K) * coeff (m + l) (θ g)))
    with h | h
  · exact le_max_of_le_right ((mul_le_mul_of_nonneg_right h (zero_le)).trans he)
  · refine le_max_of_le_left ((mul_le_mul_of_nonneg_right h (zero_le)).trans ?_)
    rw [map_mul, flowTerm_def, mul_assoc]
    exact mul_le_of_le_one_left (zero_le) (valuation_natCast_le_one v _)

/-- Each non-zero `g ∈ A` has a single dominant term, and its size is the Gauss norm. -/
theorem exists_dominant {g : K} (hg : g ∈ A) (hg0 : g ≠ 0) :
    ∃ i, (∀ m, m ≠ i → flowTerm v θ ρ g m < flowTerm v θ ρ g i) ∧
      flowTerm v θ ρ g i = familyGaussNorm v θ ρ g := by
  have hvg : 0 < v g := v.pos_iff.mpr hg0
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hS.tendsto g hg).eventually (gt_mem_nhds hvg))
  obtain ⟨i, -, hi⟩ := (Finset.range (N + 1)).exists_max_image (flowTerm v θ ρ g)
    ⟨0, by simp⟩
  have hall : ∀ n, flowTerm v θ ρ g n ≤ flowTerm v θ ρ g i := by
    intro n
    by_cases hn : n < N + 1
    · exact hi n (Finset.mem_range.mpr hn)
    · calc flowTerm v θ ρ g n ≤ v g := (hN n (by omega)).le
        _ = flowTerm v θ ρ g 0 := (flowTerm_zero hS.constantCoeff_eq g).symm
        _ ≤ _ := hi 0 (by simp)
  have hipos : 0 < flowTerm v θ ρ g i := lt_of_lt_of_le (by rwa [flowTerm_zero hS.constantCoeff_eq]) (hall 0)
  have hdom : ∀ m, m ≠ i → flowTerm v θ ρ g m < flowTerm v θ ρ g i := by
    intro m hm
    refine lt_of_le_of_ne (hall m) fun heq => hm ?_
    have hcm : coeff m (θ g) ≠ 0 := by
      intro h0
      rw [← heq, flowTerm_def, h0, map_zero, zero_mul] at hipos
      exact lt_irrefl _ hipos
    exact hS.isGenericRadius _ _ m i hcm heq
  exact ⟨i, hdom, (familyGaussNorm_eq_of_dominant hdom).symm⟩

/-- If `g` has the single dominant index `i`, `l ≤ i` and `C(i, l)` is a unit, then `θ_l(g)` has the single dominant index `i - l`, of size `|θ_i g| ρ^i / ρ^l`. -/
theorem dominant_coeff {g : K} (hg : g ∈ A) {i l : ℕ}
    (hi : ∀ m, m ≠ i → flowTerm v θ ρ g m < flowTerm v θ ρ g i)
    (hipos : 0 < flowTerm v θ ρ g i) (hl : l ≤ i) (hC : v ((i.choose l : ℕ) : K) = 1) :
    (∀ m, m ≠ i - l →
        flowTerm v θ ρ (coeff l (θ g)) m < flowTerm v θ ρ (coeff l (θ g)) (i - l)) ∧
      flowTerm v θ ρ (coeff l (θ g)) (i - l) * ρ ^ l = flowTerm v θ ρ g i := by
  have hsup := familyGaussNorm_eq_of_dominant hi
  have hc : c * flowTerm v θ ρ g i < flowTerm v θ ρ g i := mul_lt_of_lt_one_left hipos hS.lt_one
  have he := hS.almostIterative_le hg l (i - l)
  rw [Nat.sub_add_cancel hl, hsup] at he
  have hCterm : v (((i.choose l : ℕ) : K) * coeff i (θ g)) * ρ ^ i = flowTerm v θ ρ g i := by
    rw [map_mul, hC, one_mul, flowTerm_def]
  have hlt : v (coeff (i - l) (θ (coeff l (θ g))) - ((i.choose l : ℕ) : K) * coeff i (θ g)) <
      v (((i.choose l : ℕ) : K) * coeff i (θ g)) :=
    lt_of_mul_lt_mul_right (he.trans_lt (hc.trans_eq hCterm.symm)) (zero_le)
  have hval : flowTerm v θ ρ (coeff l (θ g)) (i - l) * ρ ^ l = flowTerm v θ ρ g i := by
    have hsplit : coeff (i - l) (θ (coeff l (θ g))) =
        (coeff (i - l) (θ (coeff l (θ g))) - ((i.choose l : ℕ) : K) * coeff i (θ g)) +
          ((i.choose l : ℕ) : K) * coeff i (θ g) := by ring
    rw [flowTerm_def (coeff l (θ g)) (i - l), mul_assoc, ← pow_add, Nat.sub_add_cancel hl, hsplit,
      v.map_add_eq_of_lt_right hlt, hCterm]
  refine ⟨fun m hm => ?_, hval⟩
  have hs := hS.flowTerm_coeff_mul_pow_le hg l m
  rw [hsup] at hs
  have hml : m + l ≠ i := fun h => hm (by omega)
  have h1 : flowTerm v θ ρ (coeff l (θ g)) m * ρ ^ l <
      flowTerm v θ ρ (coeff l (θ g)) (i - l) * ρ ^ l := by
    rw [hval]
    exact hs.trans_lt (max_lt (hi _ hml) hc)
  exact lt_of_mul_lt_mul_right h1 (zero_le)

/-- The least positive index `q` of a single dominant term of an element of `A` is a power of `p`: there are `a` and `W ∈ A` with the single dominant index `p^a`, and no element of `A` has a single dominant index in `(0, p^a)`. -/
theorem exists_pow_dominant (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∃ (a : ℕ) (W : K), W ∈ A ∧
      (∀ m, m ≠ p ^ a → flowTerm v θ ρ W m < flowTerm v θ ρ W (p ^ a)) ∧
      ∀ g ∈ A, ∀ j, 0 < j → j < p ^ a →
        ¬ ∀ m, m ≠ j → flowTerm v θ ρ g m < flowTerm v θ ρ g j := by
  classical
  have hex : ∃ i, 0 < i ∧ ∃ g ∈ A, ∀ m, m ≠ i → flowTerm v θ ρ g m < flowTerm v θ ρ g i := by
    obtain ⟨g, hg, hg0, hn⟩ := hS.exists_not_isIndexZero
    obtain ⟨i, hi, -⟩ := hS.exists_dominant hg hg0
    refine ⟨i, Nat.pos_of_ne_zero fun h0 => hn ?_, g, hg, hi⟩
    subst h0
    exact isIndexZero_of_dominant hS.constantCoeff_eq hg0 hi
  obtain ⟨hq0, W, hW, hWi⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ A, ∀ j, 0 < j → j < Nat.find hex →
      ¬ ∀ m, m ≠ j → flowTerm v θ ρ g m < flowTerm v θ ρ g j :=
    fun g hg j hj hjq hgj => Nat.find_min hex hjq ⟨hj, g, hg, hgj⟩
  obtain ⟨a, r, hr, hqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq0.ne' p hp.out.ne_one
  have hpa : 0 < p ^ a := pow_pos hp.out.pos a
  have hr1 : r = 1 := by
    by_contra hr1
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hr (dvd_zero p)
    have hlt : p ^ a < Nat.find hex := by
      rw [hqr]
      exact lt_mul_of_one_lt_right hpa (by omega)
    have hC : v (((Nat.find hex).choose (p ^ a) : ℕ) : K) = 1 := by
      refine valuation_natCast_eq_one_of_ne_zero p ?_
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have hmod := choose_prime_pow_mul_modEq p a r
      rw [← hqr] at hmod
      exact hr (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
    have hWq : 0 < flowTerm v θ ρ W (Nat.find hex) := (zero_le).trans_lt (hWi 0 hq0.ne)
    obtain ⟨hs, -⟩ := hS.dominant_coeff hW hWi hWq hlt.le hC
    exact hmin _ (hS.coeff_mem W hW (p ^ a)) (Nat.find hex - p ^ a) (by omega) (by omega) hs
  have hq : Nat.find hex = p ^ a := by rw [hqr, hr1, mul_one]
  refine ⟨a, W, ?_⟩
  rw [← hq]
  exact ⟨hW, hWi, hmin⟩

/-- For `W ∈ A` with the single dominant index `q > 0` there are `α ∈ A` and `ϑ < 1` with `‖θ(Wα) - T^q‖_ρ ≤ ϑ ρ^q`. -/
theorem exists_mul_near_X_pow {q : ℕ} (hq : 0 < q) {W : K} (hW : W ∈ A)
    (hWi : ∀ m, m ≠ q → flowTerm v θ ρ W m < flowTerm v θ ρ W q) :
    ∃ α ∈ A, ∃ ϑ : ℝ≥0, ϑ < 1 ∧
      ∀ n, seriesTerm v ρ (θ (W * α) - X ^ q) n ≤ ϑ * ρ ^ q := by
  have hρ := hS.pos
  have hWq : 0 < flowTerm v θ ρ W q := (zero_le).trans_lt (hWi 0 hq.ne)
  obtain ⟨hai, hav⟩ := hS.dominant_coeff hW hWi hWq le_rfl (by simp)
  rw [Nat.sub_self] at hai hav
  rw [flowTerm_zero hS.constantCoeff_eq] at hav
  have ha0 : coeff q (θ W) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hav
    exact hWq.ne hav
  have hid : IsIndexZero v θ ρ (coeff q (θ W)) := isIndexZero_of_dominant hS.constantCoeff_eq ha0 hai
  have hαA : (coeff q (θ W))⁻¹ ∈ A := hS.inv_mem _ (hS.coeff_mem W hW q) hid
  have hα0 : (coeff q (θ W))⁻¹ ≠ 0 := inv_ne_zero ha0
  have hapos : 0 < flowTerm v θ ρ (coeff q (θ W)) 0 := by
    rw [flowTerm_zero hS.constantCoeff_eq]
    exact v.pos_iff.mpr ha0
  obtain ⟨j, hj, -⟩ := hS.exists_dominant hαA hα0
  have hjpos : 0 < flowTerm v θ ρ (coeff q (θ W))⁻¹ j := by
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [flowTerm_zero hS.constantCoeff_eq]
      exact v.pos_iff.mpr hα0
    · exact (zero_le).trans_lt (hj 0 hjp.ne)
  have hj0 : j = 0 := by
    by_contra hjne
    have h := seriesTerm_mul_sub_lt hρ hj hai hjpos hapos j
    rw [← map_mul θ, inv_mul_cancel₀ ha0, map_one, PowerSeries.coeff_one, ite_eq_right hjne, add_zero, ite_eq_left rfl,
      zero_sub, Valuation.map_neg, map_mul] at h
    have e : flowTerm v θ ρ (coeff q (θ W))⁻¹ j * flowTerm v θ ρ (coeff q (θ W)) 0 =
        v (PowerSeries.coeff j (θ (coeff q (θ W))⁻¹)) *
          v (PowerSeries.coeff 0 (θ (coeff q (θ W)))) * ρ ^ j := by
      simp only [flowTerm, seriesTerm, pow_zero, mul_one]
      ring
    exact lt_irrefl _ (h.trans_eq e)
  subst hj0
  have hstr := seriesTerm_mul_sub_lt hρ hWi hj hWq hjpos
  have hR : flowTerm v θ ρ W q * flowTerm v θ ρ (coeff q (θ W))⁻¹ 0 = ρ ^ q := by
    rw [← hav, flowTerm_zero hS.constantCoeff_eq]
    calc v (coeff q (θ W)) * ρ ^ q * v (coeff q (θ W))⁻¹ =
        v (coeff q (θ W) * (coeff q (θ W))⁻¹) * ρ ^ q := by rw [map_mul]; ring
      _ = ρ ^ q := by rw [mul_inv_cancel₀ ha0, map_one, one_mul]
  have hcoef : ∀ n, PowerSeries.coeff n (θ (W * (coeff q (θ W))⁻¹) - X ^ q) =
      PowerSeries.coeff n (θ W * θ (coeff q (θ W))⁻¹) -
        if n = q + 0 then PowerSeries.coeff q (θ W) *
          PowerSeries.coeff 0 (θ (coeff q (θ W))⁻¹) else 0 := by
    intro n
    rw [map_sub, PowerSeries.coeff_X_pow, add_zero, map_mul θ]
    split_ifs
    · congr 1
      rw [coeff_zero_eq_constantCoeff_apply, hS.constantCoeff_eq, mul_inv_cancel₀ ha0]
    · rfl
  have hlt : ∀ n, seriesTerm v ρ (θ (W * (coeff q (θ W))⁻¹) - X ^ q) n < ρ ^ q := by
    intro n
    rw [← hR, seriesTerm, hcoef n]
    exact hstr n
  have hT : Tendsto (fun n => seriesTerm v ρ (θ (W * (coeff q (θ W))⁻¹) - X ^ q) n)
      atTop (𝓝 0) := by
    refine (hS.tendsto _ (A.mul_mem hW hαA)).congr' ?_
    filter_upwards [eventually_gt_atTop q] with n hn
    simp only [seriesTerm, map_sub, PowerSeries.coeff_X_pow, ite_eq_right hn.ne', sub_zero]
  obtain ⟨β, hβ, hβb⟩ := exists_lt_forall_le_of_tendsto (pow_pos hρ q) hlt hT
  refine ⟨(coeff q (θ W))⁻¹, hαA, β / ρ ^ q, (div_lt_one (pow_pos hρ q)).mpr hβ, fun n => ?_⟩
  rw [div_mul_cancel₀ _ (pow_pos hρ q).ne']
  exact hβb n

/-- One step of the division by `W`. Let `u ∈ A` with `‖θ(u) - T^q‖_ρ ≤ ϑ ρ^q`, where `q = p^a`, and let `h ∈ A` have terms at most `B`, and at most `δ` from the index `q(M + 1)` on. Then `h - θ_(qM)(h) u^M` has terms at most `δ` from the index `qM` on, and the subtracted element has terms at most `B`, and at most `ϑ B` below the index `qM`. -/
theorem reduce_step (p : ℕ) [Fact p.Prime] [CharP K p] {a q : ℕ} (hqa : q = p ^ a) {u : K}
    {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, seriesTerm v ρ (θ u - X ^ q) n ≤ ϑ * ρ ^ q) {h : K} (hh : h ∈ A)
    {B δ : ℝ≥0} (hB : ∀ n, flowTerm v θ ρ h n ≤ B) (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) (M : ℕ)
    (htop : ∀ n, q * (M + 1) ≤ n → flowTerm v θ ρ h n ≤ δ) :
    (∀ n, q * M ≤ n → flowTerm v θ ρ (h - coeff (q * M) (θ h) * u ^ M) n ≤ δ) ∧
      (∀ n, n < q * M → flowTerm v θ ρ (coeff (q * M) (θ h) * u ^ M) n ≤ ϑ * B) ∧
      ∀ n, flowTerm v θ ρ (coeff (q * M) (θ h) * u ^ M) n ≤ B := by
  have hρM : 0 < ρ ^ (q * M) := pow_pos hS.pos _
  have hsup : familyGaussNorm v θ ρ h ≤ B := familyGaussNorm_le_of_flowTerm_le hB
  have hcB : c * B ≤ B := mul_le_of_le_one_left (zero_le) hS.lt_one.le
  have hϑB : ϑ * B ≤ B := mul_le_of_le_one_left (zero_le) hϑ
  have hsplit : θ (coeff (q * M) (θ h) * u ^ M) =
      θ (coeff (q * M) (θ h)) * X ^ (q * M) +
        θ (coeff (q * M) (θ h)) * (θ u ^ M - X ^ (q * M)) := by
    rw [map_mul θ, map_pow]
    ring
  have ht : ∀ s, flowTerm v θ ρ (coeff (q * M) (θ h)) s * ρ ^ (q * M) ≤
      max (flowTerm v θ ρ h (s + q * M)) (c * B) := fun s =>
    (hS.flowTerm_coeff_mul_pow_le hh (q * M) s).trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left hsup zero_le))
  have htB : ∀ s, seriesTerm v ρ (θ (coeff (q * M) (θ h))) s ≤ B / ρ ^ (q * M) :=
    fun s => (le_div_iff₀ hρM).mpr ((ht s).trans (max_le (hB _) hcB))
  have hQ : ∀ n, seriesTerm v ρ
      (θ (coeff (q * M) (θ h)) * (θ u ^ M - X ^ (q * M))) n ≤ ϑ * B := by
    intro n
    refine (seriesTerm_mul_le htB (seriesTerm_pow_sub_X_pow_le hϑ hE M) n).trans_eq ?_
    rw [mul_comm ϑ, ← mul_assoc, div_mul_cancel₀ _ hρM.ne', mul_comm]
  have hPn : ∀ n, seriesTerm v ρ (θ (coeff (q * M) (θ h)) * X ^ (q * M)) n =
      if q * M ≤ n then flowTerm v θ ρ (coeff (q * M) (θ h)) (n - q * M) * ρ ^ (q * M) else 0 := by
    intro n
    rw [seriesTerm, PowerSeries.coeff_mul_X_pow']
    split_ifs with hn
    · rw [flowTerm_def, mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    · rw [map_zero, zero_mul]
  have hPle : ∀ n, seriesTerm v ρ (θ (coeff (q * M) (θ h)) * X ^ (q * M)) n ≤
      max (flowTerm v θ ρ h n) (c * B) := by
    intro n
    rw [hPn]
    split_ifs with hn
    · have := ht (n - q * M)
      rwa [Nat.sub_add_cancel hn] at this
    · exact zero_le
  have hD : ∀ n, q * M ≤ n → seriesTerm v ρ
      (θ h - θ (coeff (q * M) (θ h)) * X ^ (q * M)) n ≤ δ := by
    intro n hn
    by_cases hn' : q * (M + 1) ≤ n
    · exact (seriesTerm_sub_le _ _ n).trans
        (max_le (htop n hn') ((hPle n).trans (max_le (htop n hn') hcδ)))
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hr : r < p ^ a := by
        rw [← hqa]
        rw [mul_add, mul_one] at hn'
        omega
      have hC : (((q * M + r).choose (q * M) : ℕ) : K) = 1 := by
        rw [hqa]
        exact natCast_choose_pow_mul_add_eq_one p hr
      have he := hS.almostIterative_le hh (q * M) r
      rw [add_comm r, hC, one_mul] at he
      have hPc : PowerSeries.coeff (q * M + r) (θ (coeff (q * M) (θ h)) * X ^ (q * M)) =
          coeff r (θ (coeff (q * M) (θ h))) := by
        rw [coeff_mul_X_pow', ite_eq_left hn, Nat.add_sub_cancel_left]
      have hv : seriesTerm v ρ
          (θ h - θ (coeff (q * M) (θ h)) * X ^ (q * M)) (q * M + r) =
          v (coeff r (θ (coeff (q * M) (θ h))) - coeff (q * M + r) (θ h)) * ρ ^ (q * M + r) := by
        rw [seriesTerm, map_sub, hPc, Valuation.map_sub_swap]
      rw [hv]
      exact he.trans ((mul_le_mul_of_nonneg_left hsup zero_le).trans hcδ)
  have hflow : ∀ n, flowTerm v θ ρ (coeff (q * M) (θ h) * u ^ M) n ≤
      max (seriesTerm v ρ (θ (coeff (q * M) (θ h)) * X ^ (q * M)) n) (ϑ * B) := by
    intro n
    rw [flowTerm, hsplit]
    exact (seriesTerm_add_le _ _ n).trans (max_le_max le_rfl (hQ n))
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n => ?_⟩
  · rw [flowTerm, map_sub, hsplit, ← sub_sub]
    exact (seriesTerm_sub_le _ _ n).trans (max_le (hD n hn) ((hQ n).trans hϑδ))
  · refine (hflow n).trans (max_le ?_ le_rfl)
    rw [hPn, ite_eq_right (not_le.mpr hn)]
    exact zero_le
  · exact (hflow n).trans (max_le ((hPle n).trans (max_le (hB n) hcB)) hϑB)

/-- The descending induction of the division by `W`: if `θ(Wα)` is close to `T^q` and the terms of `h ∈ A` are at most `B`, and at most `δ` from the index `q(M + 1)` on, there is `y ∈ A` such that `h - Wy` has terms at most `δ` from the index `q` on, while `Wy` has terms at most `B`, and at most `ϑ B` below the index `q`. -/
theorem reduce_aux (p : ℕ) [Fact p.Prime] [CharP K p] {a q : ℕ} (hqa : q = p ^ a) {W α : K}
    (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, seriesTerm v ρ (θ (W * α) - X ^ q) n ≤ ϑ * ρ ^ q) {B δ : ℝ≥0}
    (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) (M : ℕ) :
    ∀ h ∈ A, (∀ n, flowTerm v θ ρ h n ≤ B) →
      (∀ n, q * (M + 1) ≤ n → flowTerm v θ ρ h n ≤ δ) →
      ∃ y ∈ A, (∀ n, q ≤ n → flowTerm v θ ρ (h - W * y) n ≤ δ) ∧
        (∀ n, n < q → flowTerm v θ ρ (W * y) n ≤ ϑ * B) ∧ ∀ n, flowTerm v θ ρ (W * y) n ≤ B := by
  have hu : W * α ∈ A := A.mul_mem hW hα
  induction M with
  | zero =>
    intro h hh hB htop
    refine ⟨0, A.zero_mem, fun n hn => ?_, fun n _ => ?_, fun n => ?_⟩
    · rw [mul_zero, sub_zero]
      exact htop n (by simpa using hn)
    · rw [mul_zero, flowTerm_zero_left]
      exact zero_le
    · rw [mul_zero, flowTerm_zero_left]
      exact zero_le
  | succ M ih =>
    intro h hh hB htop
    obtain ⟨h1, h2, h3⟩ := hS.reduce_step p hqa hϑ hE hh hB hcδ hϑδ (M + 1) htop
    have htA : coeff (q * (M + 1)) (θ h) ∈ A := hS.coeff_mem h hh _
    have hsA : coeff (q * (M + 1)) (θ h) * (W * α) ^ (M + 1) ∈ A := A.mul_mem htA (A.pow_mem hu _)
    obtain ⟨y, hy, hy1, hy2, hy3⟩ := ih (h - coeff (q * (M + 1)) (θ h) * (W * α) ^ (M + 1))
      (A.sub_mem hh hsA) (fun n => (flowTerm_sub_le _ _ n).trans (max_le (hB n) (h3 n))) h1
    have e : W * (coeff (q * (M + 1)) (θ h) * α * (W * α) ^ M + y) =
        coeff (q * (M + 1)) (θ h) * (W * α) ^ (M + 1) + W * y := by ring
    refine ⟨coeff (q * (M + 1)) (θ h) * α * (W * α) ^ M + y,
      A.add_mem (A.mul_mem (A.mul_mem htA hα) (A.pow_mem hu _)) hy, fun n hn => ?_,
      fun n hn => ?_, fun n => ?_⟩
    · rw [e, ← sub_sub]
      exact hy1 n hn
    · rw [e]
      have hnq : n < q * (M + 1) := by nlinarith
      exact (flowTerm_add_le _ _ n).trans (max_le (h2 n hnq) (hy2 n hn))
    · rw [e]
      exact (flowTerm_add_le _ _ n).trans (max_le (h3 n) (hy3 n))

/-- The division by `W` up to the terms of index below `q`: if `θ(Wα)` is close to `T^q`, `δ > 0` and the terms of `h ∈ A` are at most `B`, there is `y ∈ A` such that `h - Wy` has terms at most `δ` from the index `q` on, while `Wy` has terms at most `B`, and at most `ϑ B` below the index `q`. -/
theorem reduce (p : ℕ) [hp : Fact p.Prime] [CharP K p] {a q : ℕ} (hqa : q = p ^ a) {W α : K}
    (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, seriesTerm v ρ (θ (W * α) - X ^ q) n ≤ ϑ * ρ ^ q) {B δ : ℝ≥0}
    (hδ : 0 < δ) (hcδ : c * B ≤ δ) (hϑδ : ϑ * B ≤ δ) {h : K} (hh : h ∈ A)
    (hB : ∀ n, flowTerm v θ ρ h n ≤ B) :
    ∃ y ∈ A, (∀ n, q ≤ n → flowTerm v θ ρ (h - W * y) n ≤ δ) ∧
      (∀ n, n < q → flowTerm v θ ρ (W * y) n ≤ ϑ * B) ∧ ∀ n, flowTerm v θ ρ (W * y) n ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hS.tendsto h hh).eventually (gt_mem_nhds hδ))
  have hq : 0 < q := by
    rw [hqa]
    exact pow_pos hp.out.pos a
  refine hS.reduce_aux p hqa hW hα hϑ hE hcδ hϑδ N h hh hB fun n hn => (hN n ?_).le
  nlinarith

/-- One division by `W`, with `c_1 ≥ max(c, ϑ)` and `c_1 > 0`: for `g ∈ A` there is `x ∈ A` with `‖θ(Wx)‖_ρ ≤ ‖θ(g)‖_ρ` and either `‖θ(g - Wx)‖_ρ ≤ c_1 ‖θ(g)‖_ρ` or `g - Wx` of index zero. -/
theorem division_step (p : ℕ) [Fact p.Prime] [CharP K p] {a q : ℕ} (hqa : q = p ^ a) {W α : K}
    (hW : W ∈ A) (hα : α ∈ A)
    (hmin : ∀ g ∈ A, ∀ j, 0 < j → j < q →
      ¬ ∀ m, m ≠ j → flowTerm v θ ρ g m < flowTerm v θ ρ g j) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, seriesTerm v ρ (θ (W * α) - X ^ q) n ≤ ϑ * ρ ^ q) {c₁ : ℝ≥0}
    (hc₁ : 0 < c₁) (hcc₁ : c ≤ c₁) (hϑc₁ : ϑ ≤ c₁) {g : K} (hg : g ∈ A) :
    ∃ x ∈ A, familyGaussNorm v θ ρ (W * x) ≤ familyGaussNorm v θ ρ g ∧
      (familyGaussNorm v θ ρ (g - W * x) ≤ c₁ * familyGaussNorm v θ ρ g ∨ IsIndexZero v θ ρ (g - W * x)) := by
  rcases eq_or_ne g 0 with rfl | hg0
  · exact ⟨0, A.zero_mem, by simp [familyGaussNorm_zero], Or.inl (by simp [familyGaussNorm_zero])⟩
  have hBpos : 0 < familyGaussNorm v θ ρ g := by
    have := hS.flowTerm_le_familyGaussNorm hg 0
    rw [flowTerm_zero hS.constantCoeff_eq] at this
    exact (v.pos_iff.mpr hg0).trans_le this
  have hcδ : c * familyGaussNorm v θ ρ g ≤ c₁ * familyGaussNorm v θ ρ g := mul_le_mul_of_nonneg_right hcc₁ zero_le
  have hϑδ : ϑ * familyGaussNorm v θ ρ g ≤ c₁ * familyGaussNorm v θ ρ g := mul_le_mul_of_nonneg_right hϑc₁ zero_le
  obtain ⟨y, hy, hy1, hy2, hy3⟩ := hS.reduce p hqa hW hα hϑ hE (mul_pos hc₁ hBpos) hcδ hϑδ hg
    (hS.flowTerm_le_familyGaussNorm hg)
  refine ⟨y, hy, familyGaussNorm_le_of_flowTerm_le hy3, ?_⟩
  by_cases hlow : ∀ n, n < q → flowTerm v θ ρ g n ≤ c₁ * familyGaussNorm v θ ρ g
  · left
    refine familyGaussNorm_le_of_flowTerm_le fun n => ?_
    rcases lt_or_ge n q with hn | hn
    · exact (flowTerm_sub_le _ _ n).trans (max_le (hlow n hn) ((hy2 n hn).trans hϑδ))
    · exact hy1 n hn
  · right
    push Not at hlow
    obtain ⟨n, hnq, hn⟩ := hlow
    have hrA : g - W * y ∈ A := A.sub_mem hg (A.mul_mem hW hy)
    have hrn : c₁ * familyGaussNorm v θ ρ g < flowTerm v θ ρ (g - W * y) n := by
      have h1 := flowTerm_add_le (v := v) (θ := θ) (ρ := ρ) (g - W * y) (W * y) n
      rw [sub_add_cancel] at h1
      rcases lt_max_iff.mp (hn.trans_le h1) with h | h
      · exact h
      · exact absurd ((hy2 n hnq).trans hϑδ) (not_le.mpr h)
    have hr0 : g - W * y ≠ 0 := by
      intro h0
      rw [h0, flowTerm_zero_left] at hrn
      exact not_lt.mpr (zero_le) hrn
    obtain ⟨i, hi, hisup⟩ := hS.exists_dominant hrA hr0
    have hiq : i < q := by
      by_contra hiq
      have h1 := hy1 i (not_lt.mp hiq)
      rw [hisup] at h1
      exact lt_irrefl _ ((hrn.trans_le (hS.flowTerm_le_familyGaussNorm hrA n)).trans_le h1)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact isIndexZero_of_dominant hS.constantCoeff_eq hr0 hi
    · exact absurd hi (hmin _ hrA i hipos hiq)

/-- `N` divisions by `W`: for `g ∈ A` there is `x ∈ A` with `‖θ(Wx)‖_ρ ≤ ‖θ(g)‖_ρ` and either `‖θ(g - Wx)‖_ρ ≤ c_1^N ‖θ(g)‖_ρ` or `g - Wx` of index zero. -/
theorem division_pow (p : ℕ) [Fact p.Prime] [CharP K p] {a q : ℕ} (hqa : q = p ^ a) {W α : K}
    (hW : W ∈ A) (hα : α ∈ A)
    (hmin : ∀ g ∈ A, ∀ j, 0 < j → j < q →
      ¬ ∀ m, m ≠ j → flowTerm v θ ρ g m < flowTerm v θ ρ g j) {ϑ : ℝ≥0} (hϑ : ϑ ≤ 1)
    (hE : ∀ n, seriesTerm v ρ (θ (W * α) - X ^ q) n ≤ ϑ * ρ ^ q) {c₁ : ℝ≥0}
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1) (hcc₁ : c ≤ c₁) (hϑc₁ : ϑ ≤ c₁) {g : K} (hg : g ∈ A)
    (N : ℕ) :
    ∃ x ∈ A, familyGaussNorm v θ ρ (W * x) ≤ familyGaussNorm v θ ρ g ∧
      (familyGaussNorm v θ ρ (g - W * x) ≤ c₁ ^ N * familyGaussNorm v θ ρ g ∨
        IsIndexZero v θ ρ (g - W * x)) := by
  induction N with
  | zero => exact ⟨0, A.zero_mem, by simp [familyGaussNorm_zero], Or.inl (by simp)⟩
  | succ N ih =>
    obtain ⟨x, hx, hx1, hx2⟩ := ih
    rcases hx2 with hx2 | hx2
    · have hrA : g - W * x ∈ A := A.sub_mem hg (A.mul_mem hW hx)
      obtain ⟨x', hx', hx'1, hx'2⟩ :=
        hS.division_step p hqa hW hα hmin hϑ hE hc₁ hcc₁ hϑc₁ hrA
      refine ⟨x + x', A.add_mem hx hx', familyGaussNorm_le_of_flowTerm_le fun n => ?_, ?_⟩
      · rw [mul_add]
        refine (flowTerm_add_le _ _ n).trans
          (max_le ((hS.flowTerm_le_familyGaussNorm (A.mul_mem hW hx) n).trans hx1) ?_)
        calc flowTerm v θ ρ (W * x') n ≤ familyGaussNorm v θ ρ (W * x') :=
              hS.flowTerm_le_familyGaussNorm (A.mul_mem hW hx') n
          _ ≤ familyGaussNorm v θ ρ (g - W * x) := hx'1
          _ ≤ c₁ ^ N * familyGaussNorm v θ ρ g := hx2
          _ ≤ familyGaussNorm v θ ρ g := mul_le_of_le_one_left (zero_le) (pow_le_one₀ (zero_le) hc₁')
      · have e : g - W * (x + x') = (g - W * x) - W * x' := by ring
        rw [e]
        rcases hx'2 with h | h
        · left
          calc familyGaussNorm v θ ρ (g - W * x - W * x') ≤ c₁ * familyGaussNorm v θ ρ (g - W * x) := h
            _ ≤ c₁ * (c₁ ^ N * familyGaussNorm v θ ρ g) := mul_le_mul_of_nonneg_left hx2 zero_le
            _ = c₁ ^ (N + 1) * familyGaussNorm v θ ρ g := by ring
        · exact Or.inr h
    · exact ⟨x, hx, hx1, Or.inr hx2⟩

/-- A convergent stable family on `A` in characteristic `p` has a Weierstrass divisor. -/
theorem exists_isWeierstrassDivisor (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    ∃ W, IsWeierstrassDivisor v θ ρ A W := by
  obtain ⟨a, W, hW, hWi, hmin⟩ := hS.exists_pow_dominant p
  have hq : 0 < p ^ a := pow_pos hp.out.pos a
  obtain ⟨α, hα, ϑ, hϑ, hE⟩ := hS.exists_mul_near_X_pow hq hW hWi
  have hc₁ : (0 : ℝ≥0) < max (max c ϑ) (1 / 2) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc₁' : max (max c ϑ) (1 / 2) < 1 :=
    max_lt (max_lt hS.lt_one hϑ) (by norm_num)
  refine ⟨W, hW, ⟨p ^ a, hq, fun m hm => hWi m hm⟩, fun g hg ε hε => ?_⟩
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε' (by positivity : (0 : ℝ) <
    familyGaussNorm v θ ρ g + 1)) (show ((max (max c ϑ) (1 / 2) : ℝ≥0) : ℝ) < 1 by exact_mod_cast hc₁')
  obtain ⟨x, hx, hx1, hx2⟩ := hS.division_pow p rfl hW hα hmin hϑ.le hE hc₁ hc₁'.le
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) hg N
  refine ⟨x, hx, hx1, ?_⟩
  rcases hx2 with h | h
  · left
    rw [lt_div_iff₀ (by positivity)] at hN
    rw [← NNReal.coe_le_coe]
    have hB : (0 : ℝ) ≤ familyGaussNorm v θ ρ g := (familyGaussNorm v θ ρ g).2
    calc (familyGaussNorm v θ ρ (g - W * x) : ℝ)
        ≤ ((max (max c ϑ) (1 / 2) : ℝ≥0) : ℝ) ^ N * familyGaussNorm v θ ρ g := by exact_mod_cast h
      _ ≤ ((max (max c ϑ) (1 / 2) : ℝ≥0) : ℝ) ^ N * (familyGaussNorm v θ ρ g + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ε := hN.le
  · exact Or.inr h

end IsConvergentStableFamily

end Family

end Singularity
