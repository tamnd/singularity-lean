/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.StableFamily

/-!
# Localization at the elements of index zero

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 2 of item T4. Let `θ : K →+* K⟦X⟧` be a ring map with `θ_0 = id`, `v` a valuation of `K` with values in `ℝ≥0`, and `ρ` a radius. An element of index zero `g` has a series `θ(g)` whose constant term dominates strictly at `ρ`, so `θ(g)` is a unit of the series that converge at `ρ`. This file shows that `g⁻¹` behaves in the same way, and builds from a `k`-subalgebra `A` of `K` the subalgebra `A[1/s : s ∈ A of index zero]`, which keeps the properties of `A` asked by a convergent stable family and contains the inverse of each of its elements of index zero.

## Main results

* `Singularity.mul_coeff_succ_inv`: the recursion `g θ_{n+1}(g⁻¹) = -∑_{i + j = n} θ_{i+1}(g) θ_j(g⁻¹)`.
* `Singularity.IsIndexZero.inv`: the inverse of an element of index zero has index zero.
* `Singularity.IsIndexZero.exists_gap`: when the terms tend to `0`, an element of index zero has a gap `κ < 1`, with `|θ_m g| ρ^m ≤ κ |g|` for `m > 0`.
* `Singularity.IsIndexZero.tendsto_inv`: when the terms of an element `g` of index zero tend to `0`, so do the terms of `g⁻¹`.
* `Singularity.tendsto_mul_of_tendsto`: the terms of a product tend to `0` when the terms of both factors do.
* `Singularity.coeff_inv_mem`: the coefficients `θ_m(g⁻¹)` lie in a subring containing `g⁻¹` and the `θ_m(g)`.
* `Singularity.indexZeroLocalization`: the subalgebra of the quotients `a / s` with `a, s ∈ A` and `s` of index zero.
* `Singularity.coeff_mem_indexZeroLocalization`, `Singularity.tendsto_of_mem_indexZeroLocalization` and `Singularity.inv_mem_indexZeroLocalization`: the localization is stable under every `θ_m`, its series converge at `ρ`, and it contains the inverse of each of its elements of index zero.
* `Singularity.exists_eq_div_indexZeroLocalization`: if `K` is the fraction field of `A`, it is the fraction field of the localization.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries Filter Topology
open scoped NNReal

namespace Singularity

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {θ : K →+* K⟦X⟧} {ρ : ℝ≥0}

/-- Terms that are eventually below every `ε > 0` tend to `0`. -/
theorem tendsto_zero_of_forall_eventually_le {f : ℕ → ℝ≥0}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ m in atTop, f m ≤ ε) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => absurd ha (by simp), fun ε hε => ?_⟩
  exact (h (ε / 2) (half_pos hε)).mono fun m hm => hm.trans_lt (half_lt_self hε)

/-- A sum of terms with `|f i| r ≤ B` has `|∑ f i| r ≤ B`. -/
theorem valuation_sum_mul_radius_le {ι : Type*} (s : Finset ι) (f : ι → K) {r B : ℝ≥0}
    (h : ∀ i ∈ s, v (f i) * r ≤ B) : v (∑ i ∈ s, f i) * r ≤ B := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [mul_zero]
    exact zero_le
  have hr : 0 < r := pos_iff_ne_zero.2 hr
  rw [← le_div_iff₀ hr]
  exact Valuation.map_sum_le _ fun i hi => (le_div_iff₀ hr).2 (h i hi)

/-- If `θ_0 g = g`, then `θ_0(g⁻¹) = g⁻¹`. -/
theorem constantCoeff_inv {g : K} (h0 : constantCoeff (θ g) = g) :
    constantCoeff (θ g⁻¹) = g⁻¹ := by
  have := map_inv₀ ((constantCoeff : K⟦X⟧ →+* K).comp θ) g
  rw [RingHom.comp_apply, RingHom.comp_apply, h0] at this
  exact this

/-- The element `1` has index zero. -/
theorem isIndexZero_one : IsIndexZero v θ ρ 1 := by
  refine ⟨one_ne_zero, fun m hm => ?_⟩
  simp [coeff_one, hm.ne']

/-- The recursion for the coefficients of the series of `g⁻¹`: `g θ_{n+1}(g⁻¹) = -∑_{i + j = n} θ_{i+1}(g) θ_j(g⁻¹)`. -/
theorem mul_coeff_succ_inv {g : K} (h0 : constantCoeff (θ g) = g) (n : ℕ) :
    g * coeff (n + 1) (θ g⁻¹) =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff (p.1 + 1) (θ g) * coeff p.2 (θ g⁻¹) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have h1 : θ g * θ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have h2 := congrArg (coeff (n + 1)) h1
  rw [coeff_mul, coeff_one, Finset.Nat.sum_antidiagonal_succ,
    coeff_zero_eq_constantCoeff_apply, h0] at h2
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- If every product `|θ_{i+1} g| ρ^(i+1) |θ_j(g⁻¹)| ρ^j` with `i + j = n` is at most `B`, then `|θ_{n+1}(g⁻¹)| ρ^(n+1) ≤ B |g⁻¹|`. -/
theorem coeff_succ_inv_le {g : K} (h0 : constantCoeff (θ g) = g) (hg : g ≠ 0) (n : ℕ)
    {B : ℝ≥0} (h : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      v (coeff (p.1 + 1) (θ g)) * ρ ^ (p.1 + 1) * (v (coeff p.2 (θ g⁻¹)) * ρ ^ p.2) ≤ B) :
    v (coeff (n + 1) (θ g⁻¹)) * ρ ^ (n + 1) ≤ B * v g⁻¹ := by
  have key : v g * (v (coeff (n + 1) (θ g⁻¹)) * ρ ^ (n + 1)) ≤ B := by
    rw [← mul_assoc (v g), ← v.map_mul, mul_coeff_succ_inv h0, Valuation.map_neg]
    refine valuation_sum_mul_radius_le _ _ fun p hp => ?_
    have hpn : p.1 + 1 + p.2 = n + 1 := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
    rw [map_mul, ← hpn, pow_add]
    calc v (coeff (p.1 + 1) (θ g)) * v (coeff p.2 (θ g⁻¹)) * (ρ ^ (p.1 + 1) * ρ ^ p.2)
        = v (coeff (p.1 + 1) (θ g)) * ρ ^ (p.1 + 1) * (v (coeff p.2 (θ g⁻¹)) * ρ ^ p.2) := by
          ring
      _ ≤ B := h p hp
  calc v (coeff (n + 1) (θ g⁻¹)) * ρ ^ (n + 1)
      = v g⁻¹ * (v g * (v (coeff (n + 1) (θ g⁻¹)) * ρ ^ (n + 1))) := by
        rw [← mul_assoc (v g⁻¹), ← v.map_mul, inv_mul_cancel₀ hg, v.map_one, one_mul]
    _ ≤ v g⁻¹ * B := mul_le_mul_of_nonneg_left key zero_le
    _ = B * v g⁻¹ := mul_comm _ _

/-- The inverse of an element of index zero has index zero. -/
theorem IsIndexZero.inv {g : K} (h0 : constantCoeff (θ g) = g) (hg : IsIndexZero v θ ρ g) :
    IsIndexZero v θ ρ g⁻¹ := by
  have hvg : 0 < v g := (Valuation.pos_iff _).2 hg.1
  have hvi : 0 < v g⁻¹ := (Valuation.pos_iff _).2 (inv_ne_zero hg.1)
  have hone : v g * v g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg.1, map_one]
  refine ⟨inv_ne_zero hg.1, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    have hle (j : ℕ) (hj : j ≤ n) : v (coeff j (θ g⁻¹)) * ρ ^ j ≤ v g⁻¹ := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv h0]
      · exact (ih j (Nat.lt_succ_of_le hj) hj0).le
    have hlt (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) :
        v (coeff (p.1 + 1) (θ g)) * ρ ^ (p.1 + 1) * (v (coeff p.2 (θ g⁻¹)) * ρ ^ p.2) < 1 := by
      have hp2 : p.2 ≤ n := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        omega
      rw [← hone]
      calc _ ≤ v (coeff (p.1 + 1) (θ g)) * ρ ^ (p.1 + 1) * v g⁻¹ :=
            mul_le_mul_of_nonneg_left (hle p.2 hp2) zero_le
        _ < v g * v g⁻¹ := mul_lt_mul_of_pos_right (hg.2 _ p.1.succ_pos) hvi
    have hne : (Finset.HasAntidiagonal.antidiagonal n).Nonempty := ⟨(0, n), by simp⟩
    obtain ⟨B, hB, hBle⟩ : ∃ B < (1 : ℝ≥0), ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        v (coeff (p.1 + 1) (θ g)) * ρ ^ (p.1 + 1) * (v (coeff p.2 (θ g⁻¹)) * ρ ^ p.2) ≤ B :=
      ⟨_, (Finset.sup'_lt_iff hne).2 hlt, fun p hp => Finset.le_sup' (fun p : ℕ × ℕ =>
        v (coeff (p.1 + 1) (θ g)) * ρ ^ (p.1 + 1) * (v (coeff p.2 (θ g⁻¹)) * ρ ^ p.2)) hp⟩
    calc _ ≤ B * v g⁻¹ := coeff_succ_inv_le h0 hg.1 n hBle
      _ < 1 * v g⁻¹ := mul_lt_mul_of_pos_right hB hvi
      _ = v g⁻¹ := one_mul _

/-- An element of index zero whose terms tend to `0` has a gap `κ < 1`: `|θ_m g| ρ^m ≤ κ |g|` for every `m > 0`. -/
theorem IsIndexZero.exists_gap {g : K} (hg : IsIndexZero v θ ρ g)
    (ht : Tendsto (fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) atTop (𝓝 0)) :
    ∃ κ : ℝ≥0, κ < 1 ∧ ∀ m : ℕ, 0 < m → v (coeff m (θ g)) * ρ ^ m ≤ κ * v g := by
  have hvg : 0 < v g := (Valuation.pos_iff _).2 hg.1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hvg)))
  set M := (Finset.Ioo 0 N).sup fun m => v (coeff m (θ g)) * ρ ^ m
  have hM : M < v g := (Finset.sup_lt_iff hvg).2 fun m hm => hg.2 m (Finset.mem_Ioo.1 hm).1
  refine ⟨max 2⁻¹ (M / v g), max_lt two_inv_lt_one ((div_lt_one hvg).2 hM), fun m hm => ?_⟩
  rcases lt_or_ge m N with hmN | hmN
  · calc _ ≤ M := Finset.le_sup (f := fun m => v (coeff m (θ g)) * ρ ^ m)
          (Finset.mem_Ioo.2 ⟨hm, hmN⟩)
      _ = M / v g * v g := (div_mul_cancel₀ M hvg.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  · refine (hN m hmN).le.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le

/-- When the terms of an element `g` of index zero tend to `0`, so do the terms of `g⁻¹`. -/
theorem IsIndexZero.tendsto_inv {g : K} (h0 : constantCoeff (θ g) = g)
    (hg : IsIndexZero v θ ρ g)
    (ht : Tendsto (fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => v (coeff m (θ g⁻¹)) * ρ ^ m) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, hgap⟩ := hg.exists_gap ht
  have hvg : 0 < v g := (Valuation.pos_iff _).2 hg.1
  have hvi : 0 < v g⁻¹ := (Valuation.pos_iff _).2 (inv_ne_zero hg.1)
  have hone : v g * v g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg.1, map_one]
  have hinv := hg.inv h0
  refine tendsto_zero_of_forall_eventually_le fun ε hε => ?_
  set η := ε / v g⁻¹ with hη
  have hη0 : 0 < η := div_pos hε hvi
  obtain ⟨I, hI⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (mul_pos hη0 hvg)))
  -- After `k` blocks of `I + 1` steps the terms of `g⁻¹` are at most `max(κ^k, η) |g⁻¹|`.
  have claim (k : ℕ) : ∀ m : ℕ, k * (I + 1) ≤ m →
      v (coeff m (θ g⁻¹)) * ρ ^ m ≤ max (κ ^ k) η * v g⁻¹ := by
    induction k with
    | zero =>
      intro m _
      calc _ ≤ v g⁻¹ := hinv.le (constantCoeff_inv h0) m
        _ = 1 * v g⁻¹ := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [pow_zero]; exact le_max_left _ _) zero_le
    | succ k ih =>
      intro m hm
      have hkI : (k + 1) * (I + 1) = k * (I + 1) + (I + 1) := Nat.succ_mul k (I + 1)
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
      refine coeff_succ_inv_le h0 hg.1 n fun p hp => ?_
      have hpn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rcases le_or_gt I (p.1 + 1) with hpI | hpI
      · calc _ ≤ η * v g * v g⁻¹ := mul_le_mul' (hI _ hpI).le (hinv.le (constantCoeff_inv h0) _)
          _ = η := by rw [mul_assoc, hone, mul_one]
          _ ≤ max (κ ^ (k + 1)) η := le_max_right _ _
      · have hp2 : k * (I + 1) ≤ p.2 := by
          generalize k * (I + 1) = q at hm hkI ⊢
          omega
        calc _ ≤ κ * v g * (max (κ ^ k) η * v g⁻¹) := mul_le_mul' (hgap _ p.1.succ_pos) (ih _ hp2)
          _ = κ * max (κ ^ k) η * (v g * v g⁻¹) := by ring
          _ = κ * max (κ ^ k) η := by rw [hone, mul_one]
          _ ≤ max (κ ^ (k + 1)) η := by
            rw [mul_max_of_nonneg _ _ zero_le, ← pow_succ']
            exact max_le_max le_rfl (mul_le_of_le_one_left zero_le hκ.le)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη0 hκ
  refine eventually_atTop.2 ⟨k * (I + 1), fun m hm => (claim k m hm).trans ?_⟩
  rw [max_eq_right hk.le, hη, div_mul_cancel₀ ε hvi.ne']

/-- The terms of a product tend to `0` when the terms of both factors do. -/
theorem tendsto_mul_of_tendsto {f h : K}
    (hf : Tendsto (fun m : ℕ => v (coeff m (θ f)) * ρ ^ m) atTop (𝓝 0))
    (hh : Tendsto (fun m : ℕ => v (coeff m (θ h)) * ρ ^ m) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => v (coeff m (θ (f * h))) * ρ ^ m) atTop (𝓝 0) := by
  obtain ⟨Bf, hBf⟩ := hf.bddAbove_range
  obtain ⟨Bh, hBh⟩ := hh.bddAbove_range
  refine tendsto_zero_of_forall_eventually_le fun ε hε => ?_
  have hf' : Tendsto (fun m : ℕ => v (coeff m (θ f)) * ρ ^ m * Bh) atTop (𝓝 0) := by
    simpa using hf.mul_const Bh
  have hh' : Tendsto (fun m : ℕ => Bf * (v (coeff m (θ h)) * ρ ^ m)) atTop (𝓝 0) := by
    simpa using hh.const_mul Bf
  obtain ⟨I, hI⟩ := eventually_atTop.1 (hf'.eventually (gt_mem_nhds hε))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hh'.eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨I + J, fun m hm => ?_⟩
  rw [map_mul θ, coeff_mul]
  refine valuation_sum_mul_radius_le _ _ fun p hp => ?_
  have hpm : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, ← hpm, pow_add]
  have hfB := hBf ⟨p.1, rfl⟩
  have hhB := hBh ⟨p.2, rfl⟩
  calc v (coeff p.1 (θ f)) * v (coeff p.2 (θ h)) * (ρ ^ p.1 * ρ ^ p.2)
      = v (coeff p.1 (θ f)) * ρ ^ p.1 * (v (coeff p.2 (θ h)) * ρ ^ p.2) := by ring
    _ ≤ ε := by
      rcases le_or_gt I p.1 with h1 | h1
      · exact (mul_le_mul_of_nonneg_left hhB zero_le).trans (hI _ h1).le
      · exact (mul_le_mul_of_nonneg_right hfB zero_le).trans (hJ _ (by omega)).le

/-- The coefficients `θ_m(g⁻¹)` lie in a subring `S` that contains `g⁻¹` and every `θ_m(g)`. -/
theorem coeff_inv_mem {g : K} (h0 : constantCoeff (θ g) = g) {S : Subring K} (hgS : g⁻¹ ∈ S)
    (hS : ∀ m : ℕ, coeff m (θ g) ∈ S) (m : ℕ) : coeff m (θ g⁻¹) ∈ S := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | n
    · rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv h0]
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    have : coeff (n + 1) (θ g⁻¹) = g⁻¹ * (g * coeff (n + 1) (θ g⁻¹)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hg, one_mul]
    rw [this, mul_coeff_succ_inv h0]
    refine S.mul_mem hgS (S.neg_mem (S.sum_mem fun p hp => S.mul_mem (hS _) (ih _ ?_)))
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    omega

section Localization

variable {k : Type*} [Field k] [Algebra k K]

variable (v θ ρ) in
/-- The localization `A[1/s : s ∈ A of index zero]` of a `k`-subalgebra `A` of `K`: the quotients `a / s` with `a, s ∈ A` and `s` of index zero at `ρ`. -/
def indexZeroLocalization (h0 : ∀ g : K, constantCoeff (θ g) = g) (A : Subalgebra k K) :
    Subalgebra k K where
  carrier := {x | ∃ a ∈ A, ∃ s ∈ A, IsIndexZero v θ ρ s ∧ x = a * s⁻¹}
  mul_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hs0, rfl⟩ ⟨b, hb, t, ht, ht0, rfl⟩
    exact ⟨a * b, A.mul_mem ha hb, s * t, A.mul_mem hs ht, hs0.mul h0 ht0, by
      rw [mul_inv]
      ring⟩
  one_mem' := ⟨1, A.one_mem, 1, A.one_mem, isIndexZero_one, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hs0, rfl⟩ ⟨b, hb, t, ht, ht0, rfl⟩
    refine ⟨a * t + s * b, A.add_mem (A.mul_mem ha ht) (A.mul_mem hs hb), s * t,
      A.mul_mem hs ht, hs0.mul h0 ht0, ?_⟩
    simp only [← div_eq_mul_inv]
    rw [div_add_div _ _ hs0.1 ht0.1]
  zero_mem' := ⟨0, A.zero_mem, 1, A.one_mem, isIndexZero_one, by simp⟩
  algebraMap_mem' c := ⟨algebraMap k K c, A.algebraMap_mem c, 1, A.one_mem, isIndexZero_one,
    by simp⟩

variable {h0 : ∀ g : K, constantCoeff (θ g) = g} {A : Subalgebra k K}

/-- The elements of the localization of `A` at the elements of index zero are the quotients `a / s` with `a, s ∈ A` and `s` of index zero. -/
theorem mem_indexZeroLocalization {x : K} :
    x ∈ indexZeroLocalization v θ ρ h0 A ↔ ∃ a ∈ A, ∃ s ∈ A, IsIndexZero v θ ρ s ∧ x = a * s⁻¹ :=
  Iff.rfl

/-- The subalgebra `A` lies in its localization at the elements of index zero. -/
theorem le_indexZeroLocalization : A ≤ indexZeroLocalization v θ ρ h0 A :=
  fun a ha => ⟨a, ha, 1, A.one_mem, isIndexZero_one, by simp⟩

/-- The inverse of an element of index zero of `A` lies in the localization. -/
theorem inv_mem_indexZeroLocalization_of_mem {s : K} (hs : s ∈ A) (hs0 : IsIndexZero v θ ρ s) :
    s⁻¹ ∈ indexZeroLocalization v θ ρ h0 A :=
  ⟨1, A.one_mem, s, hs, hs0, by simp⟩

/-- If `A` is stable under every `θ_m`, so is its localization at the elements of index zero. -/
theorem coeff_mem_indexZeroLocalization (hA : ∀ g ∈ A, ∀ m : ℕ, coeff m (θ g) ∈ A) {x : K}
    (hx : x ∈ indexZeroLocalization v θ ρ h0 A) (m : ℕ) :
    coeff m (θ x) ∈ indexZeroLocalization v θ ρ h0 A := by
  obtain ⟨a, ha, s, hs, hs0, rfl⟩ := hx
  set B := indexZeroLocalization v θ ρ h0 A
  have hinv (j : ℕ) : coeff j (θ s⁻¹) ∈ B :=
    coeff_inv_mem (S := B.toSubring) (h0 s) (inv_mem_indexZeroLocalization_of_mem (h0 := h0) hs hs0)
      (fun i => le_indexZeroLocalization (h0 := h0) (hA s hs i)) j
  rw [map_mul θ, coeff_mul]
  exact B.sum_mem fun p _ =>
    B.mul_mem (le_indexZeroLocalization (h0 := h0) (hA a ha p.1)) (hinv p.2)

/-- If the terms `|θ_m g| ρ^m` tend to `0` for every `g ∈ A`, the same holds on the localization of `A` at the elements of index zero. -/
theorem tendsto_of_mem_indexZeroLocalization
    (hA : ∀ g ∈ A, Tendsto (fun m : ℕ => v (coeff m (θ g)) * ρ ^ m) atTop (𝓝 0)) {x : K}
    (hx : x ∈ indexZeroLocalization v θ ρ h0 A) :
    Tendsto (fun m : ℕ => v (coeff m (θ x)) * ρ ^ m) atTop (𝓝 0) := by
  obtain ⟨a, ha, s, hs, hs0, rfl⟩ := hx
  exact tendsto_mul_of_tendsto (hA a ha) (hs0.tendsto_inv (h0 s) (hA s hs))

/-- The localization of `A` at the elements of index zero contains the inverse of each of its elements of index zero. -/
theorem inv_mem_indexZeroLocalization {x : K} (hx : x ∈ indexZeroLocalization v θ ρ h0 A)
    (hx0 : IsIndexZero v θ ρ x) : x⁻¹ ∈ indexZeroLocalization v θ ρ h0 A := by
  obtain ⟨a, ha, s, hs, hs0, rfl⟩ := hx
  have ha0 : IsIndexZero v θ ρ a := by
    have := hx0.mul h0 hs0
    rwa [mul_assoc, inv_mul_cancel₀ hs0.1, mul_one] at this
  exact ⟨s, hs, a, ha, ha0, by rw [mul_inv, inv_inv, mul_comm]⟩

/-- If every element of `K` is a quotient of elements of `A`, the same holds for the localization of `A` at the elements of index zero. -/
theorem exists_eq_div_indexZeroLocalization (hA : ∀ g : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ g = a / b)
    (g : K) : ∃ a ∈ indexZeroLocalization v θ ρ h0 A, ∃ b ∈ indexZeroLocalization v θ ρ h0 A,
      b ≠ 0 ∧ g = a / b := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA g
  exact ⟨a, le_indexZeroLocalization (h0 := h0) ha, b, le_indexZeroLocalization (h0 := h0) hb,
    hb0, rfl⟩

end Localization

end Singularity
