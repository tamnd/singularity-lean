/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.Jacobian

/-!
# Bounds for determinants and the dominance of the constant term

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3c-2 of item T4. The inverse of the Jacobian of a flow is the adjugate divided by the determinant, so its Gauss norm is controlled by bounds on the entries and by a lower bound on the determinant.

For square matrices of power series whose entries have Gauss norm at most `β ≥ 1` at the radius `ρ`, the determinant and every entry of the adjugate have norm at most `β^n`, and two such matrices whose entries differ by at most `ε` have determinants differing by at most `β^n ε`. A power series `d` with constant term `1` and `‖d - 1‖_ρ ≤ 1` has `‖d⁻¹‖_ρ ≤ 1`.

The dominance lemma says that the determinant `d` of the Jacobian of an approximate flow `θ` of radius `Λ` satisfies `|d_m| Λ^m < 1` for all `m > 0`, provided the `t^M` coefficient of `θ(d_M) d` differs from `C(2M, M) d_{2M}` by less than `Λ^{-2M}` for every `M`. This is the coefficient of `s^M t^M` in the factorization `det J_Θ = θ^{(t)}(d) d(t)` compared with `det J_Θ ≈ d(s + t)`. If some `|d_m| Λ^m ≥ 1`, take the largest `M` where `|d_m| Λ^m` attains its maximum `D ≥ 1`. Then `d_M^2` is the dominant term of the `t^M` coefficient of `θ(d_M) d`, since `|θ_l(d_M)| Λ^l < |d_M|` for `l > 0`, while `C(2M, M) d_{2M}` is strictly smaller, which is a contradiction.

## Main results

* `Singularity.SeriesBdd.det`, `Singularity.SeriesBdd.adjugate`, `Singularity.SeriesBdd.det_sub_det`: bounds on determinants and adjugates.
* `Singularity.seriesBdd_inv`: the bound on the inverse of a power series close to `1`.
* `Singularity.valuation_coeff_mul_pow_lt_one`: the dominance lemma.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finset Filter Topology

noncomputable section

namespace Singularity

open scoped NNReal

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0}

section Matrix

variable {σ : Type*} {ρ β ε : ℝ≥0}

/-- A bound is kept by multiplication with a unit of `ℤ`. -/
theorem SeriesBdd.units_zsmul {B : ℝ≥0} {F : MvPowerSeries σ K} (hF : SeriesBdd v ρ B F)
    (u : ℤˣ) : SeriesBdd v ρ B (u • F) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hF.neg

/-- Two products of factors bounded by `β ≥ 1`, whose factors differ by at most `ε`, differ by at most `β^{|s|} ε`. -/
theorem SeriesBdd.prod_sub_prod {ι : Type*} (s : Finset ι) {F G : ι → MvPowerSeries σ K}
    (hβ : 1 ≤ β) (hF : ∀ i ∈ s, SeriesBdd v ρ β (F i)) (hG : ∀ i ∈ s, SeriesBdd v ρ β (G i))
    (hFG : ∀ i ∈ s, SeriesBdd v ρ ε (F i - G i)) :
    SeriesBdd v ρ (β ^ s.card * ε) (∏ i ∈ s, F i - ∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sub_self]
    exact SeriesBdd.zero
  | insert a s ha ih =>
    have ha' := mem_insert_self a s
    have h1 := (hF a ha').mul (ih (fun i hi => hF i (mem_insert_of_mem hi))
      (fun i hi => hG i (mem_insert_of_mem hi)) fun i hi => hFG i (mem_insert_of_mem hi))
    have h2 := (hFG a ha').mul (SeriesBdd.finset_prod s fun i hi => hG i (mem_insert_of_mem hi))
    rw [prod_const] at h2
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have key : F a * ∏ i ∈ s, F i - G a * ∏ i ∈ s, G i =
        F a * (∏ i ∈ s, F i - ∏ i ∈ s, G i) + (F a - G a) * ∏ i ∈ s, G i := by ring
    rw [key]
    refine (h1.add h2).mono (max_le (le_of_eq (by ring)) ?_)
    calc ε * β ^ s.card = β ^ s.card * ε * 1 := by ring
      _ ≤ β ^ s.card * ε * β := mul_le_mul_of_nonneg_left hβ zero_le
      _ = β ^ (s.card + 1) * ε := by ring

variable {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n (MvPowerSeries σ K)}

/-- The determinant of a matrix with entries bounded by `β` is bounded by `β^n`. -/
theorem SeriesBdd.det (hM : ∀ i j, SeriesBdd v ρ β (M i j)) :
    SeriesBdd v ρ (β ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply]
  refine SeriesBdd.sum _ fun π _ => ?_
  have := SeriesBdd.finset_prod univ fun i _ => hM (π i) i
  rw [prod_const, card_univ] at this
  exact this.units_zsmul _

/-- The entries of the adjugate of a matrix with entries bounded by `β ≥ 1` are bounded by `β^n`. -/
theorem SeriesBdd.adjugate (hβ : 1 ≤ β) (hM : ∀ i j, SeriesBdd v ρ β (M i j)) (i j : n) :
    SeriesBdd v ρ (β ^ Fintype.card n) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine SeriesBdd.det fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact SeriesBdd.one.mono hβ
    · exact SeriesBdd.zero
  · exact hM k l

/-- Two matrices with entries bounded by `β ≥ 1` and differing entrywise by at most `ε` have determinants differing by at most `β^n ε`. -/
theorem SeriesBdd.det_sub_det (hβ : 1 ≤ β) (hM : ∀ i j, SeriesBdd v ρ β (M i j))
    (hN : ∀ i j, SeriesBdd v ρ β (N i j)) (hMN : ∀ i j, SeriesBdd v ρ ε (M i j - N i j)) :
    SeriesBdd v ρ (β ^ Fintype.card n * ε) (M.det - N.det) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← sum_sub_distrib]
  refine SeriesBdd.sum _ fun π _ => ?_
  rw [← smul_sub]
  have := SeriesBdd.prod_sub_prod univ hβ (fun i _ => hM (π i) i) (fun i _ => hN (π i) i)
    fun i _ => hMN (π i) i
  rw [card_univ] at this
  exact this.units_zsmul _

end Matrix

/-- A power series with constant term `1` and `‖d - 1‖_ρ ≤ 1` has `‖d⁻¹‖_ρ ≤ 1`. -/
theorem seriesBdd_inv {ρ : ℝ≥0} {d : PowerSeries K} (hd : PowerSeries.constantCoeff d = 1)
    (h : SeriesBdd (σ := Unit) v ρ 1 (d - 1)) : SeriesBdd (σ := Unit) v ρ 1 d⁻¹ := by
  rw [seriesBdd_powerSeries_iff] at h ⊢
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rw [PowerSeries.coeff_inv, hd, inv_one]
  split_ifs with hm
  · subst hm
    simp
  · rw [neg_one_mul, Valuation.map_neg]
    refine valuation_sum_mul_le_of_le _ _ fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h2
    · have e : PowerSeries.coeff x.1 d = PowerSeries.coeff x.1 (d - 1) := by
        simp [PowerSeries.coeff_one, show x.1 ≠ 0 by omega]
      rw [v.map_mul, e, ← hx, pow_add]
      calc v (PowerSeries.coeff x.1 (d - 1)) * v (PowerSeries.coeff x.2 d⁻¹) * (ρ ^ x.1 * ρ ^ x.2)
          = (v (PowerSeries.coeff x.1 (d - 1)) * ρ ^ x.1) *
            (v (PowerSeries.coeff x.2 d⁻¹) * ρ ^ x.2) := by ring
        _ ≤ 1 * 1 := mul_le_mul' (h _) (ih _ h2)
        _ = 1 := one_mul 1
    · simp

private theorem valuation_natCast_le_one_of_nnreal (m : ℕ) : v (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih v.map_one.le)

/-- **The dominance lemma.** Let `θ` satisfy the bound `|θ_m g| Λ^m < |g|` of an approximate flow, and let `d` have constant term `1` with `|d_m| Λ^m → 0`. If the `t^M` coefficient of `θ(d_M) d` is within `Λ^{-2M}` of `C(2M, M) d_{2M}` for every `M`, then `|d_m| Λ^m < 1` for every `m > 0`. -/
theorem valuation_coeff_mul_pow_lt_one {θ : K →+* PowerSeries K} {Λ : ℝ≥0}
    (hθ0 : ∀ g, PowerSeries.constantCoeff (θ g) = g)
    (hlt : ∀ g : K, g ≠ 0 → ∀ m : ℕ, 0 < m → v (PowerSeries.coeff m (θ g)) * Λ ^ m < v g)
    {d : PowerSeries K} (hd : PowerSeries.constantCoeff d = 1)
    (htends : Tendsto (fun m => v (PowerSeries.coeff m d) * Λ ^ m) atTop (𝓝 0))
    (hX : ∀ M : ℕ, v (PowerSeries.coeff M (θ (PowerSeries.coeff M d) * d) -
      ((2 * M).choose M : K) * PowerSeries.coeff (2 * M) d) * Λ ^ (2 * M) < 1) :
    ∀ m, 0 < m → v (PowerSeries.coeff m d) * Λ ^ m < 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0, ∀ m, a m = v (PowerSeries.coeff m d) * Λ ^ m :=
    ⟨_, fun _ => rfl⟩
  have hfa : a = fun m => v (PowerSeries.coeff m d) * Λ ^ m := funext ha
  rw [← hfa] at htends
  by_contra hcon
  push Not at hcon
  obtain ⟨m₀, hm₀, ha₀⟩ := hcon
  rw [← ha] at ha₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htends.eventually (Iio_mem_nhds zero_lt_one))
  have hN' : ∀ m, N ≤ m → a m < 1 := fun m hm => hN m hm
  have hm₀N : m₀ < N := by
    by_contra h
    exact absurd ha₀ (not_le.2 (hN' m₀ (not_lt.1 h)))
  obtain ⟨D, hD⟩ : ∃ D, D = (range N).sup a := ⟨_, rfl⟩
  have haD : ∀ m, a m ≤ D := fun m => by
    rw [hD]
    by_cases hm : m < N
    · exact le_sup (mem_range.2 hm)
    · exact (hN' m (not_lt.1 hm)).le.trans (ha₀.trans (le_sup (mem_range.2 hm₀N)))
  have hD1 : 1 ≤ D := ha₀.trans (haD m₀)
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have hne : ((range N).filter fun m => a m = D).Nonempty := by
    obtain ⟨m, hm, hmD⟩ := exists_mem_eq_sup (range N) ⟨m₀, mem_range.2 hm₀N⟩ a
    exact ⟨m, mem_filter.2 ⟨hm, hmD ▸ hD.symm⟩⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ((range N).filter fun m => a m = D).max' hne := ⟨_, rfl⟩
  have hMmem : M ∈ (range N).filter fun m => a m = D := by
    rw [hM]
    exact max'_mem _ hne
  have haM : a M = D := (mem_filter.1 hMmem).2
  have hgt : ∀ m, M < m → a m < D := fun m hm => by
    refine lt_of_le_of_ne (haD m) fun h => ?_
    by_cases hmN : m < N
    · have hle : m ≤ M := by
        rw [hM]
        exact le_max' _ m (mem_filter.2 ⟨mem_range.2 hmN, h⟩)
      exact absurd hle (not_le.2 hm)
    · exact absurd (hN' m (not_lt.1 hmN)) (by rw [h]; exact not_lt.2 hD1)
  have hM0 : 0 < M := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h1 : a 0 = 1 := by simp [ha, hd]
    have hD' : D = 1 := by rw [← haM, h0, h1]
    exact absurd (hgt m₀ (by omega)) (not_lt.2 (hD' ▸ ha₀))
  -- The main estimate, at the index `M`.
  obtain ⟨x, hx⟩ : ∃ x, x = PowerSeries.coeff M d := ⟨_, rfl⟩
  have hxM : v x * Λ ^ M = D := by rw [hx, ← ha, haM]
  have hXM := hX M
  rw [← hx] at hXM
  have hΛM : 0 < Λ ^ M := pos_iff_ne_zero.2 fun h => by
    rw [h, mul_zero] at hxM
    exact hDpos.ne hxM
  have hx0 : x ≠ 0 := fun h => by
    rw [h, v.map_zero, zero_mul] at hxM
    exact hDpos.ne hxM
  have hg : v (x * x) * Λ ^ (2 * M) = D * D := by
    rw [v.map_mul, two_mul, pow_add, ← hxM]
    ring
  have hlt_g : ∀ y, v y * Λ ^ (2 * M) < D * D → v y < v (x * x) := fun y hy =>
    lt_of_mul_lt_mul_right (hy.trans_eq hg.symm) zero_le
  -- Split off the term `(0, M)` of the `t^M` coefficient of `θ(x) d`.
  have hmem : ((0, M) : ℕ × ℕ) ∈ antidiagonal M := by simp
  have hsplit := sum_eq_add_sum_sdiff_singleton_of_mem hmem
    fun p : ℕ × ℕ => PowerSeries.coeff p.1 (θ x) * PowerSeries.coeff p.2 d
  rw [← PowerSeries.coeff_mul] at hsplit
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ0, ← hx] at hsplit
  set R := ∑ p ∈ antidiagonal M \ {(0, M)},
    PowerSeries.coeff p.1 (θ x) * PowerSeries.coeff p.2 d with hR
  set c : K := ((2 * M).choose M : K)
  have hid : x * x = (PowerSeries.coeff M (θ x * d) - c * PowerSeries.coeff (2 * M) d) +
      c * PowerSeries.coeff (2 * M) d - R := by
    rw [hsplit]
    ring
  have hRlt : v R < v (x * x) := by
    refine v.map_sum_lt (v.ne_zero_iff.2 (mul_ne_zero hx0 hx0)) fun p hp => ?_
    simp only [Finset.mem_sdiff, HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton] at hp
    have hp1 : 0 < p.1 := by
      refine Nat.pos_of_ne_zero fun h => hp.2 ?_
      exact Prod.ext h (by simp only; omega)
    refine hlt_g _ ?_
    have hpow : Λ ^ (2 * M) = Λ ^ p.1 * (Λ ^ p.2 * Λ ^ M) := by
      rw [← hp.1]
      ring
    have hu := hlt x hx0 p.1 hp1
    have hw : v (PowerSeries.coeff p.2 d) * Λ ^ p.2 ≤ D := (ha p.2) ▸ haD p.2
    calc v (PowerSeries.coeff p.1 (θ x) * PowerSeries.coeff p.2 d) * Λ ^ (2 * M)
        = (v (PowerSeries.coeff p.1 (θ x)) * Λ ^ p.1) *
          ((v (PowerSeries.coeff p.2 d) * Λ ^ p.2) * Λ ^ M) := by
          rw [v.map_mul, hpow]
          ring
      _ ≤ (v (PowerSeries.coeff p.1 (θ x)) * Λ ^ p.1) * (D * Λ ^ M) := by gcongr
      _ < v x * (D * Λ ^ M) := mul_lt_mul_of_pos_right hu (mul_pos hDpos hΛM)
      _ = D * D := by
        rw [← hxM]
        ring
  have hClt : v (c * PowerSeries.coeff (2 * M) d) < v (x * x) := by
    refine hlt_g _ ?_
    calc v (c * PowerSeries.coeff (2 * M) d) * Λ ^ (2 * M)
        ≤ 1 * (v (PowerSeries.coeff (2 * M) d) * Λ ^ (2 * M)) := by
          rw [v.map_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (valuation_natCast_le_one_of_nnreal _) zero_le
      _ = a (2 * M) := by rw [one_mul, ha]
      _ < D := hgt _ (by omega)
      _ ≤ D * D := le_mul_of_one_le_left zero_le hD1
  have hXlt : v (PowerSeries.coeff M (θ x * d) - c * PowerSeries.coeff (2 * M) d) <
      v (x * x) := by
    refine hlt_g _ (hXM.trans_le ?_)
    calc (1 : ℝ≥0) = 1 * 1 := (one_mul 1).symm
      _ ≤ D * D := mul_le_mul' hD1 hD1
  have := v.map_sub_lt (v.map_add_lt hXlt hClt) hRlt
  rw [← hid] at this
  exact lt_irrefl _ this

end Singularity
