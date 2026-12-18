/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.InvariantIntegralClosure
import Singularity.Frames.StableIdeals
import Singularity.Frames.StableMonomial
import Singularity.Link.IdealNormIntegral

/-!
# Stability of the integral closure of the powers of a stable ideal

This file proves (DS.4c) PR 8b2 of the plan for P2 (item DS.4c of issue #1432): if `J` is a stable
ideal of a link frame `A`, so is the integral closure of `J ^ m` for every `m`
(`LinkFrame.isStable_integralClosurePowSheaf`). No chain conditions are used.

Invariance is Input 1 (`LinkFrame.IsInvariant.integralClosurePowSheaf`), and the support is that
of `J` for `m ≠ 0`; for `m = 0` the sheaf is the unit sheaf. The flow bound (Input 2,
`LinkFrame.IsStable.normLE_coeff_integralClosurePow`) is a Gauss norm argument at the point `w`
itself. Let `f` be a germ of the integral closure of `J ^ m` at the centre of `w`, so that
`f ^ N + ∑_{j < N} c_j f ^ j = 0` with `c_j ∈ J ^ (m (N - j))`. Put `F = θ_i(f)`, let `t_k` be
`|F_k|_w Λ_i ^ k`, finite and at most `1` by condition (C2), and let `s` be the supremum of the
`t_k`. Each `θ_i(c_j)` is bounded by `c ^ (N - j)`, with `c = |J|_w ^ m`, since `J ^ (m (N - j))`
is stable. If `s > c`, then `F ^ N = -∑ θ_i(c_j) F ^ j` is bounded by `c s ^ (N - 1)`, and power
multiplicativity of the Gauss norm (`BethPoint.IsBoundedSeries.pow_le_of_pow`, from the Gauss
lemma `BethPoint.IsBoundedSeries.normLE_coeff_mul_coeff`) gives `t_k ^ N ≤ c s ^ (N - 1)` for
every `k`, so `s ^ N ≤ c s ^ (N - 1)` and `s ≤ c`, a contradiction. So `t_k ≤ c`, and `c` is the
norm of the integral closure of `J ^ m` (`BethPoint.idealNorm_integralClosurePowSheaf`).

## Main results

* `Singularity.BethPoint.IsBoundedSeries.pow_le_of_pow`: if `P` is bounded and `P ^ N` is bounded
  by `C`, then `(|P_k|_w Λ ^ k) ^ N ≤ C` for every `k`.
* `Singularity.LinkFrame.IsStable.normLE_coeff_integralClosurePow`: the flow bound for the
  integral closure of `J ^ m`.
* `Singularity.LinkFrame.isStable_integralClosurePowSheaf`: the integral closure of `J ^ m` is
  stable.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace BethPoint

variable {Y : Scheme.{u}} [IsIntegral Y] {w : BethPoint Y} {Λ : ℝ}

/-- A coefficient bound in terms of `ratSeminorm`: `|q|_w ≤ x / Λ ^ k` exactly when `q` lies in
`ratSubring` with `|q|_w Λ ^ k ≤ x`. -/
theorem normLE_div_pow_iff (hΛ : 0 < Λ) {q : Y.functionField} {x : ℝ} (k : ℕ) :
    w.NormLE q (x / Λ ^ k) ↔ ∃ h : q ∈ w.ratSubring, w.ratSeminorm ⟨q, h⟩ * Λ ^ k ≤ x := by
  rw [normLE_iff_ratSeminorm]
  exact exists_congr fun _ => le_div_iff₀ (pow_pos hΛ k)

/-- **Power multiplicativity of the Gauss norm.** If `P` is bounded and `P ^ N` is bounded by `C`
with `N > 0`, then `(|P_k|_w Λ ^ k) ^ N ≤ C` for every `k`. -/
theorem IsBoundedSeries.pow_le_of_pow (hΛ : 0 < Λ) {B : ℝ} {P : Y.functionField⟦X⟧}
    (hP : w.IsBoundedSeries Λ B P) {N : ℕ} (hN : 0 < N) {C : ℝ}
    (hPN : w.IsBoundedSeries Λ C (P ^ N)) (k : ℕ) :
    ∃ h : coeff k P ∈ w.ratSubring, (w.ratSeminorm ⟨_, h⟩ * Λ ^ k) ^ N ≤ C := by
  have hB : 0 ≤ B := by simpa using (hP 0).nonneg
  obtain ⟨h, -⟩ := (normLE_div_pow_iff hΛ k).1 (hP k)
  refine ⟨h, ?_⟩
  induction N, hN using Nat.le_induction generalizing C with
  | base =>
    have hP1 := hPN k
    rw [pow_one] at hP1
    obtain ⟨h', hle⟩ := (normLE_div_pow_iff hΛ k).1 hP1
    rwa [pow_one]
  | succ N hN ih =>
    set a := w.ratSeminorm ⟨_, h⟩
    have hC : 0 ≤ C := by simpa using (hPN 0).nonneg
    have ha : 0 ≤ a := apply_nonneg _ _
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0, zero_mul, zero_pow (by omega : N + 1 ≠ 0)]
      exact hC
    have hak : 0 < a * Λ ^ k := mul_pos ha0 (pow_pos hΛ k)
    have hQ : w.IsBoundedSeries Λ (C / (a * Λ ^ k)) (P ^ N) := fun j => by
      have hG := IsBoundedSeries.normLE_coeff_mul_coeff hΛ (hP.mono hΛ (le_max_left B (B ^ N)))
        ((hP.pow hΛ hB N).mono hΛ (le_max_right B (B ^ N))) (by rwa [← pow_succ']) k j
      obtain ⟨hj, -⟩ := (normLE_div_pow_iff hΛ j).1 ((hP.pow hΛ hB N) j)
      obtain ⟨_, hle⟩ := (normLE_div_pow_iff hΛ (k + j)).1 hG
      refine (normLE_div_pow_iff hΛ j).2 ⟨hj, ?_⟩
      have e : w.ratSeminorm ⟨coeff k P * coeff j (P ^ N), Subring.mul_mem _ h hj⟩ =
          a * w.ratSeminorm ⟨_, hj⟩ := map_mul w.ratSeminorm ⟨_, h⟩ ⟨_, hj⟩
      rw [e, pow_add] at hle
      rw [le_div_iff₀ hak]
      calc w.ratSeminorm ⟨_, hj⟩ * Λ ^ j * (a * Λ ^ k) =
          a * w.ratSeminorm ⟨_, hj⟩ * (Λ ^ k * Λ ^ j) := by ring
        _ ≤ C := hle
    have := ih hQ
    rw [le_div_iff₀ hak] at this
    rw [pow_succ]
    exact this

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Input 2 of (DS.4c) PR 8b2: the flow bound.** For every germ `f` of the integral closure of
`J ^ m` at the centre of a point `w` of the link, `|θ_{i,k}(f)|_w Λ_i ^ k` is at most the norm of
the integral closure of `J ^ m`, in every degree `k`. -/
theorem IsStable.normLE_coeff_integralClosurePow {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    (m : ℕ) (i : Fin A.chainLength) (w : A.Link) (hw : w.centre ∈ A.Dom i)
    {f : A.X.presheaf.stalk w.centre}
    (hf : f ∈ stalkIdeal (integralClosurePowSheaf J m) w.centre) (k : ℕ) :
    w.NormLE (coeff k (A.flow i (algebraMap _ _ f)))
      (w.idealNorm (integralClosurePowSheaf J m) / A.radius i ^ k) := by
  have hΛ := A.radius_pos i
  set Λ := A.radius i
  set c := w.idealNorm J ^ m
  have hc : 0 ≤ c := pow_nonneg (w.idealNorm_nonneg J) m
  rw [BethPoint.idealNorm_integralClosurePowSheaf]
  rw [stalkIdeal_integralClosurePowSheaf] at hf
  obtain ⟨N, a, ha, heq⟩ := Algebra.exists_eq_zero_of_mem_integralClosurePow hf
  set θ := (A.flow i).comp (algebraMap (A.X.presheaf.stalk w.centre) A.X.functionField)
  set F := θ f
  change w.NormLE (coeff k F) (c / Λ ^ k)
  have hN : 0 < N := by
    rcases N.eq_zero_or_pos with rfl | hN
    · have := congrArg θ heq
      simp at this
    · exact hN
  -- The coefficients `θ(a_j)` are bounded by `c ^ (N - j)`.
  have hG : ∀ j, w.IsBoundedSeries Λ (c ^ (N - j)) (θ (a j)) := fun j l => by
    have hmem : a j ∈ stalkIdeal (J ^ (m * (N - j))) w.centre := by
      rw [stalkIdeal_pow]
      exact ha j
    have := (hJ.pow (m * (N - j))).normLE_coeff i w hw hmem l
    rwa [BethPoint.idealNorm_pow, pow_mul] at this
  -- The values `t_l = |F_l|_w Λ ^ l` and their supremum `s`.
  have hmem : ∀ l, coeff l F ∈ w.ratSubring := fun l =>
    ((BethPoint.normLE_div_pow_iff hΛ l).1 (A.flow_bounded i w hw f l)).1
  let t : ℕ → ℝ := fun l => w.ratSeminorm ⟨_, hmem l⟩ * Λ ^ l
  have ht0 : ∀ l, 0 ≤ t l := fun l => mul_nonneg (apply_nonneg _ _) (pow_nonneg hΛ.le l)
  have ht1 : ∀ l, t l ≤ 1 := fun l => by
    obtain ⟨_, h⟩ := (BethPoint.normLE_div_pow_iff hΛ l).1 (A.flow_bounded i w hw f l)
    exact h
  have hbdd : BddAbove (Set.range t) := ⟨1, by rintro _ ⟨l, rfl⟩; exact ht1 l⟩
  set s := ⨆ l, t l
  have hts : ∀ l, t l ≤ s := le_ciSup hbdd
  have hF : w.IsBoundedSeries Λ s F := fun l =>
    (BethPoint.normLE_div_pow_iff hΛ l).2 ⟨hmem l, hts l⟩
  suffices hsc : s ≤ c from (BethPoint.normLE_div_pow_iff hΛ k).2 ⟨hmem k, (hts k).trans hsc⟩
  by_contra! hcs
  have hs : 0 < s := hc.trans_lt hcs
  -- `F ^ N = -∑ θ(a_j) F ^ j` is bounded by `c s ^ (N - 1)`.
  have hFN : w.IsBoundedSeries Λ (c * s ^ (N - 1)) (F ^ N) := by
    have heq' : F ^ N = -∑ j ∈ Finset.range N, θ (a j) * F ^ j := by
      have := congrArg θ heq
      rw [map_add, map_pow, map_sum, map_zero] at this
      simp only [map_mul, map_pow] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [heq']
    intro l
    rw [map_neg, map_sum]
    refine BethPoint.NormLE.neg (BethPoint.NormLE.sum (div_nonneg
      (mul_nonneg hc (pow_nonneg hs.le _)) (pow_nonneg hΛ.le l)) fun j hj => ?_)
    obtain ⟨d, rfl⟩ : ∃ d, N = j + d + 1 := ⟨N - j - 1, by have := Finset.mem_range.1 hj; omega⟩
    refine ((hG j).mul hΛ (pow_nonneg hc _) (pow_nonneg hs.le j) (hF.pow hΛ hs.le j) l).mono
      (div_le_div_of_nonneg_right ?_ (pow_nonneg hΛ.le l))
    rw [show j + d + 1 - j = d + 1 by omega, show j + d + 1 - 1 = j + d by omega]
    calc c ^ (d + 1) * s ^ j = c * (c ^ d * s ^ j) := by ring
      _ ≤ c * (s ^ d * s ^ j) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hc hcs.le d) (pow_nonneg hs.le j)) hc
      _ = c * s ^ (j + d) := by ring
  -- Power multiplicativity: `t_l ^ N ≤ c s ^ (N - 1)`, so `s ^ N ≤ c s ^ (N - 1)`.
  set y := (c * s ^ (N - 1)) ^ ((N : ℝ)⁻¹)
  have hy0 : 0 ≤ c * s ^ (N - 1) := mul_nonneg hc (pow_nonneg hs.le _)
  have hy : y ^ N = c * s ^ (N - 1) := Real.rpow_inv_natCast_pow hy0 hN.ne'
  have hty : ∀ l, t l ≤ y := fun l => by
    obtain ⟨_, hl⟩ := BethPoint.IsBoundedSeries.pow_le_of_pow hΛ hF hN hFN l
    rw [← hy] at hl
    exact (pow_le_pow_iff_left₀ (ht0 l) (Real.rpow_nonneg hy0 _) hN.ne').1 hl
  have hsy : s ^ N ≤ c * s ^ (N - 1) := by
    have := pow_le_pow_left₀ hs.le (ciSup_le hty) N
    rwa [hy] at this
  obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
  rw [pow_succ', Nat.add_sub_cancel] at hsy
  exact absurd (le_of_mul_le_mul_right hsy (pow_pos hs d)) (not_le.2 hcs)

/-- **(DS.4c) PR 8b2.** The integral closure of the powers of a stable ideal are stable. -/
theorem isStable_integralClosurePowSheaf {J : A.X.IdealSheafData} (hJ : A.IsStable J) (m : ℕ) :
    A.IsStable (integralClosurePowSheaf J m) := by
  refine ⟨hJ.1.integralClosurePowSheaf m, ?_, OnDomain.of_mem fun i w hw f hf l _ =>
    hJ.normLE_coeff_integralClosurePow m i w hw hf l⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · have htop : integralClosurePowSheaf J 0 = ⊤ := Scheme.IdealSheafData.ext (funext fun U => by
      simp [integralClosurePowSheaf_ideal, Algebra.integralClosurePow_zero])
    rw [htop]
    exact A.isStable_top.2.1
  · rw [support_integralClosurePowSheaf J hm.ne']
    exact hJ.2.1

end LinkFrame

end Singularity
