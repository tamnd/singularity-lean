/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ApproxHomLift
import Singularity.Flows.Proof.Action.OrthonormalLocalization

/-!
# The existence of restricted series lifts

This file is part 5 of item F37L of the plan for Statement F (issue #1434): it assembles the steps
of `Proof/Action/RestrictedLiftDefs.lean` into `Singularity.Arc.ExistsRestrictedSeriesLift p` of
`Proof/Action/Fibre.lean`.

## The argument

* Step 2 gives `f ∈ A` with `|f| = 1` and `|D_m f| < 1` for `m > 0`, and an orthonormal
  `p`-basis `z` in `A` of the closure `B` of `A[1/f]`. Step 3 gives `φ₁`, a ring map up to
  `ε < 1` on the unit ball of `A`.
* The series `F = φ₁(f)` has constant term `f` and its other coefficients are less than `1`, so its
  inverse `U` is again restricted with coefficients at most `1`
  (`Singularity.Arc.isRestrictedSeriesLE_inv`).
* On the unit ball of `A`, `φ₁` sends elements of absolute value at most `ε` to series bounded by
  `ε`, using a scalar of `K'` of absolute value `ε`. So the series `φ₁(x) U^e` attached to the
  fractions `x / f^e` depend on the fraction only up to `ε`.
* For `y` in the unit ball of `B` choose `x / f^e` within `ε` of `y` and put
  `φ₁'(y) = φ₁(x) U^e`. This map satisfies the hypotheses of step 4 on `B`, with the series
  `φ₁(z_i)`, and step 4 gives a ring map `φ : B → P[[X]]`.
* The restriction of `φ` to `A` is the lift. It is constant on the perfect field `P₀`, since the
  image of a `p^k`-th power is a `p^k`-th power for every `k`, and on `K'` the higher
  coefficients are bounded by scaling with an element of `P₀`.

## Main results

* `Singularity.Arc.isRestrictedSeriesLE_inv`: the inverse of a restricted series with a constant
  term of absolute value `1` and other coefficients less than `1`.
* `Singularity.Arc.existsRestrictedSeriesLift_of_steps`: steps 2, 3 and 4 give restricted series
  lifts.
* `Singularity.Arc.existsRestrictedSeriesLift`: the existence of restricted series lifts.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Filter Topology

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc

section Inv

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {N : Subfield P}

/-- The recursion for the coefficients of the inverse of a series `F` with `F(0) ≠ 0`:
`F(0) (F⁻¹)_(n+1) = -∑_(k ≤ n) F_(k+1) (F⁻¹)_(n-k)`. -/
theorem constantCoeff_mul_coeff_succ_inv {F : PowerSeries P} (h : constantCoeff F ≠ 0) (n : ℕ) :
    constantCoeff F * coeff (n + 1) F⁻¹ =
      -∑ k ∈ Finset.range (n + 1), coeff (k + 1) F * coeff (n - k) F⁻¹ := by
  have e := congrArg (coeff (n + 1)) (PowerSeries.mul_inv_cancel F h)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    Finset.sum_range_succ'] at e
  simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_add_right, Nat.sub_zero,
    coeff_zero_eq_constantCoeff_apply] at e
  linear_combination e

/-- **The inverse of a restricted series.** A restricted series `F` with coefficients in `N` of
absolute value at most `1`, constant term of absolute value `1` and other coefficients of absolute
value less than `1` has a restricted inverse with coefficients in `N` of absolute value at most
`1`. If the coefficients of `F` of positive index are at most `δ < 1`, and at most `η` beyond `M`,
then the coefficients of `F⁻¹` beyond `k M` are at most `max η δ^k`. -/
theorem isRestrictedSeriesLE_inv {F : PowerSeries P} (hF : IsRestrictedSeriesLE w N 1 F)
    (h0 : w (constantCoeff F) = 1) (hlt : ∀ m, 0 < m → w (coeff m F) < 1) :
    IsRestrictedSeriesLE w N 1 F⁻¹ := by
  have ha0 : constantCoeff F ≠ 0 := fun h => by simp [h] at h0
  have haN : constantCoeff F ∈ N := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (hF.1 0).1
  have hU : ∀ n, coeff (n + 1) F⁻¹ = -(constantCoeff F)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), coeff (k + 1) F * coeff (n - k) F⁻¹ := fun n => by
    calc coeff (n + 1) F⁻¹ = (constantCoeff F)⁻¹ * (constantCoeff F * coeff (n + 1) F⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
      _ = _ := by rw [constantCoeff_mul_coeff_succ_inv ha0 n, mul_neg, neg_mul]
  have hval : ∀ n, w (coeff (n + 1) F⁻¹) =
      w (∑ k ∈ Finset.range (n + 1), coeff (k + 1) F * coeff (n - k) F⁻¹) := fun n => by
    rw [hU, Valuation.map_mul, Valuation.map_neg, map_inv₀, h0, inv_one, one_mul]
  have hmem : ∀ n, coeff n F⁻¹ ∈ N := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv]
        exact N.inv_mem haN
      | succ n =>
        rw [hU]
        exact N.mul_mem (N.neg_mem (N.inv_mem haN))
          (N.sum_mem fun k _ => N.mul_mem (hF.1 _).1 (ih _ (by omega)))
  have hle : ∀ n, w (coeff n F⁻¹) ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, map_inv₀, h0,
          inv_one]
      | succ n =>
        rw [hval]
        refine w.map_sum_le fun k _ => ?_
        rw [Valuation.map_mul]
        exact mul_le_one' (hF.1 _).2 (ih _ (by omega))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (hF.2.eventually (Iic_mem_nhds (half_pos one_pos : (0 : ℝ≥0) < 1 / 2)))
  obtain ⟨δ, hδ1, hδF⟩ : ∃ δ : ℝ≥0, δ < 1 ∧ ∀ m, 0 < m → w (coeff m F) ≤ δ := by
    refine ⟨max (1 / 2) ((Finset.Ico 1 M₀).sup fun m => w (coeff m F)),
      max_lt (by norm_num) ((Finset.sup_lt_iff (by simp)).2 fun m hm =>
        hlt m (Finset.mem_Ico.1 hm).1), fun m hm => ?_⟩
    rcases lt_or_ge m M₀ with h | h
    · exact le_max_of_le_right
        (Finset.le_sup (f := fun m => w (coeff m F)) (Finset.mem_Ico.2 ⟨hm, h⟩))
    · exact le_max_of_le_left (hM₀ m h)
  refine ⟨fun n => ⟨hmem n, hle n⟩, tendsto_zero_of_eventually_le fun η hη => ?_⟩
  obtain ⟨K, hK⟩ := NNReal.exists_pow_lt_of_lt_one hη hδ1
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hF.2.eventually (Iic_mem_nhds hη))
  have key : ∀ k n, k * (M₁ + 1) ≤ n → w (coeff n F⁻¹) ≤ max η (δ ^ k) := by
    intro k
    induction k with
    | zero => exact fun n _ => le_max_of_le_right (by simpa using hle n)
    | succ k ih =>
      intro n hn
      rw [Nat.succ_mul] at hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [hval]
      refine w.map_sum_le fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [Valuation.map_mul]
      rcases le_or_gt M₁ (j + 1) with h | h
      · refine le_max_of_le_left ?_
        calc w (coeff (j + 1) F) * w (coeff (n - j) F⁻¹) ≤ η * 1 :=
              mul_le_mul' (hM₁ _ h) (hle _)
          _ = η := mul_one η
      · calc w (coeff (j + 1) F) * w (coeff (n - j) F⁻¹) ≤ δ * max η (δ ^ k) :=
              mul_le_mul' (hδF _ (Nat.succ_pos j)) (ih _ (by omega))
          _ ≤ max η (δ ^ (k + 1)) := by
            rw [mul_max_of_nonneg _ _ zero_le, pow_succ']
            exact max_le_max (mul_le_of_le_one_left' hδ1.le) le_rfl
  exact eventually_atTop.2 ⟨K * (M₁ + 1), fun n hn => (key K n hn).trans (max_le le_rfl hK.le)⟩

end Inv

section Main

attribute [local instance] charP_powerSeries

variable (p : ℕ)

/-- **Step 5: the assembly** (item F37L-5 of the plan for Statement F). Steps 2, 3 and 4 give
restricted series lifts: the approximate homomorphism of step 3 extends to the closure `B` of
`A[1/f]` of step 2 through the inverse of `φ₁(f)`, step 4 makes it a ring map on `B`, and its
restriction to `A` is the lift. -/
theorem existsRestrictedSeriesLift_of_steps [hp : Fact p.Prime]
    (h2 : ExistsOrthonormalPBasisOfLocalization.{u} p)
    (h3 : ExistsApproximateHomLift.{u})
    (h4 : ExistsTeichmullerLift.{u} p) :
    ExistsRestrictedSeriesLift.{u} p := by
  intro P _ _ w hv P₀ K' N A r a j u D hP₀ hP₀K hK' hN hAN hu hA hD
  obtain ⟨f, B, s, z, hf1, hDf, hB, hzA, hz⟩ :=
    h2 P w hv P₀ K' A r a j u D hP₀ hP₀K hK' hu hA hD
  obtain ⟨g, hgA⟩ := f
  change w g = 1 at hf1
  have hval : ∀ ρ : ℝ≥0, ∃ x ∈ K', w x = ρ := fun ρ => by
    obtain ⟨x, hx, h⟩ := hP₀.2 ρ
    exact ⟨x, hP₀K hx, h⟩
  obtain ⟨φ₁, ε₀, hε₀, hball, hhom, hC⟩ := h3 P w hv K' N A r a D hK' hN hval hAN hA hD
  obtain ⟨ε, hε, hεpos, hε₀ε⟩ : ∃ ε : ℝ≥0, ε < 1 ∧ 0 < ε ∧ ε₀ ≤ ε :=
    ⟨max ε₀ (1 / 2), max_lt hε₀ (by norm_num), lt_max_of_lt_right (by norm_num),
      le_max_left _ _⟩
  have hhom' : ∀ y ∈ A, ∀ y' ∈ A, w y ≤ 1 → w y' ≤ 1 →
      IsRestrictedSeriesLE w N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧
        IsRestrictedSeriesLE w N ε (φ₁ (y * y') - φ₁ y * φ₁ y') := fun y hy y' hy' h h' =>
    ⟨(hhom y hy y' hy' h h').1.mono hε₀ε, (hhom y hy y' hy' h h').2.mono hε₀ε⟩
  have hC' : ∀ c ∈ K', w c ≤ 1 → IsRestrictedSeriesLE w N ε (φ₁ c - C c) :=
    fun c hc h => (hC c hc h).mono hε₀ε
  have hball' : ∀ y ∈ A, w y ≤ 1 → IsRestrictedSeriesLE w N 1 (φ₁ y) ∧ coeff 0 (φ₁ y) = y :=
    fun y hy h => ⟨(hball ⟨y, hy⟩ h).1, (hball ⟨y, hy⟩ h).2.1⟩
  have hKA : ∀ x ∈ K', x ∈ A := fun x hx => hA.2.2.1 hx
  have hg0 : g ≠ 0 := fun h => by simp [h] at hf1
  have hgpow : ∀ e : ℕ, w (g ^ e) = 1 := fun e => by rw [map_pow, hf1, one_pow]
  have hwdiv : ∀ (x : P) (e : ℕ), w (x / g ^ e) = w x := fun x e => by
    rw [map_div₀, hgpow, div_one]
  have hdp : ∀ (x : P) (e e' : ℕ), x * g ^ e' / g ^ (e + e') = x / g ^ e := fun x e e' => by
    rw [pow_add, mul_comm (g ^ e) (g ^ e'), ← div_div,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hg0)]
  have hdp' : ∀ (x : P) (e e' : ℕ), x * g ^ e / g ^ (e + e') = x / g ^ e' := fun x e e' => by
    rw [add_comm]
    exact hdp x e' e
  -- The series `φ₁(f)` and its inverse.
  have hF1 : IsRestrictedSeriesLE w N 1 (φ₁ g) := (hball' g hgA hf1.le).1
  have hF0 : constantCoeff (φ₁ g) = g := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (hball' g hgA hf1.le).2
  have hFlt : ∀ m, 0 < m → w (coeff m (φ₁ g)) < 1 := fun m hm => by
    rw [show coeff m (φ₁ g) = (coeff m (φ₁ g) - ((D m ⟨g, hgA⟩ : A) : P)) + D m ⟨g, hgA⟩ by ring]
    exact w.map_add_lt ((hball ⟨g, hgA⟩ hf1.le).2.2 m) (hDf m hm)
  obtain ⟨U, hFU, hU1, hU0⟩ : ∃ U : PowerSeries P, φ₁ g * U = 1 ∧
      IsRestrictedSeriesLE w N 1 U ∧ constantCoeff U = g⁻¹ :=
    ⟨(φ₁ g)⁻¹, PowerSeries.mul_inv_cancel _ (by rw [hF0]; exact hg0),
      isRestrictedSeriesLE_inv hF1 (by rw [hF0, hf1]) hFlt,
      by rw [PowerSeries.constantCoeff_inv, hF0]⟩
  have hUF : ∀ k l : ℕ, φ₁ g ^ l * U ^ (k + l) = U ^ k := fun k l => by
    rw [pow_add, mul_left_comm, ← mul_pow, hFU, one_pow, mul_one]
  -- `φ₁` on small elements, on differences and on multiples of powers of `f`.
  have hsmall : ∀ x ∈ A, w x ≤ ε → IsRestrictedSeriesLE w N ε (φ₁ x) := by
    intro x hx hxε
    obtain ⟨t, ht, hwt⟩ := hval ε
    have ht0 : t ≠ 0 := fun h => by
      rw [h, map_zero] at hwt
      exact hεpos.ne hwt
    have htA : t ∈ A := hKA t ht
    have hxt : x / t ∈ A := by
      rw [div_eq_mul_inv]
      exact A.mul_mem hx (hKA _ (K'.inv_mem ht))
    have hxt1 : w (x / t) ≤ 1 := by
      rw [map_div₀, hwt]
      exact div_le_one_of_le₀ hxε zero_le
    have ht1 : w t ≤ 1 := hwt ▸ hε.le
    have e1 : t * (x / t) = x := by field_simp
    have e : φ₁ x = (φ₁ (t * (x / t)) - φ₁ t * φ₁ (x / t)) + (φ₁ t - C t) * φ₁ (x / t) +
        C t * φ₁ (x / t) := by
      rw [e1]
      ring
    have k2 : IsRestrictedSeriesLE w N ε ((φ₁ t - C t) * φ₁ (x / t)) := by
      simpa only [mul_one] using (hC' t ht ht1).mul (hball' _ hxt hxt1).1
    have k3 : IsRestrictedSeriesLE w N ε (C t * φ₁ (x / t)) := by
      simpa only [mul_one] using
        (IsRestrictedSeriesLE.C_mem (hAN htA) hwt.le).mul (hball' _ hxt hxt1).1
    rw [e]
    exact ((hhom' t htA (x / t) hxt ht1 hxt1).2.add k2).add k3
  have hsub : ∀ x ∈ A, ∀ x' ∈ A, w x ≤ 1 → w x' ≤ 1 →
      IsRestrictedSeriesLE w N ε (φ₁ x - φ₁ x' - φ₁ (x - x')) := by
    intro x hx x' hx' h h'
    have k := (hhom' (x - x') (A.sub_mem hx hx') x' hx'
      ((w.map_sub _ _).trans (max_le h h')) h').1
    rw [sub_add_cancel] at k
    have e : φ₁ x - φ₁ x' - φ₁ (x - x') = φ₁ x - φ₁ (x - x') - φ₁ x' := by ring
    rw [e]
    exact k
  have hpow : ∀ x ∈ A, w x ≤ 1 → ∀ k : ℕ,
      IsRestrictedSeriesLE w N ε (φ₁ (x * g ^ k) - φ₁ x * φ₁ g ^ k) := by
    intro x hx h k
    induction k with
    | zero => simpa using IsRestrictedSeriesLE.zero
    | succ k ih =>
      have hxk : x * g ^ k ∈ A := A.mul_mem hx (A.pow_mem hgA k)
      have hxk1 : w (x * g ^ k) ≤ 1 := by
        rw [map_mul, hgpow, mul_one]
        exact h
      have k2 : IsRestrictedSeriesLE w N ε ((φ₁ (x * g ^ k) - φ₁ x * φ₁ g ^ k) * φ₁ g) := by
        simpa only [mul_one] using ih.mul hF1
      have e : φ₁ (x * g ^ (k + 1)) - φ₁ x * φ₁ g ^ (k + 1) =
          (φ₁ (x * g ^ k * g) - φ₁ (x * g ^ k) * φ₁ g) +
            (φ₁ (x * g ^ k) - φ₁ x * φ₁ g ^ k) * φ₁ g := by
        rw [pow_succ, ← mul_assoc]
        ring
      rw [e]
      exact (hhom' _ hxk _ hgA hxk1 hf1.le).2.add k2
  -- The series `φ₁(x) U^e` depends on the fraction `x / f^e` up to `ε`.
  have hL : ∀ x ∈ A, ∀ x' ∈ A, w x ≤ 1 → w x' ≤ 1 → ∀ e e' : ℕ,
      w (x / g ^ e - x' / g ^ e') ≤ ε →
      IsRestrictedSeriesLE w N ε (φ₁ x * U ^ e - φ₁ x' * U ^ e') := by
    intro x hx x' hx' h h' e e' hq
    have ha : x * g ^ e' ∈ A := A.mul_mem hx (A.pow_mem hgA e')
    have hb : x' * g ^ e ∈ A := A.mul_mem hx' (A.pow_mem hgA e)
    have ha1 : w (x * g ^ e') ≤ 1 := by
      rw [map_mul, hgpow, mul_one]
      exact h
    have hb1 : w (x' * g ^ e) ≤ 1 := by
      rw [map_mul, hgpow, mul_one]
      exact h'
    have hne : g ^ (e + e') ≠ 0 := pow_ne_zero _ hg0
    have hab : x * g ^ e' - x' * g ^ e = (x / g ^ e - x' / g ^ e') * g ^ (e + e') := by
      rw [sub_mul, ← hdp x e e', ← hdp' x' e e', div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
    have hab1 : w (x * g ^ e' - x' * g ^ e) ≤ ε := by
      rw [hab, map_mul, hgpow, mul_one]
      exact hq
    have k1 := hpow x hx h e'
    have k2 := hpow x' hx' h' e
    have k3 := hsub _ ha _ hb ha1 hb1
    have k4 := hsmall _ (A.sub_mem ha hb) hab1
    have e1 : φ₁ x * U ^ e - φ₁ x' * U ^ e' =
        (-(φ₁ (x * g ^ e') - φ₁ x * φ₁ g ^ e') + (φ₁ (x' * g ^ e) - φ₁ x' * φ₁ g ^ e) +
          (φ₁ (x * g ^ e') - φ₁ (x' * g ^ e) - φ₁ (x * g ^ e' - x' * g ^ e)) +
            φ₁ (x * g ^ e' - x' * g ^ e)) * U ^ (e + e') := by
      rw [← hUF e e', ← hUF e' e, add_comm e' e]
      ring
    rw [e1]
    simpa only [mul_one] using (((k1.neg.add k2).add k3).add k4).mul (hU1.pow_one_le (e + e'))
  -- The extension `φ₁'` to the unit ball of `B`.
  have hBcl : ∀ y ∈ B, ∀ δ : ℝ≥0, 0 < δ → ∃ x ∈ A, ∃ e : ℕ, w (y - x / g ^ e) < δ := by
    intro y hy δ hδ
    have hy' : y ∈ (B : Set P) := hy
    rw [hB] at hy'
    obtain ⟨y', ⟨x, e, rfl⟩, h⟩ := hy' δ hδ
    exact ⟨x, x.2, e, h⟩
  have hsel : ∀ y : P, ∃ x : P, ∃ e : ℕ, y ∈ B → w y ≤ 1 →
      x ∈ A ∧ w x ≤ 1 ∧ w (y - x / g ^ e) < ε := by
    intro y
    by_cases hy : y ∈ B
    · obtain ⟨x, hx, e, h⟩ := hBcl y hy ε hεpos
      refine ⟨x, e, fun _ hy1 => ⟨hx, ?_, h⟩⟩
      rw [← hwdiv x e, show x / g ^ e = y - (y - x / g ^ e) by ring]
      exact (w.map_sub _ _).trans (max_le hy1 (h.le.trans hε.le))
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose X E hXE using hsel
  have hcoeff0 : ∀ x ∈ A, w x ≤ 1 → ∀ e : ℕ, coeff 0 (φ₁ x * U ^ e) = x / g ^ e := by
    intro x hx h e
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hU0,
      ← coeff_zero_eq_constantCoeff_apply, (hball' x hx h).2, inv_pow, div_eq_mul_inv]
  have hAB : A ≤ B := by
    intro x hx
    have : x ∈ (B : Set P) := by
      rw [hB]
      exact subset_valuedClosure _ ⟨⟨x, hx⟩, 0, by simp⟩
    exact this
  have hP₀B : P₀.toSubring ≤ B := fun x hx => hAB (hKA x (hP₀K hx))
  have hBN : B ≤ N.toSubring := by
    intro y hy
    have hy' : y ∈ (B : Set P) := hy
    rw [hB] at hy'
    refine hN ?_
    intro δ hδ
    obtain ⟨y', ⟨x, e, rfl⟩, h⟩ := hy' δ hδ
    exact ⟨_, N.div_mem (hAN x.2) (N.pow_mem (hAN hgA) e), h⟩
  have hcmp : ∀ y ∈ A, w y ≤ 1 → IsRestrictedSeriesLE w N ε (φ₁ (X y) * U ^ E y - φ₁ y) := by
    intro y hy hy1
    obtain ⟨hx, hx1, hq⟩ := hXE y (hAB hy) hy1
    have k := hL _ hx y hy hx1 hy1 (E y) 0
      (by rw [pow_zero, div_one, Valuation.map_sub_swap]; exact hq.le)
    simpa only [pow_zero, mul_one] using k
  have hball₄ : ∀ y ∈ B, w y ≤ 1 → IsRestrictedSeriesLE w N 1 (φ₁ (X y) * U ^ E y) ∧
      w (coeff 0 (φ₁ (X y) * U ^ E y) - y) ≤ ε := by
    intro y hy hy1
    obtain ⟨hx, hx1, hq⟩ := hXE y hy hy1
    refine ⟨(hball' _ hx hx1).1.mul_one_le (hU1.pow_one_le _), ?_⟩
    rw [hcoeff0 _ hx hx1, Valuation.map_sub_swap]
    exact hq.le
  have hhom₄ : ∀ y ∈ B, ∀ y' ∈ B, w y ≤ 1 → w y' ≤ 1 →
      IsRestrictedSeriesLE w N ε (φ₁ (X (y + y')) * U ^ E (y + y') - φ₁ (X y) * U ^ E y -
        φ₁ (X y') * U ^ E y') ∧
      IsRestrictedSeriesLE w N ε (φ₁ (X (y * y')) * U ^ E (y * y') -
        φ₁ (X y) * U ^ E y * (φ₁ (X y') * U ^ E y')) := by
    intro y hy y' hy' hy1 hy1'
    obtain ⟨hxs, hxs1, hqs⟩ := hXE _ (B.add_mem hy hy') ((w.map_add _ _).trans (max_le hy1 hy1'))
    obtain ⟨hxm, hxm1, hqm⟩ := hXE _ (B.mul_mem hy hy')
      (by rw [map_mul]; exact mul_le_one' hy1 hy1')
    obtain ⟨hx, hx1, hq⟩ := hXE y hy hy1
    obtain ⟨hx', hx1', hq'⟩ := hXE y' hy' hy1'
    generalize X (y + y') = xs at hxs hxs1 hqs ⊢
    generalize E (y + y') = es at hqs ⊢
    generalize X (y * y') = xm at hxm hxm1 hqm ⊢
    generalize E (y * y') = em at hqm ⊢
    generalize X y = x at hx hx1 hq ⊢
    generalize E y = e at hq ⊢
    generalize X y' = x' at hx' hx1' hq' ⊢
    generalize E y' = e' at hq' ⊢
    have ha : x * g ^ e' ∈ A := A.mul_mem hx (A.pow_mem hgA e')
    have hb : x' * g ^ e ∈ A := A.mul_mem hx' (A.pow_mem hgA e)
    have ha1 : w (x * g ^ e') ≤ 1 := by
      rw [map_mul, hgpow, mul_one]
      exact hx1
    have hb1 : w (x' * g ^ e) ≤ 1 := by
      rw [map_mul, hgpow, mul_one]
      exact hx1'
    constructor
    · have hab1 : w (x * g ^ e' + x' * g ^ e) ≤ 1 := (w.map_add _ _).trans (max_le ha1 hb1)
      have k1 := hL _ hxs _ (A.add_mem ha hb) hxs1 hab1 es (e + e') (by
        rw [add_div, hdp x e e', hdp' x' e e', show xs / g ^ es - (x / g ^ e + x' / g ^ e') =
          -(y + y' - xs / g ^ es) + (y - x / g ^ e) + (y' - x' / g ^ e') by ring]
        refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ hq.le)) hq'.le)
        rw [Valuation.map_neg]
        exact hqs.le)
      have k2 := (hhom' _ ha _ hb ha1 hb1).1.mul (hU1.pow_one_le (e + e'))
      have k3 := hL _ ha _ hx ha1 hx1 (e + e') e (by rw [hdp, sub_self, map_zero]; exact zero_le)
      have k4 := hL _ hb _ hx' hb1 hx1' (e + e') e'
        (by rw [hdp', sub_self, map_zero]; exact zero_le)
      have eq : φ₁ xs * U ^ es - φ₁ x * U ^ e - φ₁ x' * U ^ e' =
          (φ₁ xs * U ^ es - φ₁ (x * g ^ e' + x' * g ^ e) * U ^ (e + e')) +
            (φ₁ (x * g ^ e' + x' * g ^ e) - φ₁ (x * g ^ e') - φ₁ (x' * g ^ e)) * U ^ (e + e') +
            (φ₁ (x * g ^ e') * U ^ (e + e') - φ₁ x * U ^ e) +
            (φ₁ (x' * g ^ e) * U ^ (e + e') - φ₁ x' * U ^ e') := by ring
      rw [eq]
      exact ((k1.add (by simpa only [mul_one] using k2)).add k3).add k4
    · have hxx : x * x' ∈ A := A.mul_mem hx hx'
      have hxx1 : w (x * x') ≤ 1 := by
        rw [map_mul]
        exact mul_le_one' hx1 hx1'
      have k1 := hL _ hxm _ hxx hxm1 hxx1 em (e + e') (by
        rw [pow_add, mul_div_mul_comm, show xm / g ^ em - x / g ^ e * (x' / g ^ e') =
          -(y * y' - xm / g ^ em) + y * (y' - x' / g ^ e') + (y - x / g ^ e) * (x' / g ^ e') by
            ring]
        refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
        · rw [Valuation.map_neg]
          exact hqm.le
        · rw [map_mul]
          exact (mul_le_of_le_one_left' hy1).trans hq'.le
        · rw [map_mul, hwdiv]
          exact (mul_le_of_le_one_right' hx1').trans hq.le)
      have k2 := (hhom' _ hx _ hx' hx1 hx1').2.mul (hU1.pow_one_le (e + e'))
      have eq : φ₁ xm * U ^ em - φ₁ x * U ^ e * (φ₁ x' * U ^ e') =
          (φ₁ xm * U ^ em - φ₁ (x * x') * U ^ (e + e')) +
            (φ₁ (x * x') - φ₁ x * φ₁ x') * U ^ (e + e') := by ring
      rw [eq]
      exact k1.add (by simpa only [mul_one] using k2)
  have hC₄ : ∀ c ∈ P₀, w c ≤ 1 → IsRestrictedSeriesLE w N ε (φ₁ (X c) * U ^ E c - C c) := by
    intro c hc hc1
    have hcK := hP₀K hc
    simpa only [sub_add_sub_cancel] using (hcmp c (hKA c hcK) hc1).add (hC' c hcK hc1)
  have hzs : ∀ i, IsRestrictedSeriesLE w N 1 (φ₁ (z i)) ∧ coeff 0 (φ₁ (z i)) = z i ∧
      IsRestrictedSeriesLE w N ε (φ₁ (X (z i)) * U ^ E (z i) - φ₁ (z i)) := fun i =>
    ⟨(hball' _ (hzA i) (hz.1 i).2).1, (hball' _ (hzA i) (hz.1 i).2).2,
      hcmp _ (hzA i) (hz.1 i).2⟩
  -- Step 4 on `B`, restricted to `A`.
  obtain ⟨φ, hφ1, hφ2⟩ := h4 P w hv P₀ N B s z (fun i => φ₁ (z i))
    (fun y => φ₁ (X y) * U ^ E y) ε hP₀ hP₀B hBN hN hz hε hball₄ hhom₄ hC₄ hzs
  have hroot : ∀ x ∈ P₀, ∀ k : ℕ, ∃ s ∈ P₀, s ^ p ^ k = x := by
    intro x hx k
    induction k with
    | zero => exact ⟨x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨s', hs', rfl⟩ := hP₀.1 s hs
      exact ⟨s', hs', by rw [pow_succ', pow_mul]⟩
  have hφC : ∀ (t : P) (ht : t ∈ P₀), φ ⟨t, hP₀B ht⟩ = C t := by
    intro t ht
    have hp1 : 1 < p := hp.out.one_lt
    rw [eq_C_of_forall_exists_pow p hp1 (φ ⟨t, hP₀B ht⟩) fun k => ?_,
      ← coeff_zero_eq_constantCoeff_apply, (hφ1 _).2]
    obtain ⟨s', hs', hst⟩ := hroot t ht k
    refine ⟨φ ⟨s', hP₀B hs'⟩, ?_⟩
    rw [← map_pow]
    congr 1
    exact Subtype.ext hst.symm
  refine ⟨φ.comp (Subring.inclusion hAB), ⟨fun y => hφ1 (Subring.inclusion hAB y),
    fun y hy1 m => ?_, ε, hε, fun y hyK m hm => ?_⟩⟩
  · have k1 := hφ2 (Subring.inclusion hAB y) hy1
    have k2 := hcmp y y.2 hy1
    have e : coeff m ((φ.comp (Subring.inclusion hAB)) y) - ((D m y : A) : P) =
        coeff m (φ (Subring.inclusion hAB y) - φ₁ (X y) * U ^ E y) +
          coeff m (φ₁ (X y) * U ^ E y - φ₁ y) + (coeff m (φ₁ y) - ((D m y : A) : P)) := by
      rw [RingHom.comp_apply, map_sub, map_sub]
      ring
    rw [e]
    exact w.map_add_lt (w.map_add_lt ((k1.1 m).2.trans_lt hε) ((k2.1 m).2.trans_lt hε))
      ((hball y hy1).2.2 m)
  · by_cases hy0 : (y : P) = 0
    · have : y = 0 := Subtype.ext hy0
      subst this
      simp
    obtain ⟨t, ht, hwt⟩ := hP₀.2 (w y)
    have hwy : w (y : P) ≠ 0 := (w.ne_zero_iff).2 hy0
    have ht0 : t ≠ 0 := fun h => by
      rw [h, map_zero] at hwt
      exact hwy hwt.symm
    have hyt : (y : P) / t ∈ K' := K'.div_mem hyK (hP₀K ht)
    have hytB : (y : P) / t ∈ B := hAB (hKA _ hyt)
    have hyt1 : w ((y : P) / t) = 1 := by rw [map_div₀, hwt, div_self hwy]
    have hsplit : (Subring.inclusion hAB y : B) = ⟨t, hP₀B ht⟩ * ⟨(y : P) / t, hytB⟩ :=
      Subtype.ext (show (y : P) = t * ((y : P) / t) by field_simp)
    have hq := hφ2 ⟨(y : P) / t, hytB⟩ hyt1.le
    have hq2 := hcmp _ (hKA _ hyt) hyt1.le
    have hq3 := hC' _ hyt hyt1.le
    have e : coeff m (φ ⟨(y : P) / t, hytB⟩) =
        coeff m (φ ⟨(y : P) / t, hytB⟩ - φ₁ (X ((y : P) / t)) * U ^ E ((y : P) / t)) +
          coeff m (φ₁ (X ((y : P) / t)) * U ^ E ((y : P) / t) - φ₁ ((y : P) / t)) +
          coeff m (φ₁ ((y : P) / t) - C ((y : P) / t)) := by
      simp only [map_sub, coeff_C, hm.ne', ↓reduceIte]
      ring
    have hcm : w (coeff m (φ ⟨(y : P) / t, hytB⟩)) ≤ ε := by
      rw [e]
      exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
        (max_le (hq.1 m).2 (hq2.1 m).2)) (hq3.1 m).2)
    change w (coeff m (φ (Subring.inclusion hAB y))) ≤ ε * w (y : P)
    rw [hsplit, map_mul, hφC t ht, coeff_C_mul, map_mul, ← hwt, mul_comm ε]
    exact mul_le_mul' le_rfl hcm

/-- **The existence of restricted series lifts** (item F37L of the plan for Statement F), from
steps 2, 3 and 4. -/
theorem existsRestrictedSeriesLift [Fact p.Prime] : ExistsRestrictedSeriesLift.{u} p :=
  existsRestrictedSeriesLift_of_steps p (existsOrthonormalPBasisOfLocalization p)
    existsApproximateHomLift (existsTeichmullerLift p)

end Main

end Arc

end Singularity
