/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Basic
import Singularity.Frames.CubeGaussSeriesNorm
import Singularity.Frames.Hartogs.Defs

/-!
# The norm of the push at the Gauss extension

This file holds step (G15) of item PC.7 of the plan for Statement P (issue #1432), Proposition 7.15(d) of the reference proof of P4. Let `η₁` be the push of a seminorm point `η` along a flow `q` at radius `c_b` on a ring `R`, and let `η′`, `η₁′` be the Gauss extensions of `η`, `η₁` to the new variables `ν = (ν_a)` with radii `c`. Let `q` fix the `ν_a`, and let `ψ = q(ν_b X)` be `q` rescaled by the push variable `ν_b`. Then `|f|_{η₁′} = ‖ψ f‖_{η′} = sup_d |coeff_d ψ(f)|_{η′}` for `f` in every ring `R′ ⊇ R[ν]` of fractions of `R[ν]` that `ψ` preserves. This is the input `hnorm` of the chart descent (`Charts.ValuedField.IsRegularLocalChart.exists_chartDenominator`).

The seminorm `η′` is a function `w : L → ℝ≥0`, multiplicative and ultrametric on a subring `O`, and the Gauss extensions are read through their formulas on finite sums `Σ g_n ν^n`.

## The proof

On `R[ν]` this is a computation: `coeff_d ψ(Σ g_n ν^n) = ν_b^|d| Σ coeff_d q(g_n) ν^n`, so its norm at `η′` is `c_b^|d| max_n |coeff_d q(g_n)|_η c^n`, and the supremum over `d` is `max_n |g_n|_{η₁} c^n = |Σ g_n ν^n|_{η₁′}`. Both sides are multiplicative on `R′`, the right side by the Gauss lemma for power series (`GaussSeries.gaussNorm_mul`), and every `f ∈ R′` is a quotient of two elements of `R[ν]`.

## Main results

* `Singularity.Hartogs.iSup_coeff_mul_eq`: `‖φ (f g)‖ = ‖φ f‖ ‖φ g‖` when the coefficients of `φ f` and `φ g` lie in a subring where `w` is a seminorm at most `1`.
* `Singularity.Hartogs.valuation_sum_eq_iSup_coeff_rescaleFlow`: Proposition 7.15(d) on `R[ν]`.
* `Singularity.Hartogs.valuation_eq_iSup_coeff_rescaleFlow`: Proposition 7.15(d) on `R′`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Hartogs

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {σ τ : Type*}

section Mul

variable {w : L → ℝ≥0} {R' : Subring L} (hw0 : w 0 = 0) (hw1 : w 1 = 1)
  (hwmul : ∀ f ∈ R', ∀ g ∈ R', w (f * g) = w f * w g)
  (hwadd : ∀ f ∈ R', ∀ g ∈ R', w (f + g) ≤ max (w f) (w g))

include hw0 hw1 hwmul hwadd in
/-- `w` as a multiplicative seminorm on `R'`. -/
private noncomputable def toSeminorm : MulRingSeminorm R' where
  toFun x := w x
  map_zero' := by simp [hw0]
  add_le' x y := by
    have := hwadd x x.2 y y.2
    exact_mod_cast this.trans (max_le le_self_add le_add_self)
  neg' x := by
    have h1 : w (-1) * w (-1) = 1 := by
      rw [← hwmul _ (neg_mem R'.one_mem) _ (neg_mem R'.one_mem), neg_mul_neg, one_mul, hw1]
    have h2 : w (-1) = 1 :=
      (mul_self_inj zero_le zero_le_one).1 (h1.trans (mul_one 1).symm)
    have : w (-(x : L)) = w x := by
      rw [← neg_one_mul, hwmul _ (neg_mem R'.one_mem) _ x.2, h2, one_mul]
    simp [this]
  map_one' := by simp [hw1]
  map_mul' x y := by simp [hwmul x x.2 y y.2]

include hw0 hw1 hwmul hwadd in
private theorem isNonarchimedean_toSeminorm :
    IsNonarchimedean (toSeminorm hw0 hw1 hwmul hwadd : R' → ℝ) := fun x y => by
  change ((w ((x : L) + y) : ℝ≥0) : ℝ) ≤ max ((w x : ℝ≥0) : ℝ) ((w y : ℝ≥0) : ℝ)
  exact_mod_cast hwadd x x.2 y y.2

include hw0 hw1 hwmul hwadd in
/-- The norm `⨆ d, w (coeff d F)` of a series over `R'` is its Gauss norm of radius `1`. -/
private theorem coe_iSup_eq_gaussNorm (F : MvPowerSeries σ R') :
    ((⨆ d, w (coeff d (map R'.subtype F)) : ℝ≥0) : ℝ) =
      gaussNorm (toSeminorm hw0 hw1 hwmul hwadd) (fun _ => (1 : ℝ)) F := by
  rw [GaussSeries.gaussNorm_const, NNReal.coe_iSup]
  refine iSup_congr fun d => ?_
  rw [one_pow, mul_one, coeff_map]
  rfl

variable [Finite σ]

include hw0 hw1 hwmul hwadd in
/-- **Multiplicativity of the sup norm on a preserved subring.** If `w` is multiplicative and
ultrametric on `R'` with `w ≤ 1` there, and the coefficients of `φ f` and `φ g` lie in `R'`, then
`‖φ (f g)‖ = ‖φ f‖ ‖φ g‖` for `‖F‖ = ⨆ d, w (coeff d F)`. -/
theorem iSup_coeff_mul_eq (hwR : ∀ f ∈ R', w f ≤ 1) {φ : L →ₐ[k] MvPowerSeries σ L} {f g : L}
    (hf : ∀ d, coeff d (φ f) ∈ R') (hg : ∀ d, coeff d (φ g) ∈ R') :
    ⨆ d, w (coeff d (φ (f * g))) =
      (⨆ d, w (coeff d (φ f))) * ⨆ d, w (coeff d (φ g)) := by
  set v := toSeminorm hw0 hw1 hwmul hwadd
  let F : MvPowerSeries σ R' := fun d => ⟨coeff d (φ f), hf d⟩
  let G : MvPowerSeries σ R' := fun d => ⟨coeff d (φ g), hg d⟩
  have hF : map R'.subtype F = φ f := MvPowerSeries.ext fun d => by rw [coeff_map]; rfl
  have hG : map R'.subtype G = φ g := MvPowerSeries.ext fun d => by rw [coeff_map]; rfl
  have hFG : φ (f * g) = map R'.subtype (F * G) := by rw [map_mul, map_mul, hF, hG]
  have hb : ∀ H : MvPowerSeries σ R', HasGaussNorm v (fun _ => (1 : ℝ)) H := fun H =>
    GaussSeries.hasGaussNorm_of_le v fun d => by
      rw [one_pow, mul_one]
      show ((w ((coeff d H : R') : L) : ℝ≥0) : ℝ) ≤ 1
      exact_mod_cast hwR _ (coeff d H).2
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, hFG, ← hF, ← hG, coe_iSup_eq_gaussNorm hw0 hw1 hwmul hwadd,
    coe_iSup_eq_gaussNorm hw0 hw1 hwmul hwadd, coe_iSup_eq_gaussNorm hw0 hw1 hwmul hwadd]
  exact GaussSeries.gaussNorm_mul (isNonarchimedean_toSeminorm hw0 hw1 hwmul hwadd) one_pos
    (hb F) (hb G)

end Mul

/-- `⨆` commutes with a finite `sup` of families that are bounded above. -/
private theorem iSup_finset_sup_eq {ι κ : Type*} (s : Finset κ) (G : ι → κ → ℝ≥0)
    (hG : ∀ n ∈ s, BddAbove (Set.range fun i => G i n)) :
    ⨆ i, s.sup (G i) = s.sup fun n => ⨆ i, G i n := by
  have hle : ∀ i, s.sup (G i) ≤ s.sup fun n => ⨆ i, G i n := fun i =>
    Finset.sup_mono_fun fun n hn => le_ciSup (hG n hn) i
  refine le_antisymm (ciSup_le' hle) (Finset.sup_le fun n hn => ciSup_le' fun i => ?_)
  exact (Finset.le_sup (f := G i) hn).trans (le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ i)

private theorem prod_pow_single [Fintype τ] {M : Type*} [CommMonoid M]
    (x : τ → M) (b : τ) : ∏ a, x a ^ (Finsupp.single b 1 : τ →₀ ℕ) a = x b := by
  rw [Finset.prod_eq_single b (fun a _ hab => by rw [Finsupp.single_eq_of_ne hab, pow_zero])
    (fun h => absurd (Finset.mem_univ b) h), Finsupp.single_eq_same, pow_one]

section Push

variable [Finite σ] [Fintype τ] {w : L → ℝ≥0} {O R R' K₀ : Subring L} (hw0 : w 0 = 0)
  (hw1 : w 1 = 1) (hwmul : ∀ f ∈ O, ∀ g ∈ O, w (f * g) = w f * w g)
  (hwadd : ∀ f ∈ O, ∀ g ∈ O, w (f + g) ≤ max (w f) (w g))
  (hR'O : R' ≤ O) (hK₀O : K₀ ≤ O) (hRR' : R ≤ R') (hwR' : ∀ f ∈ R', w f ≤ 1)
  {ν : τ → L} (hνR' : ∀ a, ν a ∈ R') {c : τ → ℝ≥0}
  (hwG : ∀ (s : Finset (τ →₀ ℕ)) (g : (τ →₀ ℕ) → L), (∀ n, g n ∈ K₀) →
    w (∑ n ∈ s, g n * ∏ a, ν a ^ n a) = s.sup fun n => w (g n) * ∏ a, c a ^ n a)
  {v₁ : Valuation L ℝ≥0}
  (hvG : ∀ (s : Finset (τ →₀ ℕ)) (g : (τ →₀ ℕ) → L), (∀ n, g n ∈ R) →
    v₁ (∑ n ∈ s, g n * ∏ a, ν a ^ n a) = s.sup fun n => v₁ (g n) * ∏ a, c a ^ n a)
  {q : L →ₐ[k] MvPowerSeries σ L} (hqν : ∀ a, q (ν a) = C (ν a))
  (hqK₀ : ∀ f ∈ R, ∀ d, coeff d (q f) ∈ K₀) (b : τ)
  (hpush : ∀ f ∈ R, v₁ f = ⨆ d, w (coeff d (q f)) * c b ^ d.degree)
  (hψR : ∀ f ∈ R', ∀ d, coeff d (rescaleFlow (ν b) q f) ∈ R')

include hw1 hwmul hR'O hνR' hwG in
/-- `w (ν_b^m x) = c_b^m w x` for `x ∈ O`. -/
private theorem w_pow_mul {x : L} (hx : x ∈ O) (m : ℕ) : w (ν b ^ m * x) = c b ^ m * w x := by
  classical
  have hb : w (ν b) = c b := by
    have := hwG {Finsupp.single b 1} (fun _ => 1) fun _ => K₀.one_mem
    rwa [Finset.sum_singleton, Finset.sup_singleton, one_mul, prod_pow_single, hw1, one_mul,
      prod_pow_single] at this
  have hνO : ν b ∈ O := hR'O (hνR' b)
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ m ih =>
    rw [pow_succ', mul_assoc, hwmul _ hνO _ (mul_mem (pow_mem hνO m) hx), ih, hb, pow_succ',
      mul_assoc]

omit [Finite σ] in
include hw1 hwmul hR'O hK₀O hRR' hwR' hνR' hwG hvG hqν hqK₀ hpush hψR in
/-- **Proposition 7.15(d) on `R[ν]`.** The norm of the rescaled flow at the Gauss extension `η′`
of `η` is the Gauss extension `η₁′` of the push `η₁`, on finite sums `Σ g_n ν^n` with `g_n ∈ R`. -/
theorem valuation_sum_eq_iSup_coeff_rescaleFlow (s : Finset (τ →₀ ℕ)) {g : (τ →₀ ℕ) → L}
    (hg : ∀ n, g n ∈ R) :
    v₁ (∑ n ∈ s, g n * ∏ a, ν a ^ n a) =
      ⨆ d, w (coeff d (rescaleFlow (ν b) q (∑ n ∈ s, g n * ∏ a, ν a ^ n a))) := by
  have hνO : ∀ a, ν a ∈ O := fun a => hR'O (hνR' a)
  have hmon : ∀ n : τ →₀ ℕ, ∏ a, ν a ^ n a ∈ O := fun n =>
    prod_mem fun a _ => pow_mem (hνO a) _
  -- the coefficients of `ψ` on `R`
  have hcoeff : ∀ (f : L) (d : σ →₀ ℕ), f ∈ R →
      w (coeff d (rescaleFlow (ν b) q f)) = w (coeff d (q f)) * c b ^ d.degree := fun f d hf => by
    rw [coeff_rescaleFlow, w_pow_mul hw1 hwmul hR'O hνR' hwG b (hK₀O (hqK₀ f hf d)), mul_comm]
  have hbdd : ∀ n ∈ s, BddAbove (Set.range fun d : σ →₀ ℕ =>
      w (coeff d (q (g n))) * c b ^ d.degree * ∏ a, c a ^ n a) := fun n _ =>
    ⟨∏ a, c a ^ n a, Set.forall_mem_range.2 fun d => by
      rw [← hcoeff _ _ (hg n)]
      exact mul_le_of_le_one_left zero_le (hwR' _ (hψR _ (hRR' (hg n)) d))⟩
  rw [hvG s g hg]
  have hd : ∀ d : σ →₀ ℕ, w (coeff d (rescaleFlow (ν b) q (∑ n ∈ s, g n * ∏ a, ν a ^ n a))) =
      s.sup fun n => w (coeff d (q (g n))) * c b ^ d.degree * ∏ a, c a ^ n a := fun d => by
    have hq : coeff d (rescaleFlow (ν b) q (∑ n ∈ s, g n * ∏ a, ν a ^ n a)) =
        ν b ^ d.degree * ∑ n ∈ s, coeff d (q (g n)) * ∏ a, ν a ^ n a := by
      rw [coeff_rescaleFlow, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hC : q (∏ a, ν a ^ n a) = C (∏ a, ν a ^ n a) := by
        rw [map_prod, map_prod]
        exact Finset.prod_congr rfl fun a _ => by rw [map_pow, map_pow, hqν]
      rw [map_mul, hC, coeff_mul_C]
    have hG := hwG s (fun n => coeff d (q (g n))) fun n => hqK₀ _ (hg n) d
    beta_reduce at hG
    rw [hq, w_pow_mul hw1 hwmul hR'O hνR' hwG b (sum_mem fun n _ =>
        mul_mem (hK₀O (hqK₀ _ (hg n) d)) (hmon n)), hG, NNReal.mul_finset_sup]
    exact Finset.sup_congr rfl fun n _ => by ring
  rw [iSup_congr hd, iSup_finset_sup_eq s _ hbdd]
  exact Finset.sup_congr rfl fun n _ => by rw [← NNReal.iSup_mul, hpush _ (hg n)]

include hw0 hw1 hwmul hwadd hR'O hK₀O hRR' hwR' hνR' hwG hvG hqν hqK₀ hpush hψR in
/-- **Proposition 7.15(d).** The norm of the rescaled flow at the Gauss extension `η′` is the
Gauss extension `η₁′` of the push on every subring `R'` of fractions of `R[ν]` that contains
`R[ν]` and is preserved by the rescaled flow. This is the input `hnorm` of the chart descent. -/
theorem valuation_eq_iSup_coeff_rescaleFlow
    (hfrac : ∀ f ∈ R', ∃ (s : Finset (τ →₀ ℕ)) (g g' : (τ →₀ ℕ) → L), (∀ n, g n ∈ R ∧ g' n ∈ R) ∧
      ∑ n ∈ s, g' n * ∏ a, ν a ^ n a ≠ 0 ∧
      f * ∑ n ∈ s, g' n * ∏ a, ν a ^ n a = ∑ n ∈ s, g n * ∏ a, ν a ^ n a) :
    ∀ f ∈ R', v₁ f = ⨆ d, w (coeff d (rescaleFlow (ν b) q f)) := by
  intro f hf
  obtain ⟨s, g, g', hgR, hQ0, hfQ⟩ := hfrac f hf
  have hsum : ∀ g : (τ →₀ ℕ) → L, (∀ n, g n ∈ R) → ∑ n ∈ s, g n * ∏ a, ν a ^ n a ∈ R' :=
    fun g hg => sum_mem fun n _ => mul_mem (hRR' (hg n)) (prod_mem fun a _ => pow_mem (hνR' a) _)
  have hpoly := fun g hg => valuation_sum_eq_iSup_coeff_rescaleFlow hw1 hwmul hR'O hK₀O
    hRR' hwR' hνR' hwG hvG hqν hqK₀ b hpush hψR s (g := g) hg
  have hmul := iSup_coeff_mul_eq hw0 hw1 (fun f hf g hg => hwmul f (hR'O hf) g (hR'O hg))
    (fun f hf g hg => hwadd f (hR'O hf) g (hR'O hg)) hwR' (hψR f hf)
    (hψR _ (hsum g' fun n => (hgR n).2))
  rw [hfQ, ← hpoly g fun n => (hgR n).1, ← hpoly g' fun n => (hgR n).2, ← hfQ, map_mul] at hmul
  have hQ : v₁ (∑ n ∈ s, g' n * ∏ a, ν a ^ n a) ≠ 0 := (Valuation.ne_zero_iff v₁).2 hQ0
  exact mul_right_cancel₀ hQ hmul

end Push

end Singularity.Hartogs
