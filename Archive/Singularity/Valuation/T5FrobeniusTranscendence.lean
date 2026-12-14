/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5RegimeAMembers
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The transcendence of `Y` and of the tails, in characteristic `p`

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It proves the two open statements of `Singularity.T5RegimeAMembers` in characteristic `p`: `TranscendentalOverKD Δ Y` (Lemma 9.33.6, part 1) and `ExistsTranscendentalTail Γ₀ Y` for every field `k`, for the series `Y = ∑ₙ aₙ^p u^{-δₙ}` of the Setting of Section 9.33. As there, the valuation `ν` is `HahnSeries.orderTop` on `HahnSeries ℝ k`.

The handbook proves Lemma 9.33.6, part 1, with Kuhlmann's theorem that an Abhyankar valuation is defectless [Kuh10, Theorem 1.1]. The proof here does not use it. It uses the Frobenius and the shape of the supports.

## The method

Let `X = ∑ₙ cₙ u^{eₙ}` with `cₙ ≠ 0` and `eₙ < 0` strictly increasing to `0`. In characteristic `p` the power `X^{p^j}` is `∑ₙ cₙ^{p^j} u^{p^j eₙ}`. If `X` is algebraic over a field `K`, then `K(X)` has finite degree over `K`, so the powers `X^{p^j}` satisfy a relation `∑_{j ∈ s} bⱼ X^{p^j} = 0` with coefficients `bⱼ ∈ K`, not all zero.

Let `G` be a point that is not approached from the left by the supports of the `bⱼ`, after the shifts by the support points of `X^{p^j}`. Then near `G`, the coefficient of `bⱼ X^{p^j}` at `G + w` is `bⱼ(G) · X^{p^j}(w)` for all `w < 0` close to `0`. So `∑ⱼ bⱼ(G) X^{p^j}(w) = 0` for these `w`. Let `j₀` be the least `j` with `bⱼ(G) ≠ 0`. At `w = p^{j₀} eₙ` the term of `j₀` is not zero, so `p^{j₀} eₙ = p^j eₘ` for some `j > j₀` and some `m`. Repeat this. Then `eₙ = p^D eₘ` for arbitrarily large `D`. If the exponent `eₙ` is not divisible by arbitrarily large powers of `p`, this is a contradiction.

## Main results

* `eventually_coeff_mul`: the window formula `(B·X)(G + w) = B(G) X(w)` for `w < 0` close to `0`.
* `false_of_sum_eq_zero`: the chain argument above, for a relation `∑ⱼ Bⱼ Xⱼ = 0`.
* `exists_frobenius_relation`: an algebraic element `x` satisfies a nontrivial relation `∑ⱼ bⱼ x^{p^j} = 0`.
* `transcendental_of_isLocFin`: in characteristic `p`, `∑ₙ cₙ u^{eₙ}` is transcendental over every field whose elements have locally finite support, if no `eₙ` is divisible by arbitrarily large powers of `p` inside `{eₘ}`.
* `transcendentalOverKD_ySeries`: **Lemma 9.33.6, part 1, in characteristic `p`.** If `Γ₀` has a basis over `ℤ` and every `aₙ` is nonzero, then `Y = ∑ₙ aₙ^p u^{-δₙ}` is transcendental over `K_Δ` for every group `Δ`.
* `not_mem_LDelta_ySeries`: Proposition 9.33.30, `Z ∉ L_Δ`, with no open hypothesis.
* `transcendental_single_mul_seqSeries`: the series `∑ₙ u^{tₙ}` with `tₙ ∈ Γ₀` increasing to a point `α` with `zα ∉ Γ₀` for every integer `z ≠ 0` is transcendental over every field of series with good support.
* `existsTranscendentalTail_of_mem_goodSub` and `existsTranscendentalTail_ySeries`: `ExistsTranscendentalTail Γ₀ Y` for every field `k` of characteristic `p`, if `Γ₀` is countable and dense.
* `exists_isRegimeAMember_ySeries`: **Corollary 9.37.17 in characteristic `p`.** Regime (A) for `B = K₀(Y)` has a member, with no open hypothesis and for every field `k`.

## What is not proved

* Target T5 is not proved, and this file closes no field of (O2).
* The results hold in characteristic `p`. Lemma 9.33.6, part 1, in characteristic `0` is not proved in Lean. The Lean statements that use it (`not_mem_LDelta_of_pow_eq_mul`) are in characteristic `p`.
* `ExistsTranscendentalTail Γ₀ Y` in characteristic `0` is proved only for a countable field `k` (`existsTranscendentalTail_of_countable`).

## References

* The handbook, Section 9.33 (Lemma 9.33.6, Proposition 9.33.30, Proposition 9.33.40) and Section 9.37 (Corollary 9.37.17).
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5FrobeniusTranscendence

open Set Filter Topology Module
open HahnSeries hiding C
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty
  Singularity.T5RegimeAMembers

variable {k : Type*} [Field k]

/-- The henselization `h(B)` of `Singularity.T5RegimeANonempty`. -/
local notation "hens" => T5RegimeANonempty.henselization

/-! ### Support lemmas -/

section Supports

/-- A sequence that tends to `0` has only finitely many values below `-η`. -/
theorem finite_range_inter_Iic {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    (range f ∩ Iic (-η)).Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.eventually (lt_mem_nhds (show -η < 0 by linarith)))
  refine ((finite_Iio N).image f).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hn⟩
  refine ⟨n, ?_, rfl⟩
  by_contra h
  simp only [mem_Iio, not_lt] at h
  have := hN n h
  simp only [mem_Iic] at hn
  linarith

/-- A locally finite set has no left accumulation point. -/
theorem not_isLeftAcc_of_isLocFin {X : Set ℝ} (h : IsLocFin X) (α : ℝ) : ¬IsLeftAcc X α :=
  fun hα => not_isLeftAcc_of_finite (h (α + 1)) α (hα.of_inter_Iio (by linarith))

/-- The order of a series is not a left accumulation point of its support. -/
theorem not_isLeftAcc_order (b : HahnSeries ℝ k) : ¬IsLeftAcc b.support b.order := by
  intro h
  obtain ⟨g, hg, -, hg2⟩ := h 1 one_pos
  exact hg (coeff_eq_zero_of_lt_order hg2)

/-- If `α` is not a left accumulation point of `S`, then `α + w ∉ S` for all `w < 0` close to `0`. -/
theorem eventually_not_mem_of_not_isLeftAcc {S : Set ℝ} {α : ℝ} (h : ¬IsLeftAcc S α) :
    ∀ᶠ w in 𝓝[<] (0 : ℝ), α + w ∉ S := by
  simp only [IsLeftAcc, not_forall] at h
  obtain ⟨ε, hε, hne⟩ := h
  filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with w hw hS
  exact hne ⟨α + w, hS, by linarith [hw.1], by linarith [hw.2]⟩

/-- A shift of the support by `c` moves the left accumulation points by `c`. -/
theorem isLeftAcc_of_mul_single {b : HahnSeries ℝ k} {c β : ℝ}
    (h : IsLeftAcc (b * single c (1 : k)).support β) : IsLeftAcc b.support (β - c) := by
  intro ε hε
  obtain ⟨g, hg, hg1, hg2⟩ := h ε hε
  refine ⟨g - c, ?_, by linarith, by linarith⟩
  have := coeff_mul_single_add (x := b) (r := (1 : k)) (a := g - c) (b := c)
  rw [sub_add_cancel, mul_one] at this
  rw [mem_support, ← this]
  exact hg

/-- The support of `u^α · ∑ₙ cₙ u^{eₙ}` lies in `{eₙ + α}`. -/
theorem support_single_mul_seqSeries_subset {e : ℕ → ℝ} (he : StrictMono e) (c : ℕ → k) (α : ℝ) :
    (single α (1 : k) * seqSeries e he c).support ⊆ range fun n => e n + α := by
  intro g hg
  rw [mem_support, ← sub_add_cancel g α, coeff_single_mul_add, one_mul] at hg
  obtain ⟨n, hn⟩ := support_seqSeries_subset he c hg
  exact ⟨n, by simp only at hn ⊢; linarith⟩

end Supports

/-! ### The window formula -/

section Window

theorem coeff_mul_eq_of_forall {B X : HahnSeries ℝ k} {g w : ℝ}
    (h : ∀ g' ∈ B.support, ∀ v ∈ X.support, g' + v = g + w → g' = g) :
    (B * X).coeff (g + w) = B.coeff g * X.coeff w := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (g, w) ?_ ?_
  · rintro ⟨g', v⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem
    obtain ⟨h1, h2, h3⟩ := hmem
    have hg' := h g' h1 v h2 h3
    subst hg'
    exact (hne (Prod.ext rfl (show v = w by linarith))).elim
  · intro hn
    rw [Finset.mem_antidiagonal] at hn
    by_cases h1 : B.coeff g = 0
    · rw [h1, zero_mul]
    · by_cases h2 : X.coeff w = 0
      · rw [h2, mul_zero]
      · exact absurd ⟨h1, h2, rfl⟩ hn

/-- **The window formula.** Let the support of `X` lie in `(-∞, 0)` and have only finitely many points below each `-η < 0`. Let `G` and every `G - v` with `v` in the support of `X` not be left accumulation points of the support of `B`. Then `(B·X)(G + w) = B(G) X(w)` for all `w < 0` close to `0`. -/
theorem eventually_coeff_mul {B X : HahnSeries ℝ k} (hX0 : X.support ⊆ Iio 0)
    (hXf : ∀ η > 0, (X.support ∩ Iic (-η)).Finite) {G : ℝ}
    (hG0 : ¬IsLeftAcc B.support G) (hGv : ∀ v ∈ X.support, ¬IsLeftAcc B.support (G - v)) :
    ∀ᶠ w in 𝓝[<] (0 : ℝ), (B * X).coeff (G + w) = B.coeff G * X.coeff w := by
  obtain ⟨η, hη, hgap⟩ : ∃ η > 0, ∀ g ∈ B.support, G < g → G + η ≤ g := by
    by_cases hne : (B.support ∩ Ioi G).Nonempty
    · have hwf : (B.support ∩ Ioi G).IsWF := B.isWF_support.mono inter_subset_left
      have hmin := (hwf.min_mem hne).2
      simp only [mem_Ioi] at hmin
      refine ⟨hwf.min hne - G, by linarith, fun g hg hGg => ?_⟩
      have := hwf.min_le hne ⟨hg, hGg⟩
      linarith
    · exact ⟨1, one_pos, fun g hg hGg => absurd ⟨g, hg, hGg⟩ hne⟩
  obtain ⟨ε, hε, hbelow⟩ : ∃ ε > 0, ∀ g ∈ B.support, g ∉ Ioo (G - ε) G := by
    simp only [IsLeftAcc, not_forall] at hG0
    obtain ⟨ε, hε, hne⟩ := hG0
    exact ⟨ε, hε, fun g hg hgI => hne ⟨g, hg, hgI⟩⟩
  have hev : ∀ᶠ w in 𝓝[<] (0 : ℝ), ∀ v ∈ X.support ∩ Iic (-η), G - v + w ∉ B.support :=
    (eventually_all_finite (hXf η hη)).2 fun v hv => eventually_not_mem_of_not_isLeftAcc (hGv v hv.1)
  filter_upwards [hev, Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with w hw hwI
  refine coeff_mul_eq_of_forall fun g hg v hv hgv => ?_
  have hv0 : v < 0 := hX0 hv
  rcases lt_trichotomy g G with hlt | heq | hgt
  · exact absurd ⟨by linarith [hwI.1], hlt⟩ (hbelow g hg)
  · exact heq
  · have h1 := hgap g hg hgt
    have hvη : v ∈ X.support ∩ Iic (-η) := ⟨hv, by simp only [mem_Iic]; linarith [hwI.2]⟩
    exact absurd (by rw [show G - v + w = g by linarith]; exact hg) (hw v hvη)

end Window

/-! ### The chain argument -/

section Chain

/-- **The chain.** Let `eₙ < 0` tend to `0`, and let no `eₙ` be `p^D eₘ` for arbitrarily large `D`. Then there is no `l < 0` such that each `eₙ > l` is `p^d eₘ` for some `d ≥ 1` and some `m`. -/
theorem chain_false {p : ℕ} (hp : 1 ≤ p) {e : ℕ → ℝ} (hneg : ∀ n, e n < 0)
    (hlim : Tendsto e atTop (𝓝 0))
    (hdiv : ∀ n, ∃ J : ℕ, ∀ D m, e n = (p : ℝ) ^ D * e m → D < J) {l : ℝ} (hl : l < 0)
    (h : ∀ n, l < e n → ∃ d, 1 ≤ d ∧ ∃ m, e n = (p : ℝ) ^ d * e m) : False := by
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hl)).exists
  have key : ∀ K : ℕ, ∃ D, K ≤ D ∧ ∃ m, e n = (p : ℝ) ^ D * e m := by
    intro K
    induction K with
    | zero => exact ⟨0, le_rfl, n, by simp⟩
    | succ K ih =>
      obtain ⟨D, hKD, m, hm⟩ := ih
      have hlm : l < e m := by
        have h1 : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hp)
        have := hneg m
        nlinarith
      obtain ⟨d, hd, m', hm'⟩ := h m hlm
      exact ⟨D + d, by omega, m', by rw [hm, hm', pow_add, mul_assoc]⟩
  obtain ⟨J, hJ⟩ := hdiv n
  obtain ⟨D, hJD, m, hm⟩ := key J
  exact absurd (hJ D m hm) (not_lt.2 hJD)

/-- **No relation along the powers.** Let `eₙ < 0` tend to `0` with no `eₙ` equal to `p^D eₘ` for arbitrarily large `D`. Let `Xⱼ` have its support in `{p^j eₙ}` and a nonzero coefficient at each `p^j eₙ`. Let `∑_{j ∈ s} Bⱼ Xⱼ = 0`, let `Bⱼ₁(G) ≠ 0` for some `j₁ ∈ s`, and let `G` and every `G - v` with `v` in the support of `Xⱼ` not be left accumulation points of the support of `Bⱼ`. Then this is a contradiction. -/
theorem false_of_sum_eq_zero {p : ℕ} (hp : 1 ≤ p) {e : ℕ → ℝ} (hneg : ∀ n, e n < 0)
    (hlim : Tendsto e atTop (𝓝 0))
    (hdiv : ∀ n, ∃ J : ℕ, ∀ D m, e n = (p : ℝ) ^ D * e m → D < J) {s : Finset ℕ}
    {B X : ℕ → HahnSeries ℝ k} (hXs : ∀ j, (X j).support ⊆ range fun n => (p : ℝ) ^ j * e n)
    (hXc : ∀ j n, (X j).coeff ((p : ℝ) ^ j * e n) ≠ 0) (hsum : ∑ j ∈ s, B j * X j = 0) {G : ℝ}
    {j₁ : ℕ} (hj₁ : j₁ ∈ s) (hG : (B j₁).coeff G ≠ 0)
    (hacc : ∀ j ∈ s, ¬IsLeftAcc (B j).support G ∧
      ∀ v ∈ (X j).support, ¬IsLeftAcc (B j).support (G - v)) : False := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpe : ∀ j n, (p : ℝ) ^ j * e n < 0 := fun j n =>
    mul_neg_of_pos_of_neg (pow_pos hp0 j) (hneg n)
  have hX0 : ∀ j, (X j).support ⊆ Iio 0 := fun j =>
    (hXs j).trans (by rintro _ ⟨n, rfl⟩; exact hpe j n)
  have hXf : ∀ j, ∀ η > 0, ((X j).support ∩ Iic (-η)).Finite := fun j η hη =>
    (finite_range_inter_Iic (by simpa using hlim.const_mul ((p : ℝ) ^ j)) hη).subset
      (inter_subset_inter_left _ (hXs j))
  have hev : ∀ᶠ w in 𝓝[<] (0 : ℝ), ∑ j ∈ s, (B j).coeff G * (X j).coeff w = 0 := by
    have := (eventually_all_finset s).2 fun j hj =>
      eventually_coeff_mul (hX0 j) (hXf j) (hacc j hj).1 (hacc j hj).2
    filter_upwards [this] with w hw
    rw [← Finset.sum_congr rfl hw, ← coeff_sum, hsum, coeff_zero]
  obtain ⟨l, hl, hlI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  have hl0 : l < 0 := hl
  set T := s.filter fun j => (B j).coeff G ≠ 0 with hT_def
  have hT : T.Nonempty := ⟨j₁, Finset.mem_filter.2 ⟨hj₁, hG⟩⟩
  have hj₀ : T.min' hT ∈ T := T.min'_mem hT
  rw [Finset.mem_filter] at hj₀
  have hq : (0 : ℝ) < (p : ℝ) ^ T.min' hT := pow_pos hp0 _
  refine chain_false hp hneg hlim hdiv (l := l / (p : ℝ) ^ T.min' hT) (div_neg_of_neg_of_pos hl0 hq)
    fun n hn => ?_
  have hw : l < (p : ℝ) ^ T.min' hT * e n := (div_lt_iff₀' hq).1 hn
  have hsum0 : ∑ j ∈ s, (B j).coeff G * (X j).coeff ((p : ℝ) ^ T.min' hT * e n) = 0 :=
    hlI ⟨hw, hpe _ n⟩
  rw [← Finset.add_sum_erase s _ hj₀.1] at hsum0
  have hterm : (B (T.min' hT)).coeff G * (X (T.min' hT)).coeff ((p : ℝ) ^ T.min' hT * e n) ≠ 0 :=
    mul_ne_zero hj₀.2 (hXc _ n)
  have hrest : ∑ j ∈ s.erase (T.min' hT),
      (B j).coeff G * (X j).coeff ((p : ℝ) ^ T.min' hT * e n) ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hsum0
    exact hterm hsum0
  obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
  obtain ⟨hjj₀, hjs⟩ := Finset.mem_erase.1 hj
  have hBj : (B j).coeff G ≠ 0 := left_ne_zero_of_mul hjne
  have hXj : (X j).coeff ((p : ℝ) ^ T.min' hT * e n) ≠ 0 := right_ne_zero_of_mul hjne
  have hle : T.min' hT ≤ j := T.min'_le j (Finset.mem_filter.2 ⟨hjs, hBj⟩)
  obtain ⟨m, hm⟩ := hXs j ((mem_support _ _).2 hXj)
  have hm' : (p : ℝ) ^ j * e m = (p : ℝ) ^ T.min' hT * e n := hm
  refine ⟨j - T.min' hT, by omega, m, ?_⟩
  have hpow : (p : ℝ) ^ j = (p : ℝ) ^ T.min' hT * (p : ℝ) ^ (j - T.min' hT) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow, mul_assoc] at hm'
  exact (mul_left_cancel₀ hq.ne' hm').symm

end Chain

/-! ### Relations among the Frobenius powers -/

section Relation

/-- An element `x` algebraic over `K` satisfies a relation `∑_{j ∈ s} bⱼ x^{p^j} = 0` with `bⱼ ∈ K` not all zero, since `K(x)` has finite degree over `K`. -/
theorem exists_frobenius_relation {K : Type*} [Field K] [Algebra K (HahnSeries ℝ k)] (p : ℕ)
    {x : HahnSeries ℝ k} (hx : IsAlgebraic K x) :
    ∃ s : Finset ℕ, ∃ b : ℕ → K,
      ∑ j ∈ s, algebraMap K (HahnSeries ℝ k) (b j) * x ^ p ^ j = 0 ∧ ∃ j ∈ s, b j ≠ 0 := by
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have hli : ¬LinearIndependent K (fun j : ℕ => x ^ p ^ j) := by
    intro h
    let v : ℕ → IntermediateField.adjoin K {x} := fun j =>
      ⟨x ^ p ^ j, pow_mem (IntermediateField.mem_adjoin_simple_self K x) _⟩
    exact Module.Finite.not_linearIndependent_of_infinite v
      (LinearIndependent.of_comp (IntermediateField.adjoin K {x}).val.toLinearMap h)
  obtain ⟨s, b, hsum, j, hj, hb⟩ := not_linearIndependent_iff.1 hli
  exact ⟨s, b, by simpa only [Algebra.smul_def] using hsum, j, hj, hb⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem seqSeries_congr {e e' : ℕ → ℝ} (he : StrictMono e) (he' : StrictMono e') {c c' : ℕ → k}
    (h : e = e') (hc : c = c') : seqSeries e he c = seqSeries e' he' c' := by
  subst h hc
  rfl

/-- In characteristic `p`, `(∑ₙ cₙ u^{eₙ})^{p^j} = ∑ₙ cₙ^{p^j} u^{p^j eₙ}`. -/
theorem seqSeries_pow_pow {e : ℕ → ℝ} (he : StrictMono e) (hneg : ∀ n, e n < 0)
    (hlim : Tendsto e atTop (𝓝 0)) (c : ℕ → k) (j : ℕ) :
    seqSeries e he c ^ p ^ j =
      seqSeries (fun n => (p : ℝ) ^ j * e n)
        (he.const_mul (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) j)) (fun n => c n ^ p ^ j) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction j with
  | zero =>
    rw [pow_zero, pow_one]
    refine seqSeries_congr _ _ ?_ ?_ <;> funext n <;> simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih]
    rw [seqSeries_pow (he.const_mul (pow_pos hp0 j))
      (fun n => mul_neg_of_pos_of_neg (pow_pos hp0 j) (hneg n))
      (by simpa using hlim.const_mul ((p : ℝ) ^ j))
      (he.const_mul (pow_pos hp0 (j + 1))) (fun n => by rw [pow_succ]; ring)]
    refine seqSeries_congr _ _ rfl ?_
    funext n
    rw [← pow_mul]

theorem support_seqSeries_pow_pow {e : ℕ → ℝ} (he : StrictMono e) (hneg : ∀ n, e n < 0)
    (hlim : Tendsto e atTop (𝓝 0)) (c : ℕ → k) (j : ℕ) :
    (seqSeries e he c ^ p ^ j).support ⊆ range fun n => (p : ℝ) ^ j * e n := by
  rw [seqSeries_pow_pow he hneg hlim]
  exact support_seqSeries_subset _ _

theorem coeff_seqSeries_pow_pow {e : ℕ → ℝ} (he : StrictMono e) (hneg : ∀ n, e n < 0)
    (hlim : Tendsto e atTop (𝓝 0)) (c : ℕ → k) (j n : ℕ) :
    (seqSeries e he c ^ p ^ j).coeff ((p : ℝ) ^ j * e n) = c n ^ p ^ j := by
  rw [seqSeries_pow_pow he hneg hlim]
  exact coeff_seqSeries _ _ n

end Relation

/-! ### Lemma 9.33.6, part 1, in characteristic `p` -/

section Transcendence

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Transcendence over the locally finite series.** In characteristic `p`, let `eₙ < 0` increase strictly to `0`, let no `eₙ` be `p^D eₘ` for arbitrarily large `D`, and let every `cₙ` be nonzero. Then `∑ₙ cₙ u^{eₙ}` is transcendental over every field `K` whose elements have locally finite support. -/
theorem transcendental_of_isLocFin {K : Type*} [Field K] [Algebra K (HahnSeries ℝ k)]
    (hK : ∀ b : K, IsLocFin (algebraMap K (HahnSeries ℝ k) b).support) {e : ℕ → ℝ}
    (he : StrictMono e) (hneg : ∀ n, e n < 0) (hlim : Tendsto e atTop (𝓝 0))
    (hdiv : ∀ n, ∃ J : ℕ, ∀ D m, e n = (p : ℝ) ^ D * e m → D < J) {c : ℕ → k}
    (hc : ∀ n, c n ≠ 0) : Transcendental K (seqSeries e he c) := by
  intro halg
  obtain ⟨s, b, hsum, j₁, hj₁, hb⟩ := exists_frobenius_relation p halg
  have hb' : algebraMap K (HahnSeries ℝ k) (b j₁) ≠ 0 := (map_ne_zero _).2 hb
  exact false_of_sum_eq_zero (Fact.out : p.Prime).one_lt.le hneg hlim hdiv
    (B := fun j => algebraMap K (HahnSeries ℝ k) (b j)) (X := fun j => seqSeries e he c ^ p ^ j)
    (fun j => support_seqSeries_pow_pow he hneg hlim c j)
    (fun j n => by
      rw [coeff_seqSeries_pow_pow he hneg hlim]
      exact pow_ne_zero _ (hc n))
    hsum hj₁ (order_mem_support hb')
    fun j _ => ⟨not_isLeftAcc_of_isLocFin (hK (b j)) _,
      fun _ _ => not_isLeftAcc_of_isLocFin (hK (b j)) _⟩

/-- The same statement for a subfield of the locally finite series. -/
theorem transcendental_of_le_LF {F : Subfield (HahnSeries ℝ k)} (hF : F ≤ LF k) {e : ℕ → ℝ}
    (he : StrictMono e) (hneg : ∀ n, e n < 0) (hlim : Tendsto e atTop (𝓝 0))
    (hdiv : ∀ n, ∃ J : ℕ, ∀ D m, e n = (p : ℝ) ^ D * e m → D < J) {c : ℕ → k}
    (hc : ∀ n, c n ≠ 0) : Transcendental F (seqSeries e he c) :=
  transcendental_of_isLocFin (fun b => hF b.2) he hneg hlim hdiv hc

theorem nsmul_pow_mem {Γ₀ : AddSubgroup ℝ} {g : ℝ} (hg : g ∈ Γ₀) (q j : ℕ) :
    (q : ℝ) ^ j * g ∈ Γ₀ := by
  have := Γ₀.nsmul_mem hg (q ^ j)
  rwa [nsmul_eq_mul, Nat.cast_pow] at this

/-- In a group with a basis over `ℤ`, a nonzero element is `p^D h` with `h` in the group only for `D` below a bound. -/
theorem exists_pow_bound {Γ₀ : AddSubgroup ℝ} {ι : Type*} (bΓ : Basis ι ℤ Γ₀) {q : ℕ} (hq : 1 < q)
    {g : ℝ} (hg : g ∈ Γ₀) (hg0 : g ≠ 0) :
    ∃ J : ℕ, ∀ D : ℕ, ∀ h ∈ Γ₀, g = (q : ℝ) ^ D * h → D < J := by
  have hx0 : (⟨g, hg⟩ : Γ₀) ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  obtain ⟨i, hi⟩ : ∃ i, bΓ.repr ⟨g, hg⟩ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (bΓ.repr.injective (by ext i; simp [hcon i]))
  refine ⟨(bΓ.repr ⟨g, hg⟩ i).natAbs, fun D h hh hgh => ?_⟩
  have hxy : (⟨g, hg⟩ : Γ₀) = (q ^ D : ℕ) • (⟨h, hh⟩ : Γ₀) := by
    ext
    simp [hgh]
  have hdvd : ((q ^ D : ℕ) : ℤ) ∣ bΓ.repr ⟨g, hg⟩ i := by
    rw [hxy, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
    exact Dvd.intro _ rfl
  have h1 : q ^ D ≤ (bΓ.repr ⟨g, hg⟩ i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hi) (Int.natCast_dvd.1 hdvd)
  exact lt_of_lt_of_le (Nat.lt_pow_self hq) h1

variable {Γ₀ : AddSubgroup ℝ} {δ : ℕ → ℝ} {ι : Type*}

theorem hdiv_neg_of_basis (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ) (n : ℕ) :
    ∃ J : ℕ, ∀ D m, -δ n = (p : ℝ) ^ D * -δ m → D < J := by
  obtain ⟨J, hJ⟩ := exists_pow_bound bΓ (Fact.out : p.Prime).one_lt (hδ.mem n) (hδ.pos n).ne'
  exact ⟨J, fun D m h => hJ D (δ m) (hδ.mem m) (by linear_combination -h)⟩

/-- **Lemma 9.33.6, part 1, in characteristic `p`.** Let `k` have characteristic `p`, let `Γ₀` have a basis over `ℤ`, let `(δₙ)` be an exponent sequence in `Γ₀`, and let every `aₙ` be nonzero. Then `Y = ∑ₙ aₙ^p u^{-δₙ}` is transcendental over `K_Δ` for every group `Δ`. -/
theorem transcendentalOverKD_ySeries (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k}
    (ha : ∀ n, a n ≠ 0) (Δ : AddSubgroup ℝ) : TranscendentalOverKD k Δ (ySeries p hδ a) :=
  transcendental_of_le_LF (KD_le_LF Δ) _ (fun n => neg_lt_zero.2 (hδ.pos n))
    (by simpa using hδ.tendsto.neg) (hdiv_neg_of_basis bΓ hδ) (fun n => pow_ne_zero _ (ha n))

/-- **Proposition 9.33.30, `Z ∉ L_Δ`, with no open hypothesis.** In characteristic `p`, let `Γ₀` have a basis over `ℤ`, let `(δₙ)` be an exponent sequence in `Γ₀`, and let every `aₙ` be nonzero. Let `μ ∈ K_Δ` be nonzero, and let `W^p = μY`. Then `W ∉ L_Δ = h(K_Δ(Y))` and `[L_Δ(W) : L_Δ] = p`. -/
theorem not_mem_LDelta_ySeries (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ) {a : ℕ → k}
    (ha : ∀ n, a n ≠ 0) {Δ : AddSubgroup ℝ} {μ : HahnSeries ℝ k} (hμ : μ ∈ KD k Δ) (hμ0 : μ ≠ 0)
    {W : HahnSeries ℝ k} (hW : W ^ p = μ * ySeries p hδ a) :
    W ∉ hens (baseField Δ (ySeries p hδ a)) ∧
      finrank (hens (baseField Δ (ySeries p hδ a)))
        (IntermediateField.adjoin (hens (baseField Δ (ySeries p hδ a))) {W}) = p :=
  not_mem_LDelta_of_pow_eq_mul (transcendentalOverKD_ySeries bΓ hδ ha Δ) hμ hμ0 hW

end Transcendence

/-! ### Transcendental tails for every field of characteristic `p` -/

section Tails

variable {Γ₀ : AddSubgroup ℝ}

/-- If `Y` has a good support, then so has every element of `B = K₀(Y)`. -/
theorem baseField_le_goodSub {Y : HahnSeries ℝ k} (hY : Y ∈ goodSub k Γ₀) :
    baseField Γ₀ Y ≤ goodSub k Γ₀ :=
  Subfield.closure_le.2 (Set.insert_subset hY fun _ hx => KD_le_goodSub Γ₀ hx)

/-- The support of `Y = ∑ₙ aₙ^p u^{-δₙ}` is good: it lies in `Γ₀`, and its only left accumulation point is `0`. -/
theorem ySeries_mem_goodSub {p : ℕ} {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ) (a : ℕ → k) :
    ySeries p hδ a ∈ goodSub k Γ₀ := by
  have hsub := support_ySeries (p := p) hδ a
  have hlim : Tendsto (fun n => -δ n) atTop (𝓝 0) := by simpa using hδ.tendsto.neg
  refine ⟨fun x hx => ?_, fun β hβ => ?_⟩
  · obtain ⟨n, hn⟩ := hsub hx
    have hxn : x = -δ n := hn.symm
    rw [hxn]
    exact Γ₀.neg_mem (hδ.mem n)
  · rcases lt_trichotomy β 0 with hβ0 | hβ0 | hβ0
    · exfalso
      have h1 := (hβ.mono hsub).of_inter_Iio (show β < β / 2 by linarith)
      refine not_isLeftAcc_of_finite
        ((finite_range_inter_Iic hlim (show 0 < -(β / 2) by linarith)).subset ?_) β h1
      refine inter_subset_inter_right _ fun x hx => ?_
      simp only [mem_Iio, mem_Iic] at hx ⊢
      linarith
    · rw [hβ0]
      exact Γ₀.zero_mem
    · exfalso
      obtain ⟨x, hx, hx1, -⟩ := hβ β hβ0
      obtain ⟨n, hn⟩ := hsub hx
      have hxn : x = -δ n := hn.symm
      have := hδ.pos n
      rw [hxn] at hx1
      linarith

/-- There is `α > r` with `zα ∉ Γ₀` for every integer `z ≠ 0`, since `Γ₀` is countable and `ℝ` is not. -/
theorem exists_zmul_not_mem [Countable Γ₀] {g : ℝ} (hg : g ∈ Γ₀) (hg0 : 0 < g) (r : ℝ) :
    ∃ α : ℝ, r < α ∧ ∀ z : ℤ, z ≠ 0 → (z : ℝ) * α ∉ Γ₀ := by
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ ∉ range fun q : ℤ × Γ₀ => (q.2 : ℝ) / q.1 := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real ((countable_range _).mono fun x _ => h x)
  obtain ⟨N, hN⟩ := exists_nat_gt ((r - α₀) / g)
  rw [div_lt_iff₀ hg0] at hN
  refine ⟨α₀ + N * g, by linarith, fun z hz hmem => hα₀ ⟨(z, ⟨(z : ℝ) * α₀, ?_⟩), ?_⟩⟩
  · have h1 : (z : ℝ) * ((N : ℝ) * g) ∈ Γ₀ := by
      have := Γ₀.zsmul_mem (Γ₀.nsmul_mem hg N) z
      rwa [zsmul_eq_mul, nsmul_eq_mul] at this
    have := Γ₀.sub_mem hmem h1
    rwa [mul_add, add_sub_cancel_right] at this
  · have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.2 hz
    simp only
    field_simp

/-- **A transcendental tail.** In characteristic `p`, let `α` be such that `zα ∉ Γ₀` for every integer `z ≠ 0`, and let `eₙ < 0` increase strictly to `0` with `eₙ + α ∈ Γ₀`. Then `u^α · ∑ₙ u^{eₙ} = ∑ₙ u^{eₙ + α}` is transcendental over every field `K` whose elements have good support. -/
theorem transcendental_single_mul_seqSeries (p : ℕ) [Fact p.Prime] [CharP k p] {K : Type*}
    [Field K] [Algebra K (HahnSeries ℝ k)] (hK : ∀ b : K, IsGood Γ₀ (algebraMap K (HahnSeries ℝ k) b).support) {α : ℝ}
    (hα : ∀ z : ℤ, z ≠ 0 → (z : ℝ) * α ∉ Γ₀) {e : ℕ → ℝ} (he : StrictMono e)
    (hneg : ∀ n, e n < 0) (hlim : Tendsto e atTop (𝓝 0)) (heΓ : ∀ n, e n + α ∈ Γ₀) :
    Transcendental K (single α (1 : k) * seqSeries e he fun _ => 1) := by
  intro halg
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  set Y' : HahnSeries ℝ k := seqSeries e he fun _ => 1 with hY'
  obtain ⟨s, b, hsum, j₁, hj₁, hb⟩ := exists_frobenius_relation p halg
  set bb : ℕ → HahnSeries ℝ k := fun j => algebraMap K (HahnSeries ℝ k) (b j) with hbb
  have hb1 : bb j₁ ≠ 0 := (map_ne_zero _).2 hb
  set g₀ := (bb j₁).order with hg₀_def
  have hg₀ : g₀ ∈ Γ₀ := (hK (b j₁)).1 (order_mem_support hb1)
  have hx : ∀ j, (single α (1 : k) * Y') ^ p ^ j = single ((p : ℝ) ^ j * α) 1 * Y' ^ p ^ j := by
    intro j
    rw [mul_pow, single_pow, one_pow, nsmul_eq_mul, Nat.cast_pow]
  have hsum' : ∑ j ∈ s, (bb j * single ((p : ℝ) ^ j * α) 1) * Y' ^ p ^ j = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx, mul_assoc]
  have hdiv : ∀ n, ∃ J : ℕ, ∀ D m, e n = (p : ℝ) ^ D * e m → D < J := fun n =>
    ⟨1, fun D m h => by
      by_contra hD
      push Not at hD
      apply hα ((p : ℤ) ^ D - 1) (sub_ne_zero.2 (ne_of_gt (one_lt_pow₀ hp1 (by omega))))
      have hmem : (p : ℝ) ^ D * (e m + α) - (e n + α) ∈ Γ₀ :=
        Γ₀.sub_mem (nsmul_pow_mem (heΓ m) p D) (heΓ n)
      convert hmem using 1
      push_cast
      linear_combination h⟩
  refine false_of_sum_eq_zero hp.one_lt.le hneg hlim hdiv
    (B := fun j => bb j * single ((p : ℝ) ^ j * α) 1) (X := fun j => Y' ^ p ^ j)
    (fun j => support_seqSeries_pow_pow he hneg hlim _ j)
    (fun j n => by
      rw [coeff_seqSeries_pow_pow he hneg hlim]
      exact pow_ne_zero _ one_ne_zero)
    hsum' hj₁ (G := g₀ + (p : ℝ) ^ j₁ * α) ?_ fun j _ => ⟨fun h => ?_, fun v hv h => ?_⟩
  · rw [coeff_mul_single_add, mul_one]
    exact order_mem_support hb1
  · have h' := isLeftAcc_of_mul_single h
    by_cases hj : j = j₁
    · subst hj
      rw [show g₀ + (p : ℝ) ^ j * α - (p : ℝ) ^ j * α = g₀ by ring] at h'
      exact not_isLeftAcc_order _ h'
    · have hm := (hK (b j)).2 _ h'
      have hne : (p : ℤ) ^ j₁ - (p : ℤ) ^ j ≠ 0 := by
        intro h0
        have h1 : (p : ℤ) ^ j₁ = (p : ℤ) ^ j := sub_eq_zero.1 h0
        have h2 : p ^ j₁ = p ^ j := by exact_mod_cast h1
        exact hj (Nat.pow_right_injective hp.two_le h2).symm
      apply hα _ hne
      have := Γ₀.sub_mem hm hg₀
      convert this using 1
      push_cast
      ring
  · obtain ⟨m, hm⟩ := support_seqSeries_pow_pow he hneg hlim _ j hv
    have hvm : v = (p : ℝ) ^ j * e m := hm.symm
    subst hvm
    have h' := isLeftAcc_of_mul_single h
    have hm' := (hK (b j)).2 _ h'
    apply hα ((p : ℤ) ^ j₁) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
    have := Γ₀.add_mem (Γ₀.sub_mem hm' hg₀) (nsmul_pow_mem (heΓ m) p j)
    convert this using 1
    push_cast
    ring

/-- **Transcendental tails for every field of characteristic `p`.** Let `k` have characteristic `p`, let `Γ₀` be countable with positive elements arbitrarily close to `0`, and let `Y` have a good support. Then `ExistsTranscendentalTail Γ₀ Y` holds: for every `r` the series `∑ₙ u^{tₙ}`, with `tₙ ∈ Γ₀` increasing to a point `α > r + 1` with `zα ∉ Γ₀` for every integer `z ≠ 0`, is transcendental over `K₀(Y)`. -/
theorem existsTranscendentalTail_of_mem_goodSub (p : ℕ) [Fact p.Prime] [CharP k p] [Countable Γ₀]
    (hΓ : ∀ ε > 0, ∃ g ∈ Γ₀, g ∈ Ioo 0 ε) {Y : HahnSeries ℝ k} (hY : Y ∈ goodSub k Γ₀) :
    ExistsTranscendentalTail Γ₀ Y := by
  intro r
  obtain ⟨g, hg, hg0, -⟩ := hΓ 1 one_pos
  obtain ⟨α, hαr, hα⟩ := exists_zmul_not_mem hg hg0 (r + 1)
  have hdense : Dense (Γ₀ : Set ℝ) := AddSubgroup.dense_of_not_isolated_zero Γ₀ hΓ
  obtain ⟨t, ht, htmem, htlim⟩ :=
    hdense.exists_seq_strictMono_tendsto_of_lt (show α - 1 < α by linarith)
  have he : StrictMono fun n => t n - α := fun _ _ h => sub_lt_sub_right (ht h) α
  have hneg : ∀ n, t n - α < 0 := fun n => sub_neg.2 (htmem n).1.2
  have hlim : Tendsto (fun n => t n - α) atTop (𝓝 0) := by simpa using htlim.sub_const α
  have heΓ : ∀ n, t n - α + α ∈ Γ₀ := fun n => by
    rw [sub_add_cancel]
    exact (htmem n).2
  have hxs := support_single_mul_seqSeries_subset (k := k) he (fun _ => 1) α
  refine ⟨single α (1 : k) * seqSeries _ he fun _ => 1, mem_HD.2 fun x hx => ?_, ?_,
    transcendental_single_mul_seqSeries p (K := baseIF Γ₀ Y)
      (fun b => baseField_le_goodSub hY b.2) hα he hneg hlim heΓ⟩
  · obtain ⟨n, hn⟩ := hxs hx
    have hxn : x = t n - α + α := hn.symm
    rw [hxn]
    exact heΓ n
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (show r < t 0 by linarith [(htmem 0).1.1]))
      (le_orderTop_iff_forall.2 fun j hj => ?_)
    by_contra hj0
    obtain ⟨n, hn⟩ := hxs hj0
    have hjn : j = t n - α + α := hn.symm
    have hj' : j < t 0 := by exact_mod_cast hj
    have := ht.monotone (Nat.zero_le n)
    rw [hjn] at hj'
    linarith

theorem isolated_zero_of_isExponentSeq {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ) :
    ∀ ε > 0, ∃ g ∈ Γ₀, g ∈ Ioo 0 ε := fun ε hε => by
  obtain ⟨n, hn⟩ := (hδ.tendsto.eventually (gt_mem_nhds hε)).exists
  exact ⟨δ n, hδ.mem n, hδ.pos n, hn⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℕ → ℝ} {ι : Type*} [Finite ι]

theorem countable_of_basis (bΓ : Basis ι ℤ Γ₀) : Countable Γ₀ := by
  have := Fintype.ofFinite ι
  exact Countable.of_equiv _ bΓ.equivFun.toEquiv.symm

/-- **Item 4 for every field of characteristic `p`.** Let `k` have characteristic `p`, let `Γ₀` have a finite basis over `ℤ`, and let `(δₙ)` be an exponent sequence in `Γ₀`. Then `ExistsTranscendentalTail Γ₀ Y` holds for `Y = ∑ₙ aₙ^p u^{-δₙ}`. -/
theorem existsTranscendentalTail_ySeries (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ)
    (a : ℕ → k) : ExistsTranscendentalTail Γ₀ (ySeries p hδ a) := by
  have := countable_of_basis bΓ
  exact existsTranscendentalTail_of_mem_goodSub p (isolated_zero_of_isExponentSeq hδ)
    (ySeries_mem_goodSub hδ a)

/-- **Corollary 9.37.17 in characteristic `p`, with no open hypothesis.** Let `k` have characteristic `p`, let `Γ₀` have a finite basis, let `(δₙ)` be an exponent sequence in `pΓ₀` with `R = {0}`, and let every `aₙ` be nonzero. Then regime (A) for `B = K₀(Y)` has a member. -/
theorem exists_isRegimeAMember_ySeries (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ)
    (hR : RecurringEqZero Γ₀ p δ) (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) :
    ∃ z, IsRegimeAMember Γ₀ (baseIF Γ₀ (ySeries p hδ a)) z :=
  exists_isRegimeAMember bΓ hδ hR hpΓ ha (existsTranscendentalTail_ySeries bΓ hδ a)

end Tails

end Singularity.T5FrobeniusTranscendence
