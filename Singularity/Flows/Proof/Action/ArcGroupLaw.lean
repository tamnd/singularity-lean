/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ArcFlow
import Singularity.Flows.Proof.Reduction

/-!
# Almost additivity of a flow near an arc from the group law

This file is part 3 of item F38 of the plan for Statement F (issue #1434). Let `φ : K → P[[X]]`
be a convergent arc of radius `Λ` over an isometric embedding `η : K → P`, and let
`θ : K → K[[X]]` be a flow near `φ` (`Singularity.Arc.IsFlowNearArc`): there is `δ < 1` with
`|η(θ_m(g)) - φ_m(g)| Λ^m ≤ δ |g|`. If the arc has the group law at a generic pair `(b, b'')`
with an isometry `σ` (`Singularity.Arc.HasGroupLawAtGenericPair`), then `θ` is almost additive:
there is `c₀ < 1` with

  `|θ_m(θ_l(g)) - binom(m + l, l) θ_(m + l)(g)| Λ^(m + l) ≤ c₀ |g|`.

Together with part 2 this gives a separating flow for every arc with coefficients near `η(K)`
that is non-null and has the group law at a generic pair
(`Singularity.Arc.hasSeparatingFlow_of_arc`).

## The proof

Fix `g ≠ 0` and write `T_l = θ_l(g)`. Let `y` be the value of `φ(g)` at `b + b''` and `y''` its
value at `σ⁻¹(b'')`, so that `|σ(y'') - y| ≤ c |y| ≤ c |g|`. For a large `N` consider the sum

  `S_N = ∑_{m, l < N} η(θ_m(T_l) - [m + l < N] binom(m + l, l) T_(m + l)) b^m b''^l`.

By the binomial theorem the second part of `S_N` is `∑_{n < N} η(T_n) (b + b'')^n`, which is
within `δ |g|` of a partial sum of `φ(g)` at `b + b''`, hence near `y`. The first part is
`∑_{l < N} (∑_{m < N} η(θ_m(T_l)) b^m) b''^l`. Its inner sums are within `δ |T_l| Λ^(-l)` of the
partial sums of `φ(T_l)` at `b`, which tend to `σ(η(T_l))` uniformly in `l`, since the terms
`|T_l| Λ^l` tend to `0`. Then `∑_{l < N} σ(η(T_l)) b''^l` is within `δ |g|` of the image under `σ`
of a partial sum of `φ(g)` at `σ⁻¹(b'')`, hence near `σ(y'')`. So `|S_N|` is at most
`max(δ, c, 1/2) |g|` for `N` large, and the general position of `(b, b'')` bounds each of its
terms by `|S_N|`.

## Main results

* `Singularity.Arc.IsFlowNearArc.almostAdditive`: a flow near a convergent arc with the group law
  at a generic pair is almost additive.
* `Singularity.Arc.hasSeparatingFlow_of_arc`: a convergent, non-null arc with the group law at a
  generic pair and coefficients near `η(K)` gives a separating flow of `(K, v)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Filter Topology

namespace Singularity

namespace Arc

open Polydisc

section Series

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A value of a series in one variable at a point is a limit of its partial sums. -/
theorem HasValueAtPoint.isSeriesLimit {f : PowerSeries P} {t y : P}
    (h : HasValueAtPoint w f t y) : IsSeriesLimit w f t y := by
  classical
  intro ε hε
  obtain ⟨S, hS⟩ := h ε hε
  refine ⟨S.sup (fun u => u ()) + 1, fun M hM => ?_⟩
  have hT : S ⊆ (Finset.range M).image (Finsupp.single ()) := by
    intro u hu
    rw [Finset.mem_image]
    exact ⟨u (), Finset.mem_range.2 (lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun u : Unit →₀ ℕ => u ()) hu)) hM),
      (Finsupp.unique_single u).symm⟩
  have := hS _ hT
  simp_rw [mvCoeff_mul_prod_eq] at this
  rw [Finset.sum_image fun a _ b _ hab => Finsupp.single_injective () hab] at this
  simpa only [Finsupp.single_eq_same, partialSum] using this

/-- A limit of a series differs from its partial sum of length `M` by at most a bound of the
later terms. -/
theorem IsSeriesLimit.valuation_sub_partialSum_le {f : PowerSeries P} {t y : P}
    (h : IsSeriesLimit w f t y) {M : ℕ} {B : ℝ≥0}
    (hB : ∀ n, M ≤ n → w (coeff n f) * w t ^ n ≤ B) : w (y - partialSum f t M) ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨M₀, hM₀⟩ := h _ (zero_le.trans_lt hlt)
  have e : y - partialSum f t M = (y - partialSum f t (max M M₀)) +
      (partialSum f t (max M M₀) - partialSum f t M) := by ring
  have := w.map_add_lt (hM₀ (max M M₀) (le_max_right M M₀))
    ((valuation_partialSum_sub_le (le_max_left M M₀) hB).trans_lt hlt)
  rw [← e] at this
  exact lt_irrefl _ this

end Series

/-- The binomial theorem for a truncated series: `∑_{n < N} a_n (x + z)^n` is the sum over
`m, l < N` with `m + l < N` of `binom(m + l, l) a_(m + l) x^m z^l`. -/
theorem sum_range_mul_add_pow {R : Type*} [CommSemiring R] (a : ℕ → R) (x z : R) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n * (x + z) ^ n =
      ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N,
        (if m + l < N then ((m + l).choose l : R) * a (m + l) else 0) * x ^ m * z ^ l := by
  classical
  simp_rw [(Commute.all x z).add_pow', Finset.mul_sum, ite_mul, zero_mul]
  rw [Finset.sum_sigma' (Finset.range N) fun n => Finset.HasAntidiagonal.antidiagonal n,
    ← Finset.sum_product' (Finset.range N) (Finset.range N), ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => x.2) (fun x => ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact Finset.mem_sigma.2
      ⟨Finset.mem_range.2 hx.2, Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩
  · rintro ⟨n, i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨-, rfl⟩ := hx
    rfl
  · rintro ⟨i, j⟩ _
    rfl
  · rintro ⟨n, i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨-, rfl⟩ := hx
    simp only [nsmul_eq_mul]
    rw [Nat.choose_symm_add]
    ring

section GroupLaw

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {φ : K →ₐ[k] PowerSeries P}
  {Λ : ℝ≥0} {θ : K →+* PowerSeries K}

namespace IsFlowNearArc

variable (h : IsFlowNearArc v w η φ Λ θ) (hη : ∀ g, w (η g) = v g)
  (hφ : IsConvergentArc w η φ Λ)
include h hη hφ

/-- The terms of a flow near a convergent arc are bounded: `|θ_l(g)| Λ^l ≤ |g|`. -/
theorem valuation_coeff_mul_le (g : K) (l : ℕ) : v (coeff l (θ g)) * Λ ^ l ≤ v g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, h.constantCoeff_eq]
  · exact (h.lt hη hφ hg hl).le

/-- **Almost additivity from the group law.** A flow `θ` near a convergent arc with the group
law at a generic pair is almost additive: there is `c₀ < 1` with
`|θ_m(θ_l(g)) - binom(m + l, l) θ_(m + l)(g)| Λ^(m + l) ≤ c₀ |g|`. -/
theorem almostAdditive (hgl : HasGroupLawAtGenericPair w η φ Λ) :
    ∃ c₀ : ℝ≥0, c₀ < 1 ∧ ∀ (g : K) (l m : ℕ),
      v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) *
        Λ ^ (m + l) ≤ c₀ * v g := by
  classical
  obtain ⟨δ, hδ, hθφ⟩ := h.near
  obtain ⟨b, b'', σ, y, y'', ⟨hbΛ, hb''Λ, hgauss⟩, hσ, hb, hy, hy'', c, hc, hclose⟩ := hgl
  refine ⟨max (max δ c) (1 / 2), max_lt (max_lt hδ hc) (half_lt_self one_pos),
    fun f l₀ m₀ => ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨ε, hε_def⟩ : ∃ ε, ε = max (max δ c) (1 / 2) * v f := ⟨_, rfl⟩
  rw [← hε_def]
  have hε : 0 < ε := by
    rw [hε_def]
    exact mul_pos (lt_max_of_lt_right (half_pos one_pos)) ((Valuation.pos_iff v).2 hf)
  have hδε : δ * v f ≤ ε := by
    rw [hε_def]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) zero_le
  have hcε : c * v f ≤ ε := by
    rw [hε_def]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) zero_le
  have hbb : w (b + b'') ≤ Λ := w.map_add_le hbΛ.le hb''Λ.le
  -- The value of `φ(f)` at `b + b''` is at most `|f|`.
  have hyf : w (y f) ≤ v f := by
    have h1 := (hy f).valuation_sub_coeff_zero_le hbb fun m _ =>
      hφ.valuation_coeff_mul_le hη f m
    rw [hφ.const] at h1
    rw [show y f = (y f - η f) + η f by ring]
    exact w.map_add_le h1 (hη f).le
  -- The tails of the series `φ(T_l)` at `b` are small uniformly in `l`.
  obtain ⟨L, hL⟩ := exists_forall_lt_of_tendsto_zero (h.tendsto hη hφ f) hε
  have hev : ∀ᶠ n in atTop, ∀ l ∈ Finset.range L,
      w (coeff n (φ (coeff l (θ f)))) * Λ ^ n * Λ ^ l < ε := by
    rw [Filter.eventually_all_finset]
    intro l _
    have := (hφ.conv (coeff l (θ f))).mul_const (Λ ^ l)
    rw [zero_mul] at this
    exact (tendsto_order.1 this).2 ε hε
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hev
  have hunif : ∀ l n, N₃ ≤ n → w (coeff n (φ (coeff l (θ f)))) * Λ ^ n * Λ ^ l ≤ ε := by
    intro l n hn
    by_cases hl : l < L
    · exact (hN₃ n hn l (Finset.mem_range.2 hl)).le
    · exact (mul_le_mul_of_nonneg_right (hφ.valuation_coeff_mul_le hη _ n) zero_le).trans
        (hL l (not_lt.1 hl)).le
  obtain ⟨N₁, hN₁⟩ := (hy f).isSeriesLimit ε hε
  obtain ⟨N₂, hN₂⟩ := (hy'' f).isSeriesLimit ε hε
  obtain ⟨N, hN⟩ : ∃ N, N = max (max N₁ N₂) (max N₃ (m₀ + l₀ + 1)) := ⟨_, rfl⟩
  have hN₁N : N₁ ≤ N := by
    rw [hN]
    exact le_max_of_le_left (le_max_left _ _)
  have hN₂N : N₂ ≤ N := by
    rw [hN]
    exact le_max_of_le_left (le_max_right _ _)
  have hN₃N : N₃ ≤ N := by
    rw [hN]
    exact le_max_of_le_right (le_max_left _ _)
  have hmlN : m₀ + l₀ < N := by
    rw [hN]
    exact Nat.lt_of_succ_le (le_max_of_le_right (le_max_right _ _))
  -- The family of the general position bound.
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → K, ∀ m l, a m l = coeff m (θ (coeff l (θ f))) -
      if m + l < N then ((m + l).choose l : K) * coeff (m + l) (θ f) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have hgN : w (η (a m₀ l₀)) * Λ ^ (m₀ + l₀) ≤
      w (∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N, η (a m l) * b ^ m * b'' ^ l) := by
    have := hgauss N (fun m l => a m l) ⟨m₀, by omega⟩ ⟨l₀, by omega⟩
    simpa only [Finset.sum_range, Fin.val_mk] using this
  have ha0 : a m₀ l₀ = coeff m₀ (θ (coeff l₀ (θ f))) -
      ((m₀ + l₀).choose l₀ : K) * coeff (m₀ + l₀) (θ f) := by
    simp only [ha, hmlN, ↓reduceIte]
  rw [← ha0, ← hη (a m₀ l₀)]
  refine hgN.trans ?_
  -- Split the sum into the part of the iterates and the binomial part.
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N,
      η (coeff m (θ (coeff l (θ f)))) * b ^ m * b'' ^ l := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ n ∈ Finset.range N, η (coeff n (θ f)) * (b + b'') ^ n :=
    ⟨_, rfl⟩
  have hsplit : ∑ m ∈ Finset.range N, ∑ l ∈ Finset.range N, η (a m l) * b ^ m * b'' ^ l =
      A - B := by
    rw [hA, hB, sum_range_mul_add_pow (fun n => η (coeff n (θ f))), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ha, map_sub]
    split_ifs
    · rw [map_mul, map_natCast]
      ring
    · rw [map_zero]
      ring
  rw [hsplit]
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ l ∈ Finset.range N, σ (η (coeff l (θ f))) * b'' ^ l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ l ∈ Finset.range N, σ (coeff l (φ f)) * b'' ^ l := ⟨_, rfl⟩
  -- The iterates are near the values of `φ` at `b`, moved by `σ`.
  have h1 : w (A - U) ≤ ε := by
    have e : A - U = ∑ l ∈ Finset.range N,
        ((∑ m ∈ Finset.range N, (η (coeff m (θ (coeff l (θ f)))) -
          coeff m (φ (coeff l (θ f)))) * b ^ m) +
          (partialSum (φ (coeff l (θ f))) b N - σ (η (coeff l (θ f))))) * b'' ^ l := by
      rw [hA, hU]
      conv_lhs => rw [Finset.sum_comm]
      simp only [partialSum, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_mul]
      ring
    rw [e]
    refine w.map_sum_le fun l _ => ?_
    rw [Valuation.map_mul, Valuation.map_pow, hb''Λ]
    have hl1 : w (∑ m ∈ Finset.range N, (η (coeff m (θ (coeff l (θ f)))) -
        coeff m (φ (coeff l (θ f)))) * b ^ m) * Λ ^ l ≤ ε := by
      have hsum : w (∑ m ∈ Finset.range N, (η (coeff m (θ (coeff l (θ f)))) -
          coeff m (φ (coeff l (θ f)))) * b ^ m) ≤ δ * v (coeff l (θ f)) :=
        w.map_sum_le fun m _ => by
          rw [Valuation.map_mul, Valuation.map_pow, hbΛ]
          exact hθφ _ m
      calc _ ≤ δ * v (coeff l (θ f)) * Λ ^ l := mul_le_mul_of_nonneg_right hsum zero_le
        _ = δ * (v (coeff l (θ f)) * Λ ^ l) := mul_assoc _ _ _
        _ ≤ δ * v f := mul_le_mul_of_nonneg_left (h.valuation_coeff_mul_le hη hφ f l) zero_le
        _ ≤ ε := hδε
    have hl2 : w (partialSum (φ (coeff l (θ f))) b N - σ (η (coeff l (θ f)))) * Λ ^ l ≤ ε := by
      have hpos : 0 < Λ ^ l := pow_pos hφ.pos l
      rw [Valuation.map_sub_swap, ← le_div_iff₀ hpos]
      refine (hb (coeff l (θ f))).isSeriesLimit.valuation_sub_partialSum_le fun n hn => ?_
      rw [hbΛ, le_div_iff₀ hpos]
      exact hunif l n (hN₃N.trans hn)
    refine (mul_le_mul_of_nonneg_right (w.map_add _ _) zero_le).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_le hl1 hl2
  -- The values of the flow are near the coefficients of `φ`.
  have h2 : w (U - V) ≤ ε := by
    rw [hU, hV, ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun l _ => ?_
    rw [← sub_mul, ← map_sub σ, Valuation.map_mul, hσ, Valuation.map_pow, hb''Λ]
    exact (hθφ f l).trans hδε
  -- The partial sums of `φ(f)` at `σ⁻¹(b'')`, moved by `σ`, tend to `σ(y'')`.
  have h3 : w (V - σ (y'' f)) ≤ ε := by
    have hVσ : V = σ (partialSum (φ f) (σ.symm b'') N) := by
      simp only [hV, partialSum, map_sum, map_mul, map_pow, AlgEquiv.apply_symm_apply]
    rw [hVσ, ← map_sub σ, hσ, Valuation.map_sub_swap]
    exact (hN₂ N hN₂N).le
  have h4 : w (σ (y'' f) - y f) ≤ ε :=
    (hclose f).trans ((mul_le_mul_of_nonneg_left hyf zero_le).trans hcε)
  have h5 : w (y f - partialSum (φ f) (b + b'') N) ≤ ε := (hN₁ N hN₁N).le
  -- The binomial part is near the partial sums of `φ(f)` at `b + b''`.
  have h6 : w (partialSum (φ f) (b + b'') N - B) ≤ ε := by
    rw [hB, partialSum, ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun n _ => ?_
    rw [← sub_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_sub_swap]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hbb n) zero_le).trans
      ((hθφ f n).trans hδε)
  have e : A - B = (A - U) + (U - V) + (V - σ (y'' f)) + (σ (y'' f) - y f) +
      (y f - partialSum (φ f) (b + b'') N) + (partialSum (φ f) (b + b'') N - B) := by ring
  rw [e]
  exact w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5)
    h6

end IsFlowNearArc

variable [PerfectField k] [Algebra.EssFiniteType k K] [IsAlgClosed P]

/-- **A separating flow from an arc.** Let `K` be finitely generated over a perfect field `k`,
with a valuation `v` that has bounded derivations over `k`, let `η` be an isometric
`k`-embedding of `(K, v)` in an algebraically closed valued field `(P, w)`, and let `φ` be a
convergent, non-null arc of radius `Λ` over `η` with the group law at a generic pair and with
coefficients near `η(K)`. Then `(K, v)` has a separating flow. -/
theorem hasSeparatingFlow_of_arc (p : ℕ) [Fact p.Prime] [CharP K p] [CharP P p]
    (hv : IsThick k v) (hη : ∀ g, w (η g) = v g) (hφ : IsConvergentArc w η φ Λ)
    (hn : IsNonNullArc w η φ Λ) (hgl : HasGroupLawAtGenericPair w η φ Λ)
    (hnear : ArcCoeffsNear w η φ Λ (Set.range η)) : HasSeparatingFlow k v := by
  obtain ⟨θ, hθ, B, hBt, hBs, hBP⟩ := exists_isFlowNearArc p hv hη hφ hnear
  exact ⟨θ, Λ, hθ.isApproximateFlow hη hφ hn (hθ.almostAdditive hη hφ hgl),
    hθ.tendsto hη hφ, B, hBt, hBs, hBP⟩

end GroupLaw

end Arc

end Singularity
