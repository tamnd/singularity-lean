/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelExpansion

/-!
# The dictionary step along a key link

Part of item LC4b-ii of the proof of Statement C. Let `P → Q` be a key link of `x` over `L` with `P`, `Q` monic over `L`, and `C'` a monomial chart of `L(x)` whose coordinate `y_{j₀}` is `P(x) / m` for a monomial `m`. When the digits of `Q` along `P` are adapted to `C'` and every element of the ring of `C'` times a monomial is approximated by a polynomial of degree below `deg P` at `x` (`HasResidueBound`), the value `Q(x)` divided by a monomial `m'` is `h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y_{j₀}^t`, with `ϖ = y_{j₀}^N / z^ν` for the least relation `N`, `ν` of `y_{j₀}` and `h` a residue polynomial of `ϖ` (`IsLevelExpansion`).

## Main results

* `Charts.HasResidueBound`: every `f M` with `f` in the ring of `C'` and `M` a nonzero monomial is approximated, below `|M|`, by `F(x)` with `F` over `L` of degree below `d`.
* `Charts.IsLevelExpansion`: the data of a level expansion `v / m' = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y_{j₀}^t`.
* `Charts.IsKeyLink.absVal_coeff_lt_one`: minimality of the dominant part along a key link.
* `Charts.IsKeyLink.exists_isLevelExpansion`: the level expansion of `Q(x)`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **Residue bound.** Every `f M`, with `f` in the ring of `C'` and `M` a nonzero monomial of `C'`, is `F(x)` up to an error below `|M|`, for some `F` with coefficients in `L` and degree below `d`. -/
def HasResidueBound (L : IntermediateField k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ)
    (C' : Chart k κ) (d : ℕ) : Prop :=
  ∀ f ∈ C'.ring, ∀ M, IsMonomial C' M → M ≠ 0 → ∃ F : Polynomial (HahnSeries ℝ κ),
    (∀ j, F.coeff j ∈ L) ∧ F.natDegree < d ∧ absVal (f * M - F.eval x) < absVal M

/-- **A level expansion** of `v` in the chart `C'` at the coordinate `y_{j₀}`: `N ≥ 1` and `ν` with `gcd(N, ν) = 1` make `ϖ = y_{j₀}^N / z^ν` a unit, `h` is a residue polynomial of `ϖ`, `m'` is a nonzero monomial, and `v / m' = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y_{j₀}^t` with each `e_t` a unit of the ring and each term of absolute value below `1`. -/
structure IsLevelExpansion (C' : Chart k κ) (j₀ : Fin C'.c) (v : HahnSeries ℝ κ) (N : ℕ)
    (ν : Fin C'.r → ℤ) (h : Polynomial (HahnSeries ℝ κ)) (m' : HahnSeries ℝ κ) (T : Finset ℕ)
    (e : ℕ → HahnSeries ℝ κ) (α : ℕ → Fin C'.r → ℤ) : Prop where
  N_pos : 0 < N
  gcd : ∀ d : ℤ, d ∣ (N : ℤ) → (∀ i, d ∣ ν i) → IsUnit d
  absVal_eq_one : absVal (exchangeUnit C' (C'.y j₀) N ν) = 1
  minpoly : IsResidueMinpoly C' (exchangeUnit C' (C'.y j₀) N ν) h
  monomial : IsMonomial C' m' ∧ m' ≠ 0
  rem : ∀ t ∈ T, IsUnitIn C'.ring (e t) ∧ absVal (e t * zMonomial C' (α t) * C'.y j₀ ^ t) < 1
  eq : v / m' = h.eval (exchangeUnit C' (C'.y j₀) N ν) +
    ∑ t ∈ T, e t * zMonomial C' (α t) * C'.y j₀ ^ t

namespace IsKeyLink

variable {x : HahnSeries ℝ κ} {P Q : Polynomial (HahnSeries ℝ κ)}

/-- **Minimality along a key link.** Let `P → Q` be a key link with `P` monic over `L` of positive degree, `C'` a monomial chart with the residue bound for `deg P`, `W` a nonzero monomial of `C'` and `ϖ W = P(x)^N` with `|ϖ| = 1`. If `deg Q = M N deg P`, a polynomial `q` over the ring of `C'` of degree below `M` with `|q(ϖ)| < 1` has all coefficients of absolute value below `1`.

Proof: the residue bound gives `G_s` over `L` of degree below `deg P` with `|q_s W^{M - s} - G_s(x)| < |W|^{M - s}`. Then `F = Σ_{s < M} G_s P^{s N}` has degree below `deg Q`, digits `G_s` at `s N`, and `|F(x) - W^M q(ϖ)| < |W|^M`, so `|F(x)| < |W|^M`. If `|q_j| = 1`, dominance for `F` gives `|F(x)| ≥ |G_j(x)| |P(x)|^{j N} = |W|^M`. -/
theorem absVal_coeff_lt_one (hl : IsKeyLink L x P Q) (hP : P.Monic) (hP0 : 0 < P.natDegree)
    (hPL : ∀ j, P.coeff j ∈ L) {L' : IntermediateField k (HahnSeries ℝ κ)} {C' : Chart k κ}
    (hC' : IsMonomialChart L' C') (hres : HasResidueBound L x C' P.natDegree)
    {W ϖ : HahnSeries ℝ κ} (hW : IsMonomial C' W) (hW0 : W ≠ 0) {N M : ℕ} (hN : 0 < N)
    (hQM : Q.natDegree = M * N * P.natDegree) (hϖ : ϖ * W = P.eval x ^ N)
    (h1 : absVal ϖ = 1) {q : Polynomial (HahnSeries ℝ κ)} (hq : ∀ i, q.coeff i ∈ C'.ring)
    (hqM : q.natDegree < M) (hq1 : absVal (q.eval ϖ) < 1) (j : ℕ) : absVal (q.coeff j) < 1 := by
  rcases le_or_gt M j with hj | hj
  · rw [coeff_eq_zero_of_natDegree_lt (hqM.trans_le hj), map_zero]
    exact zero_lt_one
  have hz := hC'.z_ne_zero
  have hWabs : absVal (P.eval x) ^ N = absVal W := by rw [← map_pow, ← hϖ, map_mul, h1, one_mul]
  have hWpos : 0 < absVal W := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hW0)
  have hPx : 0 < absVal (P.eval x) :=
    pos_iff_ne_zero.2 fun h => hWpos.ne' (by rw [← hWabs, h, zero_pow hN.ne'])
  have hG : ∀ s, ∃ G : Polynomial (HahnSeries ℝ κ), (∀ i, G.coeff i ∈ L) ∧
      G.natDegree < P.natDegree ∧
      absVal (q.coeff s * W ^ (M - s) - G.eval x) < absVal W ^ (M - s) := fun s => by
    obtain ⟨G, hGL, hGd, hGlt⟩ :=
      hres _ (hq s) _ (isMonomial_pow hz hW (M - s)) (pow_ne_zero _ hW0)
    rw [map_pow] at hGlt
    exact ⟨G, hGL, hGd, hGlt⟩
  choose G hGL hGd hGlt using hG
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Polynomial (HahnSeries ℝ κ),
      d = fun t => if N ∣ t then G (t / N) else 0 := ⟨_, rfl⟩
  have hdlt : ∀ t, (d t).natDegree < P.natDegree := fun t => by
    simp only [hd]
    split_ifs
    · exact hGd _
    · rw [Polynomial.natDegree_zero]
      exact hP0
  have hdL : ∀ t i, (d t).coeff i ∈ L := fun t i => by
    simp only [hd]
    split_ifs
    · exact hGL _ i
    · rw [coeff_zero]
      exact zero_mem _
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ t ∈ Finset.range (M * N), d t * P ^ t := ⟨_, rfl⟩
  have hFL : ∀ i, F.coeff i ∈ L := coeff_mem_of_lifts_algebraMap (by
    rw [hF]
    exact sum_mem fun t _ => mul_mem (lifts_algebraMap_of_coeff_mem (hdL t))
      (pow_mem (lifts_algebraMap_of_coeff_mem hPL) t))
  have hFdeg : F.natDegree < Q.natDegree := by
    have hpos : 0 < M * N * P.natDegree := Nat.mul_pos (Nat.mul_pos (by omega) hN) hP0
    rw [hF, hQM]
    refine (natDegree_sum_le_of_forall_le _ _ (n := M * N * P.natDegree - 1)
      fun t ht => ?_).trans_lt (by omega)
    refine natDegree_mul_le.trans ?_
    rw [hP.natDegree_pow]
    have h2 : (t + 1) * P.natDegree ≤ M * N * P.natDegree :=
      Nat.mul_le_mul_right _ (Finset.mem_range.1 ht)
    rw [add_one_mul] at h2
    have h3 := hdlt t
    omega
  have hjN : j * N < M * N := by nlinarith
  have hdig : qAdicDigit P F (j * N) = G j := by
    rw [hF, qAdicDigit_sum_mul_pow hP fun t _ => degree_lt_degree (hdlt t)]
    simp only [hjN, hd, dvd_mul_left, Nat.mul_div_cancel _ hN, ↓reduceIte]
  have hFeval : F.eval x = ∑ s ∈ Finset.range M, (G s).eval x * P.eval x ^ (s * N) := by
    have ht : ∀ t, (d t * P ^ t).eval x =
        if N ∣ t then (G (t / N)).eval x * P.eval x ^ (t / N * N) else 0 := fun t => by
      simp only [hd]
      split_ifs with h
      · rw [eval_mul, eval_pow, Nat.div_mul_cancel h]
      · rw [zero_mul, eval_zero]
    rw [hF, eval_finsetSum, Finset.sum_congr rfl fun t _ => ht t,
      sum_range_mul_ite_dvd hN M fun s => (G s).eval x * P.eval x ^ (s * N)]
  have hqeval : W ^ M * q.eval ϖ =
      ∑ s ∈ Finset.range M, q.coeff s * W ^ (M - s) * P.eval x ^ (s * N) := by
    rw [eval_eq_sum_range' hqM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mul_comm s N, pow_mul, ← hϖ, ← pow_sub_mul_pow W (Finset.mem_range.1 hs).le]
    ring
  have hterm : ∀ s < M, absVal W ^ (M - s) * absVal (P.eval x) ^ (s * N) = absVal W ^ M :=
    fun s hs => by rw [mul_comm s N, pow_mul, hWabs, ← pow_add, Nat.sub_add_cancel hs.le]
  have hdiff : absVal (F.eval x - W ^ M * q.eval ϖ) < absVal W ^ M := by
    rw [hFeval, hqeval, ← Finset.sum_sub_distrib]
    refine absVal.map_sum_lt (pow_ne_zero _ hWpos.ne') fun s hs => ?_
    rw [← sub_mul, map_mul, map_pow, absVal.map_sub_swap, ← hterm s (Finset.mem_range.1 hs)]
    exact mul_lt_mul_of_pos_right (hGlt s) (pow_pos hPx _)
  have hsmall : absVal (W ^ M * q.eval ϖ) < absVal W ^ M := by
    rw [map_mul, map_pow]
    exact mul_lt_of_lt_one_right (pow_pos hWpos M) hq1
  have hFlt : absVal (F.eval x) < absVal W ^ M := by
    rw [← sub_add_cancel (F.eval x) (W ^ M * q.eval ϖ)]
    exact absVal.map_add_lt hdiff hsmall
  refine lt_of_le_of_ne (absVal_le_one_of_mem_localRing hC'.model.2.2.2 (hq j)) fun hqj => ?_
  have hqW : absVal (q.coeff j * W ^ (M - j)) = absVal W ^ (M - j) := by
    rw [map_mul, hqj, one_mul, map_pow]
  have hGj : absVal ((G j).eval x) = absVal W ^ (M - j) := by
    rw [← hqW]
    exact absVal.map_eq_of_sub_lt (by rw [absVal.map_sub_swap, hqW]; exact hGlt j)
  have hle := absVal_digit_mul_le_qAdicAbs (x := x) hP hP0 F (j * N)
  rw [hdig, hGj, ← hl.absVal_eval_eq F hFL hFdeg, hterm j hj] at hle
  exact lt_irrefl _ (hle.trans_lt hFlt)

/-- **The dictionary step along a key link.** Let `P → Q` be a key link of `x` over `L` with `P`, `Q` monic over `L` and `deg P ≥ 1`, and `C'` a monomial chart of `L(x)` with `y_{j₀} = P(x) / m` for a nonzero monomial `m`. Suppose the nonzero digits of `Q` along `P` evaluate to adapted monomials of `C'`, and `C'` has the residue bound for `deg P`. Then `Q(x)` has a level expansion: `Q(x) / m' = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y_{j₀}^t` with `ϖ = y_{j₀}^N / z^ν`, `h` a residue polynomial of `ϖ`, each `e_t` a unit and each term of absolute value below `1`. The degrees match: `N deg h deg P = deg Q`.

Proof: `N`, `ν` is the least relation of `y_{j₀}`. Expand `Q = Σ_{t ≤ D} a_t P^t` with `D = deg Q / deg P`, so that `Q(x) = Σ_{t ≤ D} c_t y_{j₀}^t` with `c_t = a_t(x) m^t`. The dominant `t` are multiples of `N` because of `hdig`: the digits are adapted to `C'`, so each `c_t` is a monomial and its value lies in the `z`-span, and a dominant `t` then gives a relation `|y_{j₀}|^{D - t} = |z^β|`, which is a multiple of the least relation. Both `t = 0` and `t = D` are dominant (`IsKeyLink.absVal_digit_zero_eq`, `IsKeyLink.absVal_pow_eq`, with `a_D = 1`), and `|Q(x)|` is below the truncated value. So `IsMonomialChart.exists_div_eq_eval_add` applies, with its minimality hypothesis from `IsKeyLink.absVal_coeff_lt_one` for `W = m^N z^ν`. -/
theorem exists_isLevelExpansion (hl : IsKeyLink L x P Q) (hP : P.Monic) (hP0 : 0 < P.natDegree)
    (hQm : Q.Monic) (hPL : ∀ j, P.coeff j ∈ L) (hQL : ∀ j, Q.coeff j ∈ L) {C' : Chart k κ}
    (hC' : IsMonomialChart (adjoinTuple L ![x]) C') (j₀ : Fin C'.c) {m : HahnSeries ℝ κ}
    (hm : IsMonomial C' m) (hm0 : m ≠ 0) (hy : C'.y j₀ = P.eval x / m)
    (hdig : ∀ t, (qAdicDigit P Q t).eval x ≠ 0 → IsAdapted C' ((qAdicDigit P Q t).eval x))
    (hres : HasResidueBound L x C' P.natDegree) :
    ∃ (N : ℕ) (ν : Fin C'.r → ℤ) (h : Polynomial (HahnSeries ℝ κ)) (m' : HahnSeries ℝ κ)
      (T : Finset ℕ) (e : ℕ → HahnSeries ℝ κ) (α : ℕ → Fin C'.r → ℤ),
      IsLevelExpansion C' j₀ (Q.eval x) N ν h m' T e α ∧
        N * h.natDegree * P.natDegree = Q.natDegree := by
  have hz := hC'.z_ne_zero
  have hdig0 := hl.absVal_digit_zero_eq hP hP0 hQm hPL hQL
  have hpow := hl.absVal_pow_eq hP hP0 hQm hPL hQL
  obtain ⟨D, hD⟩ := hl.natDegree_dvd
  have hDA : D * P.natDegree = Q.natDegree := by rw [hD, mul_comm]
  rw [show Q.natDegree / P.natDegree = D by rw [hD, Nat.mul_div_cancel_left _ hP0]] at hpow
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => by
    have := hl.natDegree_pos hP hP0 hQm
    rw [← hDA, h, zero_mul] at this
    exact lt_irrefl _ this
  have hμ : 0 < qAdicAbs x P Q := lt_of_le_of_lt zero_le hl.absVal_eval_lt
  have hx0 : P.eval x ≠ 0 := fun h => by
    rw [h, map_zero, zero_pow hD0.ne'] at hpow
    exact hμ.ne' hpow.symm
  have hy0 : C'.y j₀ ≠ 0 := by
    rw [hy]
    exact div_ne_zero hx0 hm0
  have hAy : P.eval x = C'.y j₀ * m := by rw [hy, div_mul_cancel₀ _ hm0]
  obtain ⟨N, ν, hN, hgcd, h1, hmin⟩ := hC'.exists_exchangeRelation le_rfl rfl
    (hC'.model.localRing_subset (hC'.y_mem j₀)) hy0
  obtain ⟨c, hc⟩ : ∃ c : ℕ → HahnSeries ℝ κ, c = fun t => (qAdicDigit P Q t).eval x * m ^ t :=
    ⟨_, rfl⟩
  have hcy : ∀ t, c t * C'.y j₀ ^ t = (qAdicDigit P Q t).eval x * P.eval x ^ t := fun t => by
    simp only [hc]
    rw [hAy, mul_pow]
    ring
  have hcabs : ∀ t, absVal (c t) * absVal (C'.y j₀) ^ t =
      absVal ((qAdicDigit P Q t).eval x) * absVal (P.eval x) ^ t := fun t => by
    simpa only [map_mul, map_pow] using congrArg absVal (hcy t)
  have heval : ∑ t ∈ Finset.range (D + 1), c t * C'.y j₀ ^ t = Q.eval x := by
    have h := sum_qAdicDigit_add hP Q (D + 1)
    have hdiv0 : Q /ₘ P ^ (D + 1) = 0 := (divByMonic_eq_zero_iff (hP.pow _)).2
      (degree_lt_degree (by rw [hP.natDegree_pow, ← hDA]; nlinarith))
    rw [hdiv0, mul_zero, add_zero] at h
    conv_rhs => rw [h, eval_finsetSum]
    exact Finset.sum_congr rfl fun t _ => by rw [hcy, eval_mul, eval_pow]
  have hcD : c D = m ^ D := by
    simp only [hc, qAdicDigit_eq_one hP hP0 hQm hDA, eval_one, one_mul]
  have hzm : ∀ β, IsMonomial C' (zMonomial C' β) := fun β => ⟨1, isUnitIn_one, β, (one_mul _).symm⟩
  have hcm : ∀ t ≤ D, c t ≠ 0 → IsMonomial C' (c t) := fun t _ ht => by
    simp only [hc] at ht ⊢
    exact isMonomial_mul hz (hdig t (left_ne_zero_of_mul ht)).1 (isMonomial_pow hz hm t)
  have hW : IsMonomial C' (m ^ N * zMonomial C' ν) :=
    isMonomial_mul hz (isMonomial_pow hz hm N) (hzm ν)
  have hW0 : m ^ N * zMonomial C' ν ≠ 0 := mul_ne_zero (pow_ne_zero _ hm0) (zMonomial_ne_zero hz ν)
  have hϖ : exchangeUnit C' (C'.y j₀) N ν * (m ^ N * zMonomial C' ν) = P.eval x ^ N := by
    rw [exchangeUnit, hAy, mul_pow, div_mul_eq_mul_div, div_eq_iff (zMonomial_ne_zero hz ν)]
    ring
  obtain ⟨M, h, T, e, α, hh, hT, heq, hDM, hhM⟩ :=
    hC'.exists_div_eq_eval_add hy0 hN h1 hmin hcm
    (fun t _ => (hcabs t).trans_le (absVal_digit_mul_le_qAdicAbs hP hP0 Q t))
    (by simpa [hc] using hdig0)
    (by rw [hcabs, qAdicDigit_eq_one hP hP0 hQm hDA, eval_one, map_one, one_mul, hpow])
    (by rw [heval]; exact hl.absVal_eval_lt)
    fun M hM q hq hqM hq1 i => hl.absVal_coeff_lt_one hP hP0 hPL hC' hres hW hW0 hN
      (by rw [← hDA, hM]) hϖ h1 hq hqM hq1 i
  rw [heval, hcD] at heq
  exact ⟨N, ν, h, m ^ D * zMonomial C' ((M : ℤ) • ν), T, e, α, ⟨hN, hgcd, h1, hh,
    ⟨isMonomial_mul hz (isMonomial_pow hz hm D) (hzm _),
      mul_ne_zero (pow_ne_zero _ hm0) (zMonomial_ne_zero hz _)⟩, hT, heq⟩,
    by rw [hhM, ← hDA, hDM, Nat.mul_comm N M]⟩

end IsKeyLink

end Singularity.Charts
