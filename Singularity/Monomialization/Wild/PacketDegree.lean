/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.PacketCount

/-!
# The packet degree under a ring map into power series

The second part of item W6 of the plan on issue #1433: the degree statement for a ring map `H` into power series, which reads off the packet degree `m` of `Wild/PacketCount.lean` from the dominant term of `H(ψ)`.

Let `L` be a commutative ring with a valuation `v` with values in `ℝ≥0` and let `r > 0`. A power series `f = ∑_i f_i X^i` over `L` has Gauss norm `N > 0` at `r` with degree `d` if `|f_d| r^d = N`, `|f_i| r^i ≤ N` for all `i` and `|f_i| r^i < N` for `i > d`; then `‖f‖_r = N` and `d_r f = d`. Norms multiply and degrees add, and a finite sum has the norm and degree of a summand of largest norm whose degree is larger than that of every other summand of the same norm.

Let `F ⊆ Ω` be a subfield over a field `k` of characteristic `p`, `q = p^j`, `a ∈ F`, `T ∈ Ω` with `σ = |T^q - a| > 0`, and assume that every zero `τ` of a non-zero polynomial over `F` of degree less than `q` has `σ < |T - τ|^q`. Let `A ⊆ F` be a subring containing `a` and the coefficients of `ψ ≠ 0`, and let `H : A[X] → L[[X]]` be a ring map with `‖H(G)‖_r = σ` and `d_r H(G) = e ≥ 1` for `G = X^q - a`, with `‖H(n_{k,i})‖_r = |n_{k,i}|` and `d_r H(n_{k,i}) = 0` for every non-zero `n_{k,i}`, and such that every `H(P_k)` converges at `r`. Then `d_r H(ψ) = e m`, and `‖H(ψ)‖_r^q = V_m`.

## Main definitions

* `IsGaussDominant v r f N d`: the power series `f` has Gauss norm `N > 0` at `r`, attained at the degree `d` and at no larger index.

## Main results

* `IsGaussDominant.unique`: the norm and the degree are unique.
* `IsGaussDominant.mul` and `IsGaussDominant.pow`: norms multiply and degrees add.
* `isGaussDominant_sum`: the norm and degree of a finite sum with a dominant summand.
* `exists_isGaussDominant`: a power series that converges at `r` and is not zero there has a norm and a degree.
* `IsGaussDominant.of_pow`: if `f` converges at `r` and `f^n` has degree `0`, so has `f`.
* `isGaussDominant_map_packetDegree`: `d_r H(ψ) = e m` and `‖H(ψ)‖_r^q = V_m`.

## Choices

The norm and the degree are kept as data of a predicate, so that no supremum is taken and no convergence is needed for the product and sum rules. Convergence at `r` is the statement that `|f_i| r^i` tends to `0`; it is only used for the `H(P_k)`, through `IsGaussDominant.of_pow`. The ring map is defined on `A[X]` for a subring `A` of `F`, as in the Taylor map along a line of a chart, which is defined only on the ring of the chart. The expansion `ψ = ∑_k P_k G^k` and the identities `P_k^q = ∑_i n_{k,i} G^i` are lifted from `F[X]` to `A[X]`, using that `G` is monic.

## Proof

By `P_k^q = ∑_i n_{k,i} G^i`, `H(P_k)^q = ∑_i H(n_{k,i}) H(G)^i`, and the summand `i` has norm `|n_{k,i}| σ^i` and degree `e i`. The dominance `|n_{k,i}| σ^i < |n_{k,0}|` for `i > 0` (`packetPoly_coeff_lt`) shows that `H(P_k)^q` has norm `|n_{k,0}|` and degree `0`, so `H(P_k)` has degree `0` and norm `M_k` with `M_k^q = |n_{k,0}|`. The summand `H(P_k) H(G)^k` of `H(ψ)` then has norm `M_k σ^k`, whose `q`-th power is `V_k`, and degree `e k`. The summands with `k > m` have smaller norm, and those with `k < m` of the same norm have smaller degree, so `H(ψ)` has degree `e m`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial Filter Topology

universe u

namespace Singularity.Monomialization

section GaussDominant

variable {L : Type*} [CommRing L] (v : Valuation L ℝ≥0) (r : ℝ≥0)

/-- The power series `f` has Gauss norm `N > 0` at the radius `r`, attained at the index `d` and at no larger index: `|f_d| r^d = N`, `|f_i| r^i ≤ N` for every `i` and `|f_i| r^i < N` for `i > d`. So `‖f‖_r = N` and `d_r f = d`. -/
structure IsGaussDominant (f : PowerSeries L) (N : ℝ≥0) (d : ℕ) : Prop where
  pos : 0 < N
  eq : v (PowerSeries.coeff d f) * r ^ d = N
  le : ∀ i, v (PowerSeries.coeff i f) * r ^ i ≤ N
  lt : ∀ i, d < i → v (PowerSeries.coeff i f) * r ^ i < N

variable {v r}

/-- The Gauss norm and the degree are unique. -/
theorem IsGaussDominant.unique {f : PowerSeries L} {N N' : ℝ≥0} {d d' : ℕ}
    (h : IsGaussDominant v r f N d) (h' : IsGaussDominant v r f N' d') : N = N' ∧ d = d' := by
  have hN : N = N' := le_antisymm (h.eq ▸ h'.le d) (h'.eq ▸ h.le d')
  refine ⟨hN, ?_⟩
  rcases lt_trichotomy d d' with hd | hd | hd
  · exact absurd (h.lt d' hd) (by rw [h'.eq, hN]; exact lt_irrefl _)
  · exact hd
  · exact absurd (h'.lt d hd) (by rw [h.eq, hN]; exact lt_irrefl _)

private theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (g : ι → L)
    {c B : ℝ≥0} (hc : 0 < c) (h : ∀ i ∈ s, v (g i) * c ≤ B) : v (∑ i ∈ s, g i) * c ≤ B :=
  (le_div_iff₀ hc).1 (v.map_sum_le fun i hi => (le_div_iff₀ hc).2 (h i hi))

private theorem valuation_sum_mul_lt {ι : Type*} (s : Finset ι) (g : ι → L)
    {c B : ℝ≥0} (hc : 0 < c) (hB : 0 < B) (h : ∀ i ∈ s, v (g i) * c < B) :
    v (∑ i ∈ s, g i) * c < B :=
  (lt_div_iff₀ hc).1 (v.map_sum_lt (div_pos hB hc).ne' fun i hi => (lt_div_iff₀ hc).2 (h i hi))

private theorem weight_mul (x y : L) (i j : ℕ) :
    v (x * y) * r ^ (i + j) = (v x * r ^ i) * (v y * r ^ j) := by
  rw [map_mul, pow_add]
  ring

/-- The constant `1` has norm `1` and degree `0`. -/
theorem isGaussDominant_one : IsGaussDominant v r 1 1 0 := by
  refine ⟨one_pos, by simp, fun i => ?_, fun i hi => ?_⟩
  · rw [PowerSeries.coeff_one]
    split_ifs with h
    · simp [h]
    · simp
  · simp [PowerSeries.coeff_one, hi.ne']

/-- Norms multiply and degrees add: `‖f g‖_r = ‖f‖_r ‖g‖_r` and `d_r (f g) = d_r f + d_r g`. -/
theorem IsGaussDominant.mul (hr : 0 < r) {f g : PowerSeries L} {N M : ℝ≥0} {d e : ℕ}
    (hf : IsGaussDominant v r f N d) (hg : IsGaussDominant v r g M e) :
    IsGaussDominant v r (f * g) (N * M) (d + e) := by
  have hterm : ∀ n : ℕ, ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      v (PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) * r ^ n =
        (v (PowerSeries.coeff x.1 f) * r ^ x.1) * (v (PowerSeries.coeff x.2 g) * r ^ x.2) := by
    intro n x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, weight_mul]
  have hlt : ∀ n : ℕ, ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n, d < x.1 ∨ e < x.2 →
      v (PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g) * r ^ n < N * M := by
    intro n x hx h
    rw [hterm n x hx]
    rcases h with h | h
    · calc _ ≤ (v (PowerSeries.coeff x.1 f) * r ^ x.1) * M :=
            mul_le_mul_of_nonneg_left (hg.le _) zero_le
        _ < N * M := mul_lt_mul_of_pos_right (hf.lt _ h) hg.pos
    · calc _ ≤ N * (v (PowerSeries.coeff x.2 g) * r ^ x.2) :=
            mul_le_mul_of_nonneg_right (hf.le _) zero_le
        _ < N * M := mul_lt_mul_of_pos_left (hg.lt _ h) hf.pos
  refine ⟨mul_pos hf.pos hg.pos, ?_, fun i => ?_, fun i hi => ?_⟩
  · rw [PowerSeries.coeff_mul]
    have hmem : (d, e) ∈ Finset.HasAntidiagonal.antidiagonal (d + e) :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [Valuation.map_sum_eq_of_lt v hmem fun x hx => ?_]
    · change v (PowerSeries.coeff d f * PowerSeries.coeff e g) * r ^ (d + e) = N * M
      rw [weight_mul, hf.eq, hg.eq]
    obtain ⟨hx, hne⟩ := Finset.mem_sdiff.1 hx
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hne' : x ≠ (d, e) := fun h => hne (Finset.mem_singleton.2 h)
    have h := hlt (d + e) x hx (by
      by_contra hc
      push Not at hc
      exact hne' (Prod.ext (by omega) (by omega)))
    have hde : v (PowerSeries.coeff d f * PowerSeries.coeff e g) * r ^ (d + e) = N * M := by
      rw [weight_mul, hf.eq, hg.eq]
    exact lt_of_mul_lt_mul_right (a := r ^ (d + e)) (h.trans_eq hde.symm) zero_le
  · rw [PowerSeries.coeff_mul]
    refine valuation_sum_mul_le _ _ (pow_pos hr i) fun x hx => ?_
    rw [hterm i x hx]
    exact mul_le_mul' (hf.le _) (hg.le _)
  · rw [PowerSeries.coeff_mul]
    refine valuation_sum_mul_lt _ _ (pow_pos hr i) (mul_pos hf.pos hg.pos) fun x hx => ?_
    refine hlt i x hx ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_contra hc
    push Not at hc
    omega

/-- `‖f^n‖_r = ‖f‖_r^n` and `d_r (f^n) = n d_r f`. -/
theorem IsGaussDominant.pow (hr : 0 < r) {f : PowerSeries L} {N : ℝ≥0} {d : ℕ}
    (hf : IsGaussDominant v r f N d) (n : ℕ) : IsGaussDominant v r (f ^ n) (N ^ n) (n * d) := by
  induction n with
  | zero => simpa using (isGaussDominant_one : IsGaussDominant v r 1 1 0)
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using ih.mul hr hf

/-- The norm and the degree of a finite sum `∑_k f_k`: if `f_m` has the largest norm, and every other summand of the same norm has a smaller degree, then the sum has the norm and the degree of `f_m`. -/
theorem isGaussDominant_sum (hr : 0 < r) {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → PowerSeries L} {N : ι → ℝ≥0} {d : ι → ℕ}
    (hf : ∀ k ∈ s, IsGaussDominant v r (f k) (N k) (d k)) {m : ι} (hm : m ∈ s)
    (hle : ∀ k ∈ s, N k ≤ N m) (hd : ∀ k ∈ s, k ≠ m → N k = N m → d k < d m) :
    IsGaussDominant v r (∑ k ∈ s, f k) (N m) (d m) := by
  have hkey : ∀ k ∈ s, k ≠ m → ∀ i, d m ≤ i →
      v (PowerSeries.coeff i (f k)) * r ^ i < N m := by
    intro k hk hkm i hi
    rcases (hle k hk).lt_or_eq with h | h
    · exact ((hf k hk).le i).trans_lt h
    · exact h ▸ (hf k hk).lt i ((hd k hk hkm h).trans_le hi)
  refine ⟨(hf m hm).pos, ?_, fun i => ?_, fun i hi => ?_⟩
  · rw [map_sum, Valuation.map_sum_eq_of_lt v hm fun k hk => ?_, (hf m hm).eq]
    obtain ⟨hk, hne⟩ := Finset.mem_sdiff.1 hk
    have hkm : k ≠ m := fun h => hne (Finset.mem_singleton.2 h)
    refine lt_of_mul_lt_mul_right (a := r ^ d m) ?_ zero_le
    rw [(hf m hm).eq]
    exact hkey k hk hkm _ le_rfl
  · rw [map_sum]
    exact valuation_sum_mul_le _ _ (pow_pos hr i) fun k hk => ((hf k hk).le i).trans (hle k hk)
  · rw [map_sum]
    refine valuation_sum_mul_lt _ _ (pow_pos hr i) (hf m hm).pos fun k hk => ?_
    by_cases hkm : k = m
    · exact hkm ▸ (hf m hm).lt i hi
    · exact hkey k hk hkm i hi.le

/-- A power series that converges at `r`, that is `|f_i| r^i → 0`, and has a coefficient with `|f_{i_0}| r^{i_0} > 0`, has a Gauss norm and a degree at `r`. -/
theorem exists_isGaussDominant {f : PowerSeries L} {i₀ : ℕ}
    (h0 : 0 < v (PowerSeries.coeff i₀ f) * r ^ i₀)
    (hf : Tendsto (fun i => v (PowerSeries.coeff i f) * r ^ i) atTop (𝓝 0)) :
    ∃ N d, IsGaussDominant v r f N d := by
  classical
  set w : ℕ → ℝ≥0 := fun i => v (PowerSeries.coeff i f) * r ^ i with hw
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hf.eventually (gt_mem_nhds h0))
  have hi₀ : i₀ ∈ Finset.range M := by
    rw [Finset.mem_range]
    by_contra h
    exact lt_irrefl _ (hM i₀ (not_lt.1 h))
  have hne : (Finset.range M).Nonempty := ⟨i₀, hi₀⟩
  set N := (Finset.range M).sup' hne w
  have hN : w i₀ ≤ N := Finset.le_sup' w hi₀
  have hle : ∀ i, w i ≤ N := fun i => by
    by_cases hi : i < M
    · exact Finset.le_sup' w (Finset.mem_range.2 hi)
    · exact (hM i (not_lt.1 hi)).le.trans hN
  obtain ⟨i₁, hi₁, hi₁N⟩ := Finset.exists_mem_eq_sup' hne w
  have hne' : ((Finset.range M).filter fun i => w i = N).Nonempty :=
    ⟨i₁, Finset.mem_filter.2 ⟨hi₁, hi₁N.symm⟩⟩
  set d := ((Finset.range M).filter fun i => w i = N).max' hne'
  have hd := (Finset.mem_filter.1 (Finset.max'_mem _ hne')).2
  refine ⟨N, d, h0.trans_le hN, hd, hle, fun i hi => ?_⟩
  by_cases hiM : i < M
  · refine (hle i).lt_of_ne fun h => ?_
    have := Finset.le_max' _ i
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 hiM, h⟩ : i ∈ (Finset.range M).filter fun i => w i = N)
    omega
  · exact (hM i (not_lt.1 hiM)).trans_le hN

/-- If `f` converges at `r` and `f^n` has norm `N` and degree `0` for some `n > 0`, then `f` has degree `0` and a norm `M` with `M^n = N`. -/
theorem IsGaussDominant.of_pow (hr : 0 < r) {f : PowerSeries L} {n : ℕ} (hn : 0 < n)
    {N : ℝ≥0} (h : IsGaussDominant v r (f ^ n) N 0)
    (hf : Tendsto (fun i => v (PowerSeries.coeff i f) * r ^ i) atTop (𝓝 0)) :
    ∃ M, IsGaussDominant v r f M 0 ∧ M ^ n = N := by
  by_cases h0 : ∃ i₀, 0 < v (PowerSeries.coeff i₀ f) * r ^ i₀
  · obtain ⟨i₀, hi₀⟩ := h0
    obtain ⟨M, d, hM⟩ := exists_isGaussDominant hi₀ hf
    obtain ⟨hMN, hd⟩ := (hM.pow hr n).unique h
    obtain rfl : d = 0 := by
      rcases Nat.mul_eq_zero.1 hd with h | h
      · omega
      · exact h
    exact ⟨M, hM, hMN⟩
  · push Not at h0
    exfalso
    have hzero : ∀ (g : PowerSeries L) (i : ℕ), v (PowerSeries.coeff i (f * g)) * r ^ i ≤ 0 :=
      fun g i => by
        rw [PowerSeries.coeff_mul]
        refine valuation_sum_mul_le _ _ (pow_pos hr i) fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [← hx, weight_mul, nonpos_iff_eq_zero.1 (h0 x.1), zero_mul]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have := hzero (f ^ n) 0
    rw [← pow_succ', h.eq] at this
    exact (not_le.2 h.pos) this

end GaussDominant

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {a : F} {p j : ℕ}

/-- The weights at the packet degree: `V_k ≤ V_m` for all `k`, and `V_k < V_m` for `k > m` when `V_m > 0`. -/
theorem packetWeight_le_packetDegree [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    {T : HahnSeries ℝ κ} (hσ : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hT : ∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j)
    (ψ : Polynomial F) :
    let σ := absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))
    (∀ n, packetWeight a (p ^ j) σ ψ n ≤ packetWeight a (p ^ j) σ ψ (packetDegree a (p ^ j) σ ψ)) ∧
      (0 < packetWeight a (p ^ j) σ ψ (packetDegree a (p ^ j) σ ψ) → ∀ n,
        packetDegree a (p ^ j) σ ψ < n →
          packetWeight a (p ^ j) σ ψ n < packetWeight a (p ^ j) σ ψ (packetDegree a (p ^ j) σ ψ)) := by
  intro σ
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  obtain ⟨b₀, hb, hrσ, -, -, -⟩ := exists_root_of_lt_absVal_pow hσ hT
  obtain ⟨h1, h2⟩ := macLaneWeight_le_macLaneDegree a (p ^ j) b₀ hq (absVal (T - b₀)) ψ
  simp only [σ, ← hrσ, packetWeight_eq_macLaneWeight_pow hb, packetDegree_eq_macLaneDegree hb]
  refine ⟨fun n => pow_le_pow_left₀ zero_le (h1 n) _, fun hpos n hn => ?_⟩
  have hpos' : 0 < macLaneWeight a (p ^ j) b₀ (absVal (T - b₀)) ψ
      (macLaneDegree a (p ^ j) b₀ (absVal (T - b₀)) ψ) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_pow hq.ne'] at hpos
    exact lt_irrefl _ hpos
  exact pow_lt_pow_left₀ (h2 hpos' n hn) zero_le hq.ne'

section Lift

variable (A : Subring F) (ha : a ∈ A) (q : ℕ)

/-- The polynomial `G = X^q - a` over the subring `A`. -/
private noncomputable abbrev liftG : Polynomial A := X ^ q - C ⟨a, ha⟩

private theorem map_liftG : (liftG A ha q).map A.subtype = X ^ q - C a := by
  simp [liftG]

/-- The coefficient `P_k` of the `q`-adic expansion, computed over `A`. -/
private noncomputable def liftCoeff (ψ₀ : Polynomial A) (n : ℕ) : Polynomial A :=
  (fun f => f /ₘ liftG A ha q)^[n] ψ₀ %ₘ liftG A ha q

private theorem map_liftCoeff (hq : 0 < q) (ψ₀ : Polynomial A) (n : ℕ) :
    (liftCoeff A ha q ψ₀ n).map A.subtype = qAdicCoeff a q n (ψ₀.map A.subtype) := by
  have hm : (liftG A ha q).Monic := monic_X_pow_sub_C _ hq.ne'
  have hiter : ∀ n, ((fun f => f /ₘ liftG A ha q)^[n] ψ₀).map A.subtype =
      qAdicQuotient a q n (ψ₀.map A.subtype) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', map_divByMonic _ hm, ih, map_liftG, qAdicQuotient_succ]
  rw [liftCoeff, map_modByMonic _ hm, hiter, map_liftG, qAdicCoeff]

end Lift

/-- **The packet degree under a ring map**: let `σ = |T^q - a| > 0`, let every zero `τ` of a non-zero polynomial over `F` of degree less than `q` have `σ < |T - τ|^q`, and let `ψ ≠ 0` have its coefficients in a subring `A ∋ a` of `F`. Let `H : A[X] → L[[X]]` be a ring map such that `H(G)`, `G = X^q - a`, has norm `σ` and degree `e > 0` at `r`, every non-zero `n_{k,i}` has `‖H(n_{k,i})‖_r = |n_{k,i}|` and degree `0`, and every `H(P_k)` converges at `r`. Then `H(ψ)` has degree `e m` at `r`, where `m` is the packet degree, and its norm `N` has `N^q = V_m`. -/
theorem isGaussDominant_map_packetDegree [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime]
    [CharP k p] {T : HahnSeries ℝ κ} (hσ : 0 < absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
    (hT : ∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
      ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
        absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) < absVal (T - τ) ^ p ^ j)
    {A : Subring F} (ha : a ∈ A) {ψ₀ : Polynomial A} (hψ : ψ₀ ≠ 0)
    {L : Type*} [CommRing L] {v : Valuation L ℝ≥0} {r : ℝ≥0} (hr : 0 < r)
    (H : Polynomial A →+* PowerSeries L) {e : ℕ} (he : 0 < e)
    (hG : IsGaussDominant v r (H (X ^ p ^ j - C ⟨a, ha⟩))
      (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) e)
    (hn : ∀ n i (c : A), (c : F) = (packetPoly a (p ^ j) n (ψ₀.map A.subtype)).coeff i → c ≠ 0 →
      IsGaussDominant v r (H (C c)) (absVal ((c : F) : HahnSeries ℝ κ)) 0)
    (hconv : ∀ n (P : Polynomial A), P.map A.subtype = qAdicCoeff a (p ^ j) n (ψ₀.map A.subtype) →
      Tendsto (fun i => v (PowerSeries.coeff i (H P)) * r ^ i) atTop (𝓝 0)) :
    ∃ N, N ^ p ^ j = packetWeight a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
        (ψ₀.map A.subtype)
        (packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ))) (ψ₀.map A.subtype)) ∧
      IsGaussDominant v r (H ψ₀) N
        (e * packetDegree a (p ^ j) (absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)))
          (ψ₀.map A.subtype)) := by
  classical
  set q := p ^ j with hqdef
  set σ := absVal (T ^ p ^ j - (a : HahnSeries ℝ κ)) with hσdef
  set ψ := ψ₀.map A.subtype with hψdef
  set m := packetDegree a q σ ψ with hmdef
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos j
  have hinj : Function.Injective (Polynomial.map (A.subtype)) :=
    Polynomial.map_injective _ Subtype.val_injective
  set G₀ := liftG A ha q
  have hmapG : G₀.map A.subtype = X ^ q - C a := map_liftG A ha q
  set P₀ := liftCoeff A ha q ψ₀
  have hP₀ : ∀ n, (P₀ n).map A.subtype = qAdicCoeff a q n ψ := map_liftCoeff A ha q hq ψ₀
  -- the lifts of the Taylor expansions `∑_i n_{k,i} Y^i`
  have hQ : ∀ n, ∃ Q₀ : Polynomial A, Q₀.map A.subtype = packetPoly a q n ψ := by
    intro n
    have hpow : powCoeffs q (qAdicCoeff a q n ψ) ∈ Polynomial.lifts A.subtype := by
      rw [lifts_iff_coeff_lifts]
      intro i
      rw [coeff_powCoeffs hq, ← hP₀, coeff_map]
      exact ⟨_, (map_pow A.subtype _ q)⟩
    obtain ⟨R₀, hR₀⟩ := (mem_lifts _).1 hpow
    refine ⟨R₀.comp (X + C ⟨a, ha⟩), ?_⟩
    rw [Polynomial.map_comp, hR₀, packetPoly, taylor_apply]
    simp
  choose Q₀ hQ₀ using hQ
  -- `ψ = ∑_k P_k G^k` over `A`
  have hsum : ψ₀ = ∑ n ∈ Finset.range (ψ.natDegree + 1), P₀ n * G₀ ^ n := by
    refine hinj ?_
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_pow, hP₀, hmapG]
    exact eq_sum_qAdicCoeff hq ψ
  -- `P_k^q = ∑_i n_{k,i} G^i` over `A`
  have hpowA : ∀ n, P₀ n ^ q = (Q₀ n).comp G₀ := by
    intro n
    refine hinj ?_
    rw [Polynomial.map_pow, Polynomial.map_comp, hP₀, hQ₀, hmapG]
    exact qAdicCoeff_pow_eq_comp n ψ
  -- each non-zero `H(P_k)` has degree `0` and a norm `M_k` with `M_k^q = |n_{k,0}|`
  have hPk : ∀ n, qAdicCoeff a q n ψ ≠ 0 → ∃ M, IsGaussDominant v r (H (P₀ n)) M 0 ∧
      M ^ q = absVal (((packetPoly a q n ψ).coeff 0 : F) : HahnSeries ℝ κ) := by
    intro n hPn
    obtain ⟨hc0, hci⟩ := packetPoly_coeff_lt hσ hT hPn
    have hcoeff : ∀ i, (((Q₀ n).coeff i : A) : F) = (packetPoly a q n ψ).coeff i := fun i => by
      rw [← hQ₀ n, coeff_map]
      rfl
    have hdom : ∀ i ∈ (Q₀ n).support, IsGaussDominant v r (H (C ((Q₀ n).coeff i)) * H G₀ ^ i)
        (absVal (((packetPoly a q n ψ).coeff i : F) : HahnSeries ℝ κ) * σ ^ i) (i * e) := by
      intro i hi
      have hci0 : (Q₀ n).coeff i ≠ 0 := mem_support_iff.1 hi
      have h := (hn n i _ (hcoeff i) hci0).mul hr (hG.pow hr i)
      rw [hcoeff i, zero_add] at h
      exact h
    have h0 : 0 ∈ (Q₀ n).support := by
      rw [mem_support_iff]
      intro h
      apply hc0
      rw [← hcoeff 0, h, ZeroMemClass.coe_zero]
    have hS := isGaussDominant_sum hr hdom h0 (fun i hi => ?_) (fun i hi hi0 heq => ?_)
    · rw [zero_mul, pow_zero, mul_one] at hS
      have hH : H (P₀ n) ^ q = ∑ i ∈ (Q₀ n).support, H (C ((Q₀ n).coeff i)) * H G₀ ^ i := by
        rw [← map_pow, hpowA, comp_eq_sum_left, Polynomial.sum_def, map_sum]
        simp only [map_mul, map_pow]
      rw [← hH] at hS
      exact hS.of_pow hr hq (hconv n (P₀ n) (hP₀ n))
    · rw [pow_zero, mul_one]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [pow_zero, mul_one]
      · exact (hci i hi0).le
    · rw [pow_zero, mul_one] at heq
      exact absurd heq (hci i (Nat.pos_of_ne_zero hi0)).ne
  -- the summands of `H(ψ)`
  set s := (Finset.range (ψ.natDegree + 1)).filter fun n => qAdicCoeff a q n ψ ≠ 0
  have hHψ : H ψ₀ = ∑ n ∈ s, H (P₀ n) * H G₀ ^ n := by
    conv_lhs => rw [hsum, map_sum]
    simp only [map_mul, map_pow]
    refine (Finset.sum_filter_of_ne fun n _ hne => ?_).symm
    intro h0
    apply hne
    rw [show P₀ n = 0 from hinj (by rw [hP₀, h0, Polynomial.map_zero]), map_zero, zero_mul]
  choose! M hM hMq using hPk
  have hdom : ∀ n ∈ s, IsGaussDominant v r (H (P₀ n) * H G₀ ^ n) (M n * σ ^ n) (n * e) := by
    intro n hn'
    have h := (hM n (Finset.mem_filter.1 hn').2).mul hr (hG.pow hr n)
    rwa [zero_add] at h
  have hV : ∀ n ∈ s, (M n * σ ^ n) ^ q = packetWeight a q σ ψ n := by
    intro n hn'
    rw [mul_pow, hMq n (Finset.mem_filter.1 hn').2, packetWeight, ← pow_mul, mul_comm n q]
  obtain ⟨hmax, hgt⟩ := packetWeight_le_packetDegree hσ hT ψ
  -- some `P_k` is non-zero, so `V_m > 0`
  have hψ' : ψ ≠ 0 := fun h => hψ (hinj (by rw [Polynomial.map_zero]; exact h))
  obtain ⟨n₀, hn₀⟩ : ∃ n, qAdicCoeff a q n ψ ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ' (by rw [eq_sum_qAdicCoeff (a := a) hq ψ]; simp [h])
  have hV0 : ∀ n, qAdicCoeff a q n ψ ≠ 0 → 0 < packetWeight a q σ ψ n := fun n hn' =>
    mul_pos ((Valuation.pos_iff absVal).2 (by
        exact_mod_cast (packetPoly_coeff_lt hσ hT hn').1)) (pow_pos hσ _)
  have hVm : 0 < packetWeight a q σ ψ m := (hV0 n₀ hn₀).trans_le (hmax n₀)
  have hPm : qAdicCoeff a q m ψ ≠ 0 := by
    intro h
    rw [packetWeight, packetPoly, h] at hVm
    simp [powCoeffs] at hVm
  have hm : m ∈ s := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ?_), hPm⟩
    by_contra h
    exact hPm (qAdicCoeff_eq_zero hq ψ (not_le.1 h))
  have hS := isGaussDominant_sum hr hdom hm (fun n hn' => ?_) (fun n hn' hnm heq => ?_)
  · refine ⟨M m * σ ^ m, hV m hm, ?_⟩
    rw [hHψ, mul_comm e m]
    exact hS
  · rw [← pow_le_pow_iff_left₀ zero_le zero_le hq.ne', hV n hn', hV m hm]
    exact hmax n
  · have hVeq : packetWeight a q σ ψ n = packetWeight a q σ ψ m := by
      rw [← hV n hn', ← hV m hm, heq]
    rcases lt_or_gt_of_ne hnm with h | h
    · exact Nat.mul_lt_mul_of_pos_right h he
    · exact absurd hVeq (hgt hVm n h).ne

end Singularity.Monomialization
