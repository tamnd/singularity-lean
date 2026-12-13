/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelChart
import Singularity.Charts.Proof.LevelDictionary
import Singularity.Monomialization.OneVariable.Smallness

/-!
# The residue bound along a level step

Part of item LC4b-iv of the proof of Statement C. Let `C` be a monomial chart with
`y_{j₀} = P(x) / m` for a monomial `m` and `deg P ≤ d`, and suppose that every element of the ring
of `C` times a monomial is approximated by a polynomial of degree below `d` at `x`
(`HasResidueBound`). Then the level step at `y_{j₀}` with data `N`, `ν`, `h` has the residue bound
`N deg h d`, and toric refinements and shifts keep it.

The residues of the ring of the level step are `q(ϖ̄)` for `q` over the ring of `C` of degree
below `deg h`, because the residue of `ϖ` is integral over the residue field of `C`. A monomial of
the level step is `e ϖ^s z^γ y_{j₀}^n` with `e` a unit and `0 ≤ n < N`, so `f` times it is
`Σ_{i < deg h} q_i M_i P(x)^{N i + n}` up to a smaller error, with each `M_i` a monomial of `C`.

## Main results

* `Charts.IsExchangeCore.exists_absVal_sub_eval_lt_one`: the residues of an exchanged chart.
* `Charts.IsLevelStepData.exists_absVal_sub_eval_lt_one`: the residues of the level step.
* `Charts.HasResidueBound.exchange`: the residue bound across an exchange.
* `Charts.HasResidueBound.step`: the residue bound across one level step.
* `Charts.IsExchangeData.hasResidueBound`: the residue bound at the first level.
* `Charts.IsMonomialChart.hasResidueBound_one`: the residue bound `1` in a chart of `L`.
* `Charts.HasResidueBound.refine`: toric refinements keep the residue bound.
* `Charts.hasResidueBound_shiftY_iff`: shifts keep the residue bound.
* `Charts.HasResidueBound.levelStep`: the stepped, refined and shifted chart.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L L' L'' : IntermediateField k (HahnSeries ℝ κ)} {x u : HahnSeries ℝ κ} {C : Chart k κ}
  {j₀ : Fin C.c} {N : ℕ} {ν : Fin C.r → ℤ} {h : Polynomial (HahnSeries ℝ κ)}
  {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ} {d : ℕ}

/-- **Residues of an exchanged chart.** Every `f` in the ring of the chart of Lemma V for core data at `u` is `q(ϖ)` up to an element of absolute value below `1`, for some `q` with coefficients in the ring of `C` and degree below `deg h`. Proof: `|ζ| < 1` puts the residue of `f` in the residue field of `C[ϖ]`, which is
`K₀(ϖ̄)` for the residue field `K₀` of `C`. As `h` is monic over the ring of `C` with
`|h(ϖ)| < 1`, the residue `ϖ̄` is integral over `K₀`, so `K₀(ϖ̄) = K₀[ϖ̄]`. Lift to a polynomial
over the ring of `C` and reduce it modulo a monic lift of `h`. -/
theorem IsExchangeCore.exists_absVal_sub_eval_lt_one (hC : IsMonomialChart L' C)
    (hX : IsExchangeCore C u N ν h ζ w') {f : HahnSeries ℝ κ}
    (hf : f ∈ (exchangeChart C u N ν h ζ w').ring) :
    ∃ q : Polynomial (HahnSeries ℝ κ), (∀ i, q.coeff i ∈ C.ring) ∧
      q.natDegree < h.natDegree ∧ absVal (f - q.eval (exchangeUnit C u N ν)) < 1 := by
  set ϖ := exchangeUnit C u N ν with hϖ
  have hA := hC.model.2.2.2
  have hϖ1 : absVal ϖ = 1 := hX.absVal_exchangeUnit
  have hB : ∀ a ∈ (C.exchangeBase ϖ (h.eval ϖ)).model, absVal a ≤ 1 := fun a ha =>
    absVal_le_one_exchangeBase (C := C) (Y := h.eval ϖ) hA hϖ1.le ha
  rw [exchangeChart_eq_refine] at hf
  have hf1 : absVal f ≤ 1 := absVal_le_one_of_mem_localRing
    (fun a ha => absVal_le_one_refine hB (fun j => (hX.absVal_ζ_lt_one j).le) ha) hf
  have hy1 : ∀ j : Fin (C.c + 1),
      absVal (Fin.snoc (α := fun _ => HahnSeries ℝ κ) C.y (h.eval ϖ) j) < 1 := by
    refine Fin.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]
      exact hX.minpoly.absVal_eval_lt_one
    · rw [Fin.snoc_castSucc]
      exact hC.absVal_y_lt_one j
  obtain ⟨_, ⟨a, ha, s, hs, hs1, rfl⟩, he⟩ := exists_residue_eq_refine hB hX.absVal_ζ_lt_one hy1 hf
  obtain ⟨ψ, hψ, hψd, hψm⟩ := lifts_and_natDegree_eq_and_monic
    (f := algebraMap (localRing C.model) (HahnSeries ℝ κ))
    ((lifts_iff_coeff_lifts h).2 fun n => ⟨⟨_, hX.minpoly.coeff_mem n⟩, rfl⟩) hX.minpoly.monic
  have hψ1 : ψ ≠ 1 := by
    rintro rfl
    have h1 := hX.minpoly.absVal_eval_lt_one
    rw [← hψ, Polynomial.map_one, eval_one, map_one] at h1
    exact lt_irrefl _ h1
  have hroot : aeval (residue ϖ) (ψ.map (residueHomIn hA)) = 0 := by
    have h0 := (absVal_aeval_lt_one_iff hA hϖ1.le ψ).1
      (by rw [← eval_map_algebraMap, hψ]; exact hX.minpoly.absVal_eval_lt_one)
    rw [aeval_def, eval₂_map]
    exact h0
  have hint : IsIntegral (residueFieldIn hA) (residue ϖ) :=
    ⟨_, hψm.map _, by rwa [aeval_def] at hroot⟩
  have hK : ∀ b ∈ C.model,
      residue b ∈ IntermediateField.adjoin (residueFieldIn hA) {residue ϖ} := fun b hb =>
    IntermediateField.algebraMap_mem _
      (⟨residue b, (AlgHom.mem_range _).2 ⟨⟨b, mem_localRing_of_mem hb⟩, rfl⟩⟩ :
        residueFieldIn hA)
  have key : ∀ b ∈ (C.exchangeBase ϖ (h.eval ϖ)).model,
      residue b ∈ IntermediateField.adjoin (residueFieldIn hA) {residue ϖ} := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      rcases hb with hb | rfl
      · exact hK b hb
      · exact IntermediateField.mem_adjoin_simple_self _ _
    | algebraMap c => exact hK _ (C.model.algebraMap_mem c)
    | add b b' _ _ hb hb' =>
      rw [residue_add]
      exact add_mem hb hb'
    | mul b b' hb₁ hb₁' hb hb' =>
      rw [residue_mul (hB b hb₁) (hB b' hb₁')]
      exact mul_mem hb hb'
  have hmem : residue (a / s) ∈ IntermediateField.adjoin (residueFieldIn hA) {residue ϖ} := by
    rw [residue_div (hB a ha) hs1]
    exact div_mem (key a ha) (key s hs)
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨φ, hφ⟩ := (AlgHom.mem_range _).1 hmem
  obtain ⟨Φ, rfl⟩ := map_surjective _ (residueHomIn_surjective hA) φ
  refine ⟨(Φ %ₘ ψ).map (algebraMap (localRing C.model) (HahnSeries ℝ κ)), fun i => ?_, ?_, ?_⟩
  · rw [coeff_map]
    exact ((Φ %ₘ ψ).coeff i).2
  · rw [← hψd]
    exact natDegree_map_le.trans_lt (natDegree_modByMonic_lt Φ hψm hψ1)
  have hq : residue (aeval ϖ (Φ %ₘ ψ)) = residue (a / s) := by
    rw [residue_aeval hA hϖ1.le, ← hφ, ← aeval_modByMonic_eq_self_of_root hroot,
      ← map_modByMonic _ hψm, aeval_def, eval₂_map]
    rfl
  have has : absVal (a / s) ≤ 1 := absVal_le_one_of_mem_localRing hB ⟨a, ha, s, hs, hs1, rfl⟩
  rw [eval_map_algebraMap, ← sub_add_sub_cancel f (a / s)]
  exact absVal.map_add_lt (absVal_sub_lt_one_of_residue_eq hf1 has he)
    (absVal_sub_lt_one_of_residue_eq has (absVal_aeval_le_one_localRing hA hϖ1.le _) hq.symm)

/-- **Residues of a level step**: `IsExchangeCore.exists_absVal_sub_eval_lt_one` for `u = y_{j₀}`, since the level step and the chart of Lemma V have the same ring. -/
theorem IsLevelStepData.exists_absVal_sub_eval_lt_one (hC : IsMonomialChart L' C)
    (hX : IsLevelStepData C j₀ N ν h ζ w') {f : HahnSeries ℝ κ}
    (hf : f ∈ (levelChartStep C j₀ N ν h ζ w').ring) :
    ∃ q : Polynomial (HahnSeries ℝ κ), (∀ i, q.coeff i ∈ C.ring) ∧
      q.natDegree < h.natDegree ∧ absVal (f - q.eval (exchangeUnit C (C.y j₀) N ν)) < 1 :=
  hX.toIsExchangeCore.exists_absVal_sub_eval_lt_one hC (ring_levelChartStep (j₀ := j₀) ▸ hf)

/-- **The residue bound across an exchange.** If `C` has the residue bound `d`, with
`u = P(x) / m` for a nonzero monomial `m` and `P` over `L` of degree at most `d`, then the chart of Lemma V for core data at `u` with `N ≥ 1` has the residue bound `N deg h d`. Proof: a monomial of the new chart is `e ϖ^s z^γ u^n` with `0 ≤ n < N`, from `ζ_j = z^{p_j} u^{q_j}`. The residues of the new chart give `q` of degree below `deg h` with `f e ϖ^s ≈ q(ϖ)`, and `ϖ^i z^γ u^n = M_i P(x)^{N i + n}` with `M_i = z^{γ - i ν} / m^{N i + n}` a monomial of `C`. The bound for `C` gives `F_i` with `q_i M_i ≈ F_i(x)`, and `F = Σ_{i < deg h} F_i P^{N i + n}`. -/
theorem HasResidueBound.exchange (hres : HasResidueBound L x C d) (hC : IsMonomialChart L' C)
    (hX : IsExchangeCore C u N ν h ζ w') (hN : 0 < N) {P : Polynomial (HahnSeries ℝ κ)}
    (hPL : ∀ i, P.coeff i ∈ L) (hPd : P.natDegree ≤ d) {m : HahnSeries ℝ κ}
    (hm : IsMonomial C m) (hm0 : m ≠ 0) (hy : u = P.eval x / m) :
    HasResidueBound L x (exchangeChart C u N ν h ζ w') (N * h.natDegree * d) := by
  intro f hf M hM _
  obtain ⟨e, he, p, rfl⟩ := hM
  have hz := hC.z_ne_zero
  have hu0 : u ≠ 0 := hX.u_ne_zero
  have hB : ∀ a ∈ (exchangeChart C u N ν h ζ w').model, absVal a ≤ 1 := by
    rw [exchangeChart_eq_refine]
    exact fun a ha => absVal_le_one_refine (absVal_le_one_exchangeBase hC.model.2.2.2
      hX.absVal_exchangeUnit.le) (fun j => (hX.absVal_ζ_lt_one j).le) ha
  have hZ : zMonomial C ν ≠ 0 := zMonomial_ne_zero hz ν
  have hP0 : P.eval x ≠ 0 := fun h0 => hu0 (by rw [hy, h0, zero_div])
  have hPx : 0 < absVal (P.eval x) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hP0)
  choose pζ qζ hζ using hX.ζ_eq
  obtain ⟨a, ha⟩ : ∃ a : ℤ × (Fin C.r → ℤ), a = ∑ j, p j • (qζ j, pζ j) := ⟨_, rfl⟩
  have hprod : ∏ j, (exchangeChart C u N ν h ζ w').z j ^ p j = adjMonomial C (u) a := by
    rw [ha, adjMonomial_sum hu0 hz]
    refine Finset.prod_congr rfl fun j _ => ?_
    show ζ j ^ p j = _
    rw [adjMonomial_zsmul, hζ j]
    simp only [adjMonomial]
    rw [mul_comm]
  obtain ⟨s, n, hQ, hnN⟩ : ∃ (s : ℤ) (n : ℕ), a.1 = N * s + n ∧ n < N := by
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a.1 hNz.ne')
    refine ⟨a.1 / N, n, by rw [← hn]; exact (Int.mul_ediv_add_emod _ _).symm, ?_⟩
    have h1 := Int.emod_lt_of_pos a.1 hNz
    rw [hn] at h1
    exact_mod_cast h1
  set ϖ := exchangeUnit C (u) N ν with hϖ
  have hϖ1 : absVal ϖ = 1 := hX.absVal_exchangeUnit
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin C.r → ℤ, γ = a.2 + s • ν := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = zMonomial C γ * u ^ n := ⟨_, rfl⟩
  have hdec : adjMonomial C (u) a = ϖ ^ s * W := by
    have huN : u ^ N = ϖ * zMonomial C ν := by rw [hϖ, exchangeUnit, div_mul_cancel₀ _ hZ]
    rw [adjMonomial, hQ, zpow_add₀ hu0, zpow_mul, zpow_natCast, zpow_natCast, huN, mul_zpow,
      hW, hγ, zMonomial_add hz, zMonomial_zsmul]
    ring
  have hW0 : absVal W ≠ 0 := (Valuation.ne_zero_iff _).2
    (by rw [hW]; exact mul_ne_zero (zMonomial_ne_zero hz γ) (pow_ne_zero _ hu0))
  have hMabs : absVal (e * (ϖ ^ s * W)) = absVal W := by
    rw [map_mul, map_mul, map_zpow₀, hϖ1, one_zpow, one_mul, ((isUnitIn_localRing_iff hB).1 he).2,
      one_mul]
  obtain ⟨q, hqR, hqD, hq1⟩ := hX.exists_absVal_sub_eval_lt_one hC
    (mul_mem (mul_mem hf he.1) (isUnitIn_zpow hX.isUnitIn_exchangeUnit s).1)
  have hMi : ∀ i : ℕ, IsMonomial C (zMonomial C (γ - (i : ℤ) • ν) / m ^ (N * i + n)) ∧
      zMonomial C (γ - (i : ℤ) • ν) / m ^ (N * i + n) ≠ 0 := fun i =>
    ⟨by
      rw [div_eq_mul_inv]
      exact isMonomial_mul hz ⟨1, isUnitIn_one, _, (one_mul _).symm⟩
        (isMonomial_inv (isMonomial_pow hz hm _)),
      div_ne_zero (zMonomial_ne_zero hz _) (pow_ne_zero _ hm0)⟩
  choose F hFL hFd hFlt using fun i => hres _ (hqR i) _ (hMi i).1 (hMi i).2
  have hid : ∀ i : ℕ, ϖ ^ i * W =
      zMonomial C (γ - (i : ℤ) • ν) / m ^ (N * i + n) * P.eval x ^ (N * i + n) := fun i => by
    rw [hW, sub_eq_add_neg, ← neg_smul, zMonomial_add hz, zMonomial_zsmul, zpow_neg, zpow_natCast,
      hϖ, exchangeUnit, hy]
    ring
  obtain ⟨G, hG⟩ : ∃ G : Polynomial (HahnSeries ℝ κ),
      G = ∑ i ∈ Finset.range h.natDegree, F i * P ^ (N * i + n) := ⟨_, rfl⟩
  have hGL : ∀ j, G.coeff j ∈ L := coeff_mem_of_lifts_algebraMap (by
    rw [hG]
    exact sum_mem fun i _ => mul_mem (lifts_algebraMap_of_coeff_mem (hFL i))
      (pow_mem (lifts_algebraMap_of_coeff_mem hPL) _))
  have hD : 0 < h.natDegree := (Nat.zero_le _).trans_lt hqD
  have hd : 0 < d := (Nat.zero_le _).trans_lt (hFd 0)
  have hGd : G.natDegree < N * h.natDegree * d := by
    have hpos := Nat.mul_pos (Nat.mul_pos hN hD) hd
    rw [hG]
    refine (natDegree_sum_le_of_forall_le _ _ (n := N * h.natDegree * d - 1)
      fun i hi => ?_).trans_lt (by omega)
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_pow_le (p := P) (n := N * i + n)
    have h2 : (N * i + n) * P.natDegree ≤ (N * i + n) * d := Nat.mul_le_mul_left _ hPd
    have h3 : N * i + n + 1 ≤ N * h.natDegree := by
      have h4 : N * (i + 1) ≤ N * h.natDegree := Nat.mul_le_mul_left N (Finset.mem_range.1 hi)
      rw [mul_add, mul_one] at h4
      omega
    have h5 := Nat.mul_le_mul_right d h3
    rw [add_one_mul] at h5
    have h6 := hFd i
    omega
  have hsum : absVal (q.eval ϖ * W - G.eval x) < absVal W := by
    rw [eval_eq_sum_range' hqD, Finset.sum_mul, hG, eval_finsetSum, ← Finset.sum_sub_distrib]
    refine absVal.map_sum_lt hW0 fun i _ => ?_
    have ht : q.coeff i * ϖ ^ i * W - (F i * P ^ (N * i + n)).eval x =
        (q.coeff i * (zMonomial C (γ - (i : ℤ) • ν) / m ^ (N * i + n)) - (F i).eval x) *
          P.eval x ^ (N * i + n) := by
      rw [eval_mul, eval_pow, mul_assoc, hid i]
      ring
    have hW : absVal W = absVal (zMonomial C (γ - (i : ℤ) • ν) / m ^ (N * i + n)) *
        absVal (P.eval x) ^ (N * i + n) := by
      rw [← map_pow, ← map_mul, ← hid i, map_mul, map_pow, hϖ1, one_pow, one_mul]
    rw [ht, map_mul, map_pow, hW]
    exact mul_lt_mul_of_pos_right (hFlt i) (pow_pos hPx _)
  refine ⟨G, hGL, hGd, ?_⟩
  rw [hprod, hdec, hMabs, ← sub_add_sub_cancel _ (q.eval ϖ * W)]
  refine absVal.map_add_lt ?_ hsum
  rw [show f * (e * (ϖ ^ s * W)) - q.eval ϖ * W = (f * e * ϖ ^ s - q.eval ϖ) * W by ring,
    map_mul]
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 hW0) hq1

/-- **The residue bound across one level step**: `HasResidueBound.exchange` for `u = y_{j₀}`, since the level step and the chart of Lemma V have the same ring and the same monomial coordinates. -/
theorem HasResidueBound.step (hres : HasResidueBound L x C d) (hC : IsMonomialChart L' C)
    (hX : IsLevelStepData C j₀ N ν h ζ w') (hN : 0 < N) {P : Polynomial (HahnSeries ℝ κ)}
    (hPL : ∀ i, P.coeff i ∈ L) (hPd : P.natDegree ≤ d) {m : HahnSeries ℝ κ}
    (hm : IsMonomial C m) (hm0 : m ≠ 0) (hy : C.y j₀ = P.eval x / m) :
    HasResidueBound L x (levelChartStep C j₀ N ν h ζ w') (N * h.natDegree * d) := by
  have h' := hres.exchange hC hX.toIsExchangeCore hN hPL hPd hm hm0 hy
  rw [exchangeChart_eq_refine] at h'
  exact h'

/-- **Item LC4c-b: the residue bound at the first level.** If `C` has the residue bound `d` and `u = P(x)` for `P` over `L` of degree at most `d`, the chart of Lemma V at `u` with `N ≥ 1` has the residue bound `N deg h d` (`HasResidueBound.exchange` with `m = 1`). -/
theorem IsExchangeData.hasResidueBound (hres : HasResidueBound L x C d)
    (hC : IsMonomialChart L C) (hX : IsExchangeData L C u N ν h ζ w') (hN : 0 < N)
    {P : Polynomial (HahnSeries ℝ κ)} (hPL : ∀ i, P.coeff i ∈ L) (hPd : P.natDegree ≤ d)
    (hu : u = P.eval x) :
    HasResidueBound L x (exchangeChart C u N ν h ζ w') (N * h.natDegree * d) :=
  hres.exchange hC hX.toCore hN hPL hPd ⟨1, isUnitIn_one, 0, by simp⟩ one_ne_zero
    (by rw [hu, div_one])

/-- **Item LC4c-b: the residue bound `1` in a chart of `L`.** Every `f M` with `f` in the ring and `M` a monomial already lies in `L`, so the constant `F = f M` has error `0 < |M|`. -/
theorem IsMonomialChart.hasResidueBound_one (hC : IsMonomialChart L C) (x : HahnSeries ℝ κ) :
    HasResidueBound L x C 1 := by
  intro f hf M hM hM0
  have hML : M ∈ L := by
    obtain ⟨e, he, m, rfl⟩ := hM
    exact mul_mem (hC.model.localRing_subset he.1)
      (prod_mem fun j _ => zpow_mem (hC.model.localRing_subset (hC.z_mem j)) _)
  refine ⟨Polynomial.C (f * M), fun j => ?_, by rw [natDegree_C]; exact zero_lt_one, ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact mul_mem (hC.model.localRing_subset hf) hML
    · exact zero_mem _
  · rw [eval_C, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hM0)

/-- **Toric refinements keep the residue bound.** Each `z'_j` is a Laurent monomial in `z` (the
exponent matrix is invertible over `ℤ`), so a monomial `e z'^p` of the refinement is `e z^b`. The
residue of `f e` is that of some `f₀` in the ring of `C`, and the bound for `C` applies to `f₀ z^b`.
-/
theorem HasResidueBound.refine (hres : HasResidueBound L x C d) (hC : IsMonomialChart L' C)
    {z' : Fin C.r → HahnSeries ℝ κ} {w'' : Fin C.s → HahnSeries ℝ κ}
    {M : Matrix (Fin C.r) (Fin C.r) ℕ} (hT : IsToricRefinement L'' C z' w'' M) :
    HasResidueBound L x (C.refine z' w'') d := by
  intro f hf M' hM _
  obtain ⟨e, he, p, rfl⟩ := hM
  have hz := hC.z_ne_zero
  have hA := hC.model.2.2.2
  choose b hb using hT.exists_eq_zMonomial hz
  have hB : ∀ c ∈ (C.refine z' w'').model, absVal c ≤ 1 := fun c hc =>
    absVal_le_one_refine hA (fun j => (hT.absVal_lt_one j).le) hc
  have hprod : ∏ j, (C.refine z' w'').z j ^ p j = zMonomial C (∑ j, p j • b j) := by
    rw [zMonomial_sum hz]
    refine Finset.prod_congr rfl fun j _ => ?_
    show z' j ^ p j = _
    rw [zMonomial_zsmul, ← hb j]
  set Z := zMonomial C (∑ j, p j • b j)
  have hZ0 : Z ≠ 0 := zMonomial_ne_zero hz _
  obtain ⟨f₀, hf₀, hres₀⟩ := exists_residue_eq_refine hA hT.absVal_lt_one hC.absVal_y_lt_one
    (mul_mem hf he.1)
  obtain ⟨F, hFL, hFd, hF⟩ := hres f₀ hf₀ Z ⟨1, isUnitIn_one, _, (one_mul _).symm⟩ hZ0
  have he1 : absVal e = 1 := ((isUnitIn_localRing_iff hB).1 he).2
  have hfe : absVal (f * e - f₀) < 1 := absVal_sub_lt_one_of_residue_eq
    (by rw [map_mul, he1, mul_one]; exact absVal_le_one_of_mem_localRing hB hf)
    (absVal_le_one_of_mem_localRing hA hf₀) hres₀
  refine ⟨F, hFL, hFd, ?_⟩
  rw [hprod, map_mul, he1, one_mul, ← sub_add_sub_cancel _ (f₀ * Z)]
  refine absVal.map_add_lt ?_ hF
  rw [← mul_assoc, ← sub_mul, map_mul]
  exact mul_lt_of_lt_one_left (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hZ0)) hfe

/-- **Shifts keep the residue bound**: a shift changes neither the ring nor the monomials. -/
theorem hasResidueBound_shiftY_iff {ρ : HahnSeries ℝ κ} :
    HasResidueBound L x (C.shiftY j₀ ρ) d ↔ HasResidueBound L x C d :=
  Iff.rfl

/-- **Item LC4b-iv.** If `C` has the residue bound `d`, with `y_{j₀} = P(x) / m` for a nonzero
monomial `m` and `P` over `L` of degree at most `d`, then any toric refinement of the level step
with `N ≥ 1`, shifted at `y_{j₀}`, has the residue bound `N deg h d`. -/
theorem HasResidueBound.levelStep (hres : HasResidueBound L x C d) (hC : IsMonomialChart L' C)
    (hX : IsLevelStepData C j₀ N ν h ζ w') (hN : 0 < N) {P : Polynomial (HahnSeries ℝ κ)}
    (hPL : ∀ i, P.coeff i ∈ L) (hPd : P.natDegree ≤ d) {m : HahnSeries ℝ κ}
    (hm : IsMonomial C m) (hm0 : m ≠ 0) (hy : C.y j₀ = P.eval x / m)
    {z' : Fin C.r → HahnSeries ℝ κ} {w'' : Fin C.s → HahnSeries ℝ κ}
    {M : Matrix (Fin C.r) (Fin C.r) ℕ}
    (hT : IsToricRefinement L'' (levelChartStep C j₀ N ν h ζ w') z' w'' M) (ρ : HahnSeries ℝ κ) :
    HasResidueBound L x (((levelChartStep C j₀ N ν h ζ w').refine z' w'').shiftY j₀ ρ)
      (N * h.natDegree * d) :=
  hasResidueBound_shiftY_iff.2
    ((hres.step hC hX hN hPL hPd hm hm0 hy).refine (hX.isMonomialChart hC) hT)

end Singularity.Charts
