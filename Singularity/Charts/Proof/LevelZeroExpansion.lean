/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelZero

/-!
# The expansion at the first level of a key chain

Part (b) of item LC4b-iii of the proof of Statement C, second half. Let `C` be a monomial chart of `L`, `Q_0, …, Q_{n+1}` a key chain of `x` over `L` whose chain constants along `Q_0` are adapted, `u = Q_0(x)`, and `N`, `ν` the least relation of `u`, with `ϖ = u^N / z^ν`. The dominant digits of `Q_1` along `Q_0` give a monic `h` with `Q_1(x) / z^{Mν} = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} u^t`, every term of the sum of absolute value below `1`, and `h` is a residue polynomial of `ϖ`.

## Main results

* `Charts.IsKeyChain.exists_eval_div_eq`: the expansion `Q_1(x) / z^γ = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} u^t` with `h` a residue polynomial of `ϖ`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace IsKeyChain

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {x : HahnSeries ℝ κ} {n : ℕ}
  {Q : Fin (n + 2) → Polynomial (HahnSeries ℝ κ)}

/-- **The first level.** Let `C` be a monomial chart of `L`, `Q_0, …, Q_{n+1}` a key chain of `x` over `L` whose chain constants along `Q_0` are adapted, and `u = Q_0(x)`. Let `N ≥ 1` and `ν` give `|ϖ| = 1` for `ϖ = u^N / z^ν`, and let every `t ≥ 0` and `β` with `|u|^t = |z^β|` have `t = m N` and `β = m ν`. Then `Q_1(x) / z^γ = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} u^t` with `h` a residue polynomial of `ϖ`, each `e_t` a unit of `R` and each term of absolute value below `1`.

Proof: the digits of `Q_1` along `Q_0` are constants `c_t = e_t z^{β_t}`. The truncated value `μ` is `|u|^{deg Q_1}`, attained at `t = 0` and `t = deg Q_1`, so `deg Q_1 = M N`. A dominant digit, `|c_t u^t| = μ`, has `t = s N` and `β_t = (M - s) ν`, and contributes `e_t ϖ^s` to `Q_1(x) / z^{M ν}`; these make `h = Σ e_t T^s`, monic of degree `M`. The other digits make the sum. Minimality is `absVal_coeff_lt_one` for the remainder of `f` by `h`. -/
theorem exists_eval_div_eq (hC : IsMonomialChart L C) (hQ : IsKeyChain L x (n + 1) Q)
    {N : ℕ} {ν : Fin C.r → ℤ} (hN : 0 < N)
    (h1 : absVal (exchangeUnit C ((Q 0).eval x) N ν) = 1)
    (hmin : ∀ (t : ℕ) (β : Fin C.r → ℤ), absVal ((Q 0).eval x) ^ t = absVal (zMonomial C β) →
      ∃ m : ℕ, t = m * N ∧ β = (m : ℤ) • ν)
    (hconst : ∀ c ∈ chainConstants Q 0 (Q 1), c ≠ 0 → IsAdapted C c) :
    ∃ (h : Polynomial (HahnSeries ℝ κ)) (γ : Fin C.r → ℤ) (T : Finset ℕ)
      (e : ℕ → HahnSeries ℝ κ) (α : ℕ → Fin C.r → ℤ),
      IsResidueMinpoly C (exchangeUnit C ((Q 0).eval x) N ν) h ∧
      (∀ t ∈ T, IsUnitIn C.ring (e t) ∧
        absVal (e t * zMonomial C (α t) * (Q 0).eval x ^ t) < 1) ∧
      (Q 1).eval x / zMonomial C γ = h.eval (exchangeUnit C ((Q 0).eval x) N ν) +
        ∑ t ∈ T, e t * zMonomial C (α t) * (Q 0).eval x ^ t := by
  classical
  have hz := hC.z_ne_zero
  have hA := hC.model.2.2.2
  have hQ0 : (Q 0).Monic := hQ.monic 0
  have hQ01 : (Q 0).natDegree = 1 := hQ.natDegree_zero
  have hD : 0 < (Q 1).natDegree := hQ.natDegree_pos 1
  have hlt := hQ.absVal_eval_lt 0
  have hdig0 := hQ.absVal_digit_zero_eq 0
  have hpow := hQ.absVal_pow_eq 0
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hlt hdig0 hpow
  rw [hQ01, Nat.div_one] at hpow
  obtain ⟨u, hu⟩ : ∃ u, (Q 0).eval x = u := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, (Q 1).natDegree = D := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, qAdicAbs x (Q 0) (Q 1) = μ := ⟨_, rfl⟩
  rw [hu] at h1 hmin hpow ⊢
  rw [hμ] at hlt hdig0 hpow
  rw [hDdef] at hD hpow
  have hμpos : 0 < μ := lt_of_le_of_lt zero_le hlt
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hD.ne'] at hpow
    exact hμpos.ne hpow
  have hau : absVal u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
  obtain ⟨c, hc⟩ : ∃ c : ℕ → HahnSeries ℝ κ,
      ∀ t, qAdicDigit (Q 0) (Q 1) t = Polynomial.C (c t) :=
    ⟨fun t => (qAdicDigit (Q 0) (Q 1) t).coeff 0, fun t => eq_C_of_natDegree_eq_zero (by
      have h := natDegree_modByMonic_lt ((Q 1) /ₘ (Q 0) ^ t) hQ0 fun h => by
        rw [h, natDegree_one] at hQ01
        exact zero_ne_one hQ01
      rw [hQ01] at h
      exact Nat.lt_one_iff.1 h)⟩
  have heval : (Q 1).eval x = ∑ t ∈ Finset.range (D + 1), c t * u ^ t := by
    have h := congrArg (eval x) (sum_qAdicDigit hQ0 (by omega) (Q 1))
    simp only [eval_finsetSum, eval_mul, eval_pow, hc, eval_C, hu, hDdef] at h
    exact h
  have hle : ∀ t, absVal (c t) * absVal u ^ t ≤ μ := fun t => by
    have h := absVal_digit_mul_le_qAdicAbs (x := x) hQ0 (by omega) (Q 1) t
    rwa [hc, eval_C, hu, hμ] at h
  rw [hc, eval_C] at hdig0
  have hcD : c D = 1 := by
    have h := qAdicDigit_eq_one hQ0 (by omega) (hQ.monic 1) (d := D) (by rw [hQ01, mul_one, hDdef])
    rw [hc] at h
    exact C_inj.1 (h.trans C_1.symm)
  have hcm : ∀ t, ∃ (e : HahnSeries ℝ κ) (β : Fin C.r → ℤ),
      c t ≠ 0 → IsUnitIn C.ring e ∧ c t = e * zMonomial C β := fun t => by
    by_cases ht : c t = 0
    · exact ⟨1, 0, fun h => absurd ht h⟩
    rcases le_or_gt t D with htD | htD
    · have hmem : c t ∈ chainConstants Q 0 (Q 1) := by
        simp only [chainConstants, Finset.mem_image, Finset.mem_range, hDdef]
        exact ⟨t, by omega, by rw [hc, coeff_C_zero]⟩
      obtain ⟨e, he, m, hm⟩ := (hconst _ hmem ht).1
      exact ⟨e, m, fun _ => ⟨he, hm⟩⟩
    · have h : qAdicDigit (Q 0) (Q 1) t = 0 :=
        qAdicDigit_eq_zero_of_lt hQ0 (by rw [hQ01, mul_one, hDdef]; exact htD)
      rw [hc, C_eq_zero] at h
      exact absurd h ht
  choose e β hcm using hcm
  have he1 : ∀ t, c t ≠ 0 → absVal (e t) = 1 := fun t ht =>
    ((isUnitIn_localRing_iff hA).1 (hcm t ht).1).2
  have hrel : ∀ t, t ≤ D → c t ≠ 0 → absVal (c t) * absVal u ^ t = μ →
      ∃ m : ℕ, D - t = m * N ∧ β t = (m : ℤ) • ν := fun t htD ht0 ht => by
    refine hmin (D - t) (β t) ?_
    rw [(hcm t ht0).2, map_mul, he1 t ht0, one_mul, ← hpow, ← Nat.sub_add_cancel htD,
      pow_add] at ht
    exact (mul_right_cancel₀ (pow_ne_zero t hau) ht).symm
  have hc0 : c 0 ≠ 0 := fun h => by
    rw [h, map_zero] at hdig0
    exact hμpos.ne hdig0
  obtain ⟨M, hM, -⟩ := hrel 0 (Nat.zero_le _) hc0 (by rw [pow_zero, mul_one, hdig0])
  rw [Nat.sub_zero] at hM
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hM
    omega
  have hS : ∀ t, t ≤ D → c t ≠ 0 → absVal (c t) * absVal u ^ t = μ →
      t / N * N = t ∧ t / N ≤ M ∧ β t = ((M : ℤ) - ((t / N : ℕ) : ℤ)) • ν :=
    fun t htD ht0 ht => by
    obtain ⟨m, hm, hβ⟩ := hrel t htD ht0 ht
    have hmM : m ≤ M := Nat.le_of_mul_le_mul_right (by omega : m * N ≤ M * N) hN
    have ht' : t = (M - m) * N := by
      rw [Nat.sub_mul]
      omega
    have htN : t / N = M - m := by rw [ht', Nat.mul_div_cancel _ hN]
    refine ⟨by rw [htN, ← ht'], by omega, ?_⟩
    rw [hβ, htN, Nat.cast_sub hmM, sub_sub_cancel]
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = (Finset.range (D + 1)).filter
      (fun t => c t ≠ 0 ∧ absVal (c t) * absVal u ^ t = μ) := ⟨_, rfl⟩
  have hSmem : ∀ t, t ∈ S ↔ t ≤ D ∧ c t ≠ 0 ∧ absVal (c t) * absVal u ^ t = μ := fun t => by
    rw [hSdef, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℕ, T = ((Finset.range (D + 1)).filter
      (fun t => ¬(c t ≠ 0 ∧ absVal (c t) * absVal u ^ t = μ))).filter (fun t => c t ≠ 0) :=
    ⟨_, rfl⟩
  have hZ0 : zMonomial C ((M : ℤ) • ν) ≠ 0 := zMonomial_ne_zero hz _
  have hγabs : absVal (zMonomial C ((M : ℤ) • ν)) = μ := by
    have hw := h1
    rw [exchangeUnit, map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2
      (zMonomial_ne_zero hz ν)), map_pow] at hw
    rw [zMonomial_zsmul, zpow_natCast, map_pow, ← hw, ← pow_mul, ← hpow, hM, mul_comm]
  have hSeq : ∀ t ∈ S, c t * u ^ t / zMonomial C ((M : ℤ) • ν) =
      e t * exchangeUnit C u N ν ^ (t / N) := fun t ht => by
    obtain ⟨htD, ht0, htμ⟩ := (hSmem t).1 ht
    obtain ⟨h1', -, hβ⟩ := hS t htD ht0 htμ
    have key := zMonomial_mul_pow_eq_mul_exchangeUnit hz u N M (t / N) ν
    rw [h1'] at key
    rw [div_eq_iff hZ0, (hcm t ht0).2, hβ]
    linear_combination e t * key
  have hTeq : ∀ t, c t ≠ 0 → c t * u ^ t / zMonomial C ((M : ℤ) • ν) =
      e t * zMonomial C (β t - (M : ℤ) • ν) * u ^ t := fun t ht0 => by
    rw [(hcm t ht0).2, sub_eq_add_neg, zMonomial_add hz, ← neg_one_smul ℤ ((M : ℤ) • ν),
      zMonomial_zsmul (-1) ((M : ℤ) • ν), zpow_neg_one, div_eq_mul_inv]
    ring
  have hDS : D ∈ S :=
    (hSmem D).2 ⟨le_rfl, by rw [hcD]; exact one_ne_zero, by rw [hcD, map_one, one_mul, hpow]⟩
  have hDN : D / N = M := by rw [hM, Nat.mul_div_cancel _ hN]
  have heD : e D = 1 := by
    obtain ⟨-, -, hβ⟩ := hS D le_rfl (by rw [hcD]; exact one_ne_zero)
      (by rw [hcD, map_one, one_mul, hpow])
    have h' := (hcm D (by rw [hcD]; exact one_ne_zero)).2
    rw [hβ, hDN, sub_self, zero_smul, zMonomial_zero, mul_one, hcD] at h'
    exact h'.symm
  obtain ⟨H, hH⟩ : ∃ H : Polynomial (HahnSeries ℝ κ),
      H = ∑ t ∈ S, Polynomial.C (e t) * X ^ (t / N) := ⟨_, rfl⟩
  have hrest : (∑ t ∈ S.erase D, Polynomial.C (e t) * X ^ (t / N)).degree <
      (X ^ M : Polynomial (HahnSeries ℝ κ)).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe M)).2
      fun t ht => (degree_C_mul_X_pow_le _ _).trans_lt ?_)
    obtain ⟨htD', htS⟩ := Finset.mem_erase.1 ht
    obtain ⟨htD, ht0, htμ⟩ := (hSmem t).1 htS
    obtain ⟨h1', h2', -⟩ := hS t htD ht0 htμ
    have htM : t / N < M := lt_of_le_of_ne h2' fun h => htD' (by rw [hM, ← h1', h])
    exact WithBot.coe_lt_coe.2 htM
  have hsplit : H = X ^ M + ∑ t ∈ S.erase D, Polynomial.C (e t) * X ^ (t / N) := by
    rw [hH, ← Finset.add_sum_erase S _ hDS, heD, map_one, one_mul, hDN]
  have hmonic : H.Monic := by
    rw [hsplit]
    exact (monic_X_pow M).add_of_left hrest
  have hdeg : H.natDegree = M := by
    rw [hsplit, natDegree_add_eq_left_of_degree_lt hrest, natDegree_X_pow]
  have hHR : ∀ i, H.coeff i ∈ C.ring := fun i => by
    rw [hH, finsetSum_coeff]
    refine Subalgebra.sum_mem _ fun t ht => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact (hcm t ((hSmem t).1 ht).2.1).1.1
    · exact Subalgebra.zero_mem _
  have hHeval : H.eval (exchangeUnit C u N ν) = ∑ t ∈ S, e t * exchangeUnit C u N ν ^ (t / N) := by
    rw [hH, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hid : (Q 1).eval x / zMonomial C ((M : ℤ) • ν) = H.eval (exchangeUnit C u N ν) +
      ∑ t ∈ T, e t * zMonomial C (β t - (M : ℤ) • ν) * u ^ t := by
    have hsplit' := Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1))
      (fun t => c t ≠ 0 ∧ absVal (c t) * absVal u ^ t = μ)
      (fun t => c t * u ^ t / zMonomial C ((M : ℤ) • ν))
    have hne := Finset.sum_filter_of_ne (s := (Finset.range (D + 1)).filter
      (fun t => ¬(c t ≠ 0 ∧ absVal (c t) * absVal u ^ t = μ))) (p := fun t => c t ≠ 0)
      (f := fun t => c t * u ^ t / zMonomial C ((M : ℤ) • ν))
      (fun t _ hf h0 => hf (by simp only [h0, zero_mul, zero_div]))
    rw [heval, Finset.sum_div, ← hsplit', ← hSdef, ← hne, ← hTdef, hHeval]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl hSeq) (Finset.sum_congr rfl fun t ht =>
      hTeq t (by rw [hTdef] at ht; exact (Finset.mem_filter.1 ht).2))
  have hTlt : ∀ t ∈ T, IsUnitIn C.ring (e t) ∧
      absVal (e t * zMonomial C (β t - (M : ℤ) • ν) * u ^ t) < 1 := fun t ht => by
    rw [hTdef, Finset.mem_filter, Finset.mem_filter] at ht
    obtain ⟨⟨-, hnp⟩, ht0⟩ := ht
    refine ⟨(hcm t ht0).1, ?_⟩
    rw [← hTeq t ht0, map_div₀, map_mul, map_pow, hγabs, div_lt_one hμpos]
    exact lt_of_le_of_ne (hle t) fun h => hnp ⟨ht0, h⟩
  have hHlt : absVal (H.eval (exchangeUnit C u N ν)) < 1 := by
    rw [eq_sub_of_add_eq hid.symm]
    refine absVal.map_sub_lt ?_ (absVal.map_sum_lt one_ne_zero fun t ht => (hTlt t ht).2)
    rw [map_div₀, hγabs, div_lt_one hμpos]
    exact hlt
  refine ⟨H, (M : ℤ) • ν, T, e, fun t => β t - (M : ℤ) • ν,
    ⟨hmonic, hHR, hHlt, fun f hf hf1 => ?_⟩, hTlt, hid⟩
  have hgq := coeff_divByMonic_modByMonic_mem hmonic hHR hf
  refine ⟨f /ₘ H, f %ₘ H, fun i => (hgq i).1, fun i => ⟨(hgq i).2, ?_⟩,
    by rw [add_comm]; exact (modByMonic_add_div f H).symm⟩
  refine absVal_coeff_lt_one hC hQ hN (hDdef.trans hM) hu h1 (fun i => (hgq i).2)
    ((natDegree_modByMonic_lt f hmonic fun h' => by
      rw [h', natDegree_one] at hdeg
      omega).trans_eq hdeg) ?_ i
  rw [eq_sub_of_add_eq (modByMonic_add_div f H), eval_sub, eval_mul]
  refine absVal.map_sub_lt hf1 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (absVal_eval_le_one_of_coeff_mem hA (fun i => (hgq i).1)
    h1.le)).trans_lt hHlt

/-- **The first level from the chain.** Let `C` be a monomial chart of `L`, `Q_0, …, Q_{n+1}` a key chain of `x` over `L` whose chain constants along `Q_0` are adapted, and `x` transcendental over `L` with `rr` and `s` unchanged in `L(x)` and residues separable. Then `u = Q_0(x)` carries the exchange data of Lemma V, with `h` read off from `Q_1`, and `Q_1(x) / m₁ = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} u^t` for a monomial `m₁ ≠ 0` of the exchanged chart.

Proof: `u = x + a` with `a ∈ L`, so `u` is transcendental and `L(u) = L(x)`. `N` and `ν` are the least relation of `u` (`IsMonomialChart.exists_exchangeRelation`), `h` and the expansion come from `exists_eval_div_eq`, and the rest of the Lemma V data from `IsMonomialChart.exists_isExchangeData`; `m₁ = z^γ` is a monomial of `C`, hence of the exchanged chart. -/
theorem exists_isExchangeData_zero (hC : IsMonomialChart L C) (hQ : IsKeyChain L x (n + 1) Q)
    (hx : Transcendental L x) (hrr : ratRank (adjoinTuple L ![x]) = ratRank L)
    (hs : residueTrdeg (adjoinTuple L ![x]) = residueTrdeg L)
    (hsep : ∀ f ∈ adjoinTuple L ![x], absVal f ≤ 1 →
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => residue (C.w l))) (residue f))
    (hconst : ∀ c ∈ chainConstants Q 0 (Q 1), c ≠ 0 → IsAdapted C c) :
    ∃ (N : ℕ) (ν : Fin C.r → ℤ) (h : Polynomial (HahnSeries ℝ κ)) (ζ : Fin C.r → HahnSeries ℝ κ)
      (w' : Fin C.s → HahnSeries ℝ κ) (m₁ : HahnSeries ℝ κ) (T : Finset ℕ)
      (e : ℕ → HahnSeries ℝ κ) (α : ℕ → Fin C.r → ℤ),
      IsExchangeData L C ((Q 0).eval x) N ν h ζ w' ∧
      IsMonomial (exchangeChart C ((Q 0).eval x) N ν h ζ w') m₁ ∧ m₁ ≠ 0 ∧
      (∀ t ∈ T, IsUnitIn C.ring (e t) ∧
        absVal (e t * zMonomial C (α t) * (Q 0).eval x ^ t) < 1) ∧
      (Q 1).eval x / m₁ = h.eval (exchangeUnit C ((Q 0).eval x) N ν) +
        ∑ t ∈ T, e t * zMonomial C (α t) * (Q 0).eval x ^ t := by
  have hcL : (Q 0).coeff 0 ∈ L := hQ.coeff_mem 0 0
  have hu : (Q 0).eval x = x + (Q 0).coeff 0 := by
    conv_lhs => rw [(hQ.monic 0).eq_X_add_C hQ.natDegree_zero]
    rw [eval_add, eval_X, eval_C]
  have hut : Transcendental L ((Q 0).eval x) := by
    have h := hx.aeval (X + Polynomial.C (⟨_, hcL⟩ : L))
      (by rw [natDegree_X_add_C]; exact one_ne_zero)
      (by rw [leadingCoeff_X_add_C]; exact one_mem _)
    rw [hu]
    convert h using 1
    rw [map_add, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
  have hfield : adjoinTuple L ![(Q 0).eval x] = adjoinTuple L ![x] := by
    rw [hu]
    refine le_antisymm (adjoinTuple_add_le hcL) ?_
    have h := adjoinTuple_add_le (L := L) (y := x + (Q 0).coeff 0) (neg_mem hcL)
    rwa [add_neg_cancel_right] at h
  have huL : (Q 0).eval x ∈ adjoinTuple L ![x] := by
    rw [← hfield]
    exact mem_adjoinTuple L ![_] 0
  obtain ⟨N, ν, hN, hgcd, h1, hmin⟩ :=
    hC.exists_exchangeRelation (le_adjoinTuple L _) hrr huL hut.ne_zero
  obtain ⟨h, γ, T, e, α, hh, hT, heq⟩ := hQ.exists_eval_div_eq hC hN h1 hmin hconst
  have hϖ : exchangeUnit C ((Q 0).eval x) N ν ∈ adjoinTuple L ![x] :=
    div_mem (pow_mem huL N) (le_adjoinTuple L _
      (prod_mem fun j _ => zpow_mem (hC.model.localRing_subset (hC.z_mem j)) _))
  obtain ⟨ζ, hX, -⟩ := hC.exists_isExchangeData hut (by rw [hfield]; exact hrr)
    (by rw [hfield]; exact hs)
    hQ.absVal_eval_zero_lt_one hN hgcd h1 hh (hsep _ hϖ h1.le)
  exact ⟨N, ν, h, ζ, C.w, zMonomial C γ, T, e, α, hX,
    hX.isMonomial_of_isMonomial ⟨1, isUnitIn_one, γ, by rw [one_mul, zMonomial]⟩,
    zMonomial_ne_zero hC.z_ne_zero γ, hT, heq⟩

end IsKeyChain

end Singularity.Charts
