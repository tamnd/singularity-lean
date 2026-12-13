/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelZero

/-!
# The dominant part of an expansion in a monomial chart

Part of item LC4b-ii of the proof of Statement C. Let `C` be a monomial chart of `L`, `y ≠ 0`, and `N`, `ν` the least relation of `y`, with `ϖ = y^N / z^ν`. Let `Σ_{t ≤ D} c_t y^t` be a sum of monomials `c_t` of `C` whose terms have absolute value at most `μ`, with the bound attained at `t = 0` and `t = D`, and whose total has absolute value below `μ`. Divided by the dominant monomial `c_D z^{M ν}`, where `D = M N`, the sum is `h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y^t` with `h` monic over `R`, each `e_t` a unit of `R` and each term of absolute value below `1`. When the polynomials over `R` of degree below `M` that are small at `ϖ` have small coefficients, `h` is a residue polynomial of `ϖ`.

## Main results

* `Charts.IsMonomialChart.exists_div_eq_eval_add`: the expansion `(Σ_{t ≤ D} c_t y^t) / (c_D z^{M ν}) = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y^t` with `h` a residue polynomial of `ϖ`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **The dominant part.** Let `C` be a monomial chart of `L`, `y ≠ 0`, `N ≥ 1` and `ν` with `|ϖ| = 1` for `ϖ = y^N / z^ν`, and let every `t ≥ 0` and `β` with `|y|^t = |z^β|` have `t = m N` and `β = m ν`. Let `c_0, …, c_D` be monomials of `C` (or `0`) with `|c_t y^t| ≤ μ`, `|c_0| = |c_D y^D| = μ` and `|Σ_{t ≤ D} c_t y^t| < μ`, and suppose that whenever `D = M N`, every polynomial `q` over `R` of degree below `M` with `|q(ϖ)| < 1` has all coefficients of absolute value below `1` (`hsmall`). Then `D = M N` for some `M` and `(Σ_{t ≤ D} c_t y^t) / (c_D z^{M ν}) = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} y^t`, with `h` a residue polynomial of `ϖ` of degree `M`, each `e_t` a unit of `R` and each term of the sum of absolute value below `1`.

Proof: write `c_t = e_t z^{β_t}`. A dominant term, `|c_t y^t| = μ = |c_D y^D|`, has `|y|^{D - t} = |z^{β_t - β_D}|`, so `D - t = m N` and `β_t - β_D = m ν`; at `t = 0` this gives `D = M N`. With `t = s N` the term is `(e_t / e_D) ϖ^s` after division, and these make `h = Σ (e_t / e_D) T^s`, monic of degree `M`. The other terms make the sum, and `|h(ϖ)| < 1` by the ultrametric inequality. For minimality, divide `f` by `h` and apply the hypothesis to the remainder. -/
theorem IsMonomialChart.exists_div_eq_eval_add (hC : IsMonomialChart L C) {y : HahnSeries ℝ κ}
    (hy : y ≠ 0) {N : ℕ} {ν : Fin C.r → ℤ} (hN : 0 < N)
    (h1 : absVal (exchangeUnit C y N ν) = 1)
    (hmin : ∀ (t : ℕ) (β : Fin C.r → ℤ), absVal y ^ t = absVal (zMonomial C β) →
      ∃ m : ℕ, t = m * N ∧ β = (m : ℤ) • ν)
    {D : ℕ} {c : ℕ → HahnSeries ℝ κ} {μ : ℝ≥0} (hc : ∀ t ≤ D, c t ≠ 0 → IsMonomial C (c t))
    (hle : ∀ t ≤ D, absVal (c t) * absVal y ^ t ≤ μ) (h0 : absVal (c 0) = μ)
    (hD : absVal (c D) * absVal y ^ D = μ)
    (hlt : absVal (∑ t ∈ Finset.range (D + 1), c t * y ^ t) < μ)
    (hsmall : ∀ M : ℕ, D = M * N → ∀ q : Polynomial (HahnSeries ℝ κ),
      (∀ i, q.coeff i ∈ C.ring) → q.natDegree < M →
      absVal (q.eval (exchangeUnit C y N ν)) < 1 → ∀ i, absVal (q.coeff i) < 1) :
    ∃ (M : ℕ) (h : Polynomial (HahnSeries ℝ κ)) (T : Finset ℕ) (e : ℕ → HahnSeries ℝ κ)
      (α : ℕ → Fin C.r → ℤ),
      IsResidueMinpoly C (exchangeUnit C y N ν) h ∧
      (∀ t ∈ T, IsUnitIn C.ring (e t) ∧ absVal (e t * zMonomial C (α t) * y ^ t) < 1) ∧
      (∑ t ∈ Finset.range (D + 1), c t * y ^ t) / (c D * zMonomial C ((M : ℤ) • ν)) =
        h.eval (exchangeUnit C y N ν) + ∑ t ∈ T, e t * zMonomial C (α t) * y ^ t ∧
      D = M * N ∧ h.natDegree = M := by
  classical
  have hz := hC.z_ne_zero
  have hA := hC.model.2.2.2
  have hμpos : 0 < μ := lt_of_le_of_lt zero_le hlt
  have hay : absVal y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hcD0 : c D ≠ 0 := fun h => by
    rw [h, map_zero, zero_mul] at hD
    exact hμpos.ne hD
  have hc0 : c 0 ≠ 0 := fun h => by
    rw [h, map_zero] at h0
    exact hμpos.ne h0
  have hcm : ∀ t, ∃ (e : HahnSeries ℝ κ) (β : Fin C.r → ℤ),
      t ≤ D → c t ≠ 0 → IsUnitIn C.ring e ∧ c t = e * zMonomial C β := fun t => by
    by_cases ht : t ≤ D ∧ c t ≠ 0
    · obtain ⟨e, he, m, hm⟩ := hc t ht.1 ht.2
      exact ⟨e, m, fun _ _ => ⟨he, hm⟩⟩
    · exact ⟨1, 0, fun h h' => absurd ⟨h, h'⟩ ht⟩
  choose e β hcm using hcm
  have hcabs : ∀ t ≤ D, c t ≠ 0 → absVal (c t) = absVal (zMonomial C (β t)) := fun t htD ht => by
    rw [(hcm t htD ht).2, map_mul, ((isUnitIn_localRing_iff hA).1 (hcm t htD ht).1).2, one_mul]
  have heD0 : e D ≠ 0 := (hcm D le_rfl hcD0).1.2.1
  have hZD : absVal (zMonomial C (β D)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (zMonomial_ne_zero hz _)
  have hrel : ∀ t ≤ D, c t ≠ 0 → absVal (c t) * absVal y ^ t = μ →
      ∃ m : ℕ, D - t = m * N ∧ β t - β D = (m : ℤ) • ν := fun t htD ht0 ht => by
    refine hmin (D - t) (β t - β D) (mul_right_cancel₀ (mul_ne_zero hZD (pow_ne_zero t hay)) ?_)
    have hsplit : zMonomial C (β t) = zMonomial C (β t - β D) * zMonomial C (β D) := by
      rw [← zMonomial_add hz, sub_add_cancel]
    have hpow : absVal y ^ D = absVal y ^ (D - t) * absVal y ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htD]
    rw [← hD, hcabs t htD ht0, hcabs D le_rfl hcD0, hsplit, map_mul, hpow] at ht
    calc absVal y ^ (D - t) * (absVal (zMonomial C (β D)) * absVal y ^ t)
        = absVal (zMonomial C (β D)) * (absVal y ^ (D - t) * absVal y ^ t) := by ring
      _ = _ := ht.symm
      _ = _ := by ring
  obtain ⟨M, hM, -⟩ := hrel 0 (Nat.zero_le _) hc0 (by rw [pow_zero, mul_one, h0])
  rw [Nat.sub_zero] at hM
  have hS : ∀ t ≤ D, c t ≠ 0 → absVal (c t) * absVal y ^ t = μ →
      t / N * N = t ∧ t / N ≤ M ∧ β t - β D = ((M : ℤ) - ((t / N : ℕ) : ℤ)) • ν :=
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
      (fun t => c t ≠ 0 ∧ absVal (c t) * absVal y ^ t = μ) := ⟨_, rfl⟩
  have hSmem : ∀ t, t ∈ S ↔ t ≤ D ∧ c t ≠ 0 ∧ absVal (c t) * absVal y ^ t = μ := fun t => by
    rw [hSdef, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff]
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℕ, T = ((Finset.range (D + 1)).filter
      (fun t => ¬(c t ≠ 0 ∧ absVal (c t) * absVal y ^ t = μ))).filter (fun t => c t ≠ 0) :=
    ⟨_, rfl⟩
  have hden : c D * zMonomial C ((M : ℤ) • ν) ≠ 0 := mul_ne_zero hcD0 (zMonomial_ne_zero hz _)
  have hdenabs : absVal (c D * zMonomial C ((M : ℤ) • ν)) = μ := by
    have hw := h1
    rw [exchangeUnit, map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2
      (zMonomial_ne_zero hz ν)), map_pow] at hw
    rw [map_mul, zMonomial_zsmul, zpow_natCast, map_pow, ← hw, ← pow_mul, mul_comm N M, ← hM, hD]
  have hSeq : ∀ t ∈ S, c t * y ^ t / (c D * zMonomial C ((M : ℤ) • ν)) =
      e t * (e D)⁻¹ * exchangeUnit C y N ν ^ (t / N) := fun t ht => by
    obtain ⟨htD, ht0, htμ⟩ := (hSmem t).1 ht
    obtain ⟨h1', -, hβ⟩ := hS t htD ht0 htμ
    have key := zMonomial_mul_pow_eq_mul_exchangeUnit hz y N M (t / N) ν
    rw [h1'] at key
    have hβt : zMonomial C (β t) =
        zMonomial C (β D) * zMonomial C (((M : ℤ) - ((t / N : ℕ) : ℤ)) • ν) := by
      rw [← zMonomial_add hz, ← hβ]
      congr 1
      abel
    rw [div_eq_iff hden, (hcm t htD ht0).2, (hcm D le_rfl hcD0).2]
    linear_combination e t * y ^ t * hβt + e t * zMonomial C (β D) * key -
      exchangeUnit C y N ν ^ (t / N) * zMonomial C (β D) * zMonomial C ((M : ℤ) • ν) *
        inv_mul_cancel_right₀ heD0 (e t)
  have hTeq : ∀ t ≤ D, c t ≠ 0 → c t * y ^ t / (c D * zMonomial C ((M : ℤ) • ν)) =
      e t * (e D)⁻¹ * zMonomial C (β t - β D - (M : ℤ) • ν) * y ^ t := fun t htD ht0 => by
    have hsplit : zMonomial C (β t) = zMonomial C (β t - β D - (M : ℤ) • ν) *
        zMonomial C (β D) * zMonomial C ((M : ℤ) • ν) := by
      rw [← zMonomial_add hz, ← zMonomial_add hz]
      congr 1
      abel
    rw [div_eq_iff hden, (hcm t htD ht0).2, (hcm D le_rfl hcD0).2]
    linear_combination e t * y ^ t * hsplit - zMonomial C (β t - β D - (M : ℤ) • ν) *
      zMonomial C (β D) * zMonomial C ((M : ℤ) • ν) * y ^ t * inv_mul_cancel_right₀ heD0 (e t)
  have hDS : D ∈ S := (hSmem D).2 ⟨le_rfl, hcD0, hD⟩
  have hDN : D / N = M := by rw [hM, Nat.mul_div_cancel _ hN]
  obtain ⟨H, hH⟩ : ∃ H : Polynomial (HahnSeries ℝ κ),
      H = ∑ t ∈ S, Polynomial.C (e t * (e D)⁻¹) * X ^ (t / N) := ⟨_, rfl⟩
  have hrest : (∑ t ∈ S.erase D, Polynomial.C (e t * (e D)⁻¹) * X ^ (t / N)).degree <
      (X ^ M : Polynomial (HahnSeries ℝ κ)).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe M)).2
      fun t ht => (degree_C_mul_X_pow_le _ _).trans_lt ?_)
    obtain ⟨htD', htS⟩ := Finset.mem_erase.1 ht
    obtain ⟨htD, ht0, htμ⟩ := (hSmem t).1 htS
    obtain ⟨h1', h2', -⟩ := hS t htD ht0 htμ
    have htM : t / N < M := lt_of_le_of_ne h2' fun h => htD' (by rw [hM, ← h1', h])
    exact WithBot.coe_lt_coe.2 htM
  have hsplit : H = X ^ M + ∑ t ∈ S.erase D, Polynomial.C (e t * (e D)⁻¹) * X ^ (t / N) := by
    rw [hH, ← Finset.add_sum_erase S _ hDS, mul_inv_cancel₀ heD0, map_one, one_mul, hDN]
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
    · obtain ⟨htD, ht0, -⟩ := (hSmem t).1 ht
      exact mul_mem (hcm t htD ht0).1.1 (hcm D le_rfl hcD0).1.2.2
    · exact Subalgebra.zero_mem _
  have hHeval : H.eval (exchangeUnit C y N ν) =
      ∑ t ∈ S, e t * (e D)⁻¹ * exchangeUnit C y N ν ^ (t / N) := by
    rw [hH, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hid : (∑ t ∈ Finset.range (D + 1), c t * y ^ t) / (c D * zMonomial C ((M : ℤ) • ν)) =
      H.eval (exchangeUnit C y N ν) +
        ∑ t ∈ T, e t * (e D)⁻¹ * zMonomial C (β t - β D - (M : ℤ) • ν) * y ^ t := by
    have hsplit' := Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1))
      (fun t => c t ≠ 0 ∧ absVal (c t) * absVal y ^ t = μ)
      (fun t => c t * y ^ t / (c D * zMonomial C ((M : ℤ) • ν)))
    have hne := Finset.sum_filter_of_ne (s := (Finset.range (D + 1)).filter
      (fun t => ¬(c t ≠ 0 ∧ absVal (c t) * absVal y ^ t = μ))) (p := fun t => c t ≠ 0)
      (f := fun t => c t * y ^ t / (c D * zMonomial C ((M : ℤ) • ν)))
      (fun t _ hf h0 => hf (by simp only [h0, zero_mul, zero_div]))
    rw [Finset.sum_div, ← hsplit', ← hSdef, ← hne, ← hTdef, hHeval]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl hSeq) (Finset.sum_congr rfl fun t ht => by
      rw [hTdef, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at ht
      exact hTeq t (Nat.lt_add_one_iff.1 ht.1.1) ht.2)
  have hTlt : ∀ t ∈ T, IsUnitIn C.ring (e t * (e D)⁻¹) ∧
      absVal (e t * (e D)⁻¹ * zMonomial C (β t - β D - (M : ℤ) • ν) * y ^ t) < 1 :=
    fun t ht => by
    rw [hTdef, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨⟨htD, hnp⟩, ht0⟩ := ht
    have htD' := Nat.lt_add_one_iff.1 htD
    refine ⟨isUnitIn_mul (hcm t htD' ht0).1 (isUnitIn_inv (hcm D le_rfl hcD0).1), ?_⟩
    rw [← hTeq t htD' ht0, map_div₀, map_mul, map_pow, hdenabs, div_lt_one hμpos]
    exact lt_of_le_of_ne (hle t htD') fun h => hnp ⟨ht0, h⟩
  have hHlt : absVal (H.eval (exchangeUnit C y N ν)) < 1 := by
    rw [eq_sub_of_add_eq hid.symm]
    refine absVal.map_sub_lt ?_ (absVal.map_sum_lt one_ne_zero fun t ht => (hTlt t ht).2)
    rw [map_div₀, hdenabs, div_lt_one hμpos]
    exact hlt
  refine ⟨M, H, T, fun t => e t * (e D)⁻¹, fun t => β t - β D - (M : ℤ) • ν,
    ⟨hmonic, hHR, hHlt, fun f hf hf1 => ?_⟩, hTlt, hid, hM, hdeg⟩
  have hgq := coeff_divByMonic_modByMonic_mem hmonic hHR hf
  refine ⟨f /ₘ H, f %ₘ H, fun i => (hgq i).1, fun i => ⟨(hgq i).2, ?_⟩,
    by rw [add_comm]; exact (modByMonic_add_div f H).symm⟩
  have hH1 : H ≠ 1 := fun h => by
    rw [h, eval_one, map_one] at hHlt
    exact lt_irrefl _ hHlt
  refine hsmall M hM (f %ₘ H) (fun i => (hgq i).2)
    ((natDegree_modByMonic_lt f hmonic hH1).trans_eq hdeg) ?_ i
  rw [eq_sub_of_add_eq (modByMonic_add_div f H), eval_sub, eval_mul]
  refine absVal.map_sub_lt hf1 ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right' (absVal_eval_le_one_of_coeff_mem hA (fun i => (hgq i).1)
    h1.le)).trans_lt hHlt

end Singularity.Charts
