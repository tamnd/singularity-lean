/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelExpansion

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

/-- **The first level.** Let `C` be a monomial chart of `L`, `Q_0, …, Q_{n+1}` a key chain of `x` over `L` whose chain constants along `Q_0` are adapted, and `u = Q_0(x)`. Let `N ≥ 1` and `ν` give `|ϖ| = 1` for `ϖ = u^N / z^ν`, and let every `t ≥ 0` and `β` with `|u|^t = |z^β|` have `t = m N` and `β = m ν`. Then `Q_1(x) / z^γ = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} u^t` with `h` a residue polynomial of `ϖ`, each `e_t` a unit of `R` and each term of absolute value below `1`, and `N deg h = deg Q_1`.

Proof: the digits of `Q_1` along `Q_0` are constants `c_t`, adapted monomials of `C`, with `Q_1(x) = Σ_{t ≤ D} c_t u^t` for `D = deg Q_1`. Each term has absolute value at most the truncated value `μ = |u|^D`, attained at `t = 0` and at the top digit `c_D = 1`, and `|Q_1(x)| < μ`. So `IsMonomialChart.exists_div_eq_eval_add` gives the expansion with `γ = M ν`, and minimality is `absVal_coeff_lt_one`. -/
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
        ∑ t ∈ T, e t * zMonomial C (α t) * (Q 0).eval x ^ t ∧
      N * h.natDegree = (Q 1).natDegree := by
  classical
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
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hD.ne'] at hpow
    exact (lt_of_le_of_lt zero_le hlt).ne hpow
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
  rw [hc, eval_C] at hdig0
  have hcD : c D = 1 := by
    have h := qAdicDigit_eq_one hQ0 (by omega) (hQ.monic 1) (d := D) (by rw [hQ01, mul_one, hDdef])
    rw [hc] at h
    exact C_inj.1 (h.trans C_1.symm)
  have hcm : ∀ t ≤ D, c t ≠ 0 → IsMonomial C (c t) := fun t htD ht => by
    have hmem : c t ∈ chainConstants Q 0 (Q 1) := by
      simp only [chainConstants, Finset.mem_image, Finset.mem_range, hDdef]
      exact ⟨t, by omega, by rw [hc, coeff_C_zero]⟩
    exact (hconst _ hmem ht).1
  obtain ⟨M, h, T, e, α, hh, hT, heq, hDM, hhM⟩ := hC.exists_div_eq_eval_add hu0 hN h1 hmin hcm
    (fun t _ => by
      have h := absVal_digit_mul_le_qAdicAbs (x := x) hQ0 (by omega) (Q 1) t
      rwa [hc, eval_C, hu, hμ] at h)
    hdig0 (by rw [hcD, map_one, one_mul, hpow]) (by rw [← heval]; exact hlt)
    fun M hM q hq hqM hq1 i => absVal_coeff_lt_one hC hQ hN (hDdef.trans hM) hu h1 hq hqM hq1 i
  rw [← heval, hcD, one_mul] at heq
  exact ⟨h, (M : ℤ) • ν, T, e, α, hh, hT, heq, by rw [hhM, hDdef, hDM, Nat.mul_comm]⟩

/-- **The first level from the chain.** Let `C` be a monomial chart of `L`, `Q_0, …, Q_{n+1}` a key chain of `x` over `L` whose chain constants along `Q_0` are adapted, and `x` transcendental over `L` with `rr` and `s` unchanged in `L(x)` and residues separable. Then `u = Q_0(x)` carries the exchange data of Lemma V, with `h` read off from `Q_1`, and `Q_1(x) / m₁ = h(ϖ) + Σ_{t ∈ T} e_t z^{α_t} u^t` for a monomial `m₁ ≠ 0` of the exchanged chart, and `N deg h = deg Q_1`.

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
        ∑ t ∈ T, e t * zMonomial C (α t) * (Q 0).eval x ^ t ∧
      N * h.natDegree = (Q 1).natDegree := by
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
  obtain ⟨h, γ, T, e, α, hh, hT, heq, hdeg⟩ := hQ.exists_eval_div_eq hC hN h1 hmin hconst
  have hϖ : exchangeUnit C ((Q 0).eval x) N ν ∈ adjoinTuple L ![x] :=
    div_mem (pow_mem huL N) (le_adjoinTuple L _
      (prod_mem fun j _ => zpow_mem (hC.model.localRing_subset (hC.z_mem j)) _))
  obtain ⟨ζ, hX, -⟩ := hC.exists_isExchangeData hut (by rw [hfield]; exact hrr)
    (by rw [hfield]; exact hs)
    hQ.absVal_eval_zero_lt_one hN hgcd h1 hh (hsep _ hϖ h1.le)
  exact ⟨N, ν, h, ζ, C.w, zMonomial C γ, T, e, α, hX,
    hX.isMonomial_of_isMonomial ⟨1, isUnitIn_one, γ, by rw [one_mul, zMonomial]⟩,
    zMonomial_ne_zero hC.z_ne_zero γ, hT, heq, hdeg⟩

end IsKeyChain

end Singularity.Charts
