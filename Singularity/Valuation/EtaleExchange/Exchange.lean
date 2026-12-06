/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.EtaleExchange.HasseBound

/-!
# The étale exchange: Theorem 9.10.3, parts 1 and 2

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Volume 9, Section 9.10 of the handbook. It proves the named statement `EtaleExchangeRoot` of `Singularity.Valuation.EtaleExchange.Basic`, that is Theorem 9.10.3, parts 1 and 2, for an arbitrary subfield `K` of the big field `𝕄 = HahnSeries ℝ k`, with `𝕄` algebraically closed.

## Main results

* **Hensel's lemma, in contraction form** (the form of Lemma 10.9.3 that the proof uses). `exists_root_of_contraction`: let `L` be a closed subfield and let `P ∈ L[X]` with `P_1 = 1`, `ν(P_0) ≥ ρ + δ` and `ν(P_{m+1}) ≥ δ - m ρ` for `m ≥ 1`, where `δ > 0`. Then `P` has a root `E ∈ L` with `ν(E) ≥ ρ` and `P'(E) ≠ 0`.
* **Lemma 9.10.2, the inclusion `L_V ⊆ L_{V*}`.** `mem_Lsub_of_perturb`: let `V* ∈ L_V` with `ν(V* - V) ≥ Λ + ε` and `ε > 0`. Then `V ∈ L_{V*}`.
* **Theorem 9.10.3, parts 1 and 2.** `exists_simple_root` and `etaleExchangeRoot_holds : EtaleExchangeRoot`.

## The proof of Theorem 9.10.3

The proof follows Steps 1 to 6 of the handbook. Put `β = ν(D ℓ)` and `c₀ = ν(ℓ) - β ≤ Λ`. Choose `ℓ' = A(V)/C(V)` in `K(V)` very near `ℓ`. Then `ν(D ℓ') = β`, and the polynomial `f = A - ℓ C` has `ν(f'(V)) = ν(C(V)) + β` and `ν(f(V)) > ν(f'(V)) + ρ + 1` with `ρ = 2Λ - c₀ + 1`. Lemma 9.4.2 bounds the higher Hasse derivatives of `f` at `V`. So the polynomial `P(W) = f(V + W)/f'(V)` satisfies the hypotheses of Hensel's lemma with `δ = 1`. Its root `E` gives `V* = V + E` with `f(V*) = 0`, `f'(V*) ≠ 0` and `ν(V* - V) ≥ ρ > Λ`. Lemma 9.10.2 then gives `V ∈ L_{V*}`.

The handbook scales `W` by an element `π ∈ K₀` with `ν(π) = ρ`. The contraction form of Hensel's lemma does not need this, so the hypothesis on `π` in `EtaleExchangeRoot` is not used.

## What is not proved

* Target T5 is not proved.
* Part 4 of Theorem 9.10.3 is not stated in Lean.

## References

* The handbook, Volume 9, Section 9.10 (Lemma 9.10.2 and Theorem 9.10.3), Section 9.4 (Lemmas 9.4.2 and 9.4.3) and Section 10.9 (Lemma 10.9.3).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5EtaleExchange

open Polynomial HahnSeries IntermediateField
open Singularity.T5TestTwoHahn Singularity.T5HenselInClosure

universe u

variable {k : Type*} [Field k]

/-! ### Hensel's lemma in contraction form -/

section Hensel

theorem zero_le_orderTop_natCast (n : ℕ) :
    ((0 : ℝ) : WithTop ℝ) ≤ (n : HahnSeries ℝ k).orderTop := by
  rw [← single_zero_natCast (Γ := ℝ) (R := k) n]
  by_cases h : (n : k) = 0
  · rw [h, single_eq_zero, orderTop_zero]
    exact le_top
  · rw [orderTop_single h]

theorem coe_le_orderTop_pow_sub_pow {E₁ E₂ : HahnSeries ℝ k} {ρ R : ℝ}
    (h₁ : (ρ : WithTop ℝ) ≤ E₁.orderTop) (h₂ : (ρ : WithTop ℝ) ≤ E₂.orderTop)
    (hR : (R : WithTop ℝ) ≤ (E₁ - E₂).orderTop) (m : ℕ) :
    ((R + m * ρ : ℝ) : WithTop ℝ) ≤ (E₁ ^ (m + 1) - E₂ ^ (m + 1)).orderTop := by
  induction m with
  | zero => simpa using hR
  | succ m ih =>
    have e : E₁ ^ (m + 1 + 1) - E₂ ^ (m + 1 + 1) =
        E₁ * (E₁ ^ (m + 1) - E₂ ^ (m + 1)) + E₂ ^ (m + 1) * (E₁ - E₂) := by ring
    rw [e]
    refine le_orderTop_add (coe_le_of_le (coe_le_orderTop_mul h₁ ih) ?_)
      (coe_le_of_le (coe_le_orderTop_mul (coe_le_orderTop_pow h₂ (m + 1)) hR) ?_)
    · push_cast
      linarith
    · push_cast
      linarith

/-- **The contraction.** If `ν(Q_{m+1}) ≥ δ - m ρ` for each `m`, then `Q` maps the ball `ν(E) ≥ ρ` into itself with the factor `δ`: `ν(Q(E₁) - Q(E₂)) ≥ ν(E₁ - E₂) + δ`. -/
theorem coe_le_orderTop_eval_sub {Q : (HahnSeries ℝ k)[X]} {ρ δ : ℝ}
    (hQ : ∀ m : ℕ, ((δ - m * ρ : ℝ) : WithTop ℝ) ≤ (Q.coeff (m + 1)).orderTop)
    {E₁ E₂ : HahnSeries ℝ k} (h₁ : (ρ : WithTop ℝ) ≤ E₁.orderTop)
    (h₂ : (ρ : WithTop ℝ) ≤ E₂.orderTop) {R : ℝ} (hR : (R : WithTop ℝ) ≤ (E₁ - E₂).orderTop) :
    ((R + δ : ℝ) : WithTop ℝ) ≤ (Q.eval E₁ - Q.eval E₂).orderTop := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine le_orderTop_finset_sum _ _ fun i _ => ?_
  rw [← mul_sub]
  rcases i with _ | m
  · rw [pow_zero, pow_zero, sub_self, mul_zero, orderTop_zero]
    exact le_top
  · exact coe_le_of_le (coe_le_orderTop_mul (hQ m) (coe_le_orderTop_pow_sub_pow h₁ h₂ hR m))
      (by linarith)

theorem eval_mem_of_coeff_mem {L : Subfield (HahnSeries ℝ k)} {P : (HahnSeries ℝ k)[X]}
    (hP : ∀ i, P.coeff i ∈ L) {x : HahnSeries ℝ k} (hx : x ∈ L) : P.eval x ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hx i)

/-- The sequence `W₀ = 0`, `W_{n+1} = W_n - P(W_n)`. -/
noncomputable def contractionSeq (P : (HahnSeries ℝ k)[X]) : ℕ → HahnSeries ℝ k
  | 0 => 0
  | n + 1 => contractionSeq P n - P.eval (contractionSeq P n)

theorem contractionSeq_zero (P : (HahnSeries ℝ k)[X]) : contractionSeq P 0 = 0 :=
  rfl

theorem contractionSeq_succ (P : (HahnSeries ℝ k)[X]) (n : ℕ) :
    contractionSeq P (n + 1) = contractionSeq P n - P.eval (contractionSeq P n) :=
  rfl

/-- **Hensel's lemma in contraction form** (the form of Lemma 10.9.3 of the handbook that the proof of Theorem 9.10.3 uses). Let `L` be a closed subfield of `HahnSeries ℝ k`, and let `P ∈ L[X]` with `P_1 = 1`, `ν(P_0) ≥ ρ + δ` and `ν(P_{m+1}) ≥ δ - m ρ` for `m ≥ 1`, where `δ > 0`. Then `P` has a root `E ∈ L` with `ν(E) ≥ ρ` and `P'(E) ≠ 0`. -/
theorem exists_root_of_contraction {L : Subfield (HahnSeries ℝ k)} (hL : IsClosedSub L)
    (P : (HahnSeries ℝ k)[X]) (hP : ∀ i, P.coeff i ∈ L) (h1 : P.coeff 1 = 1) {ρ δ : ℝ}
    (hδ : 0 < δ) (h0 : ((ρ + δ : ℝ) : WithTop ℝ) ≤ (P.coeff 0).orderTop)
    (hk : ∀ m : ℕ, 1 ≤ m → ((δ - m * ρ : ℝ) : WithTop ℝ) ≤ (P.coeff (m + 1)).orderTop) :
    ∃ E ∈ L, P.eval E = 0 ∧ (ρ : WithTop ℝ) ≤ E.orderTop ∧ P.derivative.eval E ≠ 0 := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : (HahnSeries ℝ k)[X], Q = P - Polynomial.C (P.coeff 0) - X :=
    ⟨_, rfl⟩
  have hQk : ∀ m : ℕ, ((δ - m * ρ : ℝ) : WithTop ℝ) ≤ (Q.coeff (m + 1)).orderTop := by
    intro m
    rcases m with _ | m
    · simp [hQdef, h1]
    · have e : Q.coeff (m + 1 + 1) = P.coeff (m + 1 + 1) := by
        rw [hQdef]
        simp [coeff_X]
      rw [e]
      exact hk _ (by omega)
  have hPQ : ∀ x, P.eval x = P.coeff 0 + x + Q.eval x := by
    intro x
    rw [hQdef, eval_sub, eval_sub, eval_C, eval_X]
    ring
  have hQ0 : Q.eval 0 = 0 := by
    have := hPQ 0
    rw [← coeff_zero_eq_eval_zero] at this
    linear_combination -this
  have hQbound : ∀ x : HahnSeries ℝ k, (ρ : WithTop ℝ) ≤ x.orderTop →
      ((ρ + δ : ℝ) : WithTop ℝ) ≤ (Q.eval x).orderTop := by
    intro x hx
    have h00 : (ρ : WithTop ℝ) ≤ (0 : HahnSeries ℝ k).orderTop := by
      rw [orderTop_zero]
      exact le_top
    have := coe_le_orderTop_eval_sub hQk hx h00 (R := ρ) (by rwa [sub_zero])
    rwa [hQ0, sub_zero] at this
  have hd : ∀ n, contractionSeq P (n + 1) - contractionSeq P n =
      -P.eval (contractionSeq P n) := fun n => by
    rw [contractionSeq_succ, sub_sub_cancel_left]
  have hinv : ∀ n, contractionSeq P n ∈ L ∧ (ρ : WithTop ℝ) ≤ (contractionSeq P n).orderTop := by
    intro n
    induction n with
    | zero =>
      refine ⟨zero_mem L, ?_⟩
      rw [contractionSeq_zero, orderTop_zero]
      exact le_top
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [contractionSeq_succ]
        exact sub_mem ih.1 (eval_mem_of_coeff_mem hP ih.1)
      · have e : contractionSeq P (n + 1) = -P.coeff 0 - Q.eval (contractionSeq P n) := by
          rw [contractionSeq_succ, hPQ]
          ring
        rw [e]
        refine le_orderTop_sub ?_ (coe_le_of_le (hQbound _ ih.2) (by linarith))
        rw [orderTop_neg]
        exact coe_le_of_le h0 (by linarith)
  have hstep : ∀ n : ℕ, ((ρ + (n + 1) * δ : ℝ) : WithTop ℝ) ≤
      (contractionSeq P (n + 1) - contractionSeq P n).orderTop := by
    intro n
    induction n with
    | zero =>
      rw [hd, orderTop_neg, contractionSeq_zero, ← coeff_zero_eq_eval_zero]
      exact coe_le_of_le h0 (by push_cast; linarith)
    | succ n ih =>
      have e : P.eval (contractionSeq P (n + 1)) =
          Q.eval (contractionSeq P (n + 1)) - Q.eval (contractionSeq P n) := by
        linear_combination hPQ (contractionSeq P (n + 1)) + contractionSeq_succ P n -
          hPQ (contractionSeq P n)
      rw [hd, orderTop_neg, e]
      exact coe_le_of_le (coe_le_orderTop_eval_sub hQk (hinv (n + 1)).2 (hinv n).2 ih)
        (by push_cast; linarith)
  have hcauchy : ∀ m n : ℕ, m ≤ n → ((ρ + (m + 1) * δ : ℝ) : WithTop ℝ) ≤
      (contractionSeq P n - contractionSeq P m).orderTop := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [sub_self, orderTop_zero]
      exact le_top
    | succ n hmn ih =>
      have e : contractionSeq P (n + 1) - contractionSeq P m =
          (contractionSeq P (n + 1) - contractionSeq P n) +
            (contractionSeq P n - contractionSeq P m) := by ring
      rw [e]
      refine le_orderTop_add (coe_le_of_le (hstep n) ?_) ih
      have hmn' : (m : ℝ) + 1 ≤ n + 1 := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      have := mul_le_mul_of_nonneg_right hmn' hδ.le
      linarith
  have hlarge : ∀ R : ℝ, ∃ n : ℕ, R < ρ + (n + 1) * δ := by
    intro R
    obtain ⟨n, hn⟩ := exists_nat_gt ((R - ρ) / δ)
    refine ⟨n, ?_⟩
    have := (div_lt_iff₀ hδ).1 hn
    linarith
  obtain ⟨E, hE⟩ := exists_limit (contractionSeq P) (fun m => ρ + (m + 1) * δ) hlarge hcauchy
  have hEn : ∀ n : ℕ, ((ρ + (n + 1) * δ : ℝ) : WithTop ℝ) ≤ (E - contractionSeq P n).orderTop :=
    hE
  have hEρ : (ρ : WithTop ℝ) ≤ E.orderTop := by
    have := hEn 0
    rw [contractionSeq_zero, sub_zero] at this
    exact coe_le_of_le this (by push_cast; linarith)
  have hEL : E ∈ L := hL E fun R => by
    obtain ⟨n, hn⟩ := hlarge R
    exact ⟨contractionSeq P n, (hinv n).1, lt_of_lt_of_le (WithTop.coe_lt_coe.2 hn) (hEn n)⟩
  have hPE : P.eval E = 0 := by
    refine eq_zero_of_forall_le fun R => ?_
    obtain ⟨n, hn⟩ := hlarge R
    have e : P.eval E = (E - contractionSeq P n) + (Q.eval E - Q.eval (contractionSeq P n)) -
        (contractionSeq P (n + 1) - contractionSeq P n) := by
      rw [hd, hPQ E, hPQ (contractionSeq P n)]
      ring
    rw [e]
    have hc := coe_le_orderTop_eval_sub hQk hEρ (hinv n).2 (hEn n)
    exact le_orderTop_sub (le_orderTop_add (coe_le_of_le (hEn n) hn.le)
      (coe_le_of_le hc (by linarith))) (coe_le_of_le (hstep n) hn.le)
  refine ⟨E, hEL, hPE, hEρ, fun h0' => ?_⟩
  have hder : P.derivative.eval E = 1 + Q.derivative.eval E := by
    rw [hQdef]
    simp only [derivative_sub, derivative_C, derivative_X, sub_zero, eval_sub, eval_one]
    ring
  have hQ' : (δ : WithTop ℝ) ≤ (Q.derivative.eval E).orderTop := by
    rw [eval_eq_sum_range]
    refine le_orderTop_finset_sum _ _ fun i _ => ?_
    rw [coeff_derivative]
    have hn : ((0 : ℝ) : WithTop ℝ) ≤ ((i : HahnSeries ℝ k) + 1).orderTop := by
      have := zero_le_orderTop_natCast (k := k) (i + 1)
      push_cast at this
      exact this
    exact coe_le_of_le (coe_le_orderTop_mul (coe_le_orderTop_mul (hQk i) hn)
      (coe_le_orderTop_pow hEρ i)) (by linarith)
  rw [hder] at h0'
  have e : Q.derivative.eval E = -1 := by linear_combination h0'
  rw [e, orderTop_neg, orderTop_one] at hQ'
  have : δ ≤ 0 := by exact_mod_cast hQ'
  linarith

end Hensel

/-! ### Lemma 9.10.2: a perturbation inside a completion -/

section Perturbation

variable [IsAlgClosed (HahnSeries ℝ k)] {K : Subfield (HahnSeries ℝ k)} {V V' : HahnSeries ℝ k}
  {Λ ε : ℝ}

/-- The image `A(V')/C(V')` of `y = A(V)/C(V)` is near `y`: `ν(y' - y) ≥ ν(y) + ε` (Lemma 9.4.3). -/
theorem exists_near_KV
    (hΛ : ∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ))
    (hε : 0 < ε) (h : ((Λ + ε : ℝ) : WithTop ℝ) ≤ (V' - V).orderTop) {y : HahnSeries ℝ k}
    (hy : y ∈ KV K V) : ∃ y' ∈ KV K V', ∀ R : ℝ, (R : WithTop ℝ) ≤ y.orderTop →
      ((R + ε : ℝ) : WithTop ℝ) ≤ (y' - y).orderTop := by
  obtain ⟨A, Q, hQ, rfl⟩ := exists_rep hy
  obtain ⟨hQ', hbd⟩ := perturb_div hΛ hε h A Q hQ
  exact ⟨aeval V' A / aeval V' Q, div_mem (aeval_mem_KV K V' A) (aeval_mem_KV K V' Q), hbd⟩

/-- **Lemma 9.10.2, the inclusion `L_V ⊆ L_{V*}`** (Volume 9 of the handbook). Let `V* ∈ L_V` with `ν(V* - V) ≥ Λ + ε` and `ε > 0`. Then `V ∈ L_{V*}`, so `L_{V*} = L_V`.

The proof is Step 3 of the handbook. Let `z ∈ K(V*)` with `ν(V - z) ≥ s`. Approximate `V - z ∈ L_V` by `y ∈ K(V)` and replace `z` by `z + y'`, where `y'` is the image of `y` in `K(V*)`. This gives `ν(V - z - y') ≥ s + ε`. -/
theorem mem_Lsub_of_perturb
    (hΛ : ∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ))
    (hε : 0 < ε) (hV' : V' ∈ Lsub K V) (h : ((Λ + ε : ℝ) : WithTop ℝ) ≤ (V' - V).orderTop) :
    V ∈ Lsub K V' := by
  have hle : KV K V' ≤ Lsub K V :=
    (KV_le_Lsub K V').trans (Lsub_le (isClosedSub_Lsub K V) (le_Lsub K V) hV')
  have hz : ∀ n : ℕ, ∃ z ∈ KV K V', ((Λ + ε + n * ε : ℝ) : WithTop ℝ) ≤ (V - z).orderTop := by
    intro n
    induction n with
    | zero =>
      refine ⟨V', mem_KV_self K V', ?_⟩
      rw [orderTop_sub_comm]
      exact coe_le_of_le h (by simp)
    | succ n ih =>
      obtain ⟨z, hz, hVz⟩ := ih
      have hr : V - z ∈ Lsub K V := sub_mem (mem_Lsub_self K V) (hle hz)
      obtain ⟨y, hy, hry⟩ := (mem_closureField.1 hr : IsInClosure (KV K V) (V - z))
        (Λ + ε + n * ε + ε)
      have hyv : ((Λ + ε + n * ε : ℝ) : WithTop ℝ) ≤ y.orderTop := by
        have e : y = (V - z) - (V - z - y) := by ring
        rw [e]
        exact le_orderTop_sub hVz (coe_le_of_le hry.le (by linarith))
      obtain ⟨y', hy', hyy'⟩ := exists_near_KV hΛ hε h hy
      refine ⟨z + y', add_mem hz hy', ?_⟩
      have e : V - (z + y') = (V - z - y) - (y' - y) := by ring
      rw [e]
      refine le_orderTop_sub (coe_le_of_le hry.le ?_) (coe_le_of_le (hyy' _ hyv) ?_)
      · push_cast
        linarith
      · push_cast
        linarith
  refine mem_closureField.2 fun R => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - Λ - ε) / ε)
  obtain ⟨z, hz, hVz⟩ := hz n
  refine ⟨z, hz, lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) hVz⟩
  have := (div_lt_iff₀ hε).1 hn
  linarith

end Perturbation

/-! ### Theorem 9.10.3: the étale exchange -/

section Exchange

variable [IsAlgClosed (HahnSeries ℝ k)] {K : Subfield (HahnSeries ℝ k)} {V : HahnSeries ℝ k}
  {Λ : ℝ} {D : HahnSeries ℝ k → HahnSeries ℝ k}

/-- **Theorem 9.10.3, parts 1 and 2** (Volume 9 of the handbook). Let `𝕄 = HahnSeries ℝ k` be algebraically closed, let `ν(V - a) ≤ Λ` for each `a` algebraic over `K`, and let `D` be a bounded derivation of `L_V` over `K`. Let `ℓ ∈ L_V` with `D ℓ ≠ 0`. Then there is `V* ∈ L_V` with `V ∈ L_{V*}` that is a simple root of a polynomial `f = A - ℓ C` with coefficients in `K(ℓ)`. -/
theorem exists_simple_root
    (hΛ : ∀ a : HahnSeries ℝ k, IsAlgebraic K a → (V - a).orderTop ≤ (Λ : WithTop ℝ))
    (hD : IsBoundedDerivation K V Λ D) {ℓ : HahnSeries ℝ k} (hℓ : ℓ ∈ Lsub K V)
    (hDℓ : D ℓ ≠ 0) :
    ∃ V' ∈ Lsub K V, V ∈ Lsub K V' ∧ ∃ f : (HahnSeries ℝ k)[X],
      (∀ i, f.coeff i ∈ Subfield.closure (insert ℓ (K : Set (HahnSeries ℝ k)))) ∧
        f.eval V' = 0 ∧ f.derivative.eval V' ≠ 0 := by
  -- Step 1: the constants.
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    exact hDℓ hD.map_zero
  obtain ⟨gl, hgl⟩ := exists_orderTop_eq hℓ0
  obtain ⟨β, hβ⟩ := exists_orderTop_eq hDℓ
  have hc0 : gl - β ≤ Λ := by
    have h := hD.bound ℓ hℓ gl hgl.ge
    rw [hβ, WithTop.coe_le_coe] at h
    linarith
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = Λ - (gl - β) + 1 := ⟨_, rfl⟩
  have hε : 0 < ε := by linarith
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℝ, β + Λ + ε + 1 ≤ N ∧ gl ≤ N :=
    ⟨max (β + Λ + ε + 1) gl, le_max_left _ _, le_max_right _ _⟩
  -- Step 2: the approximation `ℓ' = A(V)/C(V)`.
  obtain ⟨l', hl'K, hll'⟩ := (mem_closureField.1 hℓ : IsInClosure (KV K V) ℓ) N
  have hll : (N : WithTop ℝ) < (l' - ℓ).orderTop := by rwa [orderTop_sub_comm]
  obtain ⟨A, Q, hQ, hl'⟩ := exists_rep hl'K
  obtain ⟨gq, hgq⟩ := exists_orderTop_eq hQ
  have hl'L : l' ∈ Lsub K V := KV_le_Lsub K V hl'K
  have hgl' : l'.orderTop = gl := by
    rw [orderTop_eq_of_lt (x := l') (y := ℓ)
      (by rw [hgl]; exact lt_of_le_of_lt (WithTop.coe_le_coe.2 hN2) hll), hgl]
  have ha : aeval V A = l' * aeval V Q := by rw [hl', div_mul_cancel₀ _ hQ]
  have hga : ((gl + gq : ℝ) : WithTop ℝ) ≤ (aeval V A).orderTop := by
    rw [ha, orderTop_mul, hgl', hgq, WithTop.coe_add]
  have hDA : D (aeval V A) = aeval V (derivative A) := by
    have h := (hD.aeval_mem_and hD.le_ker (mem_Lsub_self K V) A).2
    rwa [hD.map_self, mul_one] at h
  have hDQ : D (aeval V Q) = aeval V (derivative Q) := by
    have h := (hD.aeval_mem_and hD.le_ker (mem_Lsub_self K V) Q).2
    rwa [hD.map_self, mul_one] at h
  have hqL : aeval V Q ∈ Lsub K V := aeval_mem_of_le (le_Lsub K V) (mem_Lsub_self K V) Q
  have hDl' : aeval V Q * D l' = aeval V (derivative A) - l' * aeval V (derivative Q) := by
    have h := hD.map_mul l' hl'L (aeval V Q) hqL
    rw [← ha, hDA, hDQ] at h
    linear_combination -h
  have hDdiff : ((N - Λ : ℝ) : WithTop ℝ) ≤ (D l' - D ℓ).orderTop := by
    rw [← hD.map_sub hl'L hℓ]
    exact hD.bound _ (sub_mem hl'L hℓ) N hll.le
  have hβ' : (D l').orderTop = β := by
    rw [orderTop_eq_of_lt (x := D l') (y := D ℓ) ?_, hβ]
    rw [hβ]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) hDdiff
  -- Step 3: the polynomial `f = A - ℓ C`.
  obtain ⟨f, hf⟩ : ∃ f : (HahnSeries ℝ k)[X],
      f = A.map (algebraMap K (HahnSeries ℝ k)) - ℓ • Q.map (algebraMap K (HahnSeries ℝ k)) :=
    ⟨_, rfl⟩
  have hfj : ∀ j, (taylor V f).coeff j =
      aeval V (hasseDeriv j A) - ℓ * aeval V (hasseDeriv j Q) := by
    intro j
    rw [taylor_coeff, hf, _root_.map_sub, _root_.map_smul, hasseDeriv_map, hasseDeriv_map,
      eval_sub, eval_smul, smul_eq_mul, aeval_eq_eval_map, aeval_eq_eval_map]
  have hf0 : f.eval V = aeval V Q * (l' - ℓ) := by
    have h := hfj 0
    rw [taylor_coeff_zero, hasseDeriv_zero', hasseDeriv_zero'] at h
    rw [h, ha]
    ring
  have hf1 : f.derivative.eval V = aeval V Q * D l' + (l' - ℓ) * aeval V (derivative Q) := by
    have h := hfj 1
    rw [taylor_coeff_one, hasseDeriv_one', hasseDeriv_one'] at h
    rw [h]
    linear_combination -hDl'
  have hq1 := derivative_bound_aeval hΛ Q gq hgq.ge
  have hφ : (f.derivative.eval V).orderTop = ((gq + β : ℝ) : WithTop ℝ) := by
    have hmain : (aeval V Q * D l').orderTop = ((gq + β : ℝ) : WithTop ℝ) := by
      rw [orderTop_mul, hgq, hβ', WithTop.coe_add]
    rw [hf1, orderTop_add_eq_left, hmain]
    rw [hmain]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by linarith)) (coe_le_orderTop_mul hll.le hq1)
  have hφ0 : f.derivative.eval V ≠ 0 := fun h0 => by
    rw [h0, orderTop_zero] at hφ
    exact WithTop.top_ne_coe hφ
  have hφinv := T5HenselInClosure.orderTop_inv hφ
  have hφL : f.derivative.eval V ∈ Lsub K V := by
    have h := hfj 1
    rw [taylor_coeff_one, hasseDeriv_one', hasseDeriv_one'] at h
    rw [h]
    exact sub_mem (aeval_mem_of_le (le_Lsub K V) (mem_Lsub_self K V) _)
      (mul_mem hℓ (aeval_mem_of_le (le_Lsub K V) (mem_Lsub_self K V) _))
  -- Step 4: the normalized polynomial `P(W) = f(V + W)/f'(V)`.
  obtain ⟨P, hP⟩ : ∃ P : (HahnSeries ℝ k)[X],
      P = Polynomial.C (f.derivative.eval V)⁻¹ * taylor V f := ⟨_, rfl⟩
  have hPL : ∀ i, P.coeff i ∈ Lsub K V := by
    intro i
    rw [hP, coeff_C_mul, hfj]
    exact mul_mem (inv_mem hφL) (sub_mem (aeval_mem_of_le (le_Lsub K V) (mem_Lsub_self K V) _)
      (mul_mem hℓ (aeval_mem_of_le (le_Lsub K V) (mem_Lsub_self K V) _)))
  have hP1 : P.coeff 1 = 1 := by
    rw [hP, coeff_C_mul, taylor_coeff_one, inv_mul_cancel₀ hφ0]
  have hP0 : ((Λ + ε + 1 : ℝ) : WithTop ℝ) ≤ (P.coeff 0).orderTop := by
    rw [hP, coeff_C_mul, taylor_coeff_zero, hf0]
    exact coe_le_of_le (coe_le_orderTop_mul hφinv.ge (coe_le_orderTop_mul hgq.ge hll.le))
      (by linarith)
  have hPk : ∀ m : ℕ, 1 ≤ m →
      ((1 - m * (Λ + ε) : ℝ) : WithTop ℝ) ≤ (P.coeff (m + 1)).orderTop := by
    intro m hm
    rw [hP, coeff_C_mul, hfj]
    have h1 := hasse_bound_aeval hΛ A (m + 1) (gl + gq) hga
    have h2 := hasse_bound_aeval hΛ Q (m + 1) gq hgq.ge
    have h3 := coe_le_orderTop_mul hgl.ge h2
    have h4 := le_orderTop_sub h1 (coe_le_of_le h3 (le_of_eq (by ring)))
    refine coe_le_of_le (coe_le_orderTop_mul hφinv.ge h4) ?_
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hprod : 0 ≤ ((m : ℝ) - 1) * ε := mul_nonneg (by linarith) hε.le
    push_cast
    nlinarith
  -- Step 5: Hensel's lemma.
  obtain ⟨E, hEL, hPE, hρE, hP'E⟩ :=
    exists_root_of_contraction (isClosedSub_Lsub K V) P hPL hP1 one_pos hP0 hPk
  have hfE : f.eval (E + V) = 0 := by
    have e : P.eval E = (f.derivative.eval V)⁻¹ * f.eval (E + V) := by
      rw [hP, eval_mul, eval_C, taylor_eval]
    rw [e] at hPE
    exact (mul_eq_zero.1 hPE).resolve_left (inv_ne_zero hφ0)
  -- Step 6: a simple root.
  have hf'E : f.derivative.eval (E + V) ≠ 0 := by
    have e : P.derivative.eval E = (f.derivative.eval V)⁻¹ * f.derivative.eval (E + V) := by
      rw [hP, derivative_C_mul, taylor_apply, derivative_comp, eval_mul, eval_C, eval_mul,
        eval_comp]
      simp
    rw [e] at hP'E
    exact right_ne_zero_of_mul hP'E
  refine ⟨E + V, add_mem hEL (mem_Lsub_self K V), ?_, f, ?_, hfE, hf'E⟩
  · refine mem_Lsub_of_perturb hΛ hε (add_mem hEL (mem_Lsub_self K V)) ?_
    rw [add_sub_cancel_right]
    exact hρE
  · intro i
    rw [hf, Polynomial.coeff_sub, Polynomial.coeff_smul, Polynomial.coeff_map,
      Polynomial.coeff_map, smul_eq_mul]
    refine sub_mem (Subfield.subset_closure (Set.mem_insert_of_mem _ (A.coeff i).2))
      (mul_mem (Subfield.subset_closure (Set.mem_insert _ _))
        (Subfield.subset_closure (Set.mem_insert_of_mem _ (Q.coeff i).2)))

end Exchange

/-- **Theorem 9.10.3, parts 1 and 2** (Volume 9 of the handbook), as the named statement `EtaleExchangeRoot`. -/
theorem etaleExchangeRoot_holds : EtaleExchangeRoot.{u} := by
  intro k _ _ K V Λ D _ hΛ hD ℓ hℓ hDℓ
  exact exists_simple_root hΛ hD hℓ hDℓ

end Singularity.T5EtaleExchange
