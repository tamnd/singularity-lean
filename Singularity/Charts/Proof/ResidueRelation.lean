/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.Chart.Adjunction
import Singularity.Monomialization.Chart.Gauss
import Singularity.Monomialization.Chart.Regular
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# A residue relation over a monomial chart

Part 2 of the proof that a coordinate translation along a non-monomial coordinate is not tight at its radius (item SC9 of #1435, the good radius of the induction step of Statement C). Part 1 (`Charts.Proof.GaussComposition`) has the estimates on polynomials with a top term, and Part 3 (`Charts.Proof.GoodRadius`) combines them with this file.

Let `C` be a monomial chart of `L` with ring `R`.

**Residues.** The residues `w̄` of the residue coordinates are algebraically independent, and there are `s(L)` of them, the residue transcendence degree of `L`. So the residue of every `x ∈ L` with `|x| ≤ 1` is algebraic over `k[w̄]`.

**Units from monomials.** The orders of `L` are rational combinations of the orders of `z`, so for `g ≠ 0` in `L` some power `g^m` with `m ≥ 1` times a monomial in `z` has the absolute value of another monomial in `z`.

**The relation.** Let `Q : R → Ω` be a `k`-algebra map that fixes `w` and does not increase absolute values, and let `G, H ∈ R` with `H ≠ 0`, `|G| = |H|`, `Q(G) = V G` and `Q(H) = H`. The residue of `x = G/H` satisfies a relation over `k[w̄]`. Lift it to `σ = Σ_{i ≤ n} a_i x^i` with `a_i ∈ k[w]`, `|a_n| = 1` and `|σ| < 1`. As `Q` fixes `a_i` and `H`, applying `Q` to `H^n σ = Σ a_i G^i H^{n - i}` gives `|H^n ψ(V)| ≤ |H^n σ|` for `ψ = Σ a_i x^i X^i`, so `|ψ(V)| < 1`.

## Main results

* `Charts.IsMonomialChart.isAlgebraic_residue_of_mem`: residues of `L` are algebraic over `k[w̄]`.
* `Charts.IsMonomialChart.exists_absVal_pow_mul_eq`: `|g^m z^p| = |z^q|` for some `m ≥ 1`.
* `Charts.IsMonomialChart.exists_absVal_aeval_lt_one`: the relation `|ψ(V)| < 1`.
-/

open NNReal Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

local notation "Ω" => HahnSeries ℝ κ

namespace IsMonomialChart

/-- For a monomial chart `C` of `L`, the residue of every `x ∈ L` with `|x| ≤ 1` is algebraic over `k[w̄]`: the residues `w̄` are algebraically independent, and there are `s(L)` of them. -/
theorem isAlgebraic_residue_of_mem (hC : IsMonomialChart L C) {x : Ω} (hx : x ∈ L)
    (h1 : absVal x ≤ 1) :
    IsAlgebraic (Algebra.adjoin k (Set.range fun j => residue (C.w j))) (residue x) := by
  set K := IntermediateField.adjoin k (residueSet L)
  have hmem : ∀ f ∈ L, absVal f ≤ 1 → residue f ∈ K := fun f hf h1 =>
    IntermediateField.subset_adjoin k _ ⟨f, ⟨hf, h1⟩, rfl⟩
  have hw : ∀ j, residue (C.w j) ∈ K := fun j =>
    hmem _ (hC.model.localRing_subset (hC.w_mem j)) (hC.model.absVal_le_one (hC.w_mem j))
  by_contra h
  have hind := (hC.residue_algebraicIndependent.option_iff_transcendental _).2 h
  let y : Option (Fin C.s) → K := fun o => o.elim ⟨_, hmem x hx h1⟩ fun j => ⟨_, hw j⟩
  have hy : AlgebraicIndependent k y := by
    refine AlgebraicIndependent.of_comp K.val ?_
    convert hind using 1
    funext o
    cases o <;> rfl
  have hle := hy.lift_cardinalMk_le_trdeg
  change _ ≤ lift (residueTrdeg L) at hle
  rw [← hC.s_eq, Cardinal.mk_option, Cardinal.mk_fin] at hle
  simp at hle

/-- For a monomial chart `C` of `L` and `g ≠ 0` in `L`, some power `g^m` with `m ≥ 1` times a monomial in `z` has the absolute value of another monomial in `z`. -/
theorem exists_absVal_pow_mul_eq (hC : IsMonomialChart L C) {g : Ω} (hg : g ∈ L) (hg0 : g ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ p q : Fin C.r → ℕ,
      absVal (g ^ m * ∏ i, C.z i ^ p i) = absVal (∏ i, C.z i ^ q i) := by
  obtain ⟨N, hN, γ, hγ⟩ := exists_zsmul_order_eq_of_mem hC le_rfl rfl hg hg0
  obtain ⟨m, hm, γ', hγ'⟩ : ∃ m : ℕ, 0 < m ∧ ∃ γ' : Fin C.r → ℤ,
      (m : ℤ) • g.order = zOrder C γ' := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
    · exact ⟨n, by omega, γ, hγ⟩
    · refine ⟨n, by omega, -γ, ?_⟩
      rw [map_neg, ← hγ, neg_zsmul, neg_neg]
  have hz := hC.z_ne_zero
  have hcast : ∀ p : Fin C.r → ℕ, ∏ i, C.z i ^ p i = zMonomial C fun i => (p i : ℤ) :=
    fun p => by simp only [zMonomial, zpow_natCast]
  have hkey : m • g.order + zOrder C (fun i => ((-γ' i).toNat : ℤ)) =
      zOrder C (fun i => ((γ' i).toNat : ℤ)) := by
    have hsplit : (fun i => ((γ' i).toNat : ℤ)) = γ' + fun i => ((-γ' i).toNat : ℤ) := by
      funext i
      simp only [Pi.add_apply]
      linarith [Int.toNat_sub_toNat_neg (γ' i)]
    rw [hsplit, map_add, ← hγ', natCast_zsmul]
  refine ⟨m, hm, fun i => (-γ' i).toNat, fun i => (γ' i).toNat, ?_⟩
  rw [hcast, hcast, absVal_of_ne_zero (mul_ne_zero (pow_ne_zero _ hg0) (zMonomial_ne_zero hz _)),
    absVal_of_ne_zero (zMonomial_ne_zero hz _),
    HahnSeries.order_mul (pow_ne_zero _ hg0) (zMonomial_ne_zero hz _), HahnSeries.order_pow,
    order_zMonomial hz, order_zMonomial hz, hkey]

/-- **The residue relation.** Let `Q : R → Ω` be a `k`-algebra map on the ring `R` of a monomial chart that fixes the coordinates `w` and does not increase absolute values. If `G, H ∈ R` with `H ≠ 0`, `|G| = |H|`, `Q(G) = V G` and `Q(H) = H`, then some polynomial `ψ` over `L` with coefficients of absolute value at most `1`, one of absolute value `1` and smaller ones after it, has `|ψ(V)| < 1`. -/
theorem exists_absVal_aeval_lt_one (hC : IsMonomialChart L C) (Q : C.ring →ₐ[k] Ω)
    (hQ : ∀ f : C.ring, absVal (Q f) ≤ absVal (f : Ω))
    (hQw : ∀ j, Q ⟨C.w j, hC.w_mem j⟩ = C.w j) {G H : C.ring} (hH : (H : Ω) ≠ 0)
    (hGH : absVal (G : Ω) = absVal (H : Ω)) {V : Ω} (hQG : Q G = V * G) (hQH : Q H = H) :
    ∃ (ψ : L[X]) (n : ℕ), (∀ i, absVal (ψ.coeff i : Ω) ≤ 1) ∧ absVal (ψ.coeff n : Ω) = 1 ∧
      (∀ i, n < i → absVal (ψ.coeff i : Ω) < 1) ∧ absVal (aeval V ψ) < 1 := by
  have hRL : ∀ f : C.ring, (f : Ω) ∈ L := fun f => hC.model.localRing_subset f.2
  have hR1 : ∀ f : C.ring, absVal (f : Ω) ≤ 1 := fun f => hC.model.absVal_le_one f.2
  have hH1 : 0 < absVal (H : Ω) := (Valuation.pos_iff absVal).2 hH
  set x : Ω := (G : Ω) / (H : Ω) with hxdef
  have hx1 : absVal x = 1 := by rw [hxdef, map_div₀, hGH, div_self hH1.ne']
  have hxL : x ∈ L := div_mem (hRL G) (hRL H)
  obtain ⟨Pr, hPr0, hPrx⟩ := hC.isAlgebraic_residue_of_mem hxL hx1.le
  -- lift the coefficients of the relation to `k[w] ⊆ R`, which `Q` fixes
  set wR : Fin C.s → C.ring := fun j => ⟨C.w j, hC.w_mem j⟩
  set φ : C.ring →ₐ[k] κ := residueHom hC.model.2.2.2
  have hrange : (Set.range fun j => residue (C.w j)) = φ '' Set.range wR := by
    rw [← Set.range_comp]
    rfl
  have hlift : ∀ i, ∃ a ∈ Algebra.adjoin k (Set.range wR), φ a = Pr.coeff i := by
    intro i
    have hi : (Pr.coeff i : κ) ∈ (Algebra.adjoin k (Set.range wR)).map φ := by
      rw [AlgHom.map_adjoin, ← hrange]
      exact (Pr.coeff i).2
    exact Subalgebra.mem_map.1 hi
  choose a haW ha using hlift
  have hQW : ∀ i, Q (a i) = a i := fun i =>
    AlgHom.adjoin_le_equalizer Q C.ring.val (by rintro _ ⟨j, rfl⟩; exact hQw j) (haW i)
  set n := Pr.natDegree
  -- the relation `σ = Σ a_i x^i` has `|σ| < 1`
  set σ : Ω := ∑ i ∈ Finset.range (n + 1), (a i : Ω) * x ^ i with hσdef
  have hσ : absVal σ < 1 := by
    have h1 : absVal σ ≤ 1 := Valuation.map_sum_le absVal fun i _ => by
      rw [map_mul, map_pow, hx1, one_pow, mul_one]
      exact hR1 _
    rw [← residue_eq_zero_iff h1, hσdef, residue_sum, ← hPrx, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residue_mul_of_absVal_le_one (hR1 _) (by rw [map_pow, hx1, one_pow]), residue_pow hx1.le,
      Subalgebra.smul_def, ← ha i]
    rfl
  have han : absVal (a n : Ω) = 1 := by
    refine le_antisymm (hR1 _) (not_lt.1 fun hlt => hPr0 (leadingCoeff_eq_zero.1 ?_))
    have h0 : ((Pr.coeff n : _) : κ) = 0 := by
      rw [← ha n]
      exact (residue_eq_zero_iff (hR1 _)).2 hlt
    exact Subtype.ext h0
  -- the polynomial `ψ = Σ a_i x^i X^i`
  have hax : ∀ i, (a i : Ω) * x ^ i ∈ L := fun i => mul_mem (hRL _) (pow_mem hxL _)
  set ψ : L[X] := ∑ i ∈ Finset.range (n + 1), monomial i ⟨(a i : Ω) * x ^ i, hax i⟩ with hψdef
  have hψc : ∀ d, ψ.coeff d = if d < n + 1 then ⟨(a d : Ω) * x ^ d, hax d⟩ else 0 := fun d => by
    rw [hψdef, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hax1 : ∀ i, absVal ((a i : Ω) * x ^ i) = absVal (a i : Ω) := fun i => by
    rw [map_mul, map_pow, hx1, one_pow, mul_one]
  have hψV : aeval V ψ = ∑ i ∈ Finset.range (n + 1), (a i : Ω) * x ^ i * V ^ i := by
    rw [hψdef, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [aeval_monomial]; rfl
  -- `a_i (V G)^i H^{n - i} = H^n a_i x^i V^i`
  have hterm : ∀ i ≤ n, ∀ u : Ω, (a i : Ω) * (u * G) ^ i * (H : Ω) ^ (n - i) =
      (H : Ω) ^ n * ((a i : Ω) * x ^ i * u ^ i) := by
    intro i hi u
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
    have hxH : x ^ i * (H : Ω) ^ i = (G : Ω) ^ i := by rw [← mul_pow, hxdef, div_mul_cancel₀ _ hH]
    rw [ht, Nat.add_sub_cancel_left, mul_pow, ← hxH]
    ring
  set S : C.ring := ∑ i ∈ Finset.range (n + 1), a i * G ^ i * H ^ (n - i) with hSdef
  have hQS : Q S = (H : Ω) ^ n * aeval V ψ := by
    rw [hSdef, hψV, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hQW, hQG, hQH]
    exact hterm i (Finset.mem_range_succ_iff.1 hi) V
  have hS : C.ring.val S = (H : Ω) ^ n * σ := by
    rw [hSdef, hσdef, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_mul, map_pow, map_pow]
    have h := hterm i (Finset.mem_range_succ_iff.1 hi) 1
    rw [one_mul, one_pow, mul_one] at h
    exact h
  have hle := hQ S
  change absVal (Q S) ≤ absVal (C.ring.val S) at hle
  rw [hQS, hS, map_mul, map_mul] at hle
  have hHn : 0 < absVal ((H : Ω) ^ n) := by
    rw [map_pow]
    exact pow_pos hH1 n
  refine ⟨ψ, n, fun i => ?_, ?_, fun i hi => ?_, (le_of_mul_le_mul_left hle hHn).trans_lt hσ⟩
  · rw [hψc]
    split_ifs
    · exact (hax1 i).trans_le (hR1 _)
    · simp
  · rw [hψc]
    split_ifs with h'
    · exact (hax1 n).trans han
    · omega
  · rw [hψc]
    split_ifs with h'
    · omega
    · simp

end IsMonomialChart

end Singularity.Charts
