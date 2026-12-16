/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Statements.StatementO
import Singularity.Monomialization.Wild.BasisFieldOut
import Singularity.Monomialization.Wild.ChartsUpDownOut
import Singularity.Monomialization.Wild.UnimodularExchange

/-!
# The proof of Statement O

Statement 16.5.6 of Volume 10 of the handbook, Statement O, over a perfect field of
characteristic `p` in every transcendence degree (item O7 of the plan for Statement M, the
assembly of items O1 to O6, O3b and O6x). The book lists the claims a proof needs after
Statement 16.5.6; this file assembles the proofs of those claims.

Let `(l, U)` be a state, `ψ ≠ 0`, `(a, j)` a minimal power approximation of `U` at radius
`δ = dist(U, l)` and `c_0 ∈ l` with `|u| ∉ |l^×|` for `u = U - c_0`. The proof assembles the
merged pieces.

* `|U| ≤ 1` since `(l, U)` is a state, so `|c_0| ≤ 1` (otherwise `|u| = |c_0|` lies in `|l^×|`)
  and `|u| < 1` (since `|u| ≤ 1` and `1 ∈ |l^×|`). With `a_0 = a - c_0^q` we have
  `U^q - a = u^q - a_0` and `|a_0| = δ^q = |u|^q` (`pow_sub_eq_and_absVal_eq`).
* LM for `l` gives a monomial chart `S` with monomial denominators over `A` in which the elements
  of `Ψ`, `a_0`, `c_0` and the coefficients of `φ = ψ(Y + c_0)` are adapted monomials.
* Lemma 16.5.2 (`exists_unitMonomial`) gives `1 ≤ i ≤ j` and `g` such that the exponents `b` with
  `|(u, x)^b| = 1` are the multiples of `(p^i, -g)`; the unimodular exchange gives a basis `B` of
  `ℤ × ℤ^r` with `B none = (e, -g')` for a generator `(e, -g')` of the same group with `e > 0`,
  so `(e, -g') = (p^i, -g)`.
* The new state and its charts (`exists_outsideNewState_basis`) give the étale generator, its
  residue section, `c'` and, for the order `N` with `|φ_{n_0} u^{n_0}| ρ^N < |ψ(U)|`, where `ρ`
  bounds the `|x_i|`, the reduced polynomial `ψ'` with `RC(l', ζ - c', ψ'(Y + c'))` and the exact
  identity of order `N`.
* With `a_0 = ε x^b`, the kernel gives `b = p^{j-i} g`, so `U^q - a = β_0 (ζ^n - ε)` for
  `β_0 = x^b` and `n = p^{j-i}`, with `|β_0| = δ^q` and `|ζ^n - ε| < 1`. The charts up and down
  (`exists_isResolvingChart_of_chartsUpDownOut`) then give the resolving chart.

## Main results

* `statementOIn_of_isAlgClosed`: `StatementOIn k κ p d` for `Ω` algebraically closed and `k` of
  characteristic `p`.
* `statementO_of_perfect`: `StatementO k p d` for `k` perfect of characteristic `p`.

## Choices

All the inputs of the charts up and down are discharged: the unimodular exchange O6x is
`exists_isUnimodularExchange`, the étale generator and residue section O6h come from
`exists_outsideNewState_basis`, and the property RC over the exchanged field (O6β) is the
hypothesis of Statement O on states of smaller potential, also through
`exists_outsideNewState_basis`. The value transcendental branch (`ChartsUpDownValue`) is not
used, since `|u|^q = |a - c_0^q|` lies in `|l^×|`. The field `k` need not be
perfect for the proof; `statementO_of_perfect` keeps the hypothesis of the book.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Statement O in the big field `Ω`** (Statement 16.5.6 of Volume 10, item O7 of the plan
for Statement M): for `Ω` algebraically closed and `k` of characteristic `p`,
`StatementOIn k κ p d` holds for every `d`. -/
theorem statementOIn_of_isAlgClosed [IsAlgClosed (HahnSeries ℝ κ)] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] (d : ℕ) : StatementOIn k κ p d := by
  classical
  intro l U hU hd ψ hψ a j hj ha hLM hc IH A hA Ψ hΨ
  obtain ⟨c₀, hc₀l, hv⟩ := hc
  lift c₀ to l using hc₀l
  -- the basic facts on `u = U - c_0` and `a_0 = a - c_0^q`
  have hδ := absVal_sub_eq_distance_of_not_mem_valueSet c₀.2 hv
  obtain ⟨hγeq, ha₀abs⟩ := pow_sub_eq_and_absVal_eq c₀.2 hv ha
  have hu0 : U - (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h => by
    rw [h, map_zero] at hδ
    exact ha.1.ne hδ
  have hU1 : absVal U ≤ 1 := hU.absVal_lt_or.elim le_of_lt fun h => h.1.le
  have hc₀1 : absVal (c₀ : HahnSeries ℝ κ) ≤ 1 := by
    by_contra h
    have h0 : (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h0 => by simp [h0] at h
    exact hv ⟨c₀, c₀.2, h0,
      (Valuation.map_sub_eq_of_lt_right _ (hU1.trans_lt (not_le.1 h))).symm⟩
  have hu1 : absVal (U - (c₀ : HahnSeries ℝ κ)) < 1 :=
    lt_of_le_of_ne ((Valuation.map_sub _ _ _).trans (max_le hU1 hc₀1)) fun h =>
      hv (h ▸ ⟨1, one_mem l, one_ne_zero, map_one _⟩)
  have ha₀l : a - (c₀ : HahnSeries ℝ κ) ^ p ^ j ∈ l := sub_mem ha.2.1.1 (pow_mem c₀.2 _)
  have ha₀0 : a - (c₀ : HahnSeries ℝ κ) ^ p ^ j ≠ 0 := fun h => by
    rw [h, map_zero] at ha₀abs
    exact (pow_pos ha.1 _).ne ha₀abs
  set φ := ψ.comp (X + Polynomial.C c₀) with hφ
  have hφ0 : φ ≠ 0 := fun h => hψ (comp_X_add_C_eq_zero_iff.1 h)
  have hcoeff0 : ∀ n ∈ φ.support, ((φ.coeff n : l) : HahnSeries ℝ κ) ≠ 0 := fun n hn h =>
    Polynomial.mem_support_iff.1 hn (Subtype.ext h)
  -- a chart of `l` in which `Ψ`, `a_0`, `c_0` and the coefficients of `φ` are adapted
  obtain ⟨S, hS, hSA, hSad⟩ := hLM A hA
    ((Ψ ∪ insert (a - (c₀ : HahnSeries ℝ κ) ^ p ^ j) (insert (c₀ : HahnSeries ℝ κ)
      (φ.support.image fun n => ((φ.coeff n : l) : HahnSeries ℝ κ)))).filter (· ≠ 0)) (by
    intro f hf
    rw [Finset.mem_filter] at hf
    refine ⟨?_, hf.2⟩
    rcases Finset.mem_union.1 hf.1 with h | h
    · exact (hΨ f h).1
    rcases Finset.mem_insert.1 h with rfl | h
    · exact ha₀l
    rcases Finset.mem_insert.1 h with rfl | h
    · exact c₀.2
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h
    exact (φ.coeff n).2)
  have hSΨ : ∀ f ∈ Ψ, Charts.IsMonomial S f := fun f hf =>
    (hSad f (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, (hΨ f hf).2⟩)).1
  have ha₀m : Charts.IsMonomial S (a - (c₀ : HahnSeries ℝ κ) ^ p ^ j) :=
    (hSad _ (Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _), ha₀0⟩)).1
  have hc₀ad : (c₀ : HahnSeries ℝ κ) ≠ 0 → IsAdapted S c₀ := fun h =>
    hSad _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩)
  have hφm : ∀ n ∈ φ.support, Charts.IsMonomial S ((φ.coeff n : l) : HahnSeries ℝ κ) :=
    fun n hn =>
    (hSad _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hn))), hcoeff0 n hn⟩)).1
  have hc₀S : (c₀ : HahnSeries ℝ κ) ∈ S.ring := by
    by_cases h : (c₀ : HahnSeries ℝ κ) = 0
    · rw [h]
      exact zero_mem _
    · exact (hc₀ad h).2.1 hc₀1
  have hz := hS.z_ne_zero
  -- the unit monomial and the unimodular exchange
  obtain ⟨i, g, hi1, hij, hker, hζ1, -⟩ := exists_unitMonomial hS c₀.2 hv ha hU.ratRank_eq ha₀m
  obtain ⟨e, g', Bw, he0, hX, hker'⟩ := exists_isUnimodularExchange hS hu0 hu1
    ⟨p ^ j, pow_pos hp.out.pos j, ⟨_, ha₀l, ha₀0, by rw [ha₀abs, hδ]⟩⟩
  obtain ⟨t, ht⟩ := (hker' _).1 hζ1
  obtain ⟨s, hs⟩ := (hker _).1 hX.absVal_zeta
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.fst hs
  simp only [Prod.smul_fst, smul_eq_mul] at h1 h2
  have hP : (0 : ℤ) < ((p ^ i : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.out.pos i
  have hts : t * s = 1 := by
    have : ((p ^ i : ℕ) : ℤ) * (t * s - 1) = 0 := by linear_combination -h1 - t * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hP.ne')
  have ht0 : 0 ≤ t := by
    by_contra h
    have : t * (e : ℤ) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by exact_mod_cast he0)
    linarith
  rw [Int.eq_one_of_mul_eq_one_right ht0 hts, one_smul] at ht
  have he' : ((e : ℕ) : ℤ) = ((p ^ i : ℕ) : ℤ) := (congrArg Prod.fst ht).symm
  have he : e = p ^ i := by exact_mod_cast he'
  have hg : g = g' := neg_injective (congrArg Prod.snd ht)
  subst he hg
  -- the new state and its charts
  obtain ⟨θ, hθ, G, G₀, θ₁, hGS, -, hGθ, hG', hring, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁, -, -,
    c', -, hc', hred⟩ := exists_outsideNewState_basis hS hU hd hv hi1 hker hX.basis_none IH
  have hle := IsRegularLocalChart.adjoin_coord_le hS.toIsRegularLocalChart
  have hE : IsEtaleResidueSection S θ G θ₁ G₀ :=
    { hθ := hθ, hGS := hGS, hGθ := hGθ, hG' := hG', hring := hring, hG₀m := hG₀m
      hG₀ := fun n => hle (Algebra.adjoin_mono (range_residueCoord_subset S) (hG₀S n))
      hdiff := fun n => by
        obtain ⟨h, hh, hd⟩ := hdiff n
        exact ⟨h, fun i => hle (hh i), hd⟩
      hG₀θ₁ := hG₀θ₁, hG₀' := hG₀', hθθ₁ := hθθ₁, hG₀yw := hG₀S }
  have hc'1 : absVal (c' : HahnSeries ℝ κ) ≤ 1 := by
    rcases hc' with h | h
    · rw [h, map_zero]
      exact zero_le_one
    · rw [show (c' : HahnSeries ℝ κ) = adjMonomial S (U - (c₀ : HahnSeries ℝ κ))
          (((p ^ i : ℕ) : ℤ), -g) - (adjMonomial S (U - (c₀ : HahnSeries ℝ κ))
            (((p ^ i : ℕ) : ℤ), -g) - c') by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le hX.absVal_zeta.le h.le)
  -- the order `N` of the exact identity
  set n₀ := leastDominant φ (U - (c₀ : HahnSeries ℝ κ)) with hn₀
  have hn₀S : n₀ ∈ φ.support := (Finset.mem_filter.1 (leastDominant_mem hφ0)).1
  have hψU : aeval U ψ ≠ 0 := fun h => hU.transcendental ⟨ψ, hψ, h⟩
  have hXpos : 0 < absVal (((φ.coeff n₀ : l) : HahnSeries ℝ κ) *
      (U - (c₀ : HahnSeries ℝ κ)) ^ n₀) :=
    (Valuation.pos_iff _).2 (mul_ne_zero (hcoeff0 n₀ hn₀S) (pow_ne_zero _ hu0))
  set ρ : ℝ≥0 := Finset.univ.sup fun i => absVal (S.z i) with hρ
  have hρS : ∀ i, absVal (S.z i) ≤ ρ := fun i => Finset.le_sup (f := fun i => absVal (S.z i))
    (Finset.mem_univ i)
  have hρ1 : ρ < 1 := (Finset.sup_lt_iff (by norm_num)).2 fun i _ => hS.absVal_z_lt_one i
  obtain ⟨N, hN⟩ := _root_.exists_pow_lt_of_lt_one
    (div_pos ((Valuation.pos_iff _).2 hψU) hXpos) hρ1
  have hN' : absVal (((φ.coeff n₀ : l) : HahnSeries ℝ κ) * (U - (c₀ : HahnSeries ℝ κ)) ^ n₀) *
      ρ ^ N < absVal (aeval U ψ) :=
    (mul_lt_mul_of_pos_left hN hXpos).trans_eq (mul_div_cancel₀ _ hXpos.ne')
  obtain ⟨ψ', L, -, -, -, hRC, M, τ, hM, hτ, hid⟩ := hred hψ hφm N
  -- `U^q - a = β_0 (ζ^n - ε)` with `β_0 = x^b`
  obtain ⟨ε, hε, b, hb⟩ := ha₀m
  have hε1 : absVal ε = 1 := ((isUnitIn_localRing_iff hS.model.2.2.2).1 hε).2
  have hZabs : absVal (zMonomial S b) = distance l U ^ p ^ j := by
    rw [← ha₀abs, hb, map_mul, hε1, one_mul]
    rfl
  obtain ⟨t₂, ht₂⟩ := (hker (((p ^ j : ℕ) : ℤ), -b)).1 (by
    rw [absVal_adjMonomial_eq_one_iff hu0 hz, ← absVal_zpow_eq_iff hu0 hz, zpow_natCast,
      map_pow, hδ, hZabs])
  have hpj : ((p ^ j : ℕ) : ℤ) = ((p ^ (j - i) : ℕ) : ℤ) * ((p ^ i : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hij]
  have ht₂n : t₂ = ((p ^ (j - i) : ℕ) : ℤ) := by
    have h3 := congrArg Prod.fst ht₂
    simp only [Prod.smul_fst, smul_eq_mul] at h3
    exact mul_right_cancel₀ hP.ne' (h3.symm.trans hpj)
  have hζn : adjMonomial S (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ p ^ (j - i) =
      (U - (c₀ : HahnSeries ℝ κ)) ^ p ^ j * (zMonomial S b)⁻¹ := by
    rw [← zpow_natCast, ← adjMonomial_zsmul, ← ht₂n, ← ht₂, adjMonomial, zMonomial_neg,
      zpow_natCast]
  have hzb : zMonomial S b ≠ 0 := zMonomial_ne_zero hz b
  have hγ : U ^ p ^ j - a = zMonomial S b *
      (1 * adjMonomial S (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ p ^ (j - i) -
        ε) := by
    rw [hγeq, hb, hζn]
    change _ - ε * zMonomial S b = _
    linear_combination (-(U - (c₀ : HahnSeries ℝ κ)) ^ p ^ j) * mul_inv_cancel₀ hzb
  have hvα : absVal (1 * adjMonomial S (U - (c₀ : HahnSeries ℝ κ))
      (((p ^ i : ℕ) : ℤ), -g) ^ p ^ (j - i) - ε) < 1 := by
    have h := ha.2.1.2
    rw [hγ, map_mul, hZabs] at h
    exact (mul_lt_iff_lt_one_right (pow_pos ha.1 _)).1 h
  have hβ₀S : Charts.IsMonomial S (zMonomial S b) :=
    ⟨1, ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩, b, (one_mul _).symm⟩
  exact exists_isResolvingChart_of_chartsUpDownOut hS hU1 hU.transcendental hc₀S
    (fun h => (hc₀ad h).1) hu0 hv hX hE rfl hc'1 hRC hβ₀S hZabs.le (one_mem _) hε.1 hvα hγ
    le_rfl (hφm n₀ hn₀S) hρS hN' ⟨M, τ, hM, hτ, hid⟩ hA hSA hΨ hSΨ

/-- **Statement O** (Statement 16.5.6 of Volume 10, item O7 of the plan for Statement M):
`StatementO k p d` for every perfect field `k` of characteristic `p`, in every transcendence
degree `d`. The proof does not use that `k` is perfect. -/
theorem statementO_of_perfect {p : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p] (d : ℕ) : StatementO k p d := fun _ _ _ hκ =>
  haveI := hκ.isAlgClosed
  statementOIn_of_isAlgClosed d

end Singularity.Monomialization
