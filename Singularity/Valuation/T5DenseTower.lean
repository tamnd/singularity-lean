/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5DescentStates
import Singularity.Valuation.T9TaylorBound
import Singularity.Valuation.PolynomialState

/-!
# The limit step along a dense tower, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Part C of Section 9.85 of the handbook (Volume 9): Lemma 9.85.12 (the approximation step), Theorem 9.85.14 (the limit step, the property M^h along a dense tower) in the form of Remark 9.85.16, and the claim after Setting 9.85.11 that `F` has a state. At the field `F_ex` it reduces Corollary 9.85.15 to named hypotheses on the levels `F(r_n)`, and it gives the form of Remark 9.85.26, item 2: Question 9.85.25 at `F_ex` is equivalent to M(`F_ex`).

## The setting

The fields are `k ⊆ F ⊆ Ω`, and `W` is a valuation subring of `Ω`. The valuations are multiplicative, as in the other files of the repository: `v(x) < 1` is `ν(x) > 0` in additive notation, and an element `b` is close to `t` if `v(t - b)` is small. The field `B ⊆ F` is the base, and `t ∈ F` is transcendental over `B` with `F = B(t)`. A level is a field `G` with `F ⊆ G ⊆ Ω` and a subfield `V ⊆ G` that contains `B`, with `G = V(t)`, `t` transcendental over `V`, and M(`V`) (`Singularity.T5DenseTower.IsLevel`).

## Main definitions

* `Singularity.T5DenseTower.approxCoeff`: the coefficient `c_{P,i} = P^{[i]}(b) π^i / P(b)` of Lemma 9.85.12.
* `Singularity.T5DenseTower.IsApprox`: the hypotheses 1 and 2 of Lemma 9.85.12 for one polynomial, in the form that the proof uses.
* `Singularity.T5DenseTower.IsLevel`: a level of a dense tower (Setting 9.85.11 and Remark 9.85.16).
* `Singularity.T5DenseTower.IsDenseTower`: the levels contain elements as close to `t` as we like (the density hypothesis of Setting 9.85.11).

## Main results

* `Singularity.T5DenseTower.exists_isState_approx`: Lemma 9.85.12.
* `Singularity.T5DenseTower.exists_isState_of_approx`: Steps 3 and 4 of the proof of Theorem 9.85.14, at one level.
* `Singularity.T5DenseTower.hasPropertyMIn_of_isDenseTower`: Theorem 9.85.14, for a family of levels.
* `Singularity.T5DenseTower.hasPropertyMh_of_isDenseTower`: Theorem 9.85.14, the property M^h(`F`).
* `Singularity.T5DenseTower.exists_isState_of_isDenseTower`: the claim after Setting 9.85.11, `F` has a state.
* `Singularity.T5DenseTower.questionAt_iff_hasPropertyM_of_isDenseTower`: Remark 9.85.26, item 2, for a field with a dense tower.

## What is not proved

The construction of the tower `r_n` of Section 9.71 is not in Lean (`Singularity.T5ExchangeFailure.ExchangeFailureFieldExists`). So at `F_ex` the tower is an input: the statements at `F_ex` take the levels `F(r_n)` as named hypotheses, after the handbook statements that give them.

## References

* The handbook, Volume 9, Section 9.85, Part C, and Remark 9.85.26.
-/

open Polynomial

namespace Singularity

namespace T5DenseTower

open T9Rules T5ValueAscent T2MonomialTransform T5DescentStates

/-! ### Two facts on values -/

section Bounds

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **A common bound.** Let `p i γ` be a property of `γ` that goes down from `γ` to each `γ' ≤ γ`, and let it hold for some `γ ≠ 0`, for each `i` in a finite set `s`. Then there is one `γ ≠ 0` with `γ ≤ 1` such that `p i γ` holds for all `i ∈ s`. -/
theorem exists_common_bound {ι : Type*} (s : Finset ι) (p : ι → Γ₀ → Prop)
    (hp : ∀ i γ γ', γ' ≤ γ → p i γ → p i γ') (h : ∀ i ∈ s, ∃ γ ≠ 0, p i γ) :
    ∃ γ ≠ 0, γ ≤ 1 ∧ ∀ i ∈ s, p i γ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, le_rfl, fun i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨γ, hγ0, hγ1, hγ⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨δ, hδ0, hδ⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min γ δ, ?_, (min_le_left _ _).trans hγ1, fun i hi => ?_⟩
    · rcases min_choice γ δ with h' | h' <;> rw [h'] <;> assumption
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hp _ _ _ (min_le_right _ _) hδ
      · exact hp _ _ _ (min_le_left _ _) (hγ i hi)

/-- **A polynomial keeps its value near a point where it does not vanish.** Let `f(z) ≠ 0`. Then there is `γ ≠ 0` such that `v(f(y)) = v(f(z))` for each `y` with `v(y - z) < γ`. This is the continuity of Step 2 of the proof of Theorem 9.85.14. -/
theorem exists_valuation_eval_eq {K : Type*} [Field K] (v : Valuation K Γ₀) (f : K[X]) {z : K}
    (hz : f.eval z ≠ 0) : ∃ γ ≠ 0, ∀ y : K, v (y - z) < γ → v (f.eval y) = v (f.eval z) := by
  classical
  have hvz : v (f.eval z) ≠ 0 := (v.ne_zero_iff).mpr hz
  have hex : ∀ i ∈ Finset.range (f.natDegree + 1),
      ∃ γ ≠ 0, v ((hasseDeriv i f).eval z) * γ ≤ v (f.eval z) := by
    intro i _
    by_cases hc : v ((hasseDeriv i f).eval z) = 0
    · exact ⟨1, one_ne_zero, by rw [hc, zero_mul]; exact zero_le⟩
    refine ⟨v (f.eval z) / v ((hasseDeriv i f).eval z), div_ne_zero hvz hc, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_iff.mpr hc)).mp le_rfl
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_common_bound (Finset.range (f.natDegree + 1))
    (fun i γ => v ((hasseDeriv i f).eval z) * γ ≤ v (f.eval z))
    (fun i γ γ' h hp => le_trans (mul_le_mul_of_nonneg_left h zero_le) hp) hex
  refine ⟨γ, hγ0, fun y hy => Valuation.map_eq_of_sub_lt _ ?_⟩
  have htay := T9Kaplansky.aeval_eq_sum_hasseDeriv f z y
  simp only [coe_aeval_eq_eval] at htay
  rw [htay, Finset.sum_range_succ', hasseDeriv_zero', pow_zero, mul_one, add_sub_cancel_right]
  refine Valuation.map_sum_lt _ hvz fun i hi => ?_
  rw [map_mul, map_pow]
  by_cases hc : v ((hasseDeriv (i + 1) f).eval z) = 0
  · rw [hc, zero_mul]
    exact zero_lt_iff.mpr hvz
  have hy1 : v (y - z) ≤ 1 := (hy.trans_le hγ1).le
  calc v ((hasseDeriv (i + 1) f).eval z) * v (y - z) ^ (i + 1)
      ≤ v ((hasseDeriv (i + 1) f).eval z) * v (y - z) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hy1 (Nat.succ_ne_zero i)) zero_le
    _ < v ((hasseDeriv (i + 1) f).eval z) * γ := mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr hc)
    _ ≤ v (f.eval z) := hγ (i + 1) (by rw [Finset.mem_range] at hi ⊢; omega)

end Bounds

/-! ### The approximation step -/

section Approx

variable {k V G : Type*} [Field k] [Field V] [Field G] [Algebra k V] [Algebra V G] [Algebra k G]
  [IsScalarTower k V G]

/-- **The coefficient `c_{P,i}`** (Volume 9, Lemma 9.85.12 of the handbook). It is `P^{[i]}(b) π^i / P(b)`, where `P^{[i]}` is the `i`-th Hasse derivative of `P`. -/
noncomputable def approxCoeff (P : V[X]) (b π : V) (i : ℕ) : V :=
  (hasseDeriv i P).eval b * π ^ i / P.eval b

theorem approxCoeff_zero (P : V[X]) (b π : V) (hP : P.eval b ≠ 0) : approxCoeff P b π 0 = 1 := by
  rw [approxCoeff, hasseDeriv_zero', pow_zero, mul_one, div_self hP]

/-- **The Taylor formula in `w = (t - b) / π`.** If `P(b) ≠ 0`, then `P(t) / P(b) = 1 + ∑_{i ≥ 1} c_{P,i} w^i`. -/
theorem aeval_div_eq_one_add (P : V[X]) (t : G) (b : V) {π : V} (hπ : π ≠ 0)
    (hP : P.eval b ≠ 0) :
    aeval t P / algebraMap V G (P.eval b) = 1 + ∑ i ∈ Finset.range P.natDegree,
      algebraMap V G (approxCoeff P b π (i + 1)) *
        ((t - algebraMap V G b) / algebraMap V G π) ^ (i + 1) := by
  have hterm : ∀ i, algebraMap V G ((hasseDeriv i P).eval b * π ^ i) *
      ((t - algebraMap V G b) / algebraMap V G π) ^ i / algebraMap V G (P.eval b) =
      algebraMap V G (approxCoeff P b π i) * ((t - algebraMap V G b) / algebraMap V G π) ^ i := by
    intro i
    rw [approxCoeff, map_div₀]
    ring
  rw [T9TaylorBound.aeval_eq_sum_mul_pow P t b hπ, Finset.sum_div]
  simp only [hterm]
  rw [Finset.sum_range_succ', approxCoeff_zero P b π hP, map_one, pow_zero, mul_one, add_comm]

/-- **Lemma 9.85.12** (Volume 9 of the handbook, the approximation step). Let `t ∈ G` be transcendental over `V` with `G = V(t)`. Let `b, π ∈ V` with `π ≠ 0` and `v((t - b)/π) < 1`, and let `(R_V, D_V)` be a state of `V`. Then there is a state `(R', D')` of `G` with `R_V ⊆ R'`, in which the elements of `D_V` are monomials. For each polynomial `P` over `V` with `P(b) ≠ 0` and with all `c_{P,i}` for `i ≥ 1` in `R_V`, the element `u_P = P(t)/P(b)` is a unit of `R'`.

The ring `R'` is the ring `R_V[w]_{(𝔪, w)}` of the handbook, with `w = (t - b)/π`, and `D' = D_V ∪ {w}` (Lemma 3.45.17, `Singularity.PolynomialState.exists_isState_polynomial`). -/
theorem exists_isState_approx (WG : ValuationSubring G) {t : G} (htr : Transcendental V t)
    (hadj : IntermediateField.adjoin V {t} = ⊤) {b π : V} (hπ : π ≠ 0)
    (hw : WG.valuation ((t - algebraMap V G b) / algebraMap V G π) < 1)
    {RV : Subalgebra k V} {DV : Finset RV} (hRV : IsState (WG.comap (algebraMap V G)) RV DV) :
    ∃ (R' : Subalgebra k G) (D' : Finset R'), IsState WG R' D' ∧
      (∀ a ∈ RV, algebraMap V G a ∈ R') ∧ (∀ x ∈ DV, IsMonomial R' D' (algebraMap V G x)) ∧
      ∀ P : V[X], P.eval b ≠ 0 → (∀ i, 1 ≤ i → approxCoeff P b π i ∈ RV) →
        aeval t P / algebraMap V G (P.eval b) ∈ R' ∧
          (aeval t P / algebraMap V G (P.eval b))⁻¹ ∈ R' ∧
            aeval t P / algebraMap V G (P.eval b) ≠ 0 := by
  classical
  set w := (t - algebraMap V G b) / algebraMap V G π with hw_def
  have htw : Transcendental V w := T9TaylorBound.transcendental_div htr b hπ
  have hgen : ∀ z : G, ∃ p q : V[X], z = aeval w p / aeval w q := by
    intro z
    have hz : z ∈ IntermediateField.adjoin V {w} := by
      rw [hw_def, T9TaylorBound.adjoin_div_eq t b hπ, hadj]
      exact IntermediateField.mem_top
    rw [IntermediateField.mem_adjoin_simple_iff] at hz
    exact hz
  obtain ⟨R', ι, hwR, hι, hR'⟩ := PolynomialState.exists_isState_polynomial (k := k) htw hgen hw hRV
  refine ⟨R', insert ⟨w, hwR⟩ (DV.image ι), hR', fun a ha => ?_, fun x hx => ?_,
    fun P hP hc => ?_⟩
  · rw [← hι ⟨a, ha⟩]
    exact (ι ⟨a, ha⟩).2
  · rw [← hι x]
    exact isMonomial_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ι hx))
  · have hcR : ∀ i, 1 ≤ i → algebraMap V G (approxCoeff P b π i) ∈ R' := fun i hi => by
      rw [← hι ⟨_, hc i hi⟩]
      exact (ι _).2
    have hcv : ∀ i, 1 ≤ i → WG.valuation (algebraMap V G (approxCoeff P b π i)) ≤ 1 :=
      fun i hi => (WG.valuation_le_one_iff _).mpr (ValuationSubring.mem_comap.mp (hRV.mem (hc i hi)))
    rw [aeval_div_eq_one_add P t b hπ hP]
    have hxR : ∑ i ∈ Finset.range P.natDegree, algebraMap V G (approxCoeff P b π (i + 1)) *
        w ^ (i + 1) ∈ R' :=
      Subalgebra.sum_mem _ fun i _ =>
        R'.mul_mem (hcR _ (Nat.le_add_left 1 i)) (R'.pow_mem hwR _)
    have hxv : WG.valuation (∑ i ∈ Finset.range P.natDegree,
        algebraMap V G (approxCoeff P b π (i + 1)) * w ^ (i + 1)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rw [map_mul, map_pow]
      calc _ ≤ WG.valuation w ^ (i + 1) :=
            mul_le_of_le_one_left zero_le (hcv _ (Nat.le_add_left 1 i))
        _ < 1 := pow_lt_one₀ zero_le hw (Nat.succ_ne_zero i)
    have hv1 := Valuation.map_one_add_of_lt _ hxv
    have hu := R'.add_mem R'.one_mem hxR
    refine ⟨hu, hR'.inv_mem hu hv1, fun h => ?_⟩
    rw [h, map_zero] at hv1
    exact zero_ne_one hv1

/-- **The hypotheses of Lemma 9.85.12 for one polynomial.** `P(b) ≠ 0`, and `v(c_{P,i}) ≤ 1` for each `i ≥ 1`. In additive notation the second condition is `ν(P^{[i]}(b)) + i ν(π) ≥ ν(P(b))`, the hypothesis 2 of the handbook. -/
def IsApprox (WG : ValuationSubring G) (P : V[X]) (b π : V) : Prop :=
  P.eval b ≠ 0 ∧ ∀ i, 1 ≤ i → approxCoeff P b π i ∈ WG.comap (algebraMap V G)

/-- **Theorem 9.85.14, Steps 3 and 4** (Volume 9 of the handbook, one use of M(`V`)). Let M(`V`) hold, let `t ∈ G` be transcendental over `V` with `G = V(t)`, and let `b, π ∈ V` with `π ≠ 0` and `v((t - b)/π) < 1`. Let each element of the finite set `S ⊆ G` be `P(t)/Q(t)` with polynomials `P` and `Q` that satisfy the hypotheses of Lemma 9.85.12. Then there is a state `(R', D')` of `G` in which the elements of `S` are monomials and `S` is totally ordered by divisibility. -/
theorem exists_isState_of_approx (WG : ValuationSubring G)
    (hM : HasPropertyM k (WG.comap (algebraMap V G))) {t : G} (htr : Transcendental V t)
    (hadj : IntermediateField.adjoin V {t} = ⊤) {b π : V} (hπ : π ≠ 0)
    (hw : WG.valuation ((t - algebraMap V G b) / algebraMap V G π) < 1) (S : Finset G)
    (hS : ∀ s ∈ S, ∃ p q : V[X], s = aeval t p / aeval t q ∧ IsApprox WG p b π ∧
      IsApprox WG q b π) :
    ∃ (R' : Subalgebra k G) (D' : Finset R'), IsState WG R' D' ∧
      (∀ s ∈ S, IsMonomial R' D' s) ∧ IsTotallyOrderedByDivisibility R' S := by
  classical
  choose! p q hpq hp hq using hS
  set sV : G → V := fun s => (p s).eval b / (q s).eval b with hsV
  set C : Finset V := (S.biUnion fun s =>
    (Finset.range ((p s).natDegree + 1)).image (approxCoeff (p s) b π) ∪
      (Finset.range ((q s).natDegree + 1)).image (approxCoeff (q s) b π)).filter (· ≠ 0) with hC
  set SV : Finset V := insert 1 (S.image sV ∪ C) with hSV
  have hSV0 : ∀ x ∈ SV, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_ne_zero
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact div_ne_zero (hp s hs).1 (hq s hs).1
    · exact (Finset.mem_filter.mp hx).2
  have hsVmem : ∀ s ∈ S, sV s ∈ SV := fun s hs =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem sV hs))
  obtain ⟨⟨A, D, hAD⟩, hM2⟩ := hM
  obtain ⟨RV, DV, hlater, hmono, hord⟩ := hM2 A D hAD SV hSV0
  have hRV := hlater.1
  have h1 : (1 : V) ∈ SV := Finset.mem_insert_self _ _
  have hcoef : ∀ P : V[X], IsApprox WG P b π →
      (∀ i ∈ Finset.range (P.natDegree + 1), approxCoeff P b π i ≠ 0 →
        approxCoeff P b π i ∈ SV) → ∀ i, 1 ≤ i → approxCoeff P b π i ∈ RV := by
    intro P hP hmem i hi
    by_cases h0 : approxCoeff P b π i = 0
    · rw [h0]
      exact RV.zero_mem
    by_cases hdeg : i ∈ Finset.range (P.natDegree + 1)
    · exact hRV.mem_of_dividesIn (hP.2 i hi) h0 (hord _ (hmem i hdeg h0) 1 h1)
    · exfalso
      apply h0
      rw [Finset.mem_range, not_lt] at hdeg
      rw [approxCoeff, hasseDeriv_eq_zero_of_lt_natDegree P i (by omega), eval_zero, zero_mul,
        zero_div]
  have hpR : ∀ s ∈ S, ∀ i, 1 ≤ i → approxCoeff (p s) b π i ∈ RV := fun s hs =>
    hcoef _ (hp s hs) fun i hi h0 => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩, h0⟩))
  have hqR : ∀ s ∈ S, ∀ i, 1 ≤ i → approxCoeff (q s) b π i ∈ RV := fun s hs =>
    hcoef _ (hq s hs) fun i hi h0 => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩, h0⟩))
  obtain ⟨R', D', hR', hRVR', hDV, hunit⟩ := exists_isState_approx WG htr hadj hπ hw hRV
  have hD'0 : ∀ y ∈ D', (y : G) ≠ 0 := fun y hy => hR'.ne_zero hy
  have he : ∀ s ∈ S, ∃ e : G, s = algebraMap V G (sV s) * e ∧ e ∈ R' ∧ e⁻¹ ∈ R' ∧ e ≠ 0 := by
    intro s hs
    obtain ⟨hup, hup', hup0⟩ := hunit (p s) (hp s hs).1 (hpR s hs)
    obtain ⟨huq, huq', huq0⟩ := hunit (q s) (hq s hs).1 (hqR s hs)
    refine ⟨aeval t (p s) / algebraMap V G ((p s).eval b) *
      (aeval t (q s) / algebraMap V G ((q s).eval b))⁻¹, ?_, R'.mul_mem hup huq', ?_,
      mul_ne_zero hup0 (inv_ne_zero huq0)⟩
    · have hpb : algebraMap V G ((p s).eval b) ≠ 0 := (_root_.map_ne_zero _).mpr (hp s hs).1
      have hqb : algebraMap V G ((q s).eval b) ≠ 0 := (_root_.map_ne_zero _).mpr (hq s hs).1
      have hqt : aeval t (q s) ≠ 0 := by
        intro h
        apply huq0
        rw [h, zero_div]
      have hsVs : sV s = (p s).eval b / (q s).eval b := rfl
      conv_lhs => rw [hpq s hs]
      rw [hsVs, map_div₀]
      field_simp
    · rw [mul_inv, inv_inv]
      exact R'.mul_mem hup' huq
  have hdiv : ∀ s ∈ S, ∀ s' ∈ S, DividesIn RV (sV s) (sV s') → DividesIn R' s s' := by
    intro s hs s' hs' h
    have h' : algebraMap V G (sV s') / algebraMap V G (sV s) ∈ R' := DividesIn.map hRVR' h
    obtain ⟨e, heq, -, heinv, -⟩ := he s hs
    obtain ⟨e', heq', he'R, -, -⟩ := he s' hs'
    show s' / s ∈ R'
    have hkey : s' / s = algebraMap V G (sV s') / algebraMap V G (sV s) * (e' * e⁻¹) := by
      conv_lhs => rw [heq', heq]
      ring
    rw [hkey]
    exact R'.mul_mem h' (R'.mul_mem he'R heinv)
  refine ⟨R', D', hR', fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · obtain ⟨e, heq, heR, heinv, he0⟩ := he s hs
    rw [heq]
    exact (IsMonomial.map hRVR' hD'0 hDV (hmono _ (hsVmem s hs))).mul hD'0
      (isMonomial_of_inv_mem heR heinv he0)
  · rcases hord _ (hsVmem s hs) _ (hsVmem s' hs') with h | h
    · exact Or.inl (hdiv s hs s' hs' h)
    · exact Or.inr (hdiv s' hs' s hs h)

end Approx

/-! ### The levels of a dense tower -/

section Tower

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-- **A level of a dense tower** (Volume 9, Setting 9.85.11 and Remark 9.85.16 of the handbook). The field `G` lies between `F` and `Ω`, and `V ⊆ G` is a subfield with `B ⊆ V`, `G = V(t)`, `t` transcendental over `V`, and M(`V`) for the valuation of `V`. In Setting 9.85.11 the levels are `V = V_j` and `G = G_j = V_j(t)`. -/
structure IsLevel (W : ValuationSubring Ω) (B : IntermediateField k F) (t : F)
    (G : IntermediateField F Ω) (V : IntermediateField k G) : Prop where
  map_mem : ∀ x : B, algebraMap F G x ∈ V
  adjoin_eq : IntermediateField.adjoin V {algebraMap F G t} = ⊤
  transcendental : Transcendental V (algebraMap F G t)
  hasPropertyM : HasPropertyM k ((W.comap (algebraMap G Ω)).comap (algebraMap V G))

/-- **A dense tower** (Volume 9, Setting 9.85.11 and Remark 9.85.16 of the handbook). For each `y ≠ 0` there are a field `G ∈ 𝓛` with a level `V` and an element `b ∈ V` with `v(t - b) < v(y)`. In Setting 9.85.11 this is the hypothesis that `t` lies in the closure of `⋃_j V_j`. The levels need not form a chain. -/
def IsDenseTower (W : ValuationSubring Ω) (B : IntermediateField k F) (t : F)
    (𝓛 : Set (IntermediateField F Ω)) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ G ∈ 𝓛, ∃ V : IntermediateField k G, IsLevel W B t G V ∧
    ∃ b : V, W.valuation (algebraMap F Ω t - algebraMap G Ω (algebraMap V G b)) < W.valuation y

variable {B : IntermediateField k F} {G : IntermediateField F Ω} {V : IntermediateField k G}

/-- The map `B → V` of a level. -/
noncomputable def levelMap (h : ∀ x : B, algebraMap F G x ∈ V) : B →+* V :=
  ((algebraMap F G).comp (algebraMap B F)).codRestrict V h

theorem algebraMap_levelMap (h : ∀ x : B, algebraMap F G x ∈ V) (x : B) :
    algebraMap V G (levelMap h x) = algebraMap F G x :=
  rfl

/-- A polynomial over `B`, moved to `V`, has the value of the polynomial over `B` at `t`. -/
theorem aeval_map_levelMap (h : ∀ x : B, algebraMap F G x ∈ V) (H : B[X]) (t : F) :
    aeval (algebraMap F G t) (H.map (levelMap h)) = algebraMap F G (aeval t H) := by
  rw [aeval_def, eval₂_map, aeval_def, hom_eval₂]
  rfl

/-- A polynomial over `B`, moved to `V` and evaluated at `y ∈ V`, has the value in `Ω` of the polynomial over `B` at `y`. -/
theorem algebraMap_eval_map_levelMap (h : ∀ x : B, algebraMap F G x ∈ V) (H : B[X]) (y : V) :
    algebraMap G Ω (algebraMap V G ((H.map (levelMap h)).eval y)) =
      (H.map ((algebraMap F Ω).comp (algebraMap B F))).eval
        (algebraMap G Ω (algebraMap V G y)) := by
  rw [eval_map, eval_map, hom_eval₂, hom_eval₂]
  rfl

/-- **Theorem 9.85.14** (Volume 9 of the handbook, the limit step, in the form of Remark 9.85.16). Let `t ∈ F` be transcendental over `B ⊆ F` with `F = B(t)`, let `F` have a state, and let `B` have elements `π ≠ 0` of arbitrarily small value. Let the family `𝓛` carry a dense tower. Then each problem of `F` is solved by a state of some field `G ∈ 𝓛`.

The proof is the proof of the handbook. Step 1 writes the elements of the problem as quotients of polynomials over `B` in `t`. Step 2 picks `π ∈ B` and a level with `b` close to `t`, such that the hypotheses of Lemma 9.85.12 hold. Steps 3 and 4 are `exists_isState_of_approx`. The ring `A_0` goes into the state by rules (C) and (U), through a finite set `σ` of elements of `A_0` (`Singularity.T5ValueAscent.exists_map_mem_locSubalgebra`). -/
theorem hasPropertyMIn_of_isDenseTower (B : IntermediateField k F) {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hF : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D)
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    {𝓛 : Set (IntermediateField F Ω)} (hdense : IsDenseTower W B t 𝓛) :
    HasPropertyMIn k W 𝓛 := by
  classical
  refine ⟨hF, fun A₀ D₀ hA₀ P hP => ?_⟩
  set ψ : B →+* Ω := (algebraMap F Ω).comp (algebraMap B F) with hψ
  set T := algebraMap F Ω t with hT
  -- Step 1: the data.
  have hess : Algebra.EssFiniteType k A₀ := by obtain ⟨_, h, -⟩ := hA₀; exact h
  obtain ⟨σ, hσ⟩ := exists_map_mem_locSubalgebra (V := W.comap (algebraMap F Ω)) A₀
    (AlgHom.id k F) (fun a ha => hA₀.valuation_eq_one_of_isUnit ha)
  set Sg : Finset F := insert 1 ((σ.image fun a : A₀ => (a : F)).filter (· ≠ 0) ∪
    D₀.image (fun x : A₀ => (x : F)) ∪ P) with hSg
  have hSg0 : ∀ s ∈ Sg, s ≠ 0 := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact one_ne_zero
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp hs with hs | hs
      · exact (Finset.mem_filter.mp hs).2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
        exact hA₀.ne_zero hx
    · exact hP s hs
  have hrep : ∀ s : F, ∃ r q : B[X], s = aeval t r / aeval t q := by
    intro s
    have hs : s ∈ IntermediateField.adjoin B {t} := by
      rw [hadj]
      exact IntermediateField.mem_top
    rw [IntermediateField.mem_adjoin_simple_iff] at hs
    exact hs
  choose num den hnd using hrep
  have hev0 : ∀ H : B[X], H ≠ 0 → aeval t H ≠ 0 := fun H hH h => htr ⟨H, hH, h⟩
  have hnum0 : ∀ s ∈ Sg, num s ≠ 0 := by
    intro s hs h
    apply hSg0 s hs
    rw [hnd s, h, map_zero, zero_div]
  have hden0 : ∀ s ∈ Sg, den s ≠ 0 := by
    intro s hs h
    apply hSg0 s hs
    rw [hnd s, h, map_zero, div_zero]
  set Ps : Finset B[X] := Sg.image num ∪ Sg.image den with hPs
  have hPs0 : ∀ Q ∈ Ps, Q ≠ 0 := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
      exact hnum0 s hs
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
      exact hden0 s hs
  -- Step 2: the approximation.
  have hDT : ∀ H : B[X], (H.map ψ).eval T = algebraMap F Ω (aeval t H) := by
    intro H
    rw [eval_map, aeval_def, hom_eval₂]
  have hDT0 : ∀ H : B[X], H ≠ 0 → (H.map ψ).eval T ≠ 0 := by
    intro H hH
    rw [hDT]
    exact (_root_.map_ne_zero _).mpr (hev0 H hH)
  set N := Ps.sup natDegree with hN
  let p : B[X] × ℕ → W.ValueGroup → Prop := fun Qi γ => hasseDeriv Qi.2 Qi.1 ≠ 0 →
    (∀ y : Ω, W.valuation (y - T) < γ → W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval y) =
      W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval T)) ∧
    (1 ≤ Qi.2 → γ * W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval T) ≤
      W.valuation ((Qi.1.map ψ).eval T))
  have hpmono : ∀ Qi γ γ', γ' ≤ γ → p Qi γ → p Qi γ' := by
    intro Qi γ γ' hγ hp hne
    obtain ⟨h1, h2⟩ := hp hne
    exact ⟨fun y hy => h1 y (hy.trans_le hγ),
      fun hi => le_trans (mul_le_mul_of_nonneg_right hγ zero_le) (h2 hi)⟩
  obtain ⟨γ₁, hγ₁0, hγ₁1, hγ₁⟩ := exists_common_bound (Ps ×ˢ Finset.range (N + 1)) p hpmono
    (by
      rintro ⟨Q, i⟩ hQi
      have hQ : Q ∈ Ps := (Finset.mem_product.mp hQi).1
      by_cases hne : hasseDeriv i Q = 0
      · exact ⟨1, one_ne_zero, fun h => absurd hne h⟩
      have hD0 := hDT0 _ hne
      have hQ0 := hDT0 _ (hPs0 Q hQ)
      obtain ⟨γc, hγc0, hγc⟩ := exists_valuation_eval_eq W.valuation _ hD0
      have hv0 : W.valuation (((hasseDeriv i Q).map ψ).eval T) ≠ 0 :=
        (W.valuation.ne_zero_iff).mpr hD0
      have hvQ0 : W.valuation ((Q.map ψ).eval T) ≠ 0 := (W.valuation.ne_zero_iff).mpr hQ0
      refine ⟨min γc (W.valuation ((Q.map ψ).eval T) /
        W.valuation (((hasseDeriv i Q).map ψ).eval T)), ?_, fun _ => ⟨fun y hy => ?_, fun _ => ?_⟩⟩
      · rcases min_choice γc (W.valuation ((Q.map ψ).eval T) /
          W.valuation (((hasseDeriv i Q).map ψ).eval T)) with h | h <;> rw [h]
        · exact hγc0
        · exact div_ne_zero hvQ0 hv0
      · exact hγc y (hy.trans_le (min_le_left _ _))
      · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le) ?_
        exact ((le_div_iff₀ (zero_lt_iff.mpr hv0)).mp le_rfl))
  have hall : ∀ Q ∈ Ps, ∀ i, p (Q, i) γ₁ := by
    intro Q hQ i
    by_cases hi : i ∈ Finset.range (N + 1)
    · exact hγ₁ (Q, i) (Finset.mem_product.mpr ⟨hQ, hi⟩)
    · intro hne
      exfalso
      apply hne
      rw [Finset.mem_range, not_lt] at hi
      have hdeg : Q.natDegree ≤ N := Finset.le_sup (f := natDegree) hQ
      exact hasseDeriv_eq_zero_of_lt_natDegree Q i (by omega)
  obtain ⟨y₁, hy₁⟩ := W.valuation_surjective γ₁
  have hy₁0 : y₁ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy₁
    exact hγ₁0 hy₁.symm
  obtain ⟨π, hπ0, hπv⟩ := hsmall y₁ hy₁0
  rw [hy₁] at hπv
  have hψπ : ψ π ≠ 0 := (_root_.map_ne_zero _).mpr (by exact_mod_cast hπ0)
  have hvπ0 : W.valuation (ψ π) ≠ 0 := (W.valuation.ne_zero_iff).mpr hψπ
  obtain ⟨G, hG, V, hlev, b, hb⟩ := hdense (ψ π) hψπ
  set φ := levelMap hlev.map_mem with hφ
  set yb := algebraMap G Ω (algebraMap V G b) with hyb
  have hclose : W.valuation (yb - T) < γ₁ := by
    rw [Valuation.map_sub_swap]
    exact hb.trans hπv
  have hval : ∀ Q ∈ Ps, ∀ i, hasseDeriv i Q ≠ 0 →
      W.valuation (((hasseDeriv i Q).map ψ).eval yb) =
        W.valuation (((hasseDeriv i Q).map ψ).eval T) :=
    fun Q hQ i hne => ((hall Q hQ i) hne).1 yb hclose
  have happrox : ∀ Q ∈ Ps, IsApprox (W.comap (algebraMap G Ω)) (Q.map φ) b (φ π) := by
    intro Q hQ
    have hQ0 : hasseDeriv 0 Q ≠ 0 := by rw [hasseDeriv_zero']; exact hPs0 Q hQ
    have hQb := hval Q hQ 0 hQ0
    rw [hasseDeriv_zero'] at hQb
    have hQb0 : W.valuation ((Q.map ψ).eval yb) ≠ 0 := by
      rw [hQb]
      exact (W.valuation.ne_zero_iff).mpr (hDT0 Q (hPs0 Q hQ))
    refine ⟨fun h => hQb0 ?_, fun i hi => ?_⟩
    · rw [← algebraMap_eval_map_levelMap hlev.map_mem, h, map_zero, map_zero, map_zero]
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ← ValuationSubring.valuation_le_one_iff]
    by_cases hne : hasseDeriv i Q = 0
    · rw [approxCoeff, hasseDeriv_map, hne, Polynomial.map_zero, eval_zero, zero_mul, zero_div,
        map_zero, map_zero, map_zero]
      exact zero_le
    have hcoe : algebraMap G Ω (algebraMap V G (approxCoeff (Q.map φ) b (φ π) i)) =
        ((hasseDeriv i Q).map ψ).eval yb * ψ π ^ i / (Q.map ψ).eval yb := by
      rw [approxCoeff, hasseDeriv_map, map_div₀, map_mul, map_pow, map_div₀, map_mul, map_pow,
        algebraMap_eval_map_levelMap hlev.map_mem, algebraMap_eval_map_levelMap hlev.map_mem]
      rfl
    rw [hcoe, map_div₀, map_mul, map_pow, hval Q hQ i hne, hQb,
      div_le_iff₀ (zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr (hDT0 Q (hPs0 Q hQ)))), one_mul]
    have hπ1 : W.valuation (ψ π) ≤ 1 := (hπv.trans_le hγ₁1).le
    calc W.valuation (((hasseDeriv i Q).map ψ).eval T) * W.valuation (ψ π) ^ i
        ≤ W.valuation (((hasseDeriv i Q).map ψ).eval T) * γ₁ :=
          mul_le_mul_of_nonneg_left ((pow_le_of_le_one zero_le hπ1 (by omega)).trans hπv.le)
            zero_le
      _ = γ₁ * W.valuation (((hasseDeriv i Q).map ψ).eval T) := mul_comm _ _
      _ ≤ W.valuation ((Q.map ψ).eval T) := ((hall Q hQ i) hne).2 hi
  have hφπ : φ π ≠ 0 := by
    intro h
    apply hψπ
    have : algebraMap G Ω (algebraMap V G (φ π)) = ψ π := rfl
    rw [← this, h, map_zero, map_zero]
  have hw : (W.comap (algebraMap G Ω)).valuation ((algebraMap F G t - algebraMap V G b) /
      algebraMap V G (φ π)) < 1 := by
    rw [valuation_comap_lt_one_iff, map_div₀, map_sub, Valuation.map_div]
    change W.valuation (T - yb) / W.valuation (ψ π) < 1
    rw [div_lt_iff₀ (zero_lt_iff.mpr hvπ0), one_mul]
    exact hb
  -- Steps 3 and 4.
  obtain ⟨R', D', hR', hmono, hord⟩ := exists_isState_of_approx (W.comap (algebraMap G Ω))
    hlev.hasPropertyM hlev.transcendental hlev.adjoin_eq hφπ hw (Sg.image (algebraMap F G))
    (by
      intro s' hs'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'
      refine ⟨(num s).map φ, (den s).map φ, ?_, happrox _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hs)), happrox _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hs))⟩
      rw [aeval_map_levelMap, aeval_map_levelMap, ← map_div₀, ← hnd s])
  have hmem : ∀ s ∈ Sg, algebraMap F G s ∈ Sg.image (algebraMap F G) :=
    fun s hs => Finset.mem_image_of_mem _ hs
  have h1 : (1 : G) ∈ Sg.image (algebraMap F G) := by
    rw [← map_one (algebraMap F G)]
    exact hmem 1 (Finset.mem_insert_self _ _)
  have hσR : ∀ a ∈ σ, algebraMap F G a ∈ R' := by
    intro a ha
    by_cases h0 : (a : F) = 0
    · rw [h0, map_zero]
      exact R'.zero_mem
    have haS : (a : F) ∈ Sg := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha, h0⟩)))
    have haW : algebraMap F G a ∈ W.comap (algebraMap G Ω) :=
      ValuationSubring.mem_comap.mpr (ValuationSubring.mem_comap.mp (hA₀.mem a.2))
    exact hR'.mem_of_dividesIn haW ((_root_.map_ne_zero _).mpr h0) (hord _ (hmem _ haS) 1 h1)
  have hA : ∀ a ∈ A₀, algebraMap F G a ∈ R' := by
    intro a ha
    obtain ⟨x, hx, z, hz, hvz, hxz⟩ := hσ (R'.comap (IsScalarTower.toAlgHom k F G))
      (fun a ha => (Subalgebra.mem_comap _ _ _).mpr (hσR a ha)) ⟨a, ha⟩
    have hz1 : (W.comap (algebraMap G Ω)).valuation (algebraMap F G z) = 1 :=
      (valuation_comap_eq_one_iff W (algebraMap G Ω) (algebraMap F G z)).mpr
        ((valuation_comap_eq_one_iff W (algebraMap F Ω) z).mp hvz)
    have hzR : algebraMap F G z ∈ R' := hz
    have hxa : a = x / z := hxz
    rw [hxa, map_div₀, div_eq_mul_inv]
    exact R'.mul_mem hx (hR'.inv_mem hzR hz1)
  refine ⟨G, hG, R', D', hR', hA, fun x hx => hmono _ (hmem _ ?_), fun s hs => hmono _ (hmem _ ?_),
    fun s hs s' hs' => hord _ (hmem _ ?_) _ (hmem _ ?_)⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hx)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hs')

end Tower

end T5DenseTower

end Singularity
