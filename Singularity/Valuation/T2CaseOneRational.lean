/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1CaseOne
import Singularity.Valuation.T1DistanceNegative
import Singularity.Valuation.T1DistanceLink
import Singularity.Valuation.T2DefectStep
import Singularity.Valuation.T1CaseOneIrrational

/-!
# The rational case of Case 1 from the Frobenius reduction

This file is part of the Lean work on Target T2 (issue #580) and Target T1 (issue #509) of the milestone S10. It reduces the rational case of the dichotomy of Case 1 (Volume 9, Theorem 4.4.4 of the handbook, the proof, Case 1, for `λ ∈ QΓ` and `λ ∉ Γ`) to two named hypotheses: the Frobenius reduction at a good centre (Corollary 4.3.11) and the tie theorem in its top form (Theorem 4.4.2). The key lemmas are proved over a general base. The hypothesis `Singularity.T1CaseOne.CaseOneRational p r` of Target T1 is a corollary. Over the union base of Target T2, the file states the two cases of `Singularity.T2DefectStep.CaseOneDichotomy p r` and proves the rational case from the same two kinds of hypotheses.

## The setting

Let `t` be an element of a valued field `Ω` with the valuation `w`, and let `ℓ ≠ 0` be a value. The weight of the index `j` of a polynomial `f` is `w(f_j(t)) ℓ^j`, where `f_j` is the Hasse derivative of order `j`. In the rational case, `ℓ = w(ϖ)` is the greatest lower bound of the values `w(θ₀ - b)` with `b` in the base `B`, and `ℓ` is not a value of `B`.

The Frobenius reduction over the radical base `K_E` at a good centre (Corollary 4.3.11) gives a representative of the form `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)`. Here `F` has `M(F) = {1}` (Corollary 4.3.11 (3)), the weight `m` of the index `1` of `F` has `1 ≤ m` (Corollary 4.3.11 (4), `μ' ≤ 0`), each `C_a` has its coefficients of the degree `a ≠ 0` in a grading by the values (`Singularity.IsValueGrading`), and each weight `x` of each `C_a` has `x ^ p ≤ m` (Corollary 4.3.11 (5) and the component distance). The kernel 11 (`Singularity.isLinearlyDominant_of_negativeDescent`) does not need `ℓ` in the value group of the base. So it applies as it is in the rational case.

## Main results

Over a general base:

* `Singularity.false_of_tie_of_negativeDescent`: the step of kernel 11 for one tie. If `1 < m`, a tie of an index `J ≥ 2` with the index `1` of `f₀`, and a value of `f₀^[J](t)` that is the `p`-th power of a value of degree `0`, then a contradiction.
* `Singularity.isLinearlyDominant_of_negativeDescent_of_top`: kernel 11 with the tie theorem in its top form. The tie hypothesis is needed only for the largest index `J` of a tie, and only if `1 < m`. This is the form of Theorem 4.4.2 of the handbook.
* `Singularity.isLinearlyDominant_or_le_one_of_descent`: if `1 ≤ m`, then `M(f₀) = {1}` with a weight of the index `1` larger than `1`, or each weight of `f₀` of an index `j ≥ 1` is at most `1`. The first case is `μ' < 0` and the second case is `μ' = 0`.
* `Singularity.caseOne_of_descent` and `Singularity.caseOne_of_isFrobeniusDescent`: the conclusion of the rational case of Case 1 in the limit form, for a representative over a field `K`.

For Target T1:

* `Singularity.T2CaseOneRational.caseOneRational_of_frobeniusDescent`: `FrobeniusDescentRational p r` and `TieRational p r` imply `Singularity.T1CaseOne.CaseOneRational p r`.

For Target T2:

* `Singularity.T2CaseOneRational.caseOneDichotomy_of_unionCases`: `UnionCaseOneIrrational p r` and `UnionCaseOneRational p r` imply `Singularity.T2DefectStep.CaseOneDichotomy p r`.
* `Singularity.T2CaseOneRational.unionCaseOneRational_of_frobeniusDescent`: `UnionFrobeniusDescentRational p r` and `UnionTieRational p r` imply `UnionCaseOneRational p r`.

## The proof

Let `m` be the weight of the index `1` of `F`. The proof of kernel 11 shows that the weight of the index `1` of `f₀` is `m` if `1 < m`, and that each weight of `f₀` of an index `j ≥ 1` is at most `m` if `1 ≤ m` (`Singularity.endpointWeight_le_of_descent`). If `1 < m` and some index `J ≥ 2` ties with the index `1`, take the largest such `J`. It is at most the degree of `f₀`, because the weights above the degree are `0`. The tie theorem in its top form gives `y` of degree `0` with `w(f₀^[J](t)) = w(y)^p`. The argument of kernel 11 then gives a contradiction: the value of `f₀^[J](t)` is the value of a sum `∑_a (C_a^[J/p](t))^p` of components of nonzero degrees, and it is also the `p`-th power of a value of degree `0`. If `m = 1`, each weight is at most `1`. This is the second alternative of the rational case, so Sub-case 2b is not needed here.

## What is not proved

* `FrobeniusDescentRational p r` and `UnionFrobeniusDescentRational p r` are not proved. They are the Frobenius reduction of Section 4.3 of the handbook at a good centre for the weight `ℓ = w(ϖ)`: the radical base `K_E`, its graded `p`-basis, the immediate extension `N_E(θ) / N_E` and the grading of `N_E` by the values (Corollary 4.3.11 (1)), the parts (2) to (4) of Corollary 4.3.11, and the choice of the good centre (Definition 4.3.10). The bound `hCw` on the components is in the hypothesis. The merged results `Singularity.artinSchreier_cut_iff`, `Singularity.exists_valuation_aeval_sub_lt_of_artinSchreier` and `Singularity.IsTranscendentalPseudoLimit.endpointWeight_pow_le_of_artinSchreierCut` prove Corollary 4.3.11 (5), the component distance and the bound `hCw` under their own hypotheses (an archimedean value group, `M(F) = {1}` at a point near `t`, and the cut form). The merged results `Singularity.IsTranscendentalPseudoLimit.exists_frobeniusReduction` and `Singularity.IsTranscendentalPseudoLimit.exists_valuation_frobeniusReducedCoeff_eq` give the good centre and its stability. This file does not connect them to the setting of the field of roots.
* `TieRational p r` and `UnionTieRational p r` are not proved. They are Theorem 4.4.2 of the handbook in the rational case off the values, in its top form. Its proof uses the tame base change `K' = K(x^λ)` (Lemmas 4.3.4 and 4.4.11), and it is not formalized in this setting.
* The constant descent `G - ℘(y X^(J/p))` is not used. The research notes give an example where this descent does not end. The Frobenius reduction at a good centre replaces it.
* `Singularity.T1CaseOne.CaseOneIrrational p r` and `UnionCaseOneIrrational p r` are not proved here. For them, `Singularity.T1CaseOneIrrational.exists_valuation_eq_pow_of_not_isGLB` is Lemma X over a union base in the cut form, and `Singularity.T1CaseOneIrrational.caseOneIrrational_of_oddDominantRepresentative` reduces the case of Target T1 to a named hypothesis. Lemma X is for the irrational case, where no two weights are equal. The rational case has ties, so this file uses the tie theorem instead.
* Target T1 and Target T2 of the milestone S10 are not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4 (the proof, Case 1), Theorem 4.4.2, Definition 4.3.10, Corollary 4.3.11, Lemmas 4.3.4 and 4.4.11, and Theorem 5.3.8 with Theorem 5.3.7 for the union base.
-/

open Finset Polynomial

namespace Singularity

section Descent

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] [Zero G]
  (w : Valuation L Γ₀) {p : ℕ} [Fact p.Prime] [CharP L p]

omit [Zero G] in
/-- **The weight of the index `1` after the descent.** Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)`, let `m` be the weight of the index `1` of `F`, with `1 < m`, and let each weight `x` of each `C_a` have `x ^ p ≤ m`. Then the weight of the index `1` of `f₀` is `m`. This is a step of the proof of kernel 11. -/
theorem endpointWeight_one_of_negativeDescent {t : L} {ℓ : Γ₀} {F f₀ : L[X]} {S : Finset G}
    {C : G → L[X]} (hf₀ : f₀ = F + ∑ a ∈ S, (C a ^ p - C a))
    (hm : 1 < endpointWeight w t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight w t ℓ (C a) i ^ p ≤ endpointWeight w t ℓ F 1) :
    endpointWeight w t ℓ f₀ 1 = endpointWeight w t ℓ F 1 := by
  set m := endpointWeight w t ℓ F 1 with hmdef
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hm0 : m ≠ 0 := ne_of_gt (zero_lt_one.trans hm)
  have hd : w ((hasseDeriv 1 F).eval t) ≠ 0 := by
    intro h
    rw [hmdef, endpointWeight, h, zero_mul] at hm0
    exact hm0 rfl
  have hlt : ∀ a ∈ S, w ((hasseDeriv 1 (C a)).eval t) < w ((hasseDeriv 1 F).eval t) := by
    intro a ha
    have h := lt_of_pow_le_of_one_lt hp2 hm (hCw a ha 1 le_rfl)
    rw [hmdef, endpointWeight, endpointWeight] at h
    exact lt_of_mul_lt_mul_right' h
  have hsum : w (∑ a ∈ S, (hasseDeriv 1 (C a)).eval t) < w ((hasseDeriv 1 F).eval t) :=
    Valuation.map_sum_lt w hd hlt
  have hP : ∑ a ∈ S, (hasseDeriv 1 (C a ^ p)).eval t = 0 := by
    refine sum_eq_zero fun a _ => ?_
    rw [hasseDeriv_pow_char_of_not_dvd _ (Nat.Prime.not_dvd_one Fact.out), eval_zero]
  rw [hf₀, endpointWeight, eval_hasseDeriv_descent, hP, add_zero,
    Valuation.map_sub_eq_of_lt_left w hsum, hmdef, endpointWeight]

/-- **One tie gives a contradiction.** Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)` be as in kernel 11 (`Singularity.isLinearlyDominant_of_negativeDescent`), with `1 < m` for the weight `m` of the index `1` of `F`. Let the weight of an index `J ≥ 2` of `f₀` be `m`, and let `w(f₀^[J](t)) = w(y)^p` with `y` of degree `0`. Then this is a contradiction. This is the last step of the proof of kernel 11, for one index `J`. -/
theorem false_of_tie_of_negativeDescent {V : G → AddSubmonoid L} (hV : IsValueGrading w V)
    {t : L} (ht : t ∈ V 0) {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {F f₀ : L[X]} {S : Finset G} (hS : (0 : G) ∉ S)
    {C : G → L[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀ = F + ∑ a ∈ S, (C a ^ p - C a)) (hF : IsLinearlyDominant w t ℓ F)
    (hm : 1 < endpointWeight w t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight w t ℓ (C a) i ^ p ≤ endpointWeight w t ℓ F 1)
    {J : ℕ} (hJ : 2 ≤ J) (hJm : endpointWeight w t ℓ f₀ J = endpointWeight w t ℓ F 1)
    {y : L} (hy : y ∈ V 0) (hwy : w ((hasseDeriv J f₀).eval t) = w y ^ p) : False := by
  set m := endpointWeight w t ℓ F 1 with hmdef
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hm0 : m ≠ 0 := ne_of_gt (zero_lt_one.trans hm)
  have hCj : ∀ j, 1 ≤ j → ∀ a ∈ S, endpointWeight w t ℓ (C a) j < m := fun j hj a ha =>
    lt_of_pow_le_of_one_lt hp2 hm (hCw a ha j hj)
  have hpos : 0 < ℓ ^ J := zero_lt_iff.2 (pow_ne_zero J hℓ)
  set g := m * (ℓ ^ J)⁻¹ with hg
  have hg0 : g ≠ 0 := mul_ne_zero hm0 (inv_ne_zero (pow_ne_zero J hℓ))
  have hval : w ((hasseDeriv J f₀).eval t) = g := by
    rw [hg, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero J hℓ)]
    exact hJm
  -- The part `E` has a value smaller than `g`.
  set E := (hasseDeriv J F).eval t - ∑ a ∈ S, (hasseDeriv J (C a)).eval t with hE
  have hEg : w E < g := by
    have hFJ : w ((hasseDeriv J F).eval t) < g := (lt_mul_inv_iff₀ hpos).2 (hF J hJ)
    have hCJ : w (∑ a ∈ S, (hasseDeriv J (C a)).eval t) < g :=
      Valuation.map_sum_lt w hg0 fun a ha => (lt_mul_inv_iff₀ hpos).2 (hCj J (by omega) a ha)
    exact (Valuation.map_sub w _ _).trans_lt (max_lt hFJ hCJ)
  set P := ∑ a ∈ S, (hasseDeriv J (C a ^ p)).eval t with hPdef
  have hsplit : (hasseDeriv J f₀).eval t = E + P := by
    rw [hf₀, eval_hasseDeriv_descent]
  have hPval : w P = g := by
    have hPX : P = (hasseDeriv J f₀).eval t - E := by
      rw [hsplit]
      ring
    rw [hPX, Valuation.map_sub_eq_of_lt_left w (by rw [hval]; exact hEg), hval]
  by_cases hpJ : p ∣ J
  · obtain ⟨i, rfl⟩ := hpJ
    have hPi : P = ∑ a ∈ S, ((hasseDeriv i (C a)).eval t) ^ p := by
      rw [hPdef]
      refine sum_congr rfl fun a _ => ?_
      rw [hasseDeriv_mul_pow_char, eval_pow]
    have hP0 : P ≠ 0 := by
      intro h
      rw [h, map_zero] at hPval
      exact hg0 hPval.symm
    rw [hPi] at hP0 hPval
    obtain ⟨a, ha, hza, hwa⟩ := hV.exists_valuation_sum_pow_eq hp
      (fun a ha => hV.eval_hasseDeriv_mem ht (hC a ha) i) hP0
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, map_zero, zero_pow hp] at hwy
      exact hg0 (hval ▸ hwy)
    have heq : w ((hasseDeriv i (C a)).eval t) = w y := by
      rw [← pow_left_inj₀ zero_le zero_le hp, ← hwa, hPval, ← hval, hwy]
    exact hV.valuation_ne (fun h : a = 0 => hS (h ▸ ha)) (hV.eval_hasseDeriv_mem ht (hC a ha) i) hy
      hza hy0 heq
  · have hP : P = 0 := by
      rw [hPdef]
      refine sum_eq_zero fun a _ => ?_
      rw [hasseDeriv_pow_char_of_not_dvd _ hpJ, eval_zero]
    rw [hP, map_zero] at hPval
    exact hg0 hPval.symm

/-- **Kernel 11 with the tie theorem in its top form.** Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)` be as in kernel 11 (`Singularity.isLinearlyDominant_of_negativeDescent`), with `1 < m` for the weight `m` of the index `1` of `F`. The tie hypothesis `htie` is needed only for the largest index `J ≥ 2` whose weight is the weight of the index `1`, and only if this weight is larger than `1`. This is the form of Theorem 4.4.2 of the handbook. Then `M(f₀) = {1}`, and the weight of the index `1` of `f₀` is `m`. -/
theorem isLinearlyDominant_of_negativeDescent_of_top {V : G → AddSubmonoid L}
    (hV : IsValueGrading w V) {t : L} (ht : t ∈ V 0) {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {F f₀ : L[X]}
    {S : Finset G} (hS : (0 : G) ∉ S) {C : G → L[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀ = F + ∑ a ∈ S, (C a ^ p - C a)) (hF : IsLinearlyDominant w t ℓ F)
    (hm : 1 < endpointWeight w t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight w t ℓ (C a) i ^ p ≤ endpointWeight w t ℓ F 1)
    (htie : ∀ J, 2 ≤ J → 1 < endpointWeight w t ℓ f₀ 1 →
      (∀ j, 1 ≤ j → endpointWeight w t ℓ f₀ j ≤ endpointWeight w t ℓ f₀ 1) →
      endpointWeight w t ℓ f₀ J = endpointWeight w t ℓ f₀ 1 →
      (∀ j, J < j → endpointWeight w t ℓ f₀ j < endpointWeight w t ℓ f₀ 1) →
      ∃ y ∈ V 0, w ((hasseDeriv J f₀).eval t) = w y ^ p) :
    IsLinearlyDominant w t ℓ f₀ ∧ endpointWeight w t ℓ f₀ 1 = endpointWeight w t ℓ F 1 := by
  classical
  set m := endpointWeight w t ℓ F 1 with hmdef
  have h1 : endpointWeight w t ℓ f₀ 1 = m := endpointWeight_one_of_negativeDescent w hf₀ hm hCw
  have hle : ∀ j, 1 ≤ j → endpointWeight w t ℓ f₀ j ≤ m := fun j hj => by
    rw [hf₀]
    exact endpointWeight_le_of_descent w hℓ hF hm.le hCw hj
  have hzero : ∀ j, f₀.natDegree < j → endpointWeight w t ℓ f₀ j = 0 := fun j hj => by
    rw [endpointWeight, hasseDeriv_eq_zero_of_lt_natDegree _ _ hj, eval_zero, map_zero, zero_mul]
  have hm0 : 0 < m := zero_lt_one.trans hm
  refine ⟨fun J hJ => ?_, h1⟩
  rw [h1]
  refine lt_of_le_of_ne (hle J (by omega)) fun hJm => ?_
  -- The largest index of a tie.
  have hJd : J ≤ f₀.natDegree := by
    by_contra h
    rw [hzero J (not_le.1 h)] at hJm
    exact hm0.ne hJm
  let P : ℕ → Prop := fun j => 2 ≤ j ∧ endpointWeight w t ℓ f₀ j = m
  have hPJ' : 2 ≤ Nat.findGreatest P f₀.natDegree ∧
      endpointWeight w t ℓ f₀ (Nat.findGreatest P f₀.natDegree) = m :=
    Nat.findGreatest_spec (P := P) hJd ⟨hJ, hJm⟩
  have hgr : ∀ j, Nat.findGreatest P f₀.natDegree < j → j ≤ f₀.natDegree →
      ¬ (2 ≤ j ∧ endpointWeight w t ℓ f₀ j = m) := fun j hj hjd =>
    Nat.findGreatest_is_greatest hj hjd
  generalize Nat.findGreatest P f₀.natDegree = J' at hPJ' hgr
  obtain ⟨hJ'2, hJ'm⟩ := hPJ'
  have htop : ∀ j, J' < j → endpointWeight w t ℓ f₀ j < endpointWeight w t ℓ f₀ 1 := by
    intro j hj
    rw [h1]
    by_cases hjd : j ≤ f₀.natDegree
    · exact lt_of_le_of_ne (hle j (by omega)) fun h => hgr j hj hjd ⟨by omega, h⟩
    · rw [hzero j (not_le.1 hjd)]
      exact hm0
  obtain ⟨y, hy, hwy⟩ := htie J' hJ'2 (by rw [h1]; exact hm) (fun j hj => h1 ▸ hle j hj)
    (hJ'm.trans h1.symm) htop
  exact false_of_tie_of_negativeDescent w hV ht hℓ hS hC hf₀ hF hm hCw hJ'2 hJ'm hy hwy

/-- **The two alternatives of Case 1 after the descent.** Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)` be as in kernel 11, but with `1 ≤ m` for the weight `m` of the index `1` of `F` (Corollary 4.3.11 (4), `μ' ≤ 0`). Assume the tie theorem in its top form. Then `M(f₀) = {1}` and the weight of the index `1` of `f₀` is larger than `1` (the case `μ' < 0`), or each weight of `f₀` of an index `j ≥ 1` is at most `1` (the case `μ' = 0`). -/
theorem isLinearlyDominant_or_le_one_of_descent {V : G → AddSubmonoid L}
    (hV : IsValueGrading w V) {t : L} (ht : t ∈ V 0) {ℓ : Γ₀} (hℓ : ℓ ≠ 0) {F f₀ : L[X]}
    {S : Finset G} (hS : (0 : G) ∉ S) {C : G → L[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hf₀ : f₀ = F + ∑ a ∈ S, (C a ^ p - C a)) (hF : IsLinearlyDominant w t ℓ F)
    (hm : 1 ≤ endpointWeight w t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i → endpointWeight w t ℓ (C a) i ^ p ≤ endpointWeight w t ℓ F 1)
    (htie : ∀ J, 2 ≤ J → 1 < endpointWeight w t ℓ f₀ 1 →
      (∀ j, 1 ≤ j → endpointWeight w t ℓ f₀ j ≤ endpointWeight w t ℓ f₀ 1) →
      endpointWeight w t ℓ f₀ J = endpointWeight w t ℓ f₀ 1 →
      (∀ j, J < j → endpointWeight w t ℓ f₀ j < endpointWeight w t ℓ f₀ 1) →
      ∃ y ∈ V 0, w ((hasseDeriv J f₀).eval t) = w y ^ p) :
    (IsLinearlyDominant w t ℓ f₀ ∧ 1 < endpointWeight w t ℓ f₀ 1) ∨
      ∀ j, 1 ≤ j → endpointWeight w t ℓ f₀ j ≤ 1 := by
  rcases hm.lt_or_eq with h | h
  · obtain ⟨hdom, h1⟩ :=
      isLinearlyDominant_of_negativeDescent_of_top w hV ht hℓ hS hC hf₀ hF h hCw htie
    exact Or.inl ⟨hdom, by rw [h1]; exact h⟩
  · refine Or.inr fun j hj => ?_
    rw [hf₀, h]
    exact endpointWeight_le_of_descent w hℓ hF hm hCw hj

end Descent

section Base

universe u

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)

/-- **The Frobenius reduction of a representative.** The polynomial `g ∈ K[X]` has the form `F + ∑_{a ∈ S} (C_a ^ p - C_a)` over `Ω`, as at the end of the Frobenius reduction at a good centre (Corollary 4.3.11 of the handbook, and the descent `f₀ = f^{(r)} - ℘(C_0)` of Case 1 of Theorem 4.4.4). There is a grading `V` of `Ω` by the values with `K` and `t` in the degree `0`. The degrees of `S` are not `0`, and `C_a` has its coefficients in the degree `a`. At the weight `ℓ`, `M(F) = {1}`, the weight `m` of the index `1` of `F` has `1 ≤ m`, and each weight `x` of each `C_a` has `x ^ p ≤ m`. -/
def IsFrobeniusDescent (p : ℕ) (t : Ω) (ℓ : W.ValueGroup) (g : K[X]) : Prop :=
  ∃ (G : Type u) (_ : Zero G) (V : G → AddSubmonoid Ω) (S : Finset G) (C : G → Polynomial Ω)
    (F : Polynomial Ω),
    IsValueGrading W.valuation V ∧ (∀ y : K, algebraMap K Ω y ∈ V 0) ∧ t ∈ V 0 ∧
      (0 : G) ∉ S ∧ (∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a) ∧
      g.map (algebraMap K Ω) = F + ∑ a ∈ S, (C a ^ p - C a) ∧
      IsLinearlyDominant W.valuation t ℓ F ∧ 1 ≤ endpointWeight W.valuation t ℓ F 1 ∧
      ∀ a ∈ S, ∀ i, 1 ≤ i →
        endpointWeight W.valuation t ℓ (C a) i ^ p ≤ endpointWeight W.valuation t ℓ F 1

/-- **The tie theorem in its top form** (Theorem 4.4.2 of the handbook) for one representative `g ∈ K[X]`. Write `β_j = w(g_j(t))`. Let `1 < β_1 ℓ`, let `β_j ℓ^j ≤ β_1 ℓ` for each `j ≥ 1`, and let `J ≥ 2` be the largest index with `β_J ℓ^J = β_1 ℓ`. Then `β_J` is the `p`-th power of a value of `K`. In additive notation: if `μ' < 0` and `J = J(f) ≥ 2` ties with the index `1`, then `β_J ∈ pΓ`. -/
def IsTopTie (p : ℕ) (t : Ω) (ℓ : W.ValueGroup) (g : K[X]) : Prop :=
  ∀ J, 2 ≤ J → 1 < W.valuation (aeval t (hasseDeriv 1 g)) * ℓ →
    (∀ j, 1 ≤ j →
      W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j ≤ W.valuation (aeval t (hasseDeriv 1 g)) * ℓ) →
    W.valuation (aeval t (hasseDeriv J g)) * ℓ ^ J = W.valuation (aeval t (hasseDeriv 1 g)) * ℓ →
    (∀ j, J < j →
      W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j < W.valuation (aeval t (hasseDeriv 1 g)) * ℓ) →
    ∃ y : K, W.valuation (aeval t (hasseDeriv J g)) = W.valuation (algebraMap K Ω y) ^ p

variable {W} {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **The rational case of Case 1 from the descent.** Let `g ∈ K[X]` have the form `F + ∑_{a ∈ S} (C_a ^ p - C_a)` over `Ω`, as in `Singularity.isLinearlyDominant_or_le_one_of_descent`, with `K` and `t` in the degree `0`, and let the tie theorem hold for `g` in its top form. Write `β_j = w(g_j(t))`. Then `g_1(t) ≠ 0` and `β_j ℓ^(j - 1) < β_1` for `2 ≤ j ≤ deg g`, or `β_j ℓ^j ≤ 1` for `1 ≤ j ≤ deg g`. This is the conclusion of `Singularity.T1CaseOne.CaseOneRational`. -/
theorem caseOne_of_descent {G : Type*} [Zero G] {V : G → AddSubmonoid Ω}
    (hV : IsValueGrading W.valuation V) (hK : ∀ y : K, algebraMap K Ω y ∈ V 0) {t : Ω}
    (ht : t ∈ V 0) {ℓ : W.ValueGroup} (hℓ : ℓ ≠ 0) {g : K[X]} {F : Polynomial Ω}
    {S : Finset G}
    (hS : (0 : G) ∉ S) {C : G → Polynomial Ω} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a)
    (hg : g.map (algebraMap K Ω) = F + ∑ a ∈ S, (C a ^ p - C a))
    (hF : IsLinearlyDominant W.valuation t ℓ F) (hm : 1 ≤ endpointWeight W.valuation t ℓ F 1)
    (hCw : ∀ a ∈ S, ∀ i, 1 ≤ i →
      endpointWeight W.valuation t ℓ (C a) i ^ p ≤ endpointWeight W.valuation t ℓ F 1)
    (htie : IsTopTie W p t ℓ g) :
    (aeval t (hasseDeriv 1 g) ≠ 0 ∧ ∀ j ∈ Finset.Icc 2 g.natDegree,
        W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ (j - 1) <
          W.valuation (aeval t (hasseDeriv 1 g))) ∨
      ∀ j ∈ Finset.Icc 1 g.natDegree, W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j ≤ 1 := by
  have htie' : ∀ J, 2 ≤ J → 1 < endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) 1 →
      (∀ j, 1 ≤ j → endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) j ≤
        endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) 1) →
      endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) J =
        endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) 1 →
      (∀ j, J < j → endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) j <
        endpointWeight W.valuation t ℓ (g.map (algebraMap K Ω)) 1) →
      ∃ y ∈ V 0, W.valuation ((hasseDeriv J (g.map (algebraMap K Ω))).eval t) =
        W.valuation y ^ p := by
    intro J hJ h1 hle heq htop
    simp only [endpointWeight_map_algebraMap, pow_one] at h1 hle heq htop
    obtain ⟨y, hy⟩ := htie J hJ h1 hle heq htop
    refine ⟨algebraMap K Ω y, hK y, ?_⟩
    rw [hasseDeriv_map, eval_map_algebraMap]
    exact hy
  rcases isLinearlyDominant_or_le_one_of_descent W.valuation hV ht hℓ hS hC hg hF hm hCw htie' with
    ⟨hdom, h1⟩ | hle
  · rw [endpointWeight_map_algebraMap, pow_one] at h1
    refine Or.inl ⟨fun h => ?_, fun j hj => ?_⟩
    · rw [h, map_zero, zero_mul] at h1
      exact (not_lt.2 zero_le) h1
    · have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1
      have h := hdom j hj2
      rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, pow_one] at h
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, ← mul_assoc] at h
      rw [Nat.add_sub_cancel]
      exact lt_of_mul_lt_mul_right' h
  · refine Or.inr fun j hj => ?_
    have h := hle j (Finset.mem_Icc.1 hj).1
    rwa [endpointWeight_map_algebraMap] at h

/-- **The rational case of Case 1 from the two named properties.** If the representative `g ∈ K[X]` is the result of a Frobenius reduction (`Singularity.IsFrobeniusDescent`) and the tie theorem holds for `g` in its top form (`Singularity.IsTopTie`), then `g_1(t) ≠ 0` and `β_j ℓ^(j - 1) < β_1` for `2 ≤ j ≤ deg g`, or `β_j ℓ^j ≤ 1` for `1 ≤ j ≤ deg g`. -/
theorem caseOne_of_isFrobeniusDescent {t : Ω} {ℓ : W.ValueGroup} (hℓ : ℓ ≠ 0) {g : K[X]}
    (hD : IsFrobeniusDescent W p t ℓ g) (htie : IsTopTie W p t ℓ g) :
    (aeval t (hasseDeriv 1 g) ≠ 0 ∧ ∀ j ∈ Finset.Icc 2 g.natDegree,
        W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ (j - 1) <
          W.valuation (aeval t (hasseDeriv 1 g))) ∨
      ∀ j ∈ Finset.Icc 1 g.natDegree, W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j ≤ 1 := by
  obtain ⟨G, _, V, S, C, F, hV, hK, ht, hS, hC, hg, hF, hm, hCw⟩ := hD
  exact caseOne_of_descent hV hK ht hℓ hS hC hg hF hm hCw htie

end Base

namespace T2CaseOneRational

open IntermediateField T1DescentAssembly T1DefectStep T1CaseOne T2Assembly T2DefectStep

universe u

section Hypotheses

/-- **The Frobenius reduction in the rational case for Target T1** (Volume 9, Definition 4.3.10 and Corollary 4.3.11 of the handbook, and the descent of Case 1 of Theorem 4.4.4). In the setting of `Singularity.T1CaseOne.CaseOneRational`, let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be `w(ϖ)`, and let it not be a value of `B`. Then there are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` such that `g` is the result of a Frobenius reduction at the weight `w(ϖ)` (`Singularity.IsFrobeniusDescent`). This is a named hypothesis. `Singularity.T1RationalFrobenius.frobeniusDescentRational_holds` proves it. -/
def FrobeniusDescentRational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
          ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ IsFrobeniusDescent W p θ₀ (W.valuation ϖ) g

/-- **The tie theorem in the rational case for Target T1** (Volume 9, Theorem 4.4.2 of the handbook, in its top form). In the setting of `Singularity.T1CaseOne.CaseOneRational`, let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be `w(ϖ)`, and let it not be a value of `B`. Then each representative `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L` has `Singularity.IsTopTie` at the weight `w(ϖ)`. This is a named hypothesis. `Singularity.T2TameRootChange.tieRational_holds` proves it. -/
def TieRational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
          ∀ c ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ - c) ^ p - (θ - c) → IsTopTie W p θ₀ (W.valuation ϖ) g

/-- **The irrational case of Case 1 for Target T2** (Volume 9, Theorem 5.3.8, the proof, Case 1, for `λ ∉ QG'`). In the setting of `Singularity.T2DefectStep.CaseOneDichotomy`, let the values `w(θ₀ - b)` with `b` in the union base `B` have no greatest lower bound in the value group of `Ω`. Then there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` and `f_1(θ₀) ≠ 0` such that for each `j ≥ 2` some `a ∈ B` has `β_j w(θ₀ - a)^(j - 1) < β_1`. This is a named hypothesis. `Singularity.T2CaseOneIrrational.unionCaseOneIrrational_holds` proves it. -/
def UnionCaseOneIrrational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
          aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∀ j ∈ Finset.Icc 2 f.natDegree,
            ∃ a : unionBase k W ψ,
              W.valuation (aeval θ₀ (hasseDeriv j f)) *
                  W.valuation (θ₀ - algebraMap _ Ω a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 f))

/-- **The rational case of Case 1 for Target T2** (Volume 9, Theorem 5.3.8, the proof, Case 1 with Theorem 5.3.7, for `λ ∈ QG'` and `λ ∉ G'`). In the setting of `Singularity.T2DefectStep.CaseOneDichotomy`, let the greatest lower bound of the values `w(θ₀ - b)` with `b` in the union base `B` be `ℓ = w(ϖ)` with `ϖ ∈ Ω`. Then there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` such that `f_1(θ₀) ≠ 0` and `β_j ℓ^(j - 1) < β_1` for each `j ≥ 2`, or `β_j ℓ^j ≤ 1` for each `j ≥ 1`. This is the limit form of the handbook. -/
def UnionCaseOneRational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation ϖ) →
          ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
            ((aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧
              ∀ j ∈ Finset.Icc 2 f.natDegree,
                W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ (j - 1) <
                  W.valuation (aeval θ₀ (hasseDeriv 1 f))) ∨
            ∀ j ∈ Finset.Icc 1 f.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j ≤ 1)

/-- **The Frobenius reduction in the rational case for Target T2** (Volume 9, Corollary 4.3.11 of the handbook over the union base, and the descent of Case 1 of Theorem 5.3.8). In the setting of `UnionCaseOneRational`, there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` such that `f` is the result of a Frobenius reduction at the weight `w(ϖ)` (`Singularity.IsFrobeniusDescent`). This is a named hypothesis. `Singularity.T2RadicalBase.unionFrobeniusDescentRational_holds` proves it. -/
def UnionFrobeniusDescentRational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation ϖ) →
          ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
            IsFrobeniusDescent W p θ₀ (W.valuation ϖ) f

/-- **The tie theorem in the rational case for Target T2** (Volume 9, Theorem 5.3.7 of the handbook, in its top form). In the setting of `UnionCaseOneRational`, each representative `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` for some `c ∈ L` has `Singularity.IsTopTie` at the weight `w(ϖ)`. This is a named hypothesis. `Singularity.T2TameRootChange.unionTieRational_holds` proves it. -/
def UnionTieRational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation ϖ) →
          ∀ c ∈ L, ∀ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) →
            IsTopTie W p θ₀ (W.valuation ϖ) f

end Hypotheses

section Reduction

variable {p r : ℕ}

/-- **`CaseOneRational` from the Frobenius reduction and the tie theorem** (Target T1). `FrobeniusDescentRational p r` and `TieRational p r` imply `Singularity.T1CaseOne.CaseOneRational p r`. The proof is `Singularity.caseOne_of_isFrobeniusDescent`: kernel 11 with the top form of the tie theorem if `μ' < 0`, and the bound of `Singularity.endpointWeight_le_of_descent` if `μ' = 0`. -/
theorem caseOneRational_of_frobeniusDescent (hD : FrobeniusDescentRational.{u} p r)
    (hT : TieRational.{u} p r) : CaseOneRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hDs hoff ϖ hϖ0 hglb
  have : Fact p.Prime := ⟨prime_of_isDefectStep hDs⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨c, hc, g, hg, hFD⟩ := hD k K Ω V W hS z L θ₀ θ hz hC hDs hoff ϖ hϖ0 hglb
  exact ⟨c, hc, g, hg, caseOne_of_isFrobeniusDescent ((Valuation.ne_zero_iff _).2 hϖ0) hFD
    (hT k K Ω V W hS z L θ₀ θ hz hC hDs hoff ϖ hϖ0 hglb c hc g hg)⟩

/-- **`UnionCaseOneRational` from the Frobenius reduction and the tie theorem** (Target T2). `UnionFrobeniusDescentRational p r` and `UnionTieRational p r` imply `UnionCaseOneRational p r`. The proof is the same as for `caseOneRational_of_frobeniusDescent`. -/
theorem unionCaseOneRational_of_frobeniusDescent (hD : UnionFrobeniusDescentRational.{u} p r)
    (hT : UnionTieRational.{u} p r) : UnionCaseOneRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hDs hoff
    ϖ hϖ0 hglb
  have : Fact p.Prime := ⟨prime_of_isDefectStep hDs⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨c, hc, f, hf, hFD⟩ :=
    hD k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hDs hoff ϖ hϖ0 hglb
  exact ⟨c, hc, f, hf, caseOne_of_isFrobeniusDescent ((Valuation.ne_zero_iff _).2 hϖ0) hFD
    (hT k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hDs hoff ϖ hϖ0 hglb c hc f hf)⟩

/-- **The dichotomy of Case 1 for Target T2 from its two cases.** `UnionCaseOneIrrational p r` and `UnionCaseOneRational p r` imply `Singularity.T2DefectStep.CaseOneDichotomy p r`. In the rational case, the greatest lower bound `ℓ` is not `0`, because the distance of `θ₀` to the union base is finite. The limit form gives the point form by `Singularity.T1CaseOne.exists_dominant_of_isGLB` and `Singularity.T1CaseOne.forall_exists_lt_of_isGLB`. In the irrational case, the point nearest to `θ₀` serves for all the indices. -/
theorem caseOneDichotomy_of_unionCases (hI : UnionCaseOneIrrational.{u} p r)
    (hR : UnionCaseOneRational.{u} p r) : T2DefectStep.CaseOneDichotomy.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hoff
  by_cases hex : ∃ ℓ : W.ValueGroup,
      IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ
  · -- The rational case.
    obtain ⟨ℓ, hglb⟩ := hex
    obtain ⟨ϖ, rfl⟩ := W.valuation_surjective ℓ
    have hϖ0 : ϖ ≠ 0 := by
      rintro rfl
      obtain ⟨y, hy0, hy⟩ := hC.distance
      have h : W.valuation y ≤ W.valuation (0 : Ω) := hglb.2 (by
        rintro _ ⟨b, rfl⟩
        exact hy b b.2)
      rw [map_zero] at h
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm h zero_le))
    obtain ⟨c, hc, f, hf, hdom | hnn⟩ :=
      hR k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hoff ϖ hϖ0 hglb
    · obtain ⟨a, ha⟩ := T1CaseOne.exists_dominant_of_isGLB W hglb f hdom.2
      exact ⟨c, hc, f, hf, Or.inl ⟨hdom.1, a, ha⟩⟩
    · exact ⟨c, hc, f, hf, Or.inr (T1CaseOne.forall_exists_lt_of_isGLB W hglb f hnn)⟩
  · -- The irrational case.
    push Not at hex
    obtain ⟨c, hc, f, hf, h1, hj⟩ :=
      hI k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hex
    obtain ⟨a, ha⟩ := T1CaseOne.exists_forall_mul_pow_lt W.valuation
      (fun j => W.valuation (aeval θ₀ (hasseDeriv j f))) (fun j => j - 1) _ hj
    exact ⟨c, hc, f, hf, Or.inl ⟨h1, a, ha⟩⟩

end Reduction

end T2CaseOneRational

end Singularity
