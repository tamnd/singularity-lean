/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Quotient
import Singularity.Valuation.T3RationalMProof
import Singularity.Valuation.T3QuotedInputs
import Singularity.Valuation.T1ResidueField
import Singularity.Valuation.T1LocalUniformization
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.Extension.Defect
import Singularity.Valuation.Extension.HenselizationCompositum

/-!
# The limit step in rank one

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box L1 of the plan for the field `rationalM`. It proves Lemma 7.5.45 of Volume 9 of the handbook (the limit step in rank one), and with it the named hypothesis `Singularity.T3CaseAInfinite.LimitStepFacts` of Lemma 7.5.21, part 1, for the valuations of Setting RF of rank one (Definition 7.5.9). The proof uses one named hypothesis: the henselization of the field `k(z)` of an Abhyankar valuation is defectless (Corollary 5.12.4, part 1, and Theorem 5.11.9, part 1, of Volume 9, and [Kuh10, Theorem 1.1]). It does not use [Nar21, Proposition 3.5] or [NN, Section 7]. Remark 7.5.46 shows that this hypothesis is necessary: without a defectless henselization, the conclusion of `LimitStepFacts` can fail.

## The setting

Let `F` be a continuous family of augmentations of `μ` below `ν`, let `ν` agree with `μ` on the constants and in degree less than the degree of the family, let `ν` have support `0`, and let `φ` be a limit key polynomial of `F` of degree `D`. The structure `LimitData ν F φ` holds these facts.

## The proof

1. The support (Lemma 7.5.45, part 2). The limit augmentation `w_0 = [μ_∞; φ, 0]` is a valuation (`Singularity.ContinuousFamily.limitAugmentedValuation`). Its value at `f` is the limit value of the remainder of `f` modulo `φ`, and this is `ν(f %ₘ φ)`. Since `ν` has support `0`, the support of `w_0` is the ideal `(φ)`. The support is a prime ideal, so `φ` is irreducible, and `w_0` gives a valuation `w` of the field `L = K[X]/(φ)`. For `g` of degree less than `D`, `w(g(θ)) = ν(g)`.
2. The irreducibility over the henselization (Lemma 7.5.45, part 1). Let `Ω` be an algebraic closure of `L`, let `W` be a valuation ring of `Ω` over the valuation ring of `w`, and let `H` be the henselization of `K` in `Ω`. In rank one, each element of `H` is a limit of elements of `K` (Lemma 4.5.1 of Volume 9, `Singularity.henselizationOver_le_valuationClosure`). Assume that `φ = A B` over `H` with `deg A, deg B < D`. Take approximations `A'` and `B'` over `K` of degree less than `D`. Then all the coefficients of `φ - A' B'` have small values, so `μ_i(φ - A' B') < ν(φ) ≤ μ_i(φ)` for all large `i`. Thus `μ_i(φ) = μ_i(A' B')` for all large `i`. But `A' B'` is stable, since `A'` and `B'` have degree less than `D`. So `φ` is stable. This is a contradiction (`LimitData.false_of_map_eq_mul`). Thus `[H(θ) : H] = D`.
3. The degree formula (Lemma 7.5.45, parts 3 and 4). By Definition 3.2.1 of Volume 3, `e f d = [H(θ) : H]` for the extension `K(θ)/K` (`Singularity.ramificationIndex_mul_residueDegree_mul_henselizationDefect`). The named hypothesis gives `d = 1`. The condition on the residues gives `f = 1`. So `e = D`.
4. The ramification index. The value group of `K(θ)` is the group of the values `ν(g)` with `deg g < D`, and the values of `K` are `Γ_0`. So `e` is the index in `LimitStepFacts`.

## Main definitions

* `Singularity.T3QuotedInputs.AbhyankarDefectless` (in `T3QuotedInputs.lean`, box L3): the named hypothesis. The henselization of `k(z)` is defectless for a valuation that is trivial on the algebraically closed field `k`, has the residue field `k` and has free values on `z_1, ..., z_m`.
* `Singularity.T3LimitStepRF.LimitData ν F φ`: the setting of `LimitStepFacts`.

## Main results

* `Singularity.T3LimitStepRF.LimitData.supp_val0` and `Singularity.T3LimitStepRF.LimitData.irreducible`: the support `(φ)` and the irreducibility of `φ`.
* `Singularity.T3LimitStepRF.LimitData.false_of_map_eq_mul`: `φ` has no factorization into factors of smaller degree with coefficients that are limits of elements of `K`.
* `Singularity.T3LimitStepRF.relIndex_eq_of_defectless` and `Singularity.T3LimitStepRF.limitStepFacts_of_defectless`: `LimitStepFacts ν` for a valuation `ν` with an archimedean value group and a defectless henselization of the constants.
* `Singularity.T3LimitStepRF.henselizationDefect_eq_one_of_isDefectlessIn`: a defectless henselization of `k(z)` at one valuation ring `W` gives the defect `1` for each finite extension of `k(x)` in an algebraic closure.
* `Singularity.T3LimitStepRF.henselizationDefect_eq_one_of_abhyankarDefectless`: `AbhyankarDefectless` gives the defect `1` for each finite extension of `k(x)` in an algebraic closure.
* `Singularity.T3LimitStepRF.limitStepFactsRF_of_defectless`: `AbhyankarDefectless` gives `LimitStepFactsRF r`.
* `Singularity.T3LimitStepRF.rationalM_of_defectlessRF`: `AbhyankarDefectless` gives `RationalM p r`.

## References

* The handbook, Volume 9, Lemmas 7.5.21 and 7.5.45, Remark 7.5.46, Definition 7.5.9, Lemma 4.5.1, Theorem 5.11.9 and Corollary 5.12.4, and Volume 3, Definition 3.2.1.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
-/

open Polynomial IntermediateField Module

namespace Singularity

open T1DescentAssembly

namespace T3LimitStepRF

open T3AdmissibleSequence T3CaseAInfinite T3RFKeyChain T3RationalMProof T3QuotedInputs

universe u

/-! ### Approximation of polynomials -/

section Approx

variable {K : Type*} [Field K]

/-- The coefficients of the polynomial `∑_{m < D} a_m X ^ m`. -/
theorem coeff_sum_C_mul_X_pow (a : ℕ → K) (D n : ℕ) :
    (∑ m ∈ Finset.range D, C (a m) * X ^ m).coeff n = if n < D then a n else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

/-- The polynomial `∑_{m < D} a_m X ^ m` has degree less than `D`. -/
theorem degree_sum_C_mul_X_pow_lt (a : ℕ → K) (D : ℕ) :
    (∑ m ∈ Finset.range D, C (a m) * X ^ m : K[X]).degree < (D : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    simp [not_lt.2 hm]

variable {Ω : Type*} [Field Ω] [Algebra K Ω]

/-- **Approximation of a polynomial.** Let the coefficients of `p ∈ Ω[X]` be limits of elements of `K`, and let `deg p < D`. Then for each `y ≠ 0` there is `q ∈ K[X]` of degree less than `D` such that each coefficient of `p - q` has a value less than `w(y)`. The bound is for the monomial valuation `[w; X, 1]` (Lemma 3.3.2 of Volume 3). -/
theorem exists_approx (W : ValuationSubring Ω) {p : Polynomial Ω} {D : ℕ}
    (hp : ∀ n, IsValuationLimit K W (p.coeff n)) (hpd : p.natDegree < D) {y : Ω} (hy : y ≠ 0) :
    ∃ q : K[X], q.degree < D ∧
      monomialValuation W.valuation 1 (p - q.map (algebraMap K Ω)) < W.valuation y := by
  choose a ha using fun n => hp n y hy
  refine ⟨∑ m ∈ Finset.range D, C (a m) * X ^ m, degree_sum_C_mul_X_pow_lt a D, ?_⟩
  show monomialValuationFun W.valuation 1 _ < _
  refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (valuation_pos_of_ne_zero W hy))).2
    fun n _ => ?_
  rw [one_pow, mul_one, coeff_sub, coeff_map, coeff_sum_C_mul_X_pow]
  split_ifs with hn
  · exact ha n
  · rw [coeff_eq_zero_of_natDegree_lt (hpd.trans_le (not_lt.1 hn)), map_zero, sub_zero,
      map_zero]
    exact valuation_pos_of_ne_zero W hy

end Approx

/-! ### The setting -/

section Limit

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {μ : Valuation K[X] Γ₀} {ι : Type*} [LinearOrder ι]

/-- **The setting of `LimitStepFacts`** (Volume 9, Lemma 7.5.45 of the handbook). `F` is a continuous family of augmentations of `μ` below `ν` in additive notation, `ν` agrees with `μ` on the constants and in degree less than the degree of the family, `φ` is a limit key polynomial of `F`, and `ν` has support `0`. -/
structure LimitData (ν : Valuation K[X] Γ₀) (F : ContinuousFamily μ ι) (φ : K[X]) : Prop where
  map_C : ∀ c, ν (C c) = μ (C c)
  le : ∀ i f, ν f ≤ augmentedValuationFun μ (F.key i) (F.value i) f
  low : ∀ i (a : K[X]), a.degree < (F.key i).degree → ν a = μ a
  isLimitKey : F.IsLimitKeyPolynomial φ
  supp : ∀ f : K[X], ν f = 0 → f = 0

namespace LimitData

variable {ν : Valuation K[X] Γ₀} {F : ContinuousFamily μ ι} {φ : K[X]}
  [Nonempty ι] [NoMaxOrder ι] (h : LimitData ν F φ)
include h

/-- A polynomial of degree less than `D` has the limit value `ν(g)`. -/
theorem stableValue_eq {g : K[X]} (hg : g.degree < φ.degree) : F.stableValue g = ν g :=
  F.stableValue_eq_of_isStable h.le h.low (h.isLimitKey.isStable_of_degree_lt hg)

omit [NoMaxOrder ι] in
/-- The constants have degree less than `D`. -/
theorem degree_C_lt (c : K) : (C c).degree < φ.degree :=
  degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 h.isLimitKey.natDegree_pos)

omit [Nonempty ι] [NoMaxOrder ι] in
/-- The valuation `μ_i` agrees with `ν` on the constants. -/
theorem val_C (i : ι) (c : K) : F.val i (C c) = ν (C c) := by
  rw [F.val_of_degree_lt (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.1 (F.keyPolynomial i).natDegree_pos)) i, h.map_C]

/-- The limit augmentation `w_0 = [μ_∞; φ, 0]`. -/
noncomputable def val0 : Valuation K[X] Γ₀ :=
  F.limitAugmentedValuation φ 0 h.isLimitKey fun _ => zero_le

/-- **The values of `w_0`.** `w_0(f) = ν(f %ₘ φ)`. Only the term of index `0` of the `φ`-expansion is nonzero. -/
theorem val0_apply (f : K[X]) : h.val0 f = ν (f %ₘ φ) := by
  have hm := h.isLimitKey.monic
  have hd := h.isLimitKey.natDegree_pos
  rw [← h.stableValue_eq (degree_modByMonic_lt f hm)]
  show F.limitAugmentedValuationFun φ 0 f = _
  refine le_antisymm ((F.limitAugmentedValuationFun_le_iff hm hd).2 fun j => ?_)
    (F.stableValue_modByMonic_le_limitAugmentedValuationFun hm hd f)
  cases j with
  | zero => rw [expansionCoeff_zero_eq_modByMonic, pow_zero, mul_one]
  | succ j =>
    rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
    exact zero_le

theorem val0_eq_zero_iff {f : K[X]} : h.val0 f = 0 ↔ φ ∣ f := by
  rw [h.val0_apply, ← modByMonic_eq_zero_iff_dvd h.isLimitKey.monic]
  exact ⟨h.supp _, fun hf => by rw [hf, Valuation.map_zero]⟩

/-- **The support of `w_0` is `(φ)`** (Volume 9, Lemma 7.5.45, part 2, of the handbook). -/
theorem supp_val0 : h.val0.supp = Ideal.span {φ} := by
  ext f
  rw [Valuation.mem_supp_iff, Ideal.mem_span_singleton, h.val0_eq_zero_iff]

/-- **The polynomial `φ` is irreducible.** The support of a valuation is a prime ideal. -/
theorem irreducible : Irreducible φ := by
  have hp : (Ideal.span {φ}).IsPrime := h.supp_val0 ▸ inferInstance
  exact ((Ideal.span_singleton_prime h.isLimitKey.monic.ne_zero).1 hp).irreducible

/-- The valuation `w` of `K[X]/(φ)` that `w_0` gives. -/
noncomputable def valQ : Valuation (AdjoinRoot φ) Γ₀ :=
  h.val0.onQuot (le_of_eq h.supp_val0.symm)

theorem valQ_mk (g : K[X]) : h.valQ (AdjoinRoot.mk φ g) = h.val0 g :=
  rfl

/-- `w(g(θ)) = ν(g)` for `deg g < D`. -/
theorem valQ_mk_of_degree_lt {g : K[X]} (hg : g.degree < φ.degree) :
    h.valQ (AdjoinRoot.mk φ g) = ν g := by
  rw [valQ_mk, val0_apply, (modByMonic_eq_self_iff h.isLimitKey.monic).2 hg]

theorem valQ_algebraMap (c : K) : h.valQ (algebraMap K (AdjoinRoot φ) c) = ν (C c) := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, h.valQ_mk_of_degree_lt (h.degree_C_lt c)]

omit [Nonempty ι] [NoMaxOrder ι] in
/-- Each element of `K[X]/(φ)` is `g(θ)` for some `g` of degree less than `D`. -/
theorem exists_mk_eq (y : AdjoinRoot φ) :
    ∃ g : K[X], g.degree < φ.degree ∧ AdjoinRoot.mk φ g = y := by
  have hm := h.isLimitKey.monic
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨p %ₘ φ, degree_modByMonic_lt p hm, ?_⟩
  rw [← AdjoinRoot.modByMonicHom_mk hm]
  exact AdjoinRoot.mk_leftInverse hm _

omit [NoMaxOrder ι] in
/-- **No factorization with limit coefficients** (Volume 9, Lemma 7.5.45, part 1, of the handbook). Let `Ω` be a field over `K` with a valuation ring `W` that is compatible with `ν` on `K`. Let each value of `Γ₀` have a smaller value of a constant (`hthr`). Then `φ` is not a product `A B` over `Ω` with `deg A, deg B < D` and with coefficients that are limits of elements of `K`. Approximations `A'` and `B'` over `K` give `μ_i(φ - A' B') < ν(φ) ≤ μ_i(φ)` for large `i`, so `φ` is stable, a contradiction. -/
theorem false_of_map_eq_mul {Ω : Type*} [Field Ω] [Algebra K Ω] (W : ValuationSubring Ω)
    (hW : ∀ a b : K, W.valuation (algebraMap K Ω a) < W.valuation (algebraMap K Ω b) →
      ν (C a) < ν (C b))
    (hthr : ∀ δ : Γ₀, δ ≠ 0 → ∃ c : K, c ≠ 0 ∧ ∀ a : K, ν (C a) < ν (C c) → ν (C a) < δ)
    {A B : Polynomial Ω} (hA : ∀ n, IsValuationLimit K W (A.coeff n))
    (hB : ∀ n, IsValuationLimit K W (B.coeff n)) (hAd : A.natDegree < φ.natDegree)
    (hBd : B.natDegree < φ.natDegree) (hAB : φ.map (algebraMap K Ω) = A * B) : False := by
  classical
  have hm := h.isLimitKey.monic
  set D := φ.natDegree with hD
  have hφ0 : ν φ ≠ 0 := fun h0 => hm.ne_zero (h.supp φ h0)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  set M : Γ₀ := max 1 (F.val i₀ X) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : M ^ (2 * D) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hM1))
  set δ : Γ₀ := ν φ * (M ^ (2 * D))⁻¹ with hδ
  have hδ0 : δ ≠ 0 := mul_ne_zero hφ0 (inv_ne_zero hM0)
  obtain ⟨c, hc0, hc⟩ := hthr δ hδ0
  -- the monomial valuation on `Ω[X]`
  set G := monomialValuation W.valuation (1 : W.ValueGroup) with hG
  set R : W.ValueGroup := max 1 (max (G A) (G B)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hWc : 0 < W.valuation (algebraMap K Ω c) :=
    valuation_pos_of_ne_zero W ((_root_.map_ne_zero _).2 hc0)
  set ε : W.ValueGroup := min (W.valuation (algebraMap K Ω c) * R⁻¹) 1 with hε
  have hε0 : 0 < ε :=
    lt_min (zero_lt_iff.2 (mul_ne_zero hWc.ne' (inv_ne_zero hR0.ne'))) zero_lt_one
  obtain ⟨y, hy⟩ := W.valuation_surjective ε
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact hε0.ne hy
  obtain ⟨A', hA'd, hA'⟩ := exists_approx W hA hAd hy0
  obtain ⟨B', hB'd, hB'⟩ := exists_approx W hB hBd hy0
  rw [hy] at hA' hB'
  set f := φ - A' * B' with hf
  -- the monomial value of `φ - A' B'` over `Ω` is less than `w(c)`
  have hGB' : G (B'.map (algebraMap K Ω)) ≤ R := by
    have : B'.map (algebraMap K Ω) = B - (B - B'.map (algebraMap K Ω)) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact hB'.le.trans ((min_le_right _ _).trans hR1)
  have hεR : R * ε ≤ W.valuation (algebraMap K Ω c) := by
    calc R * ε ≤ R * (W.valuation (algebraMap K Ω c) * R⁻¹) := mul_le_mul_right (min_le_left _ _) R
      _ = W.valuation (algebraMap K Ω c) := by
        rw [mul_comm (W.valuation _), ← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul]
  have hGf : G (f.map (algebraMap K Ω)) < W.valuation (algebraMap K Ω c) := by
    have heq : f.map (algebraMap K Ω) = A * (B - B'.map (algebraMap K Ω)) +
        (A - A'.map (algebraMap K Ω)) * B'.map (algebraMap K Ω) := by
      rw [hf, Polynomial.map_sub, Polynomial.map_mul, hAB]
      ring
    rw [heq]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [Valuation.map_mul]
      calc G A * G (B - B'.map (algebraMap K Ω)) ≤ R * G (B - B'.map (algebraMap K Ω)) :=
            mul_le_mul_left ((le_max_left _ _).trans (le_max_right _ _)) _
        _ < R * ε := mul_lt_mul_of_pos_left hB' hR0
        _ ≤ _ := hεR
    · rw [Valuation.map_mul]
      calc G (A - A'.map (algebraMap K Ω)) * G (B'.map (algebraMap K Ω))
          ≤ G (A - A'.map (algebraMap K Ω)) * R := mul_le_mul_right hGB' _
        _ < ε * R := mul_lt_mul_of_pos_right hA' hR0
        _ ≤ _ := by rw [mul_comm]; exact hεR
  -- so each coefficient of `f` has a value less than `δ`
  have hcoeff : ∀ n, ν (C (f.coeff n)) < δ := fun n => by
    refine hc _ (hW _ _ (lt_of_le_of_lt ?_ hGf))
    have := le_monomialValuationFun (v := W.valuation) (γ := (1 : W.ValueGroup))
      (f.map (algebraMap K Ω)) n
    rwa [one_pow, mul_one, coeff_map] at this
  -- the degrees
  have hφd : φ.degree = D := degree_eq_natDegree hm.ne_zero
  have hA'φ : A'.degree < φ.degree := hφd ▸ hA'd
  have hB'φ : B'.degree < φ.degree := hφd ▸ hB'd
  have hfd : f.natDegree ≤ 2 * D := by
    have h1 : A'.natDegree ≤ D := natDegree_le_of_degree_le hA'd.le
    have h2 : B'.natDegree ≤ D := natDegree_le_of_degree_le hB'd.le
    have h3 : (A' * B').natDegree ≤ 2 * D :=
      (natDegree_mul_le_of_le h1 h2).trans (by omega : D + D ≤ 2 * D)
    rw [hf]
    exact (natDegree_sub_le_of_le (le_refl φ.natDegree) h3).trans (max_le (by omega) le_rfl)
  -- `μ_i(f) < ν(φ) ≤ μ_i(φ)` for `i ≥ i₀`
  have hval : ∀ i, i₀ ≤ i → F.val i f < F.val i φ := fun i hi => by
    refine lt_of_lt_of_le ?_ (h.le i φ)
    refine (map_le_monomialValuationFun (v := ν.comap (C : K →+* K[X]))
      (fun a => h.val_C i a) f).trans_lt ?_
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hφ0))).2 fun k hk => ?_
    have hk2 : k ≤ 2 * D := (le_natDegree_of_mem_supp k hk).trans hfd
    have hX : F.val i X ≤ M := (F.val_le_val hi X).trans (le_max_right _ _)
    calc (ν.comap (C : K →+* K[X])) (f.coeff k) * F.val i X ^ k
        ≤ ν (C (f.coeff k)) * M ^ (2 * D) := by
          refine mul_le_mul_right ((pow_le_pow_left₀ zero_le hX k).trans ?_) _
          exact pow_le_pow_right₀ hM1 hk2
      _ < δ * M ^ (2 * D) := mul_lt_mul_of_pos_right (hcoeff k) (zero_lt_iff.2 hM0)
      _ = ν φ := by rw [hδ, inv_mul_cancel_right₀ hM0]
  have hval' : ∀ i, i₀ ≤ i → F.val i (A' * B') = F.val i φ := fun i hi => by
    rw [show A' * B' = φ - f by rw [hf, sub_sub_cancel]]
    exact Valuation.map_sub_eq_of_lt_left _ (hval i hi)
  -- `A' B'` is stable, so `φ` is stable
  have hs := ((h.isLimitKey.isStable_of_degree_lt hA'φ).stableValue_mul
    (h.isLimitKey.isStable_of_degree_lt hB'φ)).1
  obtain ⟨i₁, hi₁⟩ := ContinuousFamily.isStable_iff.1 hs
  refine h.isLimitKey.not_isStable (ContinuousFamily.isStable_iff.2 ⟨max i₀ i₁, fun j hj => ?_⟩)
  have hj₀ : i₀ ≤ j := le_trans (le_max_left _ _) hj
  have hj₁ : i₁ ≤ j := le_trans (le_max_right _ _) hj
  rw [← hval' j hj₀, ← hval' _ (le_max_left _ _), hi₁ j hj₁, hi₁ _ (le_max_right _ _)]

end LimitData

end Limit

/-! ### The limit step -/

section Main

variable {K : Type u} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {μ ν : Valuation K[X] Γ₀} {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
  {F : ContinuousFamily μ ι} {φ : K[X]}

/-- **The archimedean property for an algebraic extension.** Let `Ω` be algebraic over `K`, and let the values of `W` on `K` be ordered as the values of `ν` on the constants. If the values of the constants are archimedean (`hΓ`), then so are the values of `W`. The proof is the proof of `Singularity.exists_valuation_pow_lt_of_comap_eq`. -/
theorem exists_valuation_pow_lt_of_algebraic {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (W : ValuationSubring Ω)
    (hcmp : ∀ a b : K, W.valuation (algebraMap K Ω a) < W.valuation (algebraMap K Ω b) ↔
      ν (C a) < ν (C b))
    (hsupp : ∀ f : K[X], ν f = 0 → f = 0)
    (hΓ : ∀ (a : K) (δ : Γ₀), ν (C a) < 1 → δ ≠ 0 → ∃ n : ℕ, ν (C a) ^ n < δ) {e y : Ω}
    (he : W.valuation e < 1) (hy : y ≠ 0) : ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
  have hy0 : 0 < W.valuation y := valuation_pos_of_ne_zero W hy
  by_cases he0 : e = 0
  · exact ⟨1, by rw [he0, map_zero, pow_one]; exact hy0⟩
  obtain ⟨m, hm, a, ha⟩ := exists_pow_valuation_eq_algebraMap (K := K) (w := W.valuation) he0
    (Algebra.IsAlgebraic.isAlgebraic e)
  obtain ⟨l, hl, b, hb⟩ := exists_pow_valuation_eq_algebraMap (K := K) (w := W.valuation) hy
    (Algebra.IsAlgebraic.isAlgebraic y)
  rw [map_pow] at ha hb
  have ha1 : ν (C a) < 1 := by
    rw [← map_one ν, ← C_1, ← hcmp, map_one, map_one, ← ha]
    exact pow_lt_one' he hm.ne'
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hb
    exact pow_ne_zero l hy0.ne' hb
  have hνb : ν (C b) ≠ 0 := fun h0 => hb0 (C_eq_zero.1 (hsupp _ h0))
  obtain ⟨n, hn⟩ := hΓ a _ ha1 hνb
  rw [← map_pow, ← C_pow, ← hcmp, map_pow, map_pow, ← ha, ← hb, ← pow_mul] at hn
  refine ⟨m * n, lt_of_not_ge fun hle => ?_⟩
  have h1 : W.valuation e ^ (m * n) ≤ 1 := pow_le_one' he.le _
  have h2 : W.valuation y ^ l ≤ (W.valuation e ^ (m * n)) ^ l := pow_le_pow_left' hle l
  have h3 : (W.valuation e ^ (m * n)) ^ l ≤ W.valuation e ^ (m * n) := by
    have := pow_le_pow_right_of_le_one' h1 (Nat.one_le_iff_ne_zero.2 hl.ne')
    rwa [pow_one] at this
  exact absurd (h2.trans h3) (not_le.2 hn)

/-- **Small values of constants.** If the values of the constants are archimedean, then below each nonzero value there is the value of a nonzero constant, in the sense of `hthr` of `LimitData.false_of_map_eq_mul`. If no nonzero constant has a value less than `1`, then the constant `1` works. -/
theorem exists_const_lt
    (hΓ : ∀ (a : K) (δ : Γ₀), ν (C a) < 1 → δ ≠ 0 → ∃ n : ℕ, ν (C a) ^ n < δ) {δ : Γ₀}
    (hδ : δ ≠ 0) : ∃ c : K, c ≠ 0 ∧ ∀ a : K, ν (C a) < ν (C c) → ν (C a) < δ := by
  by_cases hex : ∃ b : K, b ≠ 0 ∧ ν (C b) < 1
  · obtain ⟨b, hb0, hb1⟩ := hex
    obtain ⟨n, hn⟩ := hΓ b δ hb1 hδ
    refine ⟨b ^ n, pow_ne_zero n hb0, fun a ha => ha.trans ?_⟩
    rwa [C_pow, map_pow]
  · push Not at hex
    refine ⟨1, one_ne_zero, fun a ha => ?_⟩
    rw [C_1, map_one] at ha
    by_cases ha0 : a = 0
    · rw [ha0, C_0, map_zero]
      exact zero_lt_iff.2 hδ
    · exact absurd (hex a ha0) (not_le.2 ha)

/-- **The limit step from a defectless henselization** (Volume 9, Lemma 7.5.45, parts 3 and 4, of the handbook). Let the values of the constants be archimedean (`hΓ`). Let each algebraic closure `Ω` of `K` with a valuation ring that is compatible with `ν` on `K` have a defectless henselization of `K` (`hdef`). Let the residue field not grow (`hres`). Then the index of `Γ_0` in the group of the limit values of the polynomials of degree less than `D = deg φ` is `D`. -/
theorem relIndex_eq_of_defectless (h : LimitData ν F φ)
    (hΓ : ∀ (a : K) (δ : Γ₀), ν (C a) < 1 → δ ≠ 0 → ∃ n : ℕ, ν (C a) ^ n < δ)
    (hdef : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
      (W : ValuationSubring Ω),
      (∀ a b : K, W.valuation (algebraMap K Ω a) ≤ W.valuation (algebraMap K Ω b) ↔
        ν (C a) ≤ ν (C b)) →
      ∀ L : IntermediateField K Ω, FiniteDimensional K L → henselizationDefect W L = 1)
    (hres : ∀ g : K[X], g.degree < φ.degree → F.stableValue g = 1 →
      ∃ c : K, F.stableValue (g - C c) < 1) :
    (constGroup ν).relIndex
      (Subgroup.closure {u : Γ₀ˣ | ∃ g : K[X], g.degree < φ.degree ∧ (u : Γ₀) = F.stableValue g}) =
      φ.natDegree := by
  classical
  have hm := h.isLimitKey.monic
  have hd := h.isLimitKey.natDegree_pos
  have : Fact (Irreducible φ) := ⟨h.irreducible⟩
  -- the field `L = K[X]/(φ)`, an algebraic closure `Ω` and a valuation ring `W` over `w`
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq
    (L := AlgebraicClosure (AdjoinRoot φ)) h.valQ.valuationSubring
  have hcmpL : ∀ a b : AdjoinRoot φ,
      W.valuation (algebraMap (AdjoinRoot φ) (AlgebraicClosure (AdjoinRoot φ)) a) ≤
        W.valuation (algebraMap (AdjoinRoot φ) (AlgebraicClosure (AdjoinRoot φ)) b) ↔
        h.valQ a ≤ h.valQ b := fun a b =>
    (valuation_le_iff_of_comap_eq hW a b).symm.trans
      (h.valQ.isEquiv_valuation_valuationSubring a b).symm
  have hcmpL' : ∀ a b : AdjoinRoot φ,
      W.valuation (algebraMap (AdjoinRoot φ) (AlgebraicClosure (AdjoinRoot φ)) a) =
        W.valuation (algebraMap (AdjoinRoot φ) (AlgebraicClosure (AdjoinRoot φ)) b) ↔
        h.valQ a = h.valQ b := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, hcmpL, hcmpL]
  have hcmpLlt : ∀ a b : AdjoinRoot φ,
      W.valuation (algebraMap (AdjoinRoot φ) (AlgebraicClosure (AdjoinRoot φ)) a) <
        W.valuation (algebraMap (AdjoinRoot φ) (AlgebraicClosure (AdjoinRoot φ)) b) ↔
        h.valQ a < h.valQ b := fun a b => by
    rw [← not_le, ← not_le, hcmpL]
  set Ω := AlgebraicClosure (AdjoinRoot φ)
  have hKLΩ : ∀ c : K, algebraMap K Ω c =
      algebraMap (AdjoinRoot φ) Ω (algebraMap K (AdjoinRoot φ) c) := fun c =>
    IsScalarTower.algebraMap_apply K (AdjoinRoot φ) Ω c
  have hcmpK : ∀ a b : K, W.valuation (algebraMap K Ω a) ≤ W.valuation (algebraMap K Ω b) ↔
      ν (C a) ≤ ν (C b) := fun a b => by
    rw [hKLΩ, hKLΩ, hcmpL, h.valQ_algebraMap, h.valQ_algebraMap]
  have hcmpKlt : ∀ a b : K, W.valuation (algebraMap K Ω a) < W.valuation (algebraMap K Ω b) ↔
      ν (C a) < ν (C b) := fun a b => by
    rw [← not_le, ← not_le, hcmpK]
  -- the value group of `W` is archimedean, so the henselization is in the closure of `K`
  have : Module.Finite K (AdjoinRoot φ) := hm.finite_adjoinRoot
  have : Algebra.IsAlgebraic K (AdjoinRoot φ) := Algebra.IsAlgebraic.of_finite K _
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K (AdjoinRoot φ) Ω
  have hH : henselizationOver (F := K) W ≤ valuationClosure K W :=
    henselizationOver_le_valuationClosure W fun e y he hy =>
      exists_valuation_pow_lt_of_algebraic W hcmpKlt h.supp hΓ he hy
  -- the root `θ` and the field `L' = K(θ)`
  set θ : Ω := algebraMap (AdjoinRoot φ) Ω (AdjoinRoot.root φ) with hθdef
  have hθ : aeval θ φ = 0 := by
    rw [hθdef, aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hθK : IsIntegral K θ := ⟨φ, hm, by rw [← aeval_def]; exact hθ⟩
  set L' : IntermediateField K Ω := K⟮θ⟯ with hL'
  have : FiniteDimensional K L' := adjoin.finiteDimensional hθK
  -- the elements of `L'` are the images of the elements of `K[X]/(φ)`
  have hmemL : ∀ z : AdjoinRoot φ, algebraMap (AdjoinRoot φ) Ω z ∈ L' := fun z => by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← AdjoinRoot.aeval_eq, ← aeval_algebraMap_apply, ← hθdef,
      ← AdjoinSimple.algebraMap_gen K θ, aeval_algebraMap_apply]
    exact SetLike.coe_mem _
  have hL'mem : ∀ y ∈ L', ∃ z : AdjoinRoot φ, algebraMap (AdjoinRoot φ) Ω z = y := by
    have hle : L' ≤ (IsScalarTower.toAlgHom K (AdjoinRoot φ) Ω).fieldRange :=
      adjoin_simple_le_iff.2 ⟨AdjoinRoot.root φ, rfl⟩
    exact fun y hy => AlgHom.mem_fieldRange.1 (hle hy)
  -- `[H(θ) : H] = D`
  set H := henselizationOver (F := K) W with hHdef
  have hadj : adjoin H (L' : Set Ω) = H⟮θ⟯ := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      have hle : L' ≤ (H⟮θ⟯).restrictScalars K :=
        adjoin_simple_le_iff.2 (mem_adjoin_simple_self H θ)
      exact hle hx
    · exact adjoin_simple_le_iff.2 (subset_adjoin H _ (mem_adjoin_simple_self K θ))
  have hθH : IsIntegral H θ := hθK.tower_top
  have hθH' : aeval θ (φ.map (algebraMap K H)) = 0 := by rw [aeval_map_algebraMap]; exact hθ
  have hfin : finrank H (adjoin H (L' : Set Ω)) = φ.natDegree := by
    rw [hadj, adjoin.finrank hθH]
    apply le_antisymm
    · exact (natDegree_le_of_dvd (minpoly.dvd H θ hθH') (Polynomial.map_ne_zero hm.ne_zero)).trans
        (natDegree_map _).le
    · by_contra hlt
      push Not at hlt
      obtain ⟨ψ, hψ⟩ := minpoly.dvd H θ hθH'
      have hχ0 := minpoly.ne_zero hθH
      have hψ0 : ψ ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hψ
        exact Polynomial.map_ne_zero hm.ne_zero hψ
      have hdeg := congrArg natDegree hψ
      rw [natDegree_map, natDegree_mul hχ0 hψ0] at hdeg
      have hpos := minpoly.natDegree_pos hθH
      refine h.false_of_map_eq_mul W (fun a b => (hcmpKlt a b).1) (fun δ hδ => exists_const_lt hΓ hδ)
        (A := (minpoly H θ).map (algebraMap H Ω)) (B := ψ.map (algebraMap H Ω)) (fun n => ?_)
        (fun n => ?_) ?_ ?_ ?_
      · rw [coeff_map, IntermediateField.algebraMap_apply]
        exact hH (SetLike.coe_mem _)
      · rw [coeff_map, IntermediateField.algebraMap_apply]
        exact hH (SetLike.coe_mem _)
      · rw [natDegree_map]
        exact hlt
      · rw [natDegree_map]
        omega
      · rw [← Polynomial.map_mul, ← hψ, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  -- the residue degree `f` is `1`
  have hbot : (⊥ : IntermediateField K Ω).toSubfield ≤ L'.toSubfield := fun x hx =>
    (bot_le : (⊥ : IntermediateField K Ω) ≤ L') hx
  have hres' : UnionLevels.ResidueOver W (⊥ : IntermediateField K Ω).toSubfield L'.toSubfield := by
    intro y hy hy1
    obtain ⟨z, rfl⟩ := hL'mem y hy
    obtain ⟨g, hg, rfl⟩ := h.exists_mk_eq z
    have h1 : F.stableValue g = 1 := by
      rw [h.stableValue_eq hg, ← h.valQ_mk_of_degree_lt hg, ← map_one h.valQ, ← hcmpL', map_one,
        hy1, map_one]
    obtain ⟨c, hc⟩ := hres g hg h1
    have hgc : (g - C c).degree < φ.degree :=
      (degree_sub_le _ _).trans_lt (max_lt hg (h.degree_C_lt c))
    refine ⟨algebraMap K Ω c, IntermediateField.algebraMap_mem _ c, ?_⟩
    rw [h.stableValue_eq hgc, ← h.valQ_mk_of_degree_lt hgc, ← map_one h.valQ, ← hcmpLlt,
      map_one, map_sub, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, map_sub, ← hKLΩ] at hc
    exact hc
  have hf1 : Valuation.residueDegree W (⊥ : IntermediateField K Ω).toSubfield L'.toSubfield = 1 := by
    unfold Valuation.residueDegree
    rw [residueSubfield_eq_of_residueOver W hbot hres', Subfield.relfinrank_self]
  -- the ramification index `e` is the index of `Γ_0`
  let α : (AdjoinRoot φ)ˣ →* Γ₀ˣ := Units.map ((h.valQ : AdjoinRoot φ →*₀ Γ₀) : AdjoinRoot φ →* Γ₀)
  let β : (AdjoinRoot φ)ˣ →* W.ValueGroupˣ :=
    Units.map ((W.valuation.comap (algebraMap (AdjoinRoot φ) Ω) : AdjoinRoot φ →*₀ W.ValueGroup) :
      AdjoinRoot φ →* W.ValueGroup)
  have hrangeα : Subgroup.closure {u : Γ₀ˣ | ∃ g : K[X], g.degree < φ.degree ∧
      (u : Γ₀) = F.stableValue g} = (⊤ : Subgroup (AdjoinRoot φ)ˣ).map α := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro u ⟨g, hg, hgu⟩
      have hg0 : g ≠ 0 := by
        rintro rfl
        rw [F.stableValue_zero] at hgu
        exact u.ne_zero hgu
      have hmk : AdjoinRoot.mk φ g ≠ 0 := fun h0 => by
        rw [AdjoinRoot.mk_eq_zero] at h0
        exact (natDegree_lt_natDegree hg0 hg).not_ge (natDegree_le_of_dvd h0 hg0)
      refine ⟨Units.mk0 _ hmk, Subgroup.mem_top _, Units.ext ?_⟩
      show h.valQ (AdjoinRoot.mk φ g) = u
      rw [h.valQ_mk_of_degree_lt hg, hgu, h.stableValue_eq hg]
    · rintro _ ⟨u, -, rfl⟩
      apply Subgroup.subset_closure
      obtain ⟨g, hg, hgu⟩ := h.exists_mk_eq (u : AdjoinRoot φ)
      refine ⟨g, hg, ?_⟩
      show h.valQ (u : AdjoinRoot φ) = _
      rw [← hgu, h.valQ_mk_of_degree_lt hg, h.stableValue_eq hg]
  have hrangeβ : UnionLevels.valueGroup W L'.toSubfield =
      (⊤ : AddSubgroup (Additive (AdjoinRoot φ)ˣ)).map (MonoidHom.toAdditive β) := by
    ext a
    constructor
    · rintro ⟨y, hy, hya⟩
      obtain ⟨z, rfl⟩ := hL'mem y hy
      have hz : z ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero] at hya
        exact (Additive.toMul a).ne_zero hya.symm
      refine ⟨Additive.ofMul (Units.mk0 z hz), AddSubgroup.mem_top _, ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      exact hya
    · rintro ⟨x, -, rfl⟩
      exact ⟨_, hmemL (Additive.toMul x : (AdjoinRoot φ)ˣ), rfl⟩
  have hcomap : (Subgroup.comap α (constGroup ν)).toAddSubgroup =
      (UnionLevels.valueGroup W (⊥ : IntermediateField K Ω).toSubfield).comap
        (MonoidHom.toAdditive β) := by
    ext x
    rw [Additive.mem_toAddSubgroup, Subgroup.mem_comap, mem_constGroup, AddSubgroup.mem_comap]
    set u : (AdjoinRoot φ)ˣ := Additive.toMul x
    constructor
    · rintro ⟨b, hb0, hb⟩
      refine ⟨algebraMap K Ω b, IntermediateField.algebraMap_mem _ b, ?_⟩
      show W.valuation (algebraMap K Ω b) = W.valuation (algebraMap (AdjoinRoot φ) Ω u)
      rw [hKLΩ, hcmpL', h.valQ_algebraMap]
      exact hb
    · rintro ⟨y, hy, hyu⟩
      obtain ⟨b, rfl⟩ := (IntermediateField.mem_bot).1 hy
      have hyu' : W.valuation (algebraMap K Ω b) = W.valuation (algebraMap (AdjoinRoot φ) Ω u) :=
        hyu
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero] at hyu'
        exact ((W.valuation.comap (algebraMap (AdjoinRoot φ) Ω)).ne_zero_iff.2 u.ne_zero)
          hyu'.symm
      refine ⟨b, hb0, ?_⟩
      rw [hKLΩ, hcmpL', h.valQ_algebraMap] at hyu'
      exact hyu'
  have he : Valuation.ramificationIndex W (⊥ : IntermediateField K Ω).toSubfield L'.toSubfield =
      (constGroup ν).relIndex (Subgroup.closure {u : Γ₀ˣ | ∃ g : K[X], g.degree < φ.degree ∧
        (u : Γ₀) = F.stableValue g}) := by
    unfold Valuation.ramificationIndex
    rw [hrangeβ, ← AddSubgroup.relIndex_comap, ← hcomap, hrangeα, ← Subgroup.relIndex_comap]
    rfl
  -- the degree formula
  have hformula := ramificationIndex_mul_residueDegree_mul_henselizationDefect W L'
  rw [hf1, hdef Ω W hcmpK L' inferInstance, hfin, he] at hformula
  exact_mod_cast (by simpa using hformula)

/-- **`LimitStepFacts` from a defectless henselization** (Volume 9, Lemma 7.5.45, part 4, of the handbook). Under the hypotheses `hΓ` and `hdef` of `relIndex_eq_of_defectless`, the named hypothesis `Singularity.T3CaseAInfinite.LimitStepFacts ν` holds. -/
theorem limitStepFacts_of_defectless {Γ₀ : Type u} [LinearOrderedCommGroupWithZero Γ₀]
    {ν : Valuation K[X] Γ₀}
    (hΓ : ∀ (a : K) (δ : Γ₀), ν (C a) < 1 → δ ≠ 0 → ∃ n : ℕ, ν (C a) ^ n < δ)
    (hdef : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
      (W : ValuationSubring Ω),
      (∀ a b : K, W.valuation (algebraMap K Ω a) ≤ W.valuation (algebraMap K Ω b) ↔
        ν (C a) ≤ ν (C b)) →
      ∀ L : IntermediateField K Ω, FiniteDimensional K L → henselizationDefect W L = 1) :
    LimitStepFacts ν :=
  ⟨fun _ _ _ _ _ _ hC hν hlow _ hφ _ hsupp hres =>
    relIndex_eq_of_defectless ⟨hC, hν, hlow, hφ, hsupp⟩ hΓ hdef hres⟩

end Main

/-! ### Setting RF -/

section RF

/-- **The bridge to a defectless henselization at one valuation ring** (Volume 9, Corollary 5.12.4, part 1, of the handbook). This is the proof of `henselizationDefect_eq_one_of_abhyankarDefectless`, with the conclusion of `Singularity.T3QuotedInputs.AbhyankarDefectless` assumed only at the given `k`, `Ω` and `W`. Let `k` be algebraically closed, let `V` be a valuation ring of `K` over `k` with the residue field `k`, let `x_1, ..., x_r ∈ K` be nonzero with free values, and let `K_0 = k(x)`, given as an intermediate field `K₀` of `K` that contains each `x_i` and is in `k(x)`. Let `Ω` be an algebraic closure of `K_0` with a valuation ring `W` that is compatible with `V` on `K_0`. If the henselization of `k(z)` in `Ω` is defectless for each family `z` of nonzero elements with free values, then the defect of each finite extension `L` of `K_0` in `Ω` is `1`. -/
theorem henselizationDefect_eq_one_of_isDefectlessIn
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V))) {r : ℕ}
    {x : Fin r → K} (hx : ∀ i, x i ≠ 0) (hfree : HasFreeValues V x) (K₀ : IntermediateField k K)
    (hxK : ∀ i, x i ∈ K₀) (hK₀ : K₀ ≤ adjoin k (Set.range x)) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] [Algebra K₀ Ω] [Algebra.IsAlgebraic K₀ Ω] (W : ValuationSubring Ω)
    (hAW : ∀ [Algebra k Ω], (∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1) →
      (∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) →
      ∀ (m : ℕ) (z : Fin m → Ω), (∀ i, z i ≠ 0) → HasFreeValues W z →
        UnionLevels.IsDefectlessIn W
          (henselization W.valuation (adjoin k (Set.range z))).toSubfield)
    (hcmp : ∀ a b : K₀, W.valuation (algebraMap K₀ Ω a) ≤ W.valuation (algebraMap K₀ Ω b) ↔
      V.valuation (a : K) ≤ V.valuation (b : K))
    (L : IntermediateField K₀ Ω) [FiniteDimensional K₀ L] :
    henselizationDefect W L = 1 := by
  let : Algebra k Ω := ((algebraMap K₀ Ω).comp (algebraMap k K₀)).toAlgebra
  have : IsScalarTower k K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcmp' : ∀ a b : K₀, W.valuation (algebraMap K₀ Ω a) = W.valuation (algebraMap K₀ Ω b) ↔
      V.valuation (a : K) = V.valuation (b : K) := fun a b => by
    rw [le_antisymm_iff, le_antisymm_iff, hcmp, hcmp]
  have hcmplt : ∀ a b : K₀, W.valuation (algebraMap K₀ Ω a) < W.valuation (algebraMap K₀ Ω b) ↔
      V.valuation (a : K) < V.valuation (b : K) := fun a b => by
    rw [← not_le, ← not_le, hcmp]
  have hW1 : ∀ a : K₀, W.valuation (algebraMap K₀ Ω a) = 1 ↔ V.valuation (a : K) = 1 :=
    fun a => by
      have := hcmp' a 1
      rwa [map_one, map_one, IntermediateField.coe_one, map_one] at this
  -- the valuation is trivial on `k`
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k K₀ Ω, hW1]
    have hu : IsUnit (algebraMap k V c) := (IsUnit.mk0 c hc).map _
    have := V.valuation_unit hu.unit
    rw [IsUnit.unit_spec] at this
    have e : ((algebraMap k K₀ c : K₀) : K) = ((algebraMap k V c : V) : K) :=
      IsScalarTower.algebraMap_apply k V K c
    rw [e]
    exact this
  -- the residue field of `W` is `k`
  have hι : ∀ e : k, e ≠ 0 → (W.valuation.comap (algebraMap K₀ Ω)) (algebraMap k K₀ e) = 1 :=
    fun e he => by
      rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
      exact hk e he
  have hrs : ResidueSurjective (W.valuation.comap (algebraMap K₀ Ω)) (algebraMap k K₀) := by
    intro b hb
    rw [Valuation.comap_apply] at hb
    rcases hb.lt_or_eq with hlt | heq
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, Valuation.comap_apply]
      exact hlt
    · obtain ⟨e, he⟩ := T1LocalUniformization.exists_valuation_sub_lt_one hres ((hW1 b).1 heq)
      refine ⟨e, ?_⟩
      have h1 := (hcmplt (b - algebraMap k K₀ e) 1).2 (by
        rw [IntermediateField.coe_one, map_one]
        exact he)
      rwa [map_one, map_one] at h1
  have hresW : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1 := by
    intro a ha
    obtain ⟨e, he⟩ := hrs.exists_sub_lt_one_of_isAlgebraic (fun _ => rfl) hι
      (Algebra.IsAlgebraic.isAlgebraic a) ((W.valuation_le_one_iff a).2 ha)
    exact ⟨e, by rwa [IsScalarTower.algebraMap_apply k K₀ Ω]⟩
  -- the images `z_i` of the `x_i` have free values
  set x' : Fin r → K₀ := fun i => ⟨x i, hxK i⟩ with hx'
  set z : Fin r → Ω := fun i => algebraMap K₀ Ω (x' i) with hz
  have hz0 : ∀ i, z i ≠ 0 := fun i => by
    rw [hz, ne_eq, map_eq_zero]
    intro h0
    exact hx i (congrArg Subtype.val h0)
  have hzfree : HasFreeValues W z := fun a ha => by
    refine hfree a ?_
    have h1 : laurentMonomial z a = algebraMap K₀ Ω (laurentMonomial x' a) :=
      (map_laurentMonomial (algebraMap K₀ Ω) x' a).symm
    have h2 : ((laurentMonomial x' a : K₀) : K) = laurentMonomial x a :=
      map_laurentMonomial (algebraMap K₀ K) x' a
    rw [h1, hW1, h2] at ha
    exact ha
  have hB := hAW hk hresW r z hz0 hzfree
  -- the field `k(z)` is the image of `K₀`
  have hadj : adjoin k (Set.range z) = (IsScalarTower.toAlgHom k K₀ Ω).fieldRange := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨x' i, rfl⟩
    · have hle : adjoin k (Set.range x) ≤ K₀ := by
        rw [adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hxK i
      have key : ∀ u, u ∈ adjoin k (Set.range x) → ∀ hu : u ∈ K₀,
          algebraMap K₀ Ω ⟨u, hu⟩ ∈ adjoin k (Set.range z) := by
        intro u hu
        induction hu using IntermediateField.adjoin_induction with
        | mem u hu =>
          obtain ⟨i, rfl⟩ := hu
          intro _
          exact subset_adjoin k _ ⟨i, rfl⟩
        | algebraMap c =>
          intro _
          have : algebraMap K₀ Ω ⟨algebraMap k K c, _⟩ = algebraMap k Ω c := rfl
          rw [this]
          exact IntermediateField.algebraMap_mem _ c
        | add u v hu hv ihu ihv =>
          intro h
          have : (⟨u + v, h⟩ : K₀) = ⟨u, hle hu⟩ + ⟨v, hle hv⟩ := rfl
          rw [this, map_add]
          exact add_mem (ihu _) (ihv _)
        | inv u hu ih =>
          intro h
          have : (⟨u⁻¹, h⟩ : K₀) = (⟨u, hle hu⟩ : K₀)⁻¹ := rfl
          rw [this, map_inv₀]
          exact inv_mem (ih _)
        | mul u v hu hv ihu ihv =>
          intro h
          have : (⟨u * v, h⟩ : K₀) = ⟨u, hle hu⟩ * ⟨v, hle hv⟩ := rfl
          rw [this, map_mul]
          exact mul_mem (ihu _) (ihv _)
      rintro _ ⟨⟨b, hb⟩, rfl⟩
      exact key b (hK₀ hb) hb
  have hrange : (algebraMap (adjoin k (Set.range z)) Ω).fieldRange =
      (algebraMap K₀ Ω).fieldRange := by
    ext y
    simp only [RingHom.mem_fieldRange]
    constructor
    · rintro ⟨a, rfl⟩
      have ha : (a : Ω) ∈ (IsScalarTower.toAlgHom k K₀ Ω).fieldRange := hadj ▸ a.2
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, hb⟩
    · rintro ⟨b, rfl⟩
      have hb : algebraMap K₀ Ω b ∈ adjoin k (Set.range z) := hadj ▸ ⟨b, rfl⟩
      exact ⟨⟨_, hb⟩, rfl⟩
  have hH : (henselization W.valuation (adjoin k (Set.range z))).toSubfield =
      (henselizationOver (F := K₀) W).toSubfield := by
    rw [henselization, restrictScalars_toSubfield, ValuationSubring.valuationSubring_valuation]
    exact henselizationOver_toSubfield_eq W hrange
  rw [hH] at hB
  exact Valuation.isDefectlessIn_iff.1 hB _
    (fun _ hy => henselizationOver_le_restrictScalars W L hy)
    (relfinrank_henselizationOver_ne_zero W L)

/-- **The bridge to `AbhyankarDefectless`** (Volume 9, Corollary 5.12.4, part 1, of the handbook). Let `k` be algebraically closed, let `V` be a valuation ring of `K` over `k` with the residue field `k`, let `x_1, ..., x_r ∈ K` be nonzero with free values, and let `K_0 = k(x)`, given as an intermediate field `K₀` of `K` that contains each `x_i` and is in `k(x)`. Let `Ω` be an algebraic closure of `K_0` with a valuation ring `W` that is compatible with `V` on `K_0`. Then the named hypothesis `Singularity.T3QuotedInputs.AbhyankarDefectless` gives the defect `1` for each finite extension `L` of `K_0` in `Ω`.

The valuation of `W` is trivial on `k`, and its residue field is `k`, since `Ω` is algebraic over `K_0` (`Singularity.ResidueSurjective.exists_sub_lt_one_of_isAlgebraic`). The images `z_i` of the `x_i` in `Ω` have free values. So `AbhyankarDefectless` says that the henselization of `k(z)` in `Ω` is defectless. The field `k(z)` is the image of `K_0` in `Ω`, so this henselization is the henselization of `K_0` (`Singularity.henselizationOver_toSubfield_eq`), and the defect of `L` is `1` (`Singularity.Valuation.isDefectlessIn_iff`). -/
theorem henselizationDefect_eq_one_of_abhyankarDefectless (hA : AbhyankarDefectless.{u})
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {V : ValuationSubring K}
    [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V))) {r : ℕ}
    {x : Fin r → K} (hx : ∀ i, x i ≠ 0) (hfree : HasFreeValues V x) (K₀ : IntermediateField k K)
    (hxK : ∀ i, x i ∈ K₀) (hK₀ : K₀ ≤ adjoin k (Set.range x)) {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] [Algebra K₀ Ω] [Algebra.IsAlgebraic K₀ Ω] (W : ValuationSubring Ω)
    (hcmp : ∀ a b : K₀, W.valuation (algebraMap K₀ Ω a) ≤ W.valuation (algebraMap K₀ Ω b) ↔
      V.valuation (a : K) ≤ V.valuation (b : K))
    (L : IntermediateField K₀ Ω) [FiniteDimensional K₀ L] :
    henselizationDefect W L = 1 :=
  henselizationDefect_eq_one_of_isDefectlessIn hres hx hfree K₀ hxK hK₀ W (hA k Ω W) hcmp L

/-- **`LimitStepFactsRF` from a defectless henselization** (Volume 9, Lemma 7.5.45 and Corollary 5.12.4, part 1, of the handbook, with Definition 7.5.9). The named hypothesis `Singularity.T3QuotedInputs.AbhyankarDefectless` gives `Singularity.T3RationalMProof.LimitStepFactsRF r`. The value group of `V` is archimedean since `V` has dimension `1`. The valuation of `K_0 = k(x)` is trivial on `k`, since `k` is in `V`, and the values of `x_1, ..., x_r` are free (`henselizationDefect_eq_one_of_abhyankarDefectless`). -/
theorem limitStepFactsRF_of_defectless {r : ℕ} (hA : AbhyankarDefectless.{u}) :
    LimitStepFactsRF.{u} r := by
  intro k K _ _ _ _ V _ _ hV hres x w hx hfree _
  refine limitStepFacts_of_defectless (fun a δ ha hδ => ?_) ?_
  · obtain ⟨y, rfl⟩ := V.valuation_surjective δ
    have hy : y ≠ 0 := by
      rintro rfl
      exact hδ (map_zero _)
    simp only [rfValuation_apply, aeval_C, IntermediateField.algebraMap_apply] at ha ⊢
    exact exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV ha hy
  · intro Ω _ _ _ _ W hcmp L hL
    refine henselizationDefect_eq_one_of_abhyankarDefectless hA hres hx hfree
      (adjoin k (Set.range x)) (fun i => subset_adjoin k _ ⟨i, rfl⟩) le_rfl W (fun a b => ?_) L
    rw [hcmp]
    simp only [rfValuation_apply, aeval_C, IntermediateField.algebraMap_apply]

/-- **The field `rationalM` from a defectless henselization** (Volume 9, Theorem 7.5.30 of the handbook, with Lemma 7.5.45 and Corollary 5.12.4, part 1). The named hypothesis `Singularity.T3QuotedInputs.AbhyankarDefectless` gives `RationalM p r`. -/
theorem rationalM_of_defectlessRF {p r : ℕ} (hA : AbhyankarDefectless.{u}) :
    T3Assembly.RationalM.{u} p r :=
  rationalM_of_limitStepFactsRF (limitStepFactsRF_of_defectless hA)

end RF

end T3LimitStepRF

end Singularity
