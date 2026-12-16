/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Basic.NNReal.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Residues of a subfield and simple roots

This file is part b2a of step F26-11 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.TaylorDataHenselApproximation`. Let `Q` be a field with an absolute value `val` and `K'` a subfield. This file sets up the residues of `K'` inside the residue field of `Q` and the field theory used for the field `exists_sub_lt_one` of `Singularity.Model.LevelTower.HenselApproximation`.

## Main definitions

* `Singularity.Polydisc.res`: the residue of an element of absolute value at most `1`, and `0` for the other elements.
* `Singularity.Polydisc.resSubfield`: the residues of the elements of `K'` of absolute value at most `1`, a subfield of the residue field.

## Main results

* `Singularity.Polydisc.aeval_res_eq`: reduction commutes with evaluation of integral polynomials.
* `Singularity.Polydisc.exists_redPoly` and `Singularity.Polydisc.exists_lift_monic`: the reduction of an integral polynomial over `K'`, and integral monic lifts of monic polynomials over the residues of `K'`.
* `Singularity.Polydisc.isSeparable_res`: the residue of a simple root of an integral polynomial over `K'` is separable over the residues of `K'`.
* `Singularity.Polydisc.mem_range_of_isSeparable_of_pow_mem` and `Singularity.Polydisc.exists_pow_mem_of_aeval_minpoly`: a separable element with a `q^n`-th power in the base field lies in it, and an integral element whose minimal polynomial has a root with a `q^n`-th power in the base field has a `q^m`-th power in it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

noncomputable section

namespace Singularity

namespace Polydisc

section FieldTheory

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- A separable element with a `q^n`-th power in the base field lies in the base field. -/
theorem mem_range_of_isSeparable_of_pow_mem (q : ℕ) [ExpChar F q] {x : L} (hs : IsSeparable F x)
    (n : ℕ) (h : x ^ q ^ n ∈ (algebraMap F L).range) : x ∈ (algebraMap F L).range := by
  have h1 : (minpoly F x).natSepDegree = 1 := (minpoly.natSepDegree_eq_one_iff_pow_mem q).2 ⟨n, h⟩
  rw [natSepDegree_eq_natDegree_of_separable _ hs] at h1
  exact minpoly.natDegree_eq_one_iff.1 h1

/-- If the minimal polynomial of an integral element `y` has a root `w` with a `q^n`-th power in
the base field, then some `q^m`-th power of `y` lies in the base field. -/
theorem exists_pow_mem_of_aeval_minpoly (q : ℕ) [ExpChar F q] {y w : L} (hy : IsIntegral F y)
    (hw : aeval w (minpoly F y) = 0) (n : ℕ) (hwn : w ^ q ^ n ∈ (algebraMap F L).range) :
    ∃ m : ℕ, y ^ q ^ m ∈ (algebraMap F L).range := by
  have heq : minpoly F y = minpoly F w :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hy) hw (minpoly.monic hy)
  have h1 : (minpoly F w).natSepDegree = 1 := (minpoly.natSepDegree_eq_one_iff_pow_mem q).2 ⟨n, hwn⟩
  rw [← heq] at h1
  exact (minpoly.natSepDegree_eq_one_iff_pow_mem q).1 h1

/-- A root of a polynomial `G` at which the derivative of `G` does not vanish is separable. -/
theorem isSeparable_of_aeval_derivative_ne_zero {G : F[X]} {x : L} (h0 : aeval x G = 0)
    (h1 : aeval x (derivative G) ≠ 0) : IsSeparable F x := by
  have hG : G ≠ 0 := by
    rintro rfl
    simp at h1
  have hint : IsIntegral F x := IsAlgebraic.isIntegral ⟨G, hG, h0⟩
  obtain ⟨h, rfl⟩ := minpoly.dvd F x h0
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
  refine (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h' => ?_
  rw [h', map_zero, zero_mul] at h1
  exact h1 rfl

end FieldTheory

section Residue

variable {Q : Type*} [Field Q] (val : Valuation Q ℝ≥0)

/-- The residue field of `Q`. -/
abbrev ResField : Type _ := IsLocalRing.ResidueField val.valuationSubring

/-- The residue of an element of absolute value at most `1`, and `0` for the other elements. -/
def res (x : Q) : ResField val :=
  if h : val x ≤ 1 then
    IsLocalRing.residue _ ⟨x, (Valuation.mem_valuationSubring_iff val x).2 h⟩
  else 0

variable {val}

theorem res_coe (a : val.valuationSubring) : res val (a : Q) = IsLocalRing.residue _ a := by
  rw [res, dite_eq_left_of_eq_true (eq_true ((Valuation.mem_valuationSubring_iff val _).1 a.2))]

theorem le_one_of_mem (a : val.valuationSubring) : val (a : Q) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff val _).1 a.2

theorem res_zero : res val (0 : Q) = 0 := by
  simpa using res_coe (val := val) 0

theorem res_one : res val (1 : Q) = 1 := by
  simpa using res_coe (val := val) 1

theorem res_natCast (n : ℕ) : res val (n : Q) = n := by
  simpa using res_coe (val := val) n

theorem res_add {x y : Q} (hx : val x ≤ 1) (hy : val y ≤ 1) :
    res val (x + y) = res val x + res val y := by
  have := res_coe ((⟨x, (Valuation.mem_valuationSubring_iff val x).2 hx⟩ : val.valuationSubring) +
    ⟨y, (Valuation.mem_valuationSubring_iff val y).2 hy⟩)
  rw [map_add, ← res_coe, ← res_coe] at this
  exact this

theorem res_mul {x y : Q} (hx : val x ≤ 1) (hy : val y ≤ 1) :
    res val (x * y) = res val x * res val y := by
  have := res_coe ((⟨x, (Valuation.mem_valuationSubring_iff val x).2 hx⟩ : val.valuationSubring) *
    ⟨y, (Valuation.mem_valuationSubring_iff val y).2 hy⟩)
  rw [map_mul, ← res_coe, ← res_coe] at this
  exact this

theorem res_neg {x : Q} (hx : val x ≤ 1) : res val (-x) = -res val x := by
  have := res_coe (-⟨x, (Valuation.mem_valuationSubring_iff val x).2 hx⟩)
  rw [map_neg, ← res_coe] at this
  exact this

theorem res_sub {x y : Q} (hx : val x ≤ 1) (hy : val y ≤ 1) :
    res val (x - y) = res val x - res val y := by
  rw [sub_eq_add_neg, res_add hx (by rwa [Valuation.map_neg]), res_neg hy, sub_eq_add_neg]

theorem res_pow {x : Q} (hx : val x ≤ 1) (n : ℕ) : res val (x ^ n) = res val x ^ n := by
  have := res_coe (⟨x, (Valuation.mem_valuationSubring_iff val x).2 hx⟩ ^ n)
  rw [map_pow, ← res_coe] at this
  exact this

theorem res_sum {ι : Type*} (s : Finset ι) (f : ι → Q) (hf : ∀ i ∈ s, val (f i) ≤ 1) :
    res val (∑ i ∈ s, f i) = ∑ i ∈ s, res val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [res_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      res_add (hf a (Finset.mem_insert_self a s))
        (val.map_sum_le fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem res_eq_zero_iff {x : Q} (hx : val x ≤ 1) : res val x = 0 ↔ val x < 1 := by
  rw [res, dite_eq_left_of_eq_true (eq_true hx), IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

theorem res_eq_res_iff {x y : Q} (hx : val x ≤ 1) (hy : val y ≤ 1) :
    res val x = res val y ↔ val (x - y) < 1 := by
  rw [← sub_eq_zero, ← res_sub hx hy,
    res_eq_zero_iff ((Valuation.map_sub val x y).trans (max_le hx hy))]

variable (val) in
/-- The residues of the elements of `K'` of absolute value at most `1`. -/
def resSubfield (K' : Subfield Q) : Subfield (ResField val) where
  carrier := {z | ∃ c ∈ K', val c ≤ 1 ∧ res val c = z}
  zero_mem' := ⟨0, K'.zero_mem, by simp, res_zero⟩
  one_mem' := ⟨1, K'.one_mem, by simp, res_one⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, hc1, rfl⟩ ⟨d, hd, hd1, rfl⟩
    exact ⟨c + d, K'.add_mem hc hd, (Valuation.map_add val c d).trans (max_le hc1 hd1),
      res_add hc1 hd1⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, hc1, rfl⟩ ⟨d, hd, hd1, rfl⟩
    exact ⟨c * d, K'.mul_mem hc hd, by rw [map_mul]; exact mul_le_one' hc1 hd1,
      res_mul hc1 hd1⟩
  neg_mem' := by
    rintro _ ⟨c, hc, hc1, rfl⟩
    exact ⟨-c, K'.neg_mem hc, by rwa [Valuation.map_neg], res_neg hc1⟩
  inv_mem' := by
    rintro _ ⟨c, hc, hc1, rfl⟩
    rcases lt_or_eq_of_le hc1 with hlt | heq
    · rw [(res_eq_zero_iff hc1).2 hlt, inv_zero]
      exact ⟨0, K'.zero_mem, by simp, res_zero⟩
    · have hc0 : c ≠ 0 := fun h => by simp [h] at heq
      have hinv : val c⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
      refine ⟨c⁻¹, K'.inv_mem hc, hinv.le, ?_⟩
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← res_mul hc1 hinv.le, mul_inv_cancel₀ hc0, res_one]

theorem mem_resSubfield {K' : Subfield Q} {z : ResField val} :
    z ∈ resSubfield val K' ↔ ∃ c ∈ K', val c ≤ 1 ∧ res val c = z :=
  Iff.rfl

theorem res_mem_resSubfield {K' : Subfield Q} {c : Q} (hc : c ∈ K') (hc1 : val c ≤ 1) :
    res val c ∈ resSubfield val K' :=
  ⟨c, hc, hc1, rfl⟩

/-- Reduction commutes with evaluation: if the coefficients of `G` over the residues of `K'` are
the residues of the integral coefficients of `g`, then `G(res x) = res (g(x))` for `|x| ≤ 1`. -/
theorem aeval_res_eq {K' : Subfield Q} {g : Q[X]} (hg : ∀ i, val (g.coeff i) ≤ 1)
    {G : (resSubfield val K')[X]} (hG : ∀ i, (G.coeff i : ResField val) = res val (g.coeff i))
    {x : Q} (hx : val x ≤ 1) : aeval (res val x) G = res val (g.eval x) := by
  have hM1 : g.natDegree < g.natDegree + G.natDegree + 1 := by omega
  have hM2 : G.natDegree < g.natDegree + G.natDegree + 1 := by omega
  rw [eval_eq_sum_range' hM1, aeval_eq_sum_range' hM2, res_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, hG, res_mul (hg i) (by rw [map_pow]; exact pow_le_one' hx _),
      res_pow hx]
  · intro i _
    rw [map_mul, map_pow]
    exact mul_le_one' (hg i) (pow_le_one' hx _)

/-- The coefficients of `∑_{i < n} a_i X^i`. -/
theorem coeff_sum_monomial_range {R : Type*} [Semiring R] (a : ℕ → R) (n m : ℕ) :
    (∑ i ∈ Finset.range n, monomial i (a i)).coeff m = if m < n then a m else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]

/-- The reduction of an integral polynomial over `K'`. -/
theorem exists_redPoly {K' : Subfield Q} {g : Q[X]} (hg : ∀ i, g.coeff i ∈ K' ∧ val (g.coeff i) ≤ 1) :
    ∃ G : (resSubfield val K')[X], ∀ i, (G.coeff i : ResField val) = res val (g.coeff i) := by
  refine ⟨∑ i ∈ Finset.range (g.natDegree + 1),
    monomial i ⟨res val (g.coeff i), res_mem_resSubfield (hg i).1 (hg i).2⟩, fun i => ?_⟩
  rw [coeff_sum_monomial_range (fun i => (⟨res val (g.coeff i),
    res_mem_resSubfield (hg i).1 (hg i).2⟩ : resSubfield val K'))]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), res_zero]
    rfl

/-- An integral monic lift over `K'` of a monic polynomial over the residues of `K'`, of the same
degree. -/
theorem exists_lift_monic {K' : Subfield Q} {μ : (resSubfield val K')[X]} (hμ : μ.Monic) :
    ∃ μ' : K'[X], μ'.Monic ∧ μ'.natDegree = μ.natDegree ∧
      ∀ i, val (μ'.coeff i : Q) ≤ 1 ∧ res val (μ'.coeff i : Q) = μ.coeff i := by
  choose l hlK hl1 hlr using fun z : resSubfield val K' => mem_resSubfield.1 z.2
  set D := μ.natDegree
  set a : ℕ → K' := fun i => if i = D then 1 else ⟨l (μ.coeff i), hlK _⟩ with ha
  set μ' : K'[X] := ∑ i ∈ Finset.range (D + 1), monomial i (a i) with hμ'
  have hc : ∀ i, μ'.coeff i = if i < D + 1 then a i else 0 := coeff_sum_monomial_range a _
  have ha1 : ∀ i, i ≠ D → ((a i : K') : Q) = l (μ.coeff i) := fun i hi => by simp [ha, hi]
  have hD : μ'.coeff D = 1 := by rw [hc, ite_eq_left (by omega)]; simp [ha]
  have hdeg : μ'.natDegree = D := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hD]; exact one_ne_zero)
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [hc, ite_eq_right (by omega)]
  refine ⟨μ', by rw [Monic, leadingCoeff, hdeg, hD], hdeg, fun i => ?_⟩
  rcases lt_trichotomy i D with hi | rfl | hi
  · rw [hc, ite_eq_left (by omega), ha1 i hi.ne]
    exact ⟨hl1 _, hlr _⟩
  · rw [hD]
    refine ⟨by simp, ?_⟩
    rw [OneMemClass.coe_one, res_one, hμ.coeff_natDegree, OneMemClass.coe_one]
  · rw [hc, ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt hi]
    exact ⟨by simp, by simp [res_zero]⟩

/-- The residue of a simple root of an integral polynomial over `K'` is separable over the residues
of `K'`. -/
theorem isSeparable_res {K' : Subfield Q} {g : Q[X]} (hg : ∀ i, g.coeff i ∈ K' ∧ val (g.coeff i) ≤ 1)
    {x : Q} (hx : val x ≤ 1) (h0 : val (g.eval x) < 1) (h1 : val (g.derivative.eval x) = 1) :
    IsSeparable (resSubfield val K') (res val x) := by
  obtain ⟨G, hG⟩ := exists_redPoly hg
  have hg1 : ∀ i, val (g.coeff i) ≤ 1 := fun i => (hg i).2
  have hn : ∀ n : ℕ, val (n : Q) ≤ 1 := fun n =>
    (Valuation.mem_valuationSubring_iff val _).1 (natCast_mem val.valuationSubring n)
  have hd1 : ∀ i, val (g.derivative.coeff i) ≤ 1 := fun i => by
    rw [coeff_derivative, map_mul]
    exact mul_le_one' (hg1 _) (by exact_mod_cast hn (i + 1))
  have hdG : ∀ i, ((derivative G).coeff i : ResField val) = res val (g.derivative.coeff i) := by
    intro i
    rw [coeff_derivative, coeff_derivative, Subfield.coe_mul, hG,
      res_mul (hg1 _) (by exact_mod_cast hn (i + 1))]
    congr 1
    have := res_natCast (val := val) (i + 1)
    push_cast at this ⊢
    rw [this]
  refine isSeparable_of_aeval_derivative_ne_zero (G := G) ?_ ?_
  · rw [aeval_res_eq hg1 hG hx, res_eq_zero_iff h0.le]
    exact h0
  · rw [aeval_res_eq hd1 hdG hx, Ne, res_eq_zero_iff h1.le, h1]
    exact lt_irrefl 1

/-- If `Q` has characteristic `p` prime, so has its residue field. -/
theorem charP_resField (p : ℕ) [hp : Fact p.Prime] [CharP Q p] : CharP (ResField val) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← res_natCast, CharP.cast_eq_zero, res_zero]

/-- If `Q` has characteristic `p` prime, so has the field of residues of `K'`. -/
theorem charP_resSubfield (K' : Subfield Q) (p : ℕ) [Fact p.Prime] [CharP Q p] :
    CharP (resSubfield val K') p := by
  have := charP_resField (val := val) p
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff (ResField val) p n]
  exact Subtype.ext_iff

end Residue

end Polydisc

end Singularity
