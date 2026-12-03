/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepCriterion
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Derivation.Basic

/-!
# The derivations that kill an element, for the step by a `p`-th root of rank one

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B9.1. The box asks for (UP_1), that is `Singularity.StepByPthRootProblem p 1` of `Singularity/Valuation/StepByPthRoot.lean`. The handbook proves it with derivations and the normal form of Giraud (Volume 9, Section 7.7, which restates Section 6.13). This file proves the facts on derivations that the proof uses over the field `F`, when `[F : F^p] = p ^ 2` (the analytic regime with `m = 1`).

## Main results

* `derivation_pow_char_apply_mul`, `powChar`: in characteristic `p`, the `p`-th power `D^p` of a derivation `D` is again a derivation. This is the first step of Lemma 7.7.6, part 4 (Lemma 6.13.2, part 4).
* `apply_eq_zero_of_pow_eq_mul`: if `D ≠ 0` on a domain and `D^n = κ D`, then `D κ = 0`. This is Lemma 7.7.6, part 5 (Lemma 6.13.2, part 5).
* `finrank_adjoin`, `pthPowerAdjoin_eq_of_mem`: if `c` is not a `p`-th power, then `[F^p(c) : F^p] = p`, and fact (P5) of Section 6.13: `F^p(c') = F^p(c)` for each `c' ∈ F^p(c)` that is not a `p`-th power.
* `apply_eq_zero_iff_mem`: if `D ≠ 0` and `D c = 0`, then the kernel of `D` is `F^p(c)`. This is Lemma 7.7.6, part 3 (Lemma 6.13.2, part 3), and Lemma 6.12.15, part 1, for `m = 1`.
* `exists_eq_mul_of_apply_eq_zero`: the derivations that kill `c` form a line over `F`. This is Lemma 7.7.6, part 2 (Lemma 6.13.2, part 2), over the field.
* `exists_pow_eq_mul`: `D^p = κ D` with `D κ = 0`. This is Lemma 7.7.6, parts 4 and 5 (Lemma 6.13.2, parts 4 and 5), over the field.
* `isGoodElement_iff_of_derivation`: if `D ≠ 0` kills `c` and `y`, then `c` is good if and only if `y` is good. This is the main idea of Section 7.7 before Lemma 7.7.5.
* `isGoodElement_of_derivation_coordinate`: if `D ≠ 0` kills `c` and an entry of a rational coordinate system that is not a `p`-th power, then `c` is good. This is the last claim of Theorem 7.7.7, part 1 (Theorem 6.13.3, part 1), over the field.

## The proof

The main fact is a short argument on degrees. If `c` is not a `p`-th power, then `[F^p(c) : F^p] = p` because `X ^ p - c ^ p` is irreducible over `F^p`. The kernel of a derivation is an intermediate field that contains `F^p`. If it contains `c`, then its degree over `F^p` divides `p ^ 2` and is a multiple of `p`, so it is `F^p(c)` or `F`. If `D ≠ 0`, it is not `F`. This replaces the `p`-bases of Lemma 6.12.15 in the case `m = 1`. For the line, take `t` with `D t ≠ 0`. The derivation `D' - (D' t / D t) D` kills `c` and `t`, and `t` is not in `F^p(c)`, so this derivation is `0`. The function `κ` comes from the line, because `D^p` is a derivation that kills `c`.

## The scope of the result

* The results are over the field `F`. The ring `R` of Lemma 7.7.6, its factoriality, the generator with coprime coefficients and the cases (R) and (N) are not in this file.
* (UP_1) itself is not proved here. The quadratic sequence of Lemma 7.7.5, the normal form of Giraud (Theorem 7.7.7 and the quoted Theorem 7.7.8 and Proposition 7.7.9), and Lemmas 7.7.11 to 7.7.13 and Theorems 7.7.14 and 7.7.15 are not in Lean.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.7 (Lemma 7.7.6 and Theorem 7.7.7) and Sections 6.12 and 6.13 (Lemma 6.12.15, Lemma 6.13.2, Theorem 6.13.3 and fact (P5)).
-/

open Polynomial Module Finset

namespace Singularity

namespace T3StepRankOne

section Leibniz

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

/-- **The rule of Leibniz for a power of a derivation.** For each `n`, `D^n (a b)` is the sum of the terms `(n choose i) D^i a D^j b` over `i + j = n`. -/
theorem derivation_pow_apply_mul (n : ℕ) (a b : A) :
    (D.toLinearMap ^ n) (a * b) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • ((D.toLinearMap ^ ij.1) a * (D.toLinearMap ^ ij.2) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => (D.toLinearMap ^ i) a * (D.toLinearMap ^ j) b) n, pow_succ',
      Module.End.mul_apply, ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    rw [mem_antidiagonal] at hij
    rw [← Nat.choose_symm_of_eq_add hij.symm, ← nsmul_add, map_nsmul, pow_succ', pow_succ',
      Module.End.mul_apply, Module.End.mul_apply]
    congr 1
    simp only [Derivation.coeFn_coe, Derivation.leibniz,
      smul_eq_mul]
    ring

/-- **The rule of Leibniz for the `p`-th power of a derivation.** In characteristic `p`, `D^p (a b) = a D^p b + D^p a b`. -/
theorem derivation_pow_char_apply_mul (p : ℕ) [hp : Fact p.Prime] [CharP A p] (a b : A) :
    (D.toLinearMap ^ p) (a * b) = a * (D.toLinearMap ^ p) b + (D.toLinearMap ^ p) a * b := by
  rw [derivation_pow_apply_mul, Finset.sum_eq_add (0, p) (p, 0)]
  · simp only [Nat.choose_zero_right, pow_zero, Module.End.one_apply, one_smul,
      Nat.choose_self]
  · intro h
    exact hp.out.ne_zero (congrArg Prod.snd h)
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne.1 (by rw [← hij, zero_add])
    have hip : i < p := by
      refine lt_of_le_of_ne (hij ▸ Nat.le_add_right i j) fun hip => hne.2 ?_
      have hj : j = 0 := by omega
      rw [hip, hj]
    have hdvd : p ∣ p.choose i := Nat.Prime.dvd_choose_self hp.out hi0 hip
    rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff A p _).mpr hdvd, zero_mul]
  · intro h
    exact absurd (mem_antidiagonal.mpr (zero_add p)) h
  · intro h
    exact absurd (mem_antidiagonal.mpr (add_zero p)) h

/-- **The `p`-th power of a derivation.** In characteristic `p`, the map `D^p` is again a derivation. -/
def powChar (p : ℕ) [Fact p.Prime] [CharP A p] : Derivation R A A :=
  Derivation.mk' (D.toLinearMap ^ p) fun a b => by
    rw [derivation_pow_char_apply_mul, smul_eq_mul, smul_eq_mul]
    ring

@[simp]
theorem powChar_apply (p : ℕ) [Fact p.Prime] [CharP A p] (a : A) :
    powChar D p a = (D.toLinearMap ^ p) a :=
  rfl

/-- **The function `κ` is a constant.** Volume 9, Lemma 7.7.6, part 5 (Lemma 6.13.2, part 5), of the handbook. Let `A` be a domain and let `D ≠ 0` be a derivation with `D^n = κ D`. Then `D κ = 0`. -/
theorem apply_eq_zero_of_pow_eq_mul [IsDomain A] {D : Derivation R A A} (hD : D ≠ 0) (n : ℕ)
    {κ : A} (hκ : ∀ h, (D.toLinearMap ^ n) h = κ * D h) : D κ = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, D t ≠ 0 := by
    by_contra H
    push Not at H
    exact hD (Derivation.ext fun a => by rw [H a, Derivation.zero_apply])
  have h1 : (D.toLinearMap ^ (n + 1)) t = D κ * D t + κ * D (D t) := by
    rw [pow_succ', Module.End.mul_apply, hκ]
    simp only [Derivation.coeFn_coe, Derivation.leibniz,
      smul_eq_mul]
    ring
  have h2 : (D.toLinearMap ^ (n + 1)) t = κ * D (D t) := by
    rw [pow_succ, Module.End.mul_apply, hκ]
    rfl
  have h3 : D κ * D t = 0 := by
    have := h1.symm.trans h2
    linear_combination this
  exact (mul_eq_zero.mp h3).resolve_right ht

end Leibniz

section Kernel

variable {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

omit hp [CharP F p] in
/-- **The field `F^p(c)` over `F^p`.** The field `F^p(c)` is the intermediate field of `F` over `F^p` that `c` generates. -/
theorem adjoin_toSubfield (c : F) :
    (IntermediateField.adjoin (pthPowers F p) {c}).toSubfield = pthPowerAdjoin p c := by
  rw [IntermediateField.adjoin_toSubfield]
  apply le_antisymm
  · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact pthPowers_le_pthPowerAdjoin p c x.2
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact self_mem_pthPowerAdjoin p c
  · unfold pthPowerAdjoin
    refine Subfield.closure_le.mpr (Set.insert_subset_iff.mpr ⟨?_, ?_⟩)
    · exact Subfield.subset_closure (Or.inr rfl)
    · rintro _ ⟨x, rfl⟩
      exact Subfield.subset_closure (Or.inl ⟨⟨x ^ p, pow_mem_pthPowers p x⟩, rfl⟩)

omit hp [CharP F p] in
theorem mem_adjoin_iff {c h : F} :
    h ∈ IntermediateField.adjoin (pthPowers F p) {c} ↔ h ∈ pthPowerAdjoin p c := by
  rw [← adjoin_toSubfield, IntermediateField.mem_toSubfield]

omit [CharP F p] in
/-- **The element `c` is integral over `F^p`.** It is a root of `X ^ p - c ^ p`. -/
theorem isIntegral_pthPowers (c : F) : IsIntegral (pthPowers F p) c := by
  refine ⟨X ^ p - C ⟨c ^ p, pow_mem_pthPowers p c⟩, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
  rw [← aeval_def]
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  exact sub_self _

/-- **The degree of `F^p(c)` over `F^p`.** Volume 9, Section 6.13 of the handbook, the proof of (P5). If `c` is not a `p`-th power, then `[F^p(c) : F^p] = p`. -/
theorem finrank_adjoin {c : F} (hc : ∀ b : F, b ^ p ≠ c) :
    finrank (pthPowers F p) (IntermediateField.adjoin (pthPowers F p) {c}) = p := by
  set a : pthPowers F p := ⟨c ^ p, pow_mem_pthPowers p c⟩ with ha_def
  have ha : ∀ b : pthPowers F p, b ^ p ≠ a := by
    intro b hb
    have hb' : (b : F) ^ p = c ^ p := congrArg Subtype.val hb
    have hbc : (b : F) = c := frobenius_inj F p (by rw [frobenius_def, frobenius_def, hb'])
    obtain ⟨d, hd⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers (hbc ▸ b.2)
    exact hc d hd
  have hirr := X_pow_sub_C_irreducible_of_prime hp.out ha
  have hroot : aeval c (X ^ p - C a) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, ha_def]
    exact sub_self _
  rw [IntermediateField.adjoin.finrank (isIntegral_pthPowers c),
    ← minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C a hp.out.ne_zero),
    natDegree_X_pow_sub_C]

/-- **Fact (P5).** Volume 9, Section 6.13 of the handbook, fact (P5), restated in Section 7.7. Let `c` be an element that is not a `p`-th power, and let `c' ∈ F^p(c)` be an element that is not a `p`-th power. Then `F^p(c') = F^p(c)`. -/
theorem pthPowerAdjoin_eq_of_mem {c c' : F} (hc : ∀ b : F, b ^ p ≠ c)
    (hc' : ∀ b : F, b ^ p ≠ c') (h : c' ∈ pthPowerAdjoin p c) :
    pthPowerAdjoin p c' = pthPowerAdjoin p c := by
  have hle : IntermediateField.adjoin (pthPowers F p) {c'} ≤
      IntermediateField.adjoin (pthPowers F p) {c} :=
    IntermediateField.adjoin_simple_le_iff.mpr (mem_adjoin_iff.mpr h)
  have := IntermediateField.adjoin.finiteDimensional (isIntegral_pthPowers (p := p) c)
  have heq := IntermediateField.eq_of_le_of_finrank_eq hle
    (by rw [finrank_adjoin hc', finrank_adjoin hc])
  rw [← adjoin_toSubfield, ← adjoin_toSubfield, heq]

/-- **The kernel of a derivation.** The elements that a derivation `D` of `F` kills form an intermediate field of `F` over `F^p`. -/
def derivationKer {R : Type*} [CommRing R] [Algebra R F] (D : Derivation R F F) :
    IntermediateField (pthPowers F p) F where
  carrier := {h | D h = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := by
    intro x
    obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers x.2
    show D (x : F) = 0
    rw [← hb, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [D.leibniz_inv, hx, smul_zero]

@[simp]
theorem mem_derivationKer {R : Type*} [CommRing R] [Algebra R F] {D : Derivation R F F} {h : F} :
    h ∈ derivationKer (p := p) D ↔ D h = 0 :=
  Iff.rfl

/-- **The fields between `F^p(c)` and `F`.** Let `[F : F^p] = p ^ 2` (the analytic regime with `m = 1`), and let `c` be an element that is not a `p`-th power. Then each intermediate field of `F` over `F^p` that contains `c` is `F^p(c)` or `F`. -/
theorem eq_or_eq_top_of_adjoin_le (hF : IsAnalyticRegime F p 1) {c : F}
    (hc : ∀ b : F, b ^ p ≠ c) {K : IntermediateField (pthPowers F p) F}
    (h : IntermediateField.adjoin (pthPowers F p) {c} ≤ K) :
    K = IntermediateField.adjoin (pthPowers F p) {c} ∨ K = ⊤ := by
  have hF' : finrank (pthPowers F p) F = p ^ 2 := by
    rw [← show p ^ (1 + 1) = p ^ 2 from rfl]
    exact hF
  have : FiniteDimensional (pthPowers F p) F :=
    Module.finite_of_finrank_pos (by rw [hF']; exact pow_pos hp.out.pos 2)
  have h1 : p ∣ finrank (pthPowers F p) K := by
    have := IntermediateField.finrank_dvd_of_le_right h
    rwa [finrank_adjoin hc] at this
  have h2 : finrank (pthPowers F p) K ∣ p ^ 2 := by
    have := IntermediateField.finrank_dvd_of_le_right (le_top : K ≤ ⊤)
    rwa [IntermediateField.finrank_top', hF'] at this
  obtain ⟨i, hi, hK⟩ := (Nat.dvd_prime_pow hp.out).mp h2
  interval_cases i
  · rw [hK, pow_zero] at h1
    exact absurd (Nat.le_of_dvd one_pos h1) (not_le.mpr hp.out.one_lt)
  · left
    exact (IntermediateField.eq_of_le_of_finrank_eq h
      (by rw [finrank_adjoin hc, hK, pow_one])).symm
  · right
    exact IntermediateField.eq_of_le_of_finrank_eq le_top
      (by rw [hK, IntermediateField.finrank_top', hF'])

variable {R : Type*} [CommRing R] [Algebra R F]

/-- **The kernel of a derivation that kills `c`.** Volume 9, Lemma 7.7.6, part 3 (Lemma 6.13.2, part 3), of the handbook, and Lemma 6.12.15, part 1, for `m = 1`. Let `[F : F^p] = p ^ 2`, let `c` be an element that is not a `p`-th power, and let `D ≠ 0` be a derivation of `F` with `D c = 0`. Then `D h = 0` if and only if `h ∈ F^p(c)`. -/
theorem apply_eq_zero_iff_mem (hF : IsAnalyticRegime F p 1) {c : F} (hc : ∀ b : F, b ^ p ≠ c)
    {D : Derivation R F F} (hD : D ≠ 0) (hDc : D c = 0) (h : F) :
    D h = 0 ↔ h ∈ pthPowerAdjoin p c := by
  have hle : IntermediateField.adjoin (pthPowers F p) {c} ≤ derivationKer D :=
    IntermediateField.adjoin_simple_le_iff.mpr hDc
  rcases eq_or_eq_top_of_adjoin_le hF hc hle with heq | htop
  · rw [← mem_adjoin_iff, ← heq, mem_derivationKer]
  · refine absurd (Derivation.ext fun x => ?_) hD
    have hx : x ∈ derivationKer (p := p) D := htop ▸ IntermediateField.mem_top
    rw [mem_derivationKer] at hx
    rw [hx, Derivation.zero_apply]

/-- **The derivations that kill `c` form a line.** Volume 9, Section 7.7 of the handbook, the remark before Lemma 7.7.5, and Lemma 7.7.6, part 2 (Lemma 6.13.2, part 2), over the field. Let `[F : F^p] = p ^ 2`, let `c` be an element that is not a `p`-th power, and let `D ≠ 0` and `D'` be derivations of `F` that kill `c`. Then `D' = κ D` for some `κ ∈ F`. -/
theorem exists_eq_mul_of_apply_eq_zero (hF : IsAnalyticRegime F p 1) {c : F}
    (hc : ∀ b : F, b ^ p ≠ c) {D D' : Derivation R F F} (hD : D ≠ 0) (hDc : D c = 0)
    (hD'c : D' c = 0) : ∃ κ : F, ∀ h, D' h = κ * D h := by
  obtain ⟨t, ht⟩ : ∃ t, D t ≠ 0 := by
    by_contra H
    push Not at H
    exact hD (Derivation.ext fun a => by rw [H a, Derivation.zero_apply])
  refine ⟨D' t / D t, fun h => ?_⟩
  set D'' : Derivation R F F := D' - (D' t / D t) • D with hD''
  have hD''c : D'' c = 0 := by
    rw [hD'', Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, hDc, hD'c, smul_zero,
      sub_zero]
  have hD''t : D'' t = 0 := by
    rw [hD'', Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ ht, sub_self]
  have hD''0 : D'' = 0 := by
    by_contra hne
    exact ht ((apply_eq_zero_iff_mem hF hc hD hDc t).mpr
      ((apply_eq_zero_iff_mem hF hc hne hD''c t).mp hD''t))
  have := congrArg (fun E : Derivation R F F => E h) hD''0
  simp only [hD'', Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul,
    Derivation.zero_apply, sub_eq_zero] at this
  exact this

/-- **The `p`-th power of a generator.** Volume 9, Lemma 7.7.6, part 4 (Lemma 6.13.2, part 4), of the handbook, over the field. Let `[F : F^p] = p ^ 2`, let `c` be an element that is not a `p`-th power, and let `D ≠ 0` be a derivation with `D c = 0`. Then `D^p = κ D` for some `κ ∈ F`, and `D κ = 0` (part 5). -/
theorem exists_pow_eq_mul (hF : IsAnalyticRegime F p 1) {c : F} (hc : ∀ b : F, b ^ p ≠ c)
    {D : Derivation R F F} (hD : D ≠ 0) (hDc : D c = 0) :
    ∃ κ : F, (∀ h, (D.toLinearMap ^ p) h = κ * D h) ∧ D κ = 0 := by
  have hpc : powChar D p c = 0 := by
    rw [powChar_apply, ← Nat.sub_add_cancel hp.out.one_le, pow_succ, Module.End.mul_apply]
    simp [hDc]
  obtain ⟨κ, hκ⟩ := exists_eq_mul_of_apply_eq_zero hF hc hD hDc hpc
  exact ⟨κ, hκ, apply_eq_zero_of_pow_eq_mul hD p hκ⟩

/-- **The field `F^p(c)` from a derivation.** Volume 9, Section 7.7 of the handbook, the main idea before Lemma 7.7.5, with (P5). Let `[F : F^p] = p ^ 2`, let `c` and `y` be elements that are not `p`-th powers, and let `D ≠ 0` be a derivation with `D c = 0` and `D y = 0`. Then `F^p(y) = F^p(c)`. -/
theorem pthPowerAdjoin_eq_of_derivation (hF : IsAnalyticRegime F p 1) {c y : F}
    (hc : ∀ b : F, b ^ p ≠ c) (hy : ∀ b : F, b ^ p ≠ y) {D : Derivation R F F} (hD : D ≠ 0)
    (hDc : D c = 0) (hDy : D y = 0) : pthPowerAdjoin p y = pthPowerAdjoin p c :=
  pthPowerAdjoin_eq_of_mem hc hy ((apply_eq_zero_iff_mem hF hc hD hDc y).mp hDy)

end Kernel

section Good

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ₀]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] {v : Valuation F Γ₀} {R : Type*} [CommRing R]
  [Algebra R F]

/-- **Good elements from a derivation.** Volume 9, Section 7.7 of the handbook, the main idea before Lemma 7.7.5. Let `[F : F^p] = p ^ 2`, let `c` and `y` be elements that are not `p`-th powers, and let `D ≠ 0` be a derivation with `D c = 0` and `D y = 0`. Then `c` is good if and only if `y` is good. -/
theorem isGoodElement_iff_of_derivation (hF : IsAnalyticRegime F p 1) {m : ℕ} {c y : F}
    (hc : ∀ b : F, b ^ p ≠ c) (hy : ∀ b : F, b ^ p ≠ y) {D : Derivation R F F} (hD : D ≠ 0)
    (hDc : D c = 0) (hDy : D y = 0) : IsGoodElement k v p m c ↔ IsGoodElement k v p m y :=
  isGoodElement_iff_of_pthPowerAdjoin_eq (pthPowerAdjoin_eq_of_derivation hF hc hy hD hDc hDy).symm
    hc hy

/-- **A derivation that kills a coordinate.** Volume 9, Theorem 7.7.7, part 1 (Theorem 6.13.3, part 1), of the handbook, the last claim, over the field. Let `[F : F^p] = p ^ 2`, let `ζ` be a rational coordinate system of `F`, and let `ζ j` be an entry that is not a `p`-th power. Let `c` be an element that is not a `p`-th power, and let `D ≠ 0` be a derivation with `D c = 0` and `D (ζ j) = 0`. Then `c` is good. -/
theorem isGoodElement_of_derivation_coordinate [CharP k p] [PerfectRing k p]
    (hF : IsAnalyticRegime F p 1) {m : ℕ} {ζ : Fin (m + 1) → F}
    (hζ : IsRationalCoordinateSystem k v ⊤ ζ) (j : Fin (m + 1)) (hj : ∀ b : F, b ^ p ≠ ζ j)
    {c : F} (hc : ∀ b : F, b ^ p ≠ c) {D : Derivation R F F} (hD : D ≠ 0) (hDc : D c = 0)
    (hDj : D (ζ j) = 0) : IsGoodElement k v p m c :=
  (isGoodElement_iff_of_derivation hF hc hj hD hDc hDj).mpr
    (T3StepCriterion.isGoodElement_coordinate hζ j hj)

end Good

end T3StepRankOne

end Singularity
