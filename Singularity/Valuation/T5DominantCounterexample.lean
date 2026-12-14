/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ArtinSchreier
import Singularity.Valuation.T5OddClasses

/-!
# No representative of the second kind: the counterexample to Question 9.6.11

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR. It formalizes the results of the second research note on Question 9.6.11 of Volume 9 of the handbook (Section 9.6) that its referee report lists as ready for Lean, with the repairs of the report. The central result is Theorem P2.4 of the note, which is Theorem 9.28.23 of the handbook (Section 9.28): for the steps `g = D + κ w(t₂) ^ p` with `ν(κ) ∉ pΓ`, no representative of `g` is constant and no representative has the dominant set `{1}`. So the first half of Question 9.6.11 has a negative answer.

The valuation is an abstract additive valuation `ν : AddValuation Ω (WithTop ℝ)`, as in the note: a smaller value means that the element is farther from `0`. The element `T` plays the role of `t₂`, and the real number `Λ` plays the role of `λ₂`. The map `℘(y) = y ^ p - y` is the Artin-Schreier map. Proposition P2.1 is about the classes of the base, and it uses the multiplicative valuation `W.valuation` of `Singularity.T5OddClasses`.

## Main results

* **The weights** (Section 0 of the note). `weight ν Λ T f i` is `w_i(f) = ν(f^[i](T)) + iΛ`, with the Hasse derivative `f^[i]`. `minWeight` is `μ_f`, the least weight at an index `i ≥ 1`, and `dominantSet` is `M(f)`. The polynomials with coefficients in a subfield `L` form the subring `coeffs L`.
* **(W2) and the coset rule.** `weight_pow_char_of_not_dvd` and `weight_pow_char_mul`: `w_i(h ^ p) = ⊤` for `p ∤ i`, and `w_{pj}(h ^ p) = p w_j(h)`. `valuation_pow_add_mul_pow`: if `ν(κ) ∉ pΓ_L` (`¬ IsNsmulValue ν p L (ν κ)`), then `ν(b ^ p + κ a ^ p) = min(p ν(b), ν(κ) + p ν(a))` for `a, b ∈ L`. `weight_pow_add_C_mul_pow` is the same rule for the weights. `valuation_artinSchreier_of_pos` is (W3).
* **Theorem P2.4, the cores.** `nonconst_minWeight_le_not_mem_dominantSet_one` (part 1) and `nonconst_minWeight_le_dominantSet_ne_one` (part 2): for each polynomial of the form of Lemma P2.3, `f` is not constant, `μ_f ≤ μ₀`, and `1 ∉ M(f)` (part 1) or `M(f) ≠ {1}` (part 2). `minWeight_dominantSet_C_add_C_mul_pow` and `minWeight_dominantSet_secondFamily` compute `μ_{f₀}`, `M(f₀)` and `f₀^[p](T)` for the maximizers `f₀`.
* **Lemma P2.3.** `exists_eq_add_artinSchreier_add`: each representative `f ∈ R` of `g = D + e(t₂)` is `D + e + ℘(h) + F₊` with all the weights of `F₊` positive. `IsRep p N₁ N₂ T g f` is `f ∈ R`. `Alt1` and `Alt2` are the representatives of the first and of the second kind.
* **Theorem P2.4 (Theorem 9.28.23 of the handbook).** `no_rep_second_kind_one` (part 1) and `no_rep_second_kind_two` (part 2). In both cases each `f ∈ R` is nonconstant with `μ_f ≤ μ₀`, the maximum `μ* = μ₀` is attained by `f₀` (`IsGreatest`), (P1) fails at `f₀` in part 1 (`M(f₀) = p M(w)`) and (P2) fails at `f₀` in part 2 (`M(f₀) = {1, p}` and `f₀^[p](t₂) = κ`), and neither Alt1 nor Alt2 holds.
* **Proposition P2.13.** `alt1_of_pos_minWeight`: a representative with `μ_f > 0` gives a constant representative. `alt1_iff_and_dichotomy`: Alt1 holds if and only if some `f ∈ R` has `μ_f = ⊤`, and either Alt1 holds or `μ_f ≤ 0` for each `f ∈ R`.
* **Proposition P2.1 ((Odd*) is the same as (Odd)).** `IsDefectClass` is a defect class. `ramified_add_of_isDefectClass` (part 1): `[κ + D]_B` is ramified with the attained supremum `ν(κ)`. `not_mem_odd_of_isDefectClass` (part 2): it has no odd element. `not_isDefectClass_of_oddRamifiedClasses`: under (Odd*) there is no defect class. `oddRamifiedClasses_iff_oddClasses`: (Odd*) is equivalent to (Odd).
* **Theorem P2.8, (a), (b) and (c).** `IsGen`, `MeetsGen`, `IsExchangedGen` and `Alt3` are `Gen(N)`, condition (a), condition (b) and (Alt3) of Definition P2.8a. `meetsGen_iff_isExchangedGen` is (a) if and only if (b), with the explicit form `sup_adjoin_eq_hen_of_eq_hen` of (a) implies (b) and the degree count `eq_hen_of_sup_adjoin_eq` for (b) implies (a). `meetsGen_iff_alt3` is (a) if and only if (c).
* **Proposition P2.9.** `isGen_and_sup_adjoin_eq`: if `N₁ = h(E₀(D - ℘(c)))`, then `g - ℘(c)` lies in `Gen(N₂)` with the partner `T₂`, and `N₂(θ) = h(E₀(θ - c, T₂))`.
* **Lemma P2.10.** `exists_gen_of_chain`: (a) along a chain of steps of degree `p` gives generators `L_i = h(E₀(s₁, s₂))` for each field of the chain.

## The repairs of the referee

* Theorem P2.4 needs no parity condition and no hypothesis that `g` is a defect step. The hypothesis `ν(κ) ∉ pΓ` is taken over `N₂`, the field that contains the values `h^[j](t₂)`. In part 2 the value `ν(κ₁)` need not be in `pΓ`, as the report notes.
* Proposition P2.1: the existence of `κ` is the hypothesis `hκex` (odd elements of arbitrarily small additive value). The report replaces the density argument of the note by the coset `ν(x₁) + pΓ`, which is unbounded below.
* Proposition P2.13: the range of `μ*` is `(-∞, 0]` or `⊤`. Here the dichotomy is proved for each representative.
* Lemma P2.10: the hypothesis is stated through `Gen(L_i)` (`MeetsGen`), as the report asks, and not through generators whose existence is the conclusion.
* Items 1 to 3 of Theorem P2.8 are Setting H statements (or need Proposition 4.5.12 of the handbook). They are not formalized.

## The choices

* The density statement Lemma 9.6.9 of the handbook (`hdens`), the two halves of (W1) (`hW1`, from Lemma 3.60.10, part 1, of the handbook and Proposition Q.2), and Hensel's lemma for `℘` over `N₂` (`hHensel`, Lemma 4.2.19 of the handbook) are named hypotheses. They are the inputs that the note cites, and the rest is proved. In the multiplicative form, Hensel's lemma for `℘` is `Singularity.T5OddClasses.exists_artinSchreier_eq_of_lt_one`.
* The value group `Γ` is not fixed. The condition `ν(κ) ∉ pΓ` is `¬ IsNsmulValue ν p N₂ (ν κ)`: `ν(κ)` is not `p ν(y)` for any `y ∈ N₂`.
* The odd elements are an abstract additive subgroup `O`, as in `Singularity.T5OddClasses`. Proposition P2.1 uses only that a nonzero odd element has its value outside `pΓ_B`.
* The henselizations are the henselizations inside the algebraically closed field `Ω` (`Singularity.henselization`), and `E₀` plays the role of `k(x)` or `k(y)`.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* Lemma P2.2, Corollary P2.5, Lemma P2.6, Theorem P2.7 and Proposition P2.11 are not formalized. Lemma P2.6 and Theorem P2.7 need Hahn series supports, Proposition 4.4.5 and Lemma P.10 of the handbook.
* The inputs `hdens`, `hW1` and `hHensel` are not derived from the data of Part T5-R here.
* Items 1 to 3 of Theorem P2.8 and the algebraic independence of `x, θ', z` in (b) are not formalized.

## References

* The handbook, Volume 9, Section 9.6 (Question 9.6.11, Lemma 9.6.9, Proposition 9.6.7), Section 9.28 (Theorem 9.28.23), Section 3.60 (Setting H, Lemma 3.60.10), Lemma 4.2.19.
* The second research note on Question 9.6.11, Proposition P2.1, Lemma P2.3, Theorem P2.4, Definition P2.8a, Theorem P2.8, Proposition P2.9, Lemma P2.10 and Proposition P2.13, and its referee report, sections 1.4, 1.6, 2 and 6.
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5DominantCounterexample

open T5OddClasses

/-! ### Arithmetic in `WithTop ℝ` -/

section WithTopReal

theorem coe_mul_eq_nsmul (n : ℕ) (r : ℝ) : (((n : ℝ) * r : ℝ) : WithTop ℝ) = n • (r : WithTop ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← ih, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]

theorem nsmul_top_eq {n : ℕ} (hn : n ≠ 0) : n • (⊤ : WithTop ℝ) = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [succ_nsmul, WithTop.add_top]

theorem nsmul_lt_nsmul_of_lt {x y : WithTop ℝ} (h : x < y) {n : ℕ} (hn : n ≠ 0) :
    n • x < n • y := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd h (not_top_lt)
  | coe a =>
    induction y using WithTop.recTopCoe with
    | top => rw [nsmul_top_eq hn, ← coe_mul_eq_nsmul]; exact WithTop.coe_lt_top _
    | coe b =>
      rw [← coe_mul_eq_nsmul, ← coe_mul_eq_nsmul, WithTop.coe_lt_coe]
      have hb : a < b := WithTop.coe_lt_coe.1 h
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact mul_lt_mul_of_pos_left hb hn'

theorem nsmul_le_nsmul_of_le {x y : WithTop ℝ} (h : x ≤ y) (n : ℕ) : n • x ≤ n • y := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases h.lt_or_eq with h | rfl
  · exact (nsmul_lt_nsmul_of_lt h hn).le
  · exact le_rfl

theorem nsmul_lt_self_of_neg {x : WithTop ℝ} (hx : x < 0) {n : ℕ} (hn : 1 < n) : n • x < x := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd hx (not_top_lt)
  | coe a =>
    rw [← coe_mul_eq_nsmul, WithTop.coe_lt_coe]
    have ha : a < 0 := by exact_mod_cast hx
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    nlinarith

theorem nsmul_le_self_of_nonpos {x : WithTop ℝ} (hx : x ≤ 0) {n : ℕ} (hn : 1 ≤ n) : n • x ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd hx (by simp)
  | coe a =>
    rw [← coe_mul_eq_nsmul, WithTop.coe_le_coe]
    have ha : a ≤ 0 := by exact_mod_cast hx
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem lt_nsmul_self_of_pos {x : WithTop ℝ} (hx : 0 < x) (hxt : x ≠ ⊤) {n : ℕ} (hn : 1 < n) :
    x < n • x := by
  induction x using WithTop.recTopCoe with
  | top => exact absurd rfl hxt
  | coe a =>
    rw [← coe_mul_eq_nsmul, WithTop.coe_lt_coe]
    have ha : 0 < a := by exact_mod_cast hx
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    nlinarith

theorem nsmul_nonneg_of_nonneg {x : WithTop ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ n • x := by
  have := nsmul_le_nsmul_of_le hx n
  rwa [nsmul_zero] at this

theorem nsmul_injective_of_ne_zero {n : ℕ} (hn : n ≠ 0) {x y : WithTop ℝ} (h : n • x = n • y) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (nsmul_lt_nsmul_of_lt hlt hn).ne
  · exact heq
  · exact absurd h (nsmul_lt_nsmul_of_lt hgt hn).ne'

theorem add_right_cancel_of_ne_top {a b c : WithTop ℝ} (hc : c ≠ ⊤) (h : a + c = b + c) : a = b := by
  lift c to ℝ using hc
  have key : ∀ x : WithTop ℝ, x + (c : WithTop ℝ) + ((-c : ℝ) : WithTop ℝ) = x := fun x => by
    rw [add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero]
  rw [← key a, h, key b]

theorem add_left_cancel_of_ne_top {a b c : WithTop ℝ} (ha : a ≠ ⊤) (h : a + b = a + c) : b = c :=
  add_right_cancel_of_ne_top ha (by rwa [add_comm b, add_comm c])

theorem lt_of_add_lt_add_right_coe {a b : WithTop ℝ} {r : ℝ} (h : a + (r : WithTop ℝ) < b + r) :
    a < b := by
  by_contra hle
  exact absurd h (not_lt.2 (add_le_add (not_lt.1 hle) le_rfl))

theorem min_add_add_right_eq (a b c : WithTop ℝ) : min (a + c) (b + c) = min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
  · rw [min_eq_right h, min_eq_right (add_le_add h le_rfl)]

end WithTopReal

/-! ### Polynomials with coefficients in a subfield -/

section Coeffs

variable {Ω : Type*} [Field Ω]

/-- The subring of the polynomials over `Ω` whose coefficients lie in the subfield `L`. This is `L[S]` inside `Ω[S]`. -/
noncomputable def coeffs (L : Subfield Ω) : Subring (Polynomial Ω) :=
  liftsRing L.subtype

theorem mem_coeffs {L : Subfield Ω} {f : Polynomial Ω} : f ∈ coeffs L ↔ ∀ n, f.coeff n ∈ L := by
  rw [coeffs, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  simp

theorem C_mem_coeffs {L : Subfield Ω} {a : Ω} (ha : a ∈ L) : C a ∈ coeffs L := by
  rw [mem_coeffs]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem L

theorem X_mem_coeffs (L : Subfield Ω) : (X : Polynomial Ω) ∈ coeffs L := by
  rw [mem_coeffs]
  intro n
  rw [coeff_X]
  split_ifs
  · exact one_mem L
  · exact zero_mem L

theorem coeffs_mono {L L' : Subfield Ω} (h : L ≤ L') {f : Polynomial Ω} (hf : f ∈ coeffs L) :
    f ∈ coeffs L' :=
  mem_coeffs.2 fun n => h (mem_coeffs.1 hf n)

theorem hasseDeriv_mem_coeffs {L : Subfield Ω} {f : Polynomial Ω} (hf : f ∈ coeffs L) (k : ℕ) :
    hasseDeriv k f ∈ coeffs L := by
  rw [mem_coeffs]
  intro n
  rw [hasseDeriv_coeff]
  exact mul_mem (natCast_mem L _) (mem_coeffs.1 hf _)

theorem eval_mem_of_mem_coeffs {L : Subfield Ω} {f : Polynomial Ω} (hf : f ∈ coeffs L) {T : Ω}
    (hT : T ∈ L) : f.eval T ∈ L := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (mem_coeffs.1 hf i) (pow_mem hT i)

end Coeffs

/-! ### Weights and dominant sets -/

section Weight

variable {Ω : Type*} [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) (Λ : ℝ) (T : Ω)

/-- **The weight** `w_i(f) = ν(f^[i](T)) + iΛ` of the polynomial `f` at the index `i` (Section 0 of the research note). Here `f^[i]` is the Hasse derivative of order `i`, `T` plays the role of `t₂` and `Λ` the role of `λ₂`. The weight is `⊤` if `f^[i](T) = 0`. -/
noncomputable def weight (f : Polynomial Ω) (i : ℕ) : WithTop ℝ :=
  ν ((hasseDeriv i f).eval T) + (((i : ℝ) * Λ : ℝ) : WithTop ℝ)

/-- **The least weight** `μ_f = min_{i ≥ 1} w_i(f)` (Section 0 of the research note). It is `⊤` for a constant polynomial. -/
noncomputable def minWeight (f : Polynomial Ω) : WithTop ℝ :=
  (Finset.Icc 1 f.natDegree).inf (weight ν Λ T f)

/-- **The dominant set** `M(f)`: the indices `i ≥ 1` with `w_i(f) = μ_f < ⊤` (Section 0 of the research note). -/
def dominantSet (f : Polynomial Ω) : Set ℕ :=
  {i | 1 ≤ i ∧ minWeight ν Λ T f ≠ ⊤ ∧ weight ν Λ T f i = minWeight ν Λ T f}

variable {ν Λ T}

theorem weight_eq_top_of_natDegree_lt {f : Polynomial Ω} {i : ℕ} (h : f.natDegree < i) :
    weight ν Λ T f i = ⊤ := by
  rw [weight, hasseDeriv_eq_zero_of_lt_natDegree f i h, eval_zero, AddValuation.map_zero,
    WithTop.top_add]

theorem minWeight_le {f : Polynomial Ω} {i : ℕ} (hi : 1 ≤ i) : minWeight ν Λ T f ≤ weight ν Λ T f i := by
  by_cases h : i ≤ f.natDegree
  · exact Finset.inf_le (Finset.mem_Icc.2 ⟨hi, h⟩)
  · rw [weight_eq_top_of_natDegree_lt (not_le.1 h)]
    exact le_top

theorem le_minWeight {f : Polynomial Ω} {γ : WithTop ℝ} (h : ∀ i, 1 ≤ i → γ ≤ weight ν Λ T f i) :
    γ ≤ minWeight ν Λ T f :=
  Finset.le_inf fun i hi => h i (Finset.mem_Icc.1 hi).1

theorem minWeight_eq_top_of_natDegree_eq_zero {f : Polynomial Ω} (h : f.natDegree = 0) :
    minWeight ν Λ T f = ⊤ := by
  rw [minWeight, h]
  simp

theorem natDegree_pos_of_minWeight_ne_top {f : Polynomial Ω} (h : minWeight ν Λ T f ≠ ⊤) :
    0 < f.natDegree :=
  Nat.pos_of_ne_zero fun h0 => h (minWeight_eq_top_of_natDegree_eq_zero h0)

theorem exists_weight_eq_minWeight {f : Polynomial Ω} (h : minWeight ν Λ T f ≠ ⊤) :
    ∃ i, 1 ≤ i ∧ weight ν Λ T f i = minWeight ν Λ T f := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf (Finset.Icc 1 f.natDegree)
    ⟨1, Finset.mem_Icc.2 ⟨le_rfl, natDegree_pos_of_minWeight_ne_top h⟩⟩ (weight ν Λ T f)
  exact ⟨i, (Finset.mem_Icc.1 hi).1, he.symm⟩

theorem weight_add (f g : Polynomial Ω) (i : ℕ) :
    min (weight ν Λ T f i) (weight ν Λ T g i) ≤ weight ν Λ T (f + g) i := by
  rw [weight, weight, weight, min_add_add_right_eq, (hasseDeriv i).map_add, eval_add]
  exact add_le_add (AddValuation.map_add ν _ _) le_rfl

theorem weight_add_eq_left {f g : Polynomial Ω} {i : ℕ} (h : weight ν Λ T f i < weight ν Λ T g i) :
    weight ν Λ T (f + g) i = weight ν Λ T f i := by
  have h' := lt_of_add_lt_add_right_coe h
  rw [weight, weight, (hasseDeriv i).map_add, eval_add, AddValuation.map_add_eq_of_lt_left ν h']

theorem weight_add_eq_right {f g : Polynomial Ω} {i : ℕ} (h : weight ν Λ T g i < weight ν Λ T f i) :
    weight ν Λ T (f + g) i = weight ν Λ T g i := by
  rw [add_comm]
  exact weight_add_eq_left h

theorem weight_neg (f : Polynomial Ω) (i : ℕ) : weight ν Λ T (-f) i = weight ν Λ T f i := by
  rw [weight, weight, LinearMap.map_neg, eval_neg, AddValuation.map_neg]

theorem weight_C_add (D : Ω) (f : Polynomial Ω) {i : ℕ} (hi : 1 ≤ i) :
    weight ν Λ T (C D + f) i = weight ν Λ T f i := by
  rw [weight, weight, (hasseDeriv i).map_add, hasseDeriv_C (r := D) (hk := hi), zero_add]

theorem weight_C_mul (κ : Ω) (f : Polynomial Ω) (i : ℕ) :
    weight ν Λ T (C κ * f) i = ν κ + weight ν Λ T f i := by
  rw [weight, weight, C_mul', (hasseDeriv i).map_smul, eval_smul, smul_eq_mul,
    AddValuation.map_mul, add_assoc]

/-- The weights of `X - b`: `w₁(X - b) = Λ`, and `w_j(X - b) = ⊤` for `j ≥ 2`. -/
theorem weight_X_sub_C_one (b : Ω) : weight ν Λ T (X - C b) 1 = (Λ : WithTop ℝ) := by
  rw [weight, hasseDeriv_one', derivative_sub, derivative_X, derivative_C, sub_zero, eval_one,
    AddValuation.map_one, zero_add, Nat.cast_one, one_mul]

theorem weight_X_sub_C_of_two_le (b : Ω) {j : ℕ} (hj : 2 ≤ j) : weight ν Λ T (X - C b) j = ⊤ :=
  weight_eq_top_of_natDegree_lt (by rw [natDegree_X_sub_C]; omega)

end Weight

/-! ### The `p`-th powers and the coset rule -/

section Powers

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {Λ : ℝ} {T : Ω} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p]

/-- **(W2), the values.** The Hasse derivative of order `n` of `h ^ p` at `r` is `0` if `p ∤ n`, and it is `h^[n/p](r) ^ p` if `p ∣ n`. -/
theorem eval_hasseDeriv_pow_char (h : Polynomial Ω) (n : ℕ) (r : Ω) :
    (hasseDeriv n (h ^ p)).eval r = if p ∣ n then (hasseDeriv (n / p) h).eval r ^ p else 0 := by
  have := eval_hasseDeriv_expand_map_iterateFrobenius (p := p) h 1 n r
  rwa [expand_map_iterateFrobenius, pow_one] at this

/-- **(W2), the weights off `pℕ`.** `w_i(h ^ p) = ⊤` if `p ∤ i`. -/
theorem weight_pow_char_of_not_dvd (h : Polynomial Ω) {i : ℕ} (hi : ¬ p ∣ i) :
    weight ν Λ T (h ^ p) i = ⊤ := by
  rw [weight, eval_hasseDeriv_pow_char, ite_eq_right hi, AddValuation.map_zero, WithTop.top_add]

/-- **(W2), the weights on `pℕ`.** `w_{pj}(h ^ p) = p w_j(h)`. -/
theorem weight_pow_char_mul (h : Polynomial Ω) (j : ℕ) :
    weight ν Λ T (h ^ p) (p * j) = p • weight ν Λ T h j := by
  rw [weight, weight, eval_hasseDeriv_pow_char, ite_eq_left (dvd_mul_right p j),
    Nat.mul_div_cancel_left j hp.out.pos, AddValuation.map_pow,
    show (((p * j : ℕ) : ℝ) * Λ) = (p : ℝ) * ((j : ℝ) * Λ) by push_cast; ring, coe_mul_eq_nsmul,
    smul_add]

/-- **The `p`-th power values.** `IsNsmulValue ν p L γ` says that `γ = p ν(y)` for some `y ∈ L`. In the notation of the research note, `γ ∈ pΓ`, where `Γ` is the value group of `L`. -/
def IsNsmulValue (ν : AddValuation Ω (WithTop ℝ)) (p : ℕ) (L : Subfield Ω) (γ : WithTop ℝ) :
    Prop :=
  ∃ y ∈ L, p • ν y = γ

omit [CharP Ω p] in
theorem ne_zero_of_not_isNsmulValue {L : Subfield Ω} {κ : Ω} (hκ : ¬ IsNsmulValue ν p L (ν κ)) :
    κ ≠ 0 := by
  rintro rfl
  exact hκ ⟨0, zero_mem L, by rw [AddValuation.map_zero, nsmul_top_eq hp.out.ne_zero]⟩

omit [CharP Ω p] in
/-- **The coset rule** (proof of Theorem P2.4 of the research note). Let `a, b ∈ L`, and let `ν(κ)` not lie in `pΓ_L`. Then `b ^ p` and `κ a ^ p` do not cancel: `ν(b ^ p + κ a ^ p) = min(p ν(b), ν(κ) + p ν(a))`. -/
theorem valuation_pow_add_mul_pow {L : Subfield Ω} {κ a b : Ω}
    (hκ : ¬ IsNsmulValue ν p L (ν κ)) (ha : a ∈ L) (hb : b ∈ L) :
    ν (b ^ p + κ * a ^ p) = min (p • ν b) (ν κ + p • ν a) := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_pow hp.out.ne_zero, mul_zero, add_zero, AddValuation.map_zero,
      nsmul_top_eq hp.out.ne_zero, WithTop.add_top, min_top_right, AddValuation.map_pow]
  rw [← AddValuation.map_pow, ← AddValuation.map_pow, ← AddValuation.map_mul]
  apply AddValuation.map_add_of_distinct_val
  intro heq
  have hpa : p • ν a ≠ ⊤ := by
    rw [← AddValuation.map_pow]
    exact (AddValuation.ne_top_iff ν).2 (pow_ne_zero _ ha0)
  apply hκ
  refine ⟨b / a, div_mem hb ha, add_right_cancel_of_ne_top hpa ?_⟩
  calc p • ν (b / a) + p • ν a = p • ν b := by
        rw [← smul_add, ← AddValuation.map_mul, div_mul_cancel₀ b ha0]
    _ = ν κ + p • ν a := by
        rw [← AddValuation.map_pow, ← AddValuation.map_pow, ← AddValuation.map_mul]
        exact heq

/-- **The coset rule for weights.** Let `T ∈ L`, let `h` and `w` have coefficients in `L`, and let `ν(κ) ∉ pΓ_L`. Then `w_{pj}(h ^ p + κ w ^ p) = min(p w_j(h), ν(κ) + p w_j(w))`. -/
theorem weight_pow_add_C_mul_pow {L : Subfield Ω} {κ : Ω} {h w : Polynomial Ω}
    (hκ : ¬ IsNsmulValue ν p L (ν κ)) (hT : T ∈ L) (hh : h ∈ coeffs L) (hw : w ∈ coeffs L)
    (j : ℕ) :
    weight ν Λ T (h ^ p + C κ * w ^ p) (p * j) =
      min (p • weight ν Λ T h j) (ν κ + p • weight ν Λ T w j) := by
  have key := valuation_pow_add_mul_pow hκ
    (eval_mem_of_mem_coeffs (hasseDeriv_mem_coeffs hw j) hT)
    (eval_mem_of_mem_coeffs (hasseDeriv_mem_coeffs hh j) hT)
  have e : (hasseDeriv (p * j) (h ^ p + C κ * w ^ p)).eval T =
      ((hasseDeriv j h).eval T) ^ p + κ * ((hasseDeriv j w).eval T) ^ p := by
    rw [(hasseDeriv (p * j)).map_add, C_mul', (hasseDeriv (p * j)).map_smul, eval_add, eval_smul,
      smul_eq_mul, eval_hasseDeriv_pow_char, eval_hasseDeriv_pow_char,
      ite_eq_left (dvd_mul_right p j), ite_eq_left (dvd_mul_right p j),
      Nat.mul_div_cancel_left j hp.out.pos]
  rw [weight, weight, weight, e, key,
    show (((p * j : ℕ) : ℝ) * Λ) = (p : ℝ) * ((j : ℝ) * Λ) by push_cast; ring, coe_mul_eq_nsmul,
    ← min_add_add_right_eq, smul_add, smul_add, add_assoc]

omit [CharP Ω p] in
/-- **(W3).** If `ν(u) > 0`, then `ν(u ^ p - u) = ν(u)`. -/
theorem valuation_artinSchreier_of_pos {u : Ω} (hu : 0 < ν u) : ν (u ^ p - u) = ν u := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [zero_pow hp.out.ne_zero, sub_zero]
  have hlt : ν (-u) < ν (u ^ p) := by
    rw [AddValuation.map_neg, AddValuation.map_pow]
    exact lt_nsmul_self_of_pos hu ((AddValuation.ne_top_iff ν).2 hu0) hp.out.one_lt
  rw [sub_eq_neg_add, AddValuation.map_add_eq_of_lt_left ν hlt, AddValuation.map_neg]

end Powers

/-! ### Theorem P2.4: the cores -/

section CoreP24

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {Λ : ℝ} {T : Ω} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p]

omit [CharP Ω p] hp in
/-- The terms `-h + F` at an index `i ≥ 1` have a weight `≥ min(μ_h, 0)` if all the weights of `F` are positive. -/
theorem min_le_weight_neg_add {h F : Polynomial Ω} (hF : ∀ i, 1 ≤ i → 0 < weight ν Λ T F i)
    {i : ℕ} (hi : 1 ≤ i) : min (minWeight ν Λ T h) 0 ≤ weight ν Λ T (-h + F) i :=
  calc min (minWeight ν Λ T h) 0 ≤ min (weight ν Λ T h i) (weight ν Λ T F i) :=
        min_le_min (minWeight_le hi) (hF i hi).le
    _ = min (weight ν Λ T (-h) i) (weight ν Λ T F i) := by rw [weight_neg]
    _ ≤ weight ν Λ T (-h + F) i := weight_add _ _ _

/-- The weight of `h ^ p + κ w ^ p` at an index prime to `p` is `⊤`. -/
theorem weight_pow_add_C_mul_pow_of_not_dvd {κ : Ω} {h w : Polynomial Ω} {i : ℕ} (hi : ¬ p ∣ i) :
    weight ν Λ T (h ^ p + C κ * w ^ p) i = ⊤ := by
  apply top_le_iff.1
  have := weight_add (ν := ν) (Λ := Λ) (T := T) (h ^ p) (C κ * w ^ p) i
  rwa [weight_pow_char_of_not_dvd h hi, weight_C_mul, weight_pow_char_of_not_dvd w hi,
    WithTop.add_top, min_self] at this

omit [CharP Ω p] in
theorem lt_min_of_lt_nsmul {x μ : WithTop ℝ} (hx : x < 0) (hxμ : x < p • μ) : x < min μ 0 := by
  refine lt_min ?_ hx
  by_cases hn : μ ≤ 0
  · exact hxμ.trans_le (nsmul_le_self_of_nonpos hn hp.out.one_lt.le)
  · exact hx.trans (not_le.1 hn)

/-- **Theorem P2.4, part 1, the core** (Theorem 9.28.23 of the handbook, the first family). Let `T ∈ L`, let `h, w` have coefficients in `L`, let `ν(κ) ∉ pΓ_L`, and let `μ₀ = ν(κ) + p μ_w < 0`. Let `F` have only positive weights, and let `f = D + κ w ^ p + ℘(h) + F`. Then `f` is not constant, `μ_f ≤ μ₀`, and `1 ∉ M(f)`. By Lemma P2.3 each representative of `g = D + κ w(t₂) ^ p` has this form. -/
theorem nonconst_minWeight_le_not_mem_dominantSet_one {L : Subfield Ω} {κ D : Ω}
    {h w F f : Polynomial Ω} (hT : T ∈ L) (hh : h ∈ coeffs L) (hw : w ∈ coeffs L)
    (hκ : ¬ IsNsmulValue ν p L (ν κ)) (hμ₀ : ν κ + p • minWeight ν Λ T w < 0)
    (hF : ∀ i, 1 ≤ i → 0 < weight ν Λ T F i) (hf : f = C D + C κ * w ^ p + (h ^ p - h) + F) :
    0 < f.natDegree ∧ minWeight ν Λ T f ≤ ν κ + p • minWeight ν Λ T w ∧
      1 ∉ dominantSet ν Λ T f := by
  have hp1 : 1 < p := hp.out.one_lt
  set P := h ^ p + C κ * w ^ p with hP
  set Q := -h + F with hQ
  have hwf : ∀ i, 1 ≤ i → weight ν Λ T f i = weight ν Λ T (P + Q) i := fun i hi => by
    rw [show f = C D + (P + Q) by rw [hf, hP, hQ]; ring, weight_C_add _ _ hi]
  have hQi : ∀ i, 1 ≤ i → min (minWeight ν Λ T h) 0 ≤ weight ν Λ T Q i :=
    fun i hi => min_le_weight_neg_add hF hi
  have hP1 : weight ν Λ T P 1 = ⊤ :=
    weight_pow_add_C_mul_pow_of_not_dvd (fun hd => hp1.ne' (Nat.dvd_one.1 hd))
  have hPj : ∀ j, weight ν Λ T P (p * j) =
      min (p • weight ν Λ T h j) (ν κ + p • weight ν Λ T w j) :=
    weight_pow_add_C_mul_pow hκ hT hh hw
  have hμw : minWeight ν Λ T w ≠ ⊤ := by
    intro htop
    rw [htop, nsmul_top_eq hp.out.ne_zero, WithTop.add_top] at hμ₀
    exact not_top_lt hμ₀
  obtain ⟨j₁, hj₁, hwj₁⟩ := exists_weight_eq_minWeight hμw
  have hpj₁ : 1 ≤ p * j₁ := Nat.mul_pos hp.out.pos hj₁
  -- Case A and the second half of Case B: the index `p j₁` has the weight `μ₀`.
  have claimA : ν κ + p • minWeight ν Λ T w < p • minWeight ν Λ T h →
      weight ν Λ T f (p * j₁) = ν κ + p • minWeight ν Λ T w := by
    intro hlt
    have h1 : weight ν Λ T P (p * j₁) = ν κ + p • minWeight ν Λ T w := by
      rw [hPj, hwj₁]
      exact min_eq_right (hlt.trans_le (nsmul_le_nsmul_of_le (minWeight_le hj₁) p)).le
    have h2 : weight ν Λ T P (p * j₁) < weight ν Λ T Q (p * j₁) := by
      rw [h1]
      exact (lt_min_of_lt_nsmul hμ₀ hlt).trans_le (hQi _ hpj₁)
    rw [hwf _ hpj₁, weight_add_eq_left h2, h1]
  -- Case B: the index `p j₀` has a weight `≤ p μ_h`.
  have claimB : minWeight ν Λ T h < 0 →
      ∃ i, 1 ≤ i ∧ weight ν Λ T f i ≤ p • minWeight ν Λ T h := by
    intro hneg
    obtain ⟨j₀, hj₀, hhj₀⟩ := exists_weight_eq_minWeight hneg.ne_top
    have hpj₀ : 1 ≤ p * j₀ := Nat.mul_pos hp.out.pos hj₀
    have h1 : weight ν Λ T P (p * j₀) ≤ p • minWeight ν Λ T h := by
      rw [hPj, hhj₀]
      exact min_le_left _ _
    have h2 : p • minWeight ν Λ T h < weight ν Λ T Q (p * j₀) :=
      (nsmul_lt_self_of_neg hneg hp1).trans_le ((min_eq_left hneg.le).ge.trans (hQi _ hpj₀))
    refine ⟨p * j₀, hpj₀, ?_⟩
    rw [hwf _ hpj₀, weight_add_eq_left (h1.trans_lt h2)]
    exact h1
  have hmin : minWeight ν Λ T f ≤ ν κ + p • minWeight ν Λ T w := by
    by_cases hlt : ν κ + p • minWeight ν Λ T w < p • minWeight ν Λ T h
    · exact (minWeight_le hpj₁).trans (claimA hlt).le
    · have hle := not_lt.1 hlt
      have hneg : minWeight ν Λ T h < 0 := by
        by_contra hn
        exact absurd ((nsmul_nonneg_of_nonneg (not_lt.1 hn) p).trans hle) (not_le.2 hμ₀)
      obtain ⟨i, hi, hwi⟩ := claimB hneg
      exact (minWeight_le hi).trans (hwi.trans hle)
  refine ⟨natDegree_pos_of_minWeight_ne_top (hmin.trans_lt hμ₀).ne_top, hmin, ?_⟩
  rintro ⟨-, -, heq⟩
  have hQ1 : weight ν Λ T Q 1 ≤ weight ν Λ T f 1 := by
    rw [hwf 1 le_rfl]
    have := weight_add (ν := ν) (Λ := Λ) (T := T) P Q 1
    rwa [hP1, min_top_left] at this
  have hlt1 : minWeight ν Λ T f < weight ν Λ T Q 1 := by
    by_cases hn : 0 ≤ minWeight ν Λ T h
    · exact (hmin.trans_lt hμ₀).trans_le ((min_eq_right hn).ge.trans (hQi 1 le_rfl))
    · have hneg := not_le.1 hn
      obtain ⟨i, hi, hwi⟩ := claimB hneg
      exact ((minWeight_le hi).trans hwi).trans_lt ((nsmul_lt_self_of_neg hneg hp1).trans_le
        ((min_eq_left hneg.le).ge.trans (hQi 1 le_rfl)))
  exact absurd heq (hlt1.trans_le hQ1).ne'

/-- **Theorem P2.4, part 1, the maximizer** (Theorem 9.28.23 of the handbook). The polynomial `f₀ = D + κ w ^ p` has `μ_{f₀} = μ₀ = ν(κ) + p μ_w` and `M(f₀) = p M(w)`. So `1 ∉ M(f₀)`. -/
theorem minWeight_dominantSet_C_add_C_mul_pow {L : Subfield Ω} {κ D : Ω} {w : Polynomial Ω}
    (hκ : ¬ IsNsmulValue ν p L (ν κ)) (hμ₀ : ν κ + p • minWeight ν Λ T w < 0) :
    minWeight ν Λ T (C D + C κ * w ^ p) = ν κ + p • minWeight ν Λ T w ∧
      dominantSet ν Λ T (C D + C κ * w ^ p) = {i | ∃ j ∈ dominantSet ν Λ T w, i = p * j} := by
  have hκt : ν κ ≠ ⊤ := (AddValuation.ne_top_iff ν).2 (ne_zero_of_not_isNsmulValue hκ)
  have hwt : ∀ i, 1 ≤ i → weight ν Λ T (C D + C κ * w ^ p) i = ν κ + weight ν Λ T (w ^ p) i :=
    fun i hi => by rw [weight_C_add _ _ hi, weight_C_mul]
  have hdiv : ∀ j, 1 ≤ j →
      weight ν Λ T (C D + C κ * w ^ p) (p * j) = ν κ + p • weight ν Λ T w j :=
    fun j hj => by rw [hwt _ (Nat.mul_pos hp.out.pos hj), weight_pow_char_mul]
  have hndiv : ∀ i, ¬ p ∣ i → 1 ≤ i → weight ν Λ T (C D + C κ * w ^ p) i = ⊤ :=
    fun i hn hi => by rw [hwt _ hi, weight_pow_char_of_not_dvd _ hn, WithTop.add_top]
  have hμw : minWeight ν Λ T w ≠ ⊤ := by
    intro htop
    rw [htop, nsmul_top_eq hp.out.ne_zero, WithTop.add_top] at hμ₀
    exact not_top_lt hμ₀
  obtain ⟨j₁, hj₁, hwj₁⟩ := exists_weight_eq_minWeight hμw
  have hj : ∀ j, 1 ≤ p * j → 1 ≤ j := fun j h => Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  have hge : ∀ i, 1 ≤ i →
      ν κ + p • minWeight ν Λ T w ≤ weight ν Λ T (C D + C κ * w ^ p) i := by
    intro i hi
    by_cases hd : p ∣ i
    · obtain ⟨j, rfl⟩ := hd
      rw [hdiv j (hj j hi)]
      exact add_le_add le_rfl (nsmul_le_nsmul_of_le (minWeight_le (hj j hi)) p)
    · rw [hndiv i hd hi]
      exact le_top
  have hmin : minWeight ν Λ T (C D + C κ * w ^ p) = ν κ + p • minWeight ν Λ T w :=
    le_antisymm ((minWeight_le (Nat.mul_pos hp.out.pos hj₁)).trans_eq (by rw [hdiv j₁ hj₁, hwj₁]))
      (le_minWeight hge)
  refine ⟨hmin, ?_⟩
  ext i
  constructor
  · rintro ⟨hi, -, heq⟩
    by_cases hd : p ∣ i
    · obtain ⟨j, rfl⟩ := hd
      refine ⟨j, ⟨hj j hi, hμw, ?_⟩, rfl⟩
      rw [hdiv j (hj j hi), hmin] at heq
      exact nsmul_injective_of_ne_zero hp.out.ne_zero (add_left_cancel_of_ne_top hκt heq)
    · rw [hndiv i hd hi, hmin] at heq
      exact absurd heq.symm hμ₀.ne_top
  · rintro ⟨j, ⟨hj1, -, hwj⟩, rfl⟩
    refine ⟨Nat.mul_pos hp.out.pos hj1, by rw [hmin]; exact hμ₀.ne_top, ?_⟩
    rw [hdiv j hj1, hwj, hmin]

/-- **Theorem P2.4, part 2, the core** (Theorem 9.28.23 of the handbook, the second family). Let `T, b₁ ∈ L`, let `h` have coefficients in `L`, let `ν(κ) ∉ pΓ_L`, and let `ν(κ₁) + Λ = ν(κ) + pΛ = μ₀ < 0`. Let `F` have only positive weights, and let `f = D + κ₁ (S - b₁) + κ (S - b₁) ^ p + ℘(h) + F`. Then `f` is not constant, `μ_f ≤ μ₀`, and `M(f) ≠ {1}`. -/
theorem nonconst_minWeight_le_dominantSet_ne_one {L : Subfield Ω} {κ κ₁ D b₁ : Ω}
    {h F f : Polynomial Ω} (hT : T ∈ L) (hb₁ : b₁ ∈ L) (hh : h ∈ coeffs L)
    (hκ : ¬ IsNsmulValue ν p L (ν κ))
    (hκ₁ : ν κ₁ + (Λ : WithTop ℝ) = ν κ + p • (Λ : WithTop ℝ))
    (hμ₀ : ν κ + p • (Λ : WithTop ℝ) < 0) (hF : ∀ i, 1 ≤ i → 0 < weight ν Λ T F i)
    (hf : f = C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p) + (h ^ p - h) + F) :
    0 < f.natDegree ∧ minWeight ν Λ T f ≤ ν κ + p • (Λ : WithTop ℝ) ∧
      dominantSet ν Λ T f ≠ {1} := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp2 : 2 ≤ p := hp.out.two_le
  have hw : X - C b₁ ∈ coeffs L := sub_mem (X_mem_coeffs L) (C_mem_coeffs hb₁)
  set G := C κ₁ * (X - C b₁) with hG
  set P := h ^ p + C κ * (X - C b₁) ^ p with hP
  set Q := G + (-h + F) with hQ
  have hwf : ∀ i, 1 ≤ i → weight ν Λ T f i = weight ν Λ T (P + Q) i := fun i hi => by
    rw [show f = C D + (P + Q) by rw [hf, hP, hQ]; ring, weight_C_add _ _ hi]
  have hG1 : weight ν Λ T G 1 = ν κ + p • (Λ : WithTop ℝ) := by
    rw [hG, weight_C_mul, weight_X_sub_C_one, hκ₁]
  have hG2 : ∀ i, 2 ≤ i → weight ν Λ T G i = ⊤ := fun i hi => by
    rw [hG, weight_C_mul, weight_X_sub_C_of_two_le _ hi, WithTop.add_top]
  have hR : ∀ i, 1 ≤ i → min (minWeight ν Λ T h) 0 ≤ weight ν Λ T (-h + F) i :=
    fun i hi => min_le_weight_neg_add hF hi
  have hP1 : weight ν Λ T P 1 = ⊤ :=
    weight_pow_add_C_mul_pow_of_not_dvd (fun hd => hp1.ne' (Nat.dvd_one.1 hd))
  have hPj : ∀ j, weight ν Λ T P (p * j) =
      min (p • weight ν Λ T h j) (ν κ + p • weight ν Λ T (X - C b₁) j) :=
    weight_pow_add_C_mul_pow hκ hT hh hw
  have hPp : weight ν Λ T P p = min (p • weight ν Λ T h 1) (ν κ + p • (Λ : WithTop ℝ)) := by
    have := hPj 1
    rwa [mul_one, weight_X_sub_C_one] at this
  have hQ1le : weight ν Λ T Q 1 ≤ weight ν Λ T f 1 := by
    rw [hwf 1 le_rfl]
    have := weight_add (ν := ν) (Λ := Λ) (T := T) P Q 1
    rwa [hP1, min_top_left] at this
  have hQ2 : ∀ i, 2 ≤ i → weight ν Λ T (-h + F) i ≤ weight ν Λ T Q i := fun i hi => by
    have := weight_add (ν := ν) (Λ := Λ) (T := T) G (-h + F) i
    rwa [hG2 i hi, min_top_left] at this
  by_cases hcase : minWeight ν Λ T h ≤ ν κ + p • (Λ : WithTop ℝ)
  · -- Case B'
    have hneg : minWeight ν Λ T h < 0 := hcase.trans_lt hμ₀
    obtain ⟨j₀, hj₀, hhj₀⟩ := exists_weight_eq_minWeight hneg.ne_top
    have hpj₀ : 2 ≤ p * j₀ := hp2.trans (Nat.le_mul_of_pos_right p hj₀)
    have h1 : weight ν Λ T P (p * j₀) ≤ p • minWeight ν Λ T h := by
      rw [hPj, hhj₀]
      exact min_le_left _ _
    have h2 : p • minWeight ν Λ T h < weight ν Λ T Q (p * j₀) :=
      (nsmul_lt_self_of_neg hneg hp1).trans_le ((min_eq_left hneg.le).ge.trans
        ((hR _ (by omega)).trans (hQ2 _ hpj₀)))
    have hfj₀ : weight ν Λ T f (p * j₀) ≤ p • minWeight ν Λ T h := by
      rw [hwf _ (by omega), weight_add_eq_left (h1.trans_lt h2)]
      exact h1
    have hmin : minWeight ν Λ T f ≤ p • minWeight ν Λ T h :=
      (minWeight_le (by omega)).trans hfj₀
    have hQ1 : minWeight ν Λ T h ≤ weight ν Λ T Q 1 := by
      have := weight_add (ν := ν) (Λ := Λ) (T := T) G (-h + F) 1
      rw [hG1] at this
      exact (le_min hcase ((min_eq_left hneg.le).ge.trans (hR 1 le_rfl))).trans this
    have hmin' : minWeight ν Λ T f ≤ ν κ + p • (Λ : WithTop ℝ) :=
      hmin.trans ((nsmul_le_self_of_nonpos hneg.le hp1.le).trans hcase)
    refine ⟨natDegree_pos_of_minWeight_ne_top (hmin'.trans_lt hμ₀).ne_top, hmin', ?_⟩
    intro hM
    have h1M : (1 : ℕ) ∈ dominantSet ν Λ T f := by rw [hM]; rfl
    obtain ⟨-, -, heq⟩ := h1M
    exact absurd heq
      ((hmin.trans_lt (nsmul_lt_self_of_neg hneg hp1)).trans_le (hQ1.trans hQ1le)).ne'
  · -- Case A'
    have hlt : ν κ + p • (Λ : WithTop ℝ) < minWeight ν Λ T h := not_le.1 hcase
    have hRgt : ∀ i, 1 ≤ i → ν κ + p • (Λ : WithTop ℝ) < weight ν Λ T (-h + F) i :=
      fun i hi => (lt_min hlt hμ₀).trans_le (hR i hi)
    have hQ1 : weight ν Λ T Q 1 = ν κ + p • (Λ : WithTop ℝ) := by
      rw [hQ, weight_add_eq_left (by rw [hG1]; exact hRgt 1 le_rfl), hG1]
    have hf1 : weight ν Λ T f 1 = ν κ + p • (Λ : WithTop ℝ) := by
      rw [hwf 1 le_rfl, weight_add_eq_right (by rw [hP1, hQ1]; exact hμ₀.trans_le le_top), hQ1]
    have hmin : minWeight ν Λ T f ≤ ν κ + p • (Λ : WithTop ℝ) := (minWeight_le le_rfl).trans hf1.le
    refine ⟨natDegree_pos_of_minWeight_ne_top (hmin.trans_lt hμ₀).ne_top, hmin, ?_⟩
    intro hM
    have h1M : (1 : ℕ) ∈ dominantSet ν Λ T f := by rw [hM]; rfl
    obtain ⟨-, hne, heq⟩ := h1M
    rw [hf1] at heq
    have hQp : ν κ + p • (Λ : WithTop ℝ) < weight ν Λ T Q p :=
      (hRgt p hp1.le).trans_le (hQ2 p hp2)
    have hPp' : weight ν Λ T P p ≤ ν κ + p • (Λ : WithTop ℝ) := by
      rw [hPp]
      exact min_le_right _ _
    have hfp : weight ν Λ T f p = weight ν Λ T P p := by
      rw [hwf p hp1.le, weight_add_eq_left (hPp'.trans_lt hQp)]
    have hpM : p ∈ dominantSet ν Λ T f :=
      ⟨hp1.le, hne, le_antisymm (by rw [hfp]; exact hPp'.trans heq.le) (minWeight_le hp1.le)⟩
    rw [hM] at hpM
    exact hp1.ne' (Set.mem_singleton_iff.1 hpM)

omit [CharP Ω p] in
theorem natDegree_C_mul_X_sub_C_lt (κ₁ b₁ : Ω) {i : ℕ} (hi : 2 ≤ i) :
    (C κ₁ * (X - C b₁)).natDegree < i :=
  (natDegree_C_mul_le κ₁ _).trans_lt (by rw [natDegree_X_sub_C]; omega)

/-- **Theorem P2.4, part 2, the maximizer** (Theorem 9.28.23 of the handbook). The polynomial `f₀ = D + κ₁ (S - b₁) + κ (S - b₁) ^ p` has `μ_{f₀} = μ₀`, `M(f₀) = {1, p}`, and `f₀^[p](T) = κ`, so `β_p(f₀) = ν(κ) ∉ pΓ`. -/
theorem minWeight_dominantSet_secondFamily {κ κ₁ D b₁ : Ω}
    (hκ₁ : ν κ₁ + (Λ : WithTop ℝ) = ν κ + p • (Λ : WithTop ℝ))
    (hμ₀ : ν κ + p • (Λ : WithTop ℝ) < 0) :
    minWeight ν Λ T (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p)) =
        ν κ + p • (Λ : WithTop ℝ) ∧
      dominantSet ν Λ T (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p)) = {1, p} ∧
      (hasseDeriv p (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p))).eval T = κ := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp2 : 2 ≤ p := hp.out.two_le
  set G := C κ₁ * (X - C b₁) with hG
  set E := C κ * (X - C b₁) ^ p with hE
  set f₀ := C D + (G + E) with hf₀
  have hwt : ∀ i, 1 ≤ i → weight ν Λ T f₀ i = weight ν Λ T (G + E) i :=
    fun i hi => weight_C_add _ _ hi
  have hG1 : weight ν Λ T G 1 = ν κ + p • (Λ : WithTop ℝ) := by
    rw [hG, weight_C_mul, weight_X_sub_C_one, hκ₁]
  have hG2 : ∀ i, 2 ≤ i → weight ν Λ T G i = ⊤ := fun i hi => by
    rw [hG, weight_C_mul, weight_X_sub_C_of_two_le _ hi, WithTop.add_top]
  have hEp : weight ν Λ T E p = ν κ + p • (Λ : WithTop ℝ) := by
    have := weight_pow_char_mul (ν := ν) (Λ := Λ) (T := T) (p := p) (X - C b₁) 1
    rw [mul_one, weight_X_sub_C_one] at this
    rw [hE, weight_C_mul, this]
  have hEne : ∀ i, 1 ≤ i → i ≠ p → weight ν Λ T E i = ⊤ := by
    intro i hi hip
    rw [hE, weight_C_mul]
    by_cases hd : p ∣ i
    · obtain ⟨j, rfl⟩ := hd
      have hj2 : 2 ≤ j := by
        rcases Nat.lt_or_ge j 2 with h | h
        · interval_cases j
          · simp at hi
          · simp at hip
        · exact h
      rw [weight_pow_char_mul, weight_X_sub_C_of_two_le _ hj2, nsmul_top_eq hp.out.ne_zero,
        WithTop.add_top]
    · rw [weight_pow_char_of_not_dvd _ hd, WithTop.add_top]
  have hμt : ν κ + p • (Λ : WithTop ℝ) < ⊤ := hμ₀.trans_le le_top
  have h1 : weight ν Λ T f₀ 1 = ν κ + p • (Λ : WithTop ℝ) := by
    have hlt : weight ν Λ T G 1 < weight ν Λ T E 1 := by
      rw [hG1, hEne 1 le_rfl hp1.ne]
      exact hμt
    rw [hwt 1 le_rfl, weight_add_eq_left hlt, hG1]
  have hpw : weight ν Λ T f₀ p = ν κ + p • (Λ : WithTop ℝ) := by
    have hlt : weight ν Λ T E p < weight ν Λ T G p := by
      rw [hEp, hG2 p hp2]
      exact hμt
    rw [hwt p hp1.le, weight_add_eq_right hlt, hEp]
  have hother : ∀ i, 1 ≤ i → i ≠ 1 → i ≠ p → weight ν Λ T f₀ i = ⊤ := by
    intro i hi hi1 hip
    apply top_le_iff.1
    have := weight_add (ν := ν) (Λ := Λ) (T := T) G E i
    rw [hG2 i (by omega), hEne i hi hip, min_self] at this
    rwa [hwt i hi]
  have hmin : minWeight ν Λ T f₀ = ν κ + p • (Λ : WithTop ℝ) := by
    refine le_antisymm ((minWeight_le le_rfl).trans h1.le) (le_minWeight fun i hi => ?_)
    by_cases hi1 : i = 1
    · rw [hi1, h1]
    by_cases hip : i = p
    · rw [hip, hpw]
    rw [hother i hi hi1 hip]
    exact le_top
  refine ⟨hmin, ?_, ?_⟩
  · ext i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hi, -, heq⟩
      by_contra hne
      rw [not_or] at hne
      rw [hother i hi hne.1 hne.2, hmin] at heq
      exact hμ₀.ne_top heq.symm
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, by rw [hmin]; exact hμ₀.ne_top, by rw [h1, hmin]⟩
      · exact ⟨hp1.le, by rw [hmin]; exact hμ₀.ne_top, by rw [hpw, hmin]⟩
  · rw [hf₀, (hasseDeriv p).map_add, (hasseDeriv p).map_add, hasseDeriv_C (r := D) (hk := hp.out.pos),
      hasseDeriv_eq_zero_of_lt_natDegree G p (natDegree_C_mul_X_sub_C_lt κ₁ b₁ hp2), zero_add,
      zero_add, hE, C_mul', (hasseDeriv p).map_smul, eval_smul, smul_eq_mul,
      eval_hasseDeriv_pow_char, ite_eq_left (dvd_refl p), Nat.div_self hp.out.pos, hasseDeriv_one',
      derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, one_pow, mul_one]

end CoreP24

/-! ### The representatives: Lemma P2.3, Theorem P2.4 and Proposition P2.13 -/

section Representatives

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {Λ : ℝ} {T : Ω} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {N₁ N₂ : Subfield Ω}

/-- **The set `R`** of the representatives of `g` (Section 0 of the research note): the polynomials `f` with coefficients in `N₁` and `f(t₂) ∈ g + ℘(N₂)`. Here `T` plays the role of `t₂`. -/
def IsRep (p : ℕ) (N₁ N₂ : Subfield Ω) (T g : Ω) (f : Polynomial Ω) : Prop :=
  f ∈ coeffs N₁ ∧ ∃ c ∈ N₂, f.eval T = g + (c ^ p - c)

/-- **Alt1, the representative of the first kind** (Section 0 of the research note): `R` contains a constant. -/
def Alt1 (p : ℕ) (N₁ N₂ : Subfield Ω) (T g : Ω) : Prop :=
  ∃ f, IsRep p N₁ N₂ T g f ∧ f.natDegree = 0

/-- **Alt2, the representative of the second kind** (Section 0 of the research note): `R` contains a nonconstant `f₁` with `M(f₁) = {1}`. This is the hypothesis of Proposition 9.6.10, part 2, of the handbook. -/
def Alt2 (ν : AddValuation Ω (WithTop ℝ)) (Λ : ℝ) (p : ℕ) (N₁ N₂ : Subfield Ω) (T g : Ω) :
    Prop :=
  ∃ f, IsRep p N₁ N₂ T g f ∧ 0 < f.natDegree ∧ dominantSet ν Λ T f = {1}

omit hp [CharP Ω p] in
/-- If no representative is constant and no representative has `M(f) = {1}`, then neither Alt1 nor Alt2 holds. -/
theorem not_alt1_and_not_alt2 {g : Ω}
    (h : ∀ f, IsRep p N₁ N₂ T g f → 0 < f.natDegree ∧ dominantSet ν Λ T f ≠ {1}) :
    ¬ Alt1 p N₁ N₂ T g ∧ ¬ Alt2 ν Λ p N₁ N₂ T g :=
  ⟨fun ⟨f, hf, h0⟩ => (h f hf).1.ne' h0, fun ⟨f, hf, _, hM⟩ => (h f hf).2 hM⟩

omit [CharP Ω p] in
theorem isRep_C_add {D : Ω} {e : Polynomial Ω} (hD : D ∈ N₁) (he : e ∈ coeffs N₁) :
    IsRep p N₁ N₂ T (D + e.eval T) (C D + e) :=
  ⟨add_mem (C_mem_coeffs hD) he, 0, zero_mem _, by
    rw [eval_add, eval_C, zero_pow hp.out.ne_zero, sub_zero, add_zero]⟩

/-- **Lemma P2.3 (the shape of all representatives).** Let `g = D + e(t₂)` with `D ∈ N₁` and `e ∈ N₁[S]`, and let `f ∈ R`. Then `f = D + e + ℘(h) + F₊` with `h, F₊ ∈ N₁[S]`, and every weight of `F₊` is positive. The hypothesis `hdens` is Lemma 9.6.9 of the handbook (each `c ∈ N₂` is close to some `h(t₂)`), and `hW1` is one half of (W1): `ν(F(t₂) - c) ≤ μ_F` for each nonconstant `F ∈ N₁[S]` and each `c ∈ N₁`. -/
theorem exists_eq_add_artinSchreier_add
    (hdens : ∀ c ∈ N₂, ∃ h ∈ coeffs N₁, 0 < ν (c - h.eval T))
    (hW1 : ∀ F ∈ coeffs N₁, 0 < F.natDegree → ∀ c ∈ N₁, ν (F.eval T - c) ≤ minWeight ν Λ T F)
    {D : Ω} {e f : Polynomial Ω} (hD : D ∈ N₁) (he : e ∈ coeffs N₁)
    (hf : IsRep p N₁ N₂ T (D + e.eval T) f) :
    ∃ h ∈ coeffs N₁, ∃ F ∈ coeffs N₁, f = C D + e + (h ^ p - h) + F ∧
      ∀ i, 1 ≤ i → 0 < weight ν Λ T F i := by
  obtain ⟨hfN, c, hc, hfc⟩ := hf
  obtain ⟨h, hh, hch⟩ := hdens c hc
  set F := f - (C D + e + (h ^ p - h)) with hF
  have hFN : F ∈ coeffs N₁ :=
    sub_mem hfN (add_mem (add_mem (C_mem_coeffs hD) he) (sub_mem (pow_mem hh p) hh))
  have hFT : F.eval T = (c - h.eval T) ^ p - (c - h.eval T) := by
    rw [hF, eval_sub, hfc, eval_add, eval_add, eval_C, eval_sub, eval_pow, sub_pow_char]
    ring
  have hFv : 0 < ν (F.eval T) := by
    rw [hFT, valuation_artinSchreier_of_pos (p := p) hch]
    exact hch
  refine ⟨h, hh, F, hFN, by rw [hF]; ring, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · rw [weight_eq_top_of_natDegree_lt (by omega)]
    exact WithTop.coe_lt_top 0
  · have := hW1 F hFN hpos 0 (zero_mem _)
    rw [sub_zero] at this
    exact (hFv.trans_le this).trans_le (minWeight_le hi)

/-- **Theorem P2.4, part 1 (no representative of the second kind)** (Theorem 9.28.23 of the handbook). Let `D, κ ∈ N₁` with `ν(κ) ∉ pΓ_{N₂}`, let `w ∈ N₁[S]`, and let `μ₀ = ν(κ) + p μ_w < 0`. Let `g = D + κ w(t₂) ^ p`. Then:
* every `f ∈ R` is nonconstant, has `μ_f ≤ μ₀`, and has `1 ∉ M(f)`;
* `f₀ = D + κ w ^ p` lies in `R`, and `μ* = μ₀` is attained by `f₀`;
* `M(f₀) = p M(w)`, so the maximizer `f₀` has `1 ∉ M(f₀)`, and (P1) fails;
* neither Alt1 nor Alt2 holds for `g`.

No parity condition is assumed, and `g` need not be a defect step. The hypotheses `hdens` and `hW1` are those of Lemma P2.3. -/
theorem no_rep_second_kind_one (hN : N₁ ≤ N₂) (hT : T ∈ N₂)
    (hdens : ∀ c ∈ N₂, ∃ h ∈ coeffs N₁, 0 < ν (c - h.eval T))
    (hW1 : ∀ F ∈ coeffs N₁, 0 < F.natDegree → ∀ c ∈ N₁, ν (F.eval T - c) ≤ minWeight ν Λ T F)
    {κ D : Ω} {w : Polynomial Ω} (hD : D ∈ N₁) (hκN : κ ∈ N₁) (hw : w ∈ coeffs N₁)
    (hκ : ¬ IsNsmulValue ν p N₂ (ν κ)) (hμ₀ : ν κ + p • minWeight ν Λ T w < 0) :
    (∀ f, IsRep p N₁ N₂ T (D + κ * w.eval T ^ p) f →
      0 < f.natDegree ∧ minWeight ν Λ T f ≤ ν κ + p • minWeight ν Λ T w ∧
        1 ∉ dominantSet ν Λ T f) ∧
    IsRep p N₁ N₂ T (D + κ * w.eval T ^ p) (C D + C κ * w ^ p) ∧
    IsGreatest (minWeight ν Λ T '' {f | IsRep p N₁ N₂ T (D + κ * w.eval T ^ p) f})
      (ν κ + p • minWeight ν Λ T w) ∧
    dominantSet ν Λ T (C D + C κ * w ^ p) = {i | ∃ j ∈ dominantSet ν Λ T w, i = p * j} ∧
    ¬ Alt1 p N₁ N₂ T (D + κ * w.eval T ^ p) ∧ ¬ Alt2 ν Λ p N₁ N₂ T (D + κ * w.eval T ^ p) := by
  have he : C κ * w ^ p ∈ coeffs N₁ := mul_mem (C_mem_coeffs hκN) (pow_mem hw p)
  have hg : D + κ * w.eval T ^ p = D + (C κ * w ^ p).eval T := by
    rw [eval_mul, eval_C, eval_pow]
  have hall : ∀ f, IsRep p N₁ N₂ T (D + κ * w.eval T ^ p) f →
      0 < f.natDegree ∧ minWeight ν Λ T f ≤ ν κ + p • minWeight ν Λ T w ∧
        1 ∉ dominantSet ν Λ T f := by
    intro f hf
    rw [hg] at hf
    obtain ⟨h, hh, F, -, hfe, hF⟩ := exists_eq_add_artinSchreier_add hdens hW1 hD he hf
    exact nonconst_minWeight_le_not_mem_dominantSet_one hT (coeffs_mono hN hh)
      (coeffs_mono hN hw) hκ hμ₀ hF hfe
  have hrep : IsRep p N₁ N₂ T (D + κ * w.eval T ^ p) (C D + C κ * w ^ p) := by
    rw [hg]
    exact isRep_C_add hD he
  have hmax := minWeight_dominantSet_C_add_C_mul_pow (D := D) (T := T) (Λ := Λ) hκ hμ₀
  refine ⟨hall, hrep, ⟨⟨_, hrep, hmax.1⟩, ?_⟩, hmax.2, not_alt1_and_not_alt2 fun f hf => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hall f hf).2.1
  · refine ⟨(hall f hf).1, fun hM => (hall f hf).2.2 ?_⟩
    rw [hM]
    exact Set.mem_singleton 1

/-- **Theorem P2.4, part 2 (no representative of the second kind, the (P2) variant)** (Theorem 9.28.23 of the handbook). Let `D, κ, κ₁, b₁ ∈ N₁` with `ν(κ) ∉ pΓ_{N₂}` and `ν(κ₁) + λ₂ = ν(κ) + pλ₂ = μ₀ < 0`. Let `g = D + κ₁ (t₂ - b₁) + κ (t₂ - b₁) ^ p`. Then:
* every `f ∈ R` is nonconstant, has `μ_f ≤ μ₀`, and has `M(f) ≠ {1}`;
* `f₀ = D + κ₁ (S - b₁) + κ (S - b₁) ^ p` lies in `R`, and `μ* = μ₀` is attained by `f₀`;
* `M(f₀) = {1, p}` and `f₀^[p](t₂) = κ`, so `J(f₀) = p` and `β_p(f₀) = ν(κ) ∉ pΓ`, and (P2) fails;
* neither Alt1 nor Alt2 holds for `g`.

The hypotheses `hdens` and `hW1` are those of Lemma P2.3. -/
theorem no_rep_second_kind_two (hN : N₁ ≤ N₂) (hT : T ∈ N₂)
    (hdens : ∀ c ∈ N₂, ∃ h ∈ coeffs N₁, 0 < ν (c - h.eval T))
    (hW1 : ∀ F ∈ coeffs N₁, 0 < F.natDegree → ∀ c ∈ N₁, ν (F.eval T - c) ≤ minWeight ν Λ T F)
    {κ κ₁ D b₁ : Ω} (hD : D ∈ N₁) (hκN : κ ∈ N₁) (hκ₁N : κ₁ ∈ N₁) (hb₁ : b₁ ∈ N₁)
    (hκ : ¬ IsNsmulValue ν p N₂ (ν κ))
    (hκ₁ : ν κ₁ + (Λ : WithTop ℝ) = ν κ + p • (Λ : WithTop ℝ))
    (hμ₀ : ν κ + p • (Λ : WithTop ℝ) < 0) :
    (∀ f, IsRep p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p)) f →
      0 < f.natDegree ∧ minWeight ν Λ T f ≤ ν κ + p • (Λ : WithTop ℝ) ∧
        dominantSet ν Λ T f ≠ {1}) ∧
    IsRep p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p))
      (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p)) ∧
    IsGreatest (minWeight ν Λ T ''
        {f | IsRep p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p)) f})
      (ν κ + p • (Λ : WithTop ℝ)) ∧
    dominantSet ν Λ T (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p)) = {1, p} ∧
    (hasseDeriv p (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p))).eval T = κ ∧
    ¬ Alt1 p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p)) ∧
    ¬ Alt2 ν Λ p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p)) := by
  have hX : X - C b₁ ∈ coeffs N₁ := sub_mem (X_mem_coeffs N₁) (C_mem_coeffs hb₁)
  have he : C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p ∈ coeffs N₁ :=
    add_mem (mul_mem (C_mem_coeffs hκ₁N) hX) (mul_mem (C_mem_coeffs hκN) (pow_mem hX p))
  have hg : D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p) =
      D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p).eval T := by
    rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_sub, eval_X, eval_C]
  have hall : ∀ f, IsRep p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p)) f →
      0 < f.natDegree ∧ minWeight ν Λ T f ≤ ν κ + p • (Λ : WithTop ℝ) ∧
        dominantSet ν Λ T f ≠ {1} := by
    intro f hf
    rw [hg] at hf
    obtain ⟨h, hh, F, -, hfe, hF⟩ := exists_eq_add_artinSchreier_add hdens hW1 hD he hf
    exact nonconst_minWeight_le_dominantSet_ne_one hT (hN hb₁) (coeffs_mono hN hh) hκ hκ₁ hμ₀
      hF hfe
  have hrep : IsRep p N₁ N₂ T (D + (κ₁ * (T - b₁) + κ * (T - b₁) ^ p))
      (C D + (C κ₁ * (X - C b₁) + C κ * (X - C b₁) ^ p)) := by
    rw [hg]
    exact isRep_C_add hD he
  have hmax := minWeight_dominantSet_secondFamily (D := D) (T := T) (b₁ := b₁) hκ₁ hμ₀
  refine ⟨hall, hrep, ⟨⟨_, hrep, hmax.1⟩, ?_⟩, hmax.2.1, hmax.2.2,
    not_alt1_and_not_alt2 fun f hf => ⟨(hall f hf).1, (hall f hf).2.2⟩⟩
  rintro _ ⟨f, hf, rfl⟩
  exact (hall f hf).2.1

omit hp [CharP Ω p] in
/-- A constant representative has `μ_f = ⊤`. -/
theorem minWeight_eq_top_of_alt1 {g : Ω} (h : Alt1 p N₁ N₂ T g) :
    ∃ f, IsRep p N₁ N₂ T g f ∧ minWeight ν Λ T f = ⊤ :=
  let ⟨f, hf, h0⟩ := h
  ⟨f, hf, minWeight_eq_top_of_natDegree_eq_zero h0⟩

/-- **Proposition P2.13, the main step (`μ_f > 0` gives Alt1).** If some `f ∈ R` has `μ_f > 0`, then `R` contains a constant. The hypothesis `hW1` is the other half of (W1): `dist(F(t₂), N₁) ≥ μ_F` for each nonconstant `F ∈ N₁[S]`. The hypothesis `hHensel` is Lemma 4.2.19 of the handbook for `N₂`: each `x ∈ N₂` with `ν(x) > 0` lies in `℘(N₂)`. -/
theorem alt1_of_pos_minWeight (hN : N₁ ≤ N₂) (hT : T ∈ N₂)
    (hW1 : ∀ F ∈ coeffs N₁, 0 < F.natDegree → ∀ η < minWeight ν Λ T F,
      ∃ c ∈ N₁, η < ν (F.eval T - c))
    (hHensel : ∀ x ∈ N₂, 0 < ν x → ∃ d ∈ N₂, d ^ p - d = x) {g : Ω} {f : Polynomial Ω}
    (hf : IsRep p N₁ N₂ T g f) (hpos : 0 < minWeight ν Λ T f) : Alt1 p N₁ N₂ T g := by
  obtain ⟨hfN, c', hc', hfc⟩ := hf
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hdeg
  · exact ⟨f, ⟨hfN, c', hc', hfc⟩, h0⟩
  obtain ⟨c, hc, hcv⟩ := hW1 f hfN hdeg 0 hpos
  have hfT : f.eval T ∈ N₂ := eval_mem_of_mem_coeffs (coeffs_mono hN hfN) hT
  obtain ⟨d, hd, hdx⟩ := hHensel _ (sub_mem hfT (hN hc)) hcv
  refine ⟨C c, ⟨C_mem_coeffs hc, c' - d, sub_mem hc' hd, ?_⟩, natDegree_C c⟩
  rw [eval_C, sub_pow_char]
  linear_combination hfc + hdx

/-- **Proposition P2.13 (`μ*` above `0` means Alt1).** Alt1 holds if and only if some `f ∈ R` has `μ_f = ⊤`. Moreover either Alt1 holds, or every `f ∈ R` has `μ_f ≤ 0`, so `μ* ∈ [-∞, 0] ∪ {∞}`. The hypotheses are those of `alt1_of_pos_minWeight`. -/
theorem alt1_iff_and_dichotomy (hN : N₁ ≤ N₂) (hT : T ∈ N₂)
    (hW1 : ∀ F ∈ coeffs N₁, 0 < F.natDegree → ∀ η < minWeight ν Λ T F,
      ∃ c ∈ N₁, η < ν (F.eval T - c))
    (hHensel : ∀ x ∈ N₂, 0 < ν x → ∃ d ∈ N₂, d ^ p - d = x) (g : Ω) :
    (Alt1 p N₁ N₂ T g ↔ ∃ f, IsRep p N₁ N₂ T g f ∧ minWeight ν Λ T f = ⊤) ∧
      (Alt1 p N₁ N₂ T g ∨ ∀ f, IsRep p N₁ N₂ T g f → minWeight ν Λ T f ≤ 0) := by
  refine ⟨⟨minWeight_eq_top_of_alt1, fun ⟨f, hf, htop⟩ => alt1_of_pos_minWeight hN hT hW1 hHensel
    hf (by rw [htop]; exact WithTop.coe_lt_top 0)⟩, ?_⟩
  by_cases h : ∃ f, IsRep p N₁ N₂ T g f ∧ 0 < minWeight ν Λ T f
  · obtain ⟨f, hf, hpos⟩ := h
    exact Or.inl (alt1_of_pos_minWeight hN hT hW1 hHensel hf hpos)
  · exact Or.inr fun f hf => not_lt.1 fun hlt => h ⟨f, hf, hlt⟩

end Representatives

/-! ### Proposition P2.1: (Odd*) is the same as (Odd) -/

section OddStar

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {B : IntermediateField k Ω}

/-- **A defect class** `[D]_B` (Lemma P.1, part 3, of the research note `t5-research-p.md`). Each element `D - ℘(c)` of the class, with `c ∈ B`, has a value `> 1` that is the `p`-th power of a value of `B`. In additive notation: each element of the class has a negative value in `pΓ_B`. -/
def IsDefectClass (W : ValuationSubring Ω) (p : ℕ) (B : IntermediateField k Ω) (D : Ω) : Prop :=
  ∀ c ∈ B, 1 < W.valuation (D - (c ^ p - c)) ∧ IsPowValue W p B (W.valuation (D - (c ^ p - c)))

/-- **Proposition P2.1, part 1.** Let `[D]_B` be a defect class, and let `κ ∈ B` with `v(κ)` not a `p`-th power of a value of `B`, and `v(D - ℘(c₀)) < v(κ)` for some `c₀ ∈ B`. In additive notation, `ν(κ) ∉ pΓ` and `ν(κ) < s_D`. Then the class `[κ + D]_B` is ramified with the attained supremum `ν(κ)`: the element `κ + D - ℘(c₀)` has the value `v(κ) > 1`, and no element of the class has a smaller value. -/
theorem ramified_add_of_isDefectClass {D κ c₀ : Ω}
    (hdef : IsDefectClass W p B D) (hc₀ : c₀ ∈ B)
    (hlt : W.valuation (D - (c₀ ^ p - c₀)) < W.valuation κ)
    (hκ : ¬ IsPowValue W p B (W.valuation κ)) :
    W.valuation (κ + D - (c₀ ^ p - c₀)) = W.valuation κ ∧ 1 < W.valuation κ ∧
      ∀ c ∈ B, W.valuation κ ≤ W.valuation (κ + D - (c ^ p - c)) := by
  have h1 : W.valuation (κ + D - (c₀ ^ p - c₀)) = W.valuation κ := by
    rw [add_sub_assoc]
    exact Valuation.map_add_eq_of_lt_left _ hlt
  have hone : 1 < W.valuation κ := (hdef c₀ hc₀).1.trans hlt
  refine ⟨h1, hone, fun c hc => ?_⟩
  have ha1 : 1 < W.valuation (κ + D - (c₀ ^ p - c₀)) := by
    rw [h1]
    exact hone
  have hpow : ¬ IsPowValue W p B (W.valuation (κ + D - (c₀ ^ p - c₀))) := by
    rw [h1]
    exact hκ
  have := le_valuation_sub_artinSchreier ha1 hpow (sub_mem hc hc₀)
  rwa [h1, show κ + D - (c₀ ^ p - c₀) - ((c - c₀) ^ p - (c - c₀)) = κ + D - (c ^ p - c) by
    rw [sub_pow_char]
    ring] at this

omit hp [CharP Ω p] in
/-- **Proposition P2.1, part 2.** Let `[D]_B` be a defect class, let `κ` be odd, and let no nonzero odd element have a value that is a `p`-th power of a value of `B`. Then the class `[κ + D]_B` contains no odd element. -/
theorem not_mem_odd_of_isDefectClass {O : AddSubgroup Ω} {D κ : Ω}
    (hdef : IsDefectClass W p B D) (hκO : κ ∈ O)
    (hO : ∀ a ∈ O, a ≠ 0 → ¬ IsPowValue W p B (W.valuation a)) {c : Ω} (hc : c ∈ B) :
    κ + D - (c ^ p - c) ∉ O := by
  intro hz
  have hmem : D - (c ^ p - c) ∈ O := by
    have := O.sub_mem hz hκO
    rwa [show κ + D - (c ^ p - c) - κ = D - (c ^ p - c) by ring] at this
  have hne : D - (c ^ p - c) ≠ 0 := by
    intro h0
    have := (hdef c hc).1
    rw [h0, map_zero] at this
    exact not_lt_zero this
  exact hO _ hmem hne (hdef c hc).2

/-- **Proposition P2.1, the consequence for (Odd*).** Let `B` have (Odd*). Let no nonzero odd element have a value that is a `p`-th power of a value of `B`, and let `B` contain nonzero odd elements of arbitrarily large value `v`, that is, of arbitrarily small additive value (the monomials `κ ∈ K₀` with `ν(κ) ∉ pΓ`). Then `B` has no defect class. -/
theorem not_isDefectClass_of_oddRamifiedClasses {O : AddSubgroup Ω}
    (hodd : OddRamifiedClasses W p B O)
    (hO : ∀ a ∈ O, a ≠ 0 → ¬ IsPowValue W p B (W.valuation a))
    (hκex : ∀ γ : W.ValueGroup, ∃ κ ∈ B, κ ∈ O ∧ κ ≠ 0 ∧ γ < W.valuation κ)
    {D : Ω} (hD : D ∈ B) : ¬ IsDefectClass W p B D := by
  intro hdef
  obtain ⟨κ, hκB, hκO, hκ0, hκv⟩ := hκex (W.valuation (D - ((0 : Ω) ^ p - 0)))
  have hκ := hO κ hκO hκ0
  obtain ⟨h1, hone, -⟩ := ramified_add_of_isDefectClass hdef (zero_mem B) hκv hκ
  obtain ⟨c', hc', hc'O⟩ := hodd (κ + D) (add_mem hκB hD) 0 (zero_mem B)
    (by rw [h1]; exact hone) (by rw [h1]; exact hκ)
  exact not_mem_odd_of_isDefectClass hdef hκO hO hc' hc'O

/-- **Proposition P2.1 ((Odd*) is the same as (Odd)).** Let `B` be henselian with the residue field `k`, in the form `hres`, and let `k` be algebraically closed. Let the odd elements satisfy the hypotheses `hO` and `hκex` of `not_isDefectClass_of_oddRamifiedClasses`. Then (Odd*) for `B` is equivalent to (Odd). In particular a field with a defect class, such as the field `N₁` of Proposition 4.4.5 of the handbook (Corollary P2.1a), does not have (Odd*), and Proposition P.13 is vacuous. -/
theorem oddRamifiedClasses_iff_oddClasses [IsAlgClosed k] (hB : IsHenselianIn W.valuation B)
    (hres : ∀ a ∈ B, W.valuation a ≤ 1 → ∃ ω : k, W.valuation (a - algebraMap k Ω ω) < 1)
    {O : AddSubgroup Ω} (hO : ∀ a ∈ O, a ≠ 0 → ¬ IsPowValue W p B (W.valuation a))
    (hκex : ∀ γ : W.ValueGroup, ∃ κ ∈ B, κ ∈ O ∧ κ ≠ 0 ∧ γ < W.valuation κ) :
    OddRamifiedClasses W p B O ↔ OddClasses p B O := by
  refine ⟨fun hodd a ha => ?_, OddClasses.oddRamifiedClasses⟩
  by_cases htriv : ∃ c ∈ B, W.valuation (a - (c ^ p - c)) ≤ 1
  · obtain ⟨c, hc, hv⟩ := htriv
    obtain ⟨c', hc', hc'e⟩ := exists_artinSchreier_eq_of_le_one (p := p) hB hres
      (sub_mem ha (sub_mem (pow_mem hc p) hc)) hv
    refine ⟨c + c', add_mem hc hc', ?_⟩
    rw [add_pow_char, show a - (c ^ p + c' ^ p - (c + c')) = a - (c ^ p - c) - (c' ^ p - c') by
      ring, hc'e, sub_self]
    exact O.zero_mem
  · push Not at htriv
    by_cases hram : ∃ c ∈ B, ¬ IsPowValue W p B (W.valuation (a - (c ^ p - c)))
    · obtain ⟨c, hc, hpow⟩ := hram
      exact hodd a ha c hc (htriv c hc) hpow
    · push Not at hram
      exact absurd (fun c hc => ⟨htriv c hc, hram c hc⟩)
        (not_isDefectClass_of_oddRamifiedClasses hodd hO hκex ha)

end OddStar

/-! ### Theorem P2.8, Proposition P2.9 and Lemma P2.10: generators -/

section Generators

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {p : ℕ}
  [hp : Fact p.Prime] [CharP Ω p] {W : ValuationSubring Ω}

/-- **The set `Gen(N)`** (Definition P2.8a of the research note). The element `y ∈ N` is a generator of `N` over `E₀` if `N = h(E₀(y, z))` for some `z ∈ N`, the partner of `y`. In the second level application `E₀ = k(x)` and `N = N₂`. -/
def IsGen (W : ValuationSubring Ω) (E₀ N : IntermediateField k Ω) (y : Ω) : Prop :=
  y ∈ N ∧ ∃ z ∈ N, N = henselization W.valuation (E₀ ⊔ k⟮y⟯ ⊔ k⟮z⟯)

/-- **Condition (a) of Theorem P2.8**: the class `[g]_N` meets `Gen(N)`. -/
def MeetsGen (W : ValuationSubring Ω) (p : ℕ) (E₀ N : IntermediateField k Ω) (g : Ω) : Prop :=
  ∃ c ∈ N, IsGen W E₀ N (g - (c ^ p - c))

/-- **Condition (b) of Theorem P2.8**: `N(θ) = h(E₀(θ', z))` with `θ' - θ ∈ N` and `z ∈ N`. -/
def IsExchangedGen (W : ValuationSubring Ω) (E₀ N : IntermediateField k Ω) (θ : Ω) : Prop :=
  ∃ θ' z : Ω, θ' - θ ∈ N ∧ z ∈ N ∧ N ⊔ k⟮θ⟯ = henselization W.valuation (E₀ ⊔ k⟮θ'⟯ ⊔ k⟮z⟯)

/-- **Condition (Alt3)** (Definition P2.8a of the research note): for some generators `t₁', t₂'` of `N = h(E₀(t₁', t₂'))`, the class `[g]_N` contains `u t₁' + v` with `u, v ∈ h(E₀(t₂'))` and `u ≠ 0`. -/
def Alt3 (W : ValuationSubring Ω) (p : ℕ) (E₀ N : IntermediateField k Ω) (g : Ω) : Prop :=
  ∃ t₁ ∈ N, ∃ t₂ ∈ N, N = henselization W.valuation (E₀ ⊔ k⟮t₁⟯ ⊔ k⟮t₂⟯) ∧
    ∃ u ∈ henselization W.valuation (E₀ ⊔ k⟮t₂⟯), ∃ v ∈ henselization W.valuation (E₀ ⊔ k⟮t₂⟯),
      u ≠ 0 ∧ ∃ c ∈ N, u * t₁ + v = g - (c ^ p - c)

omit [IsAlgClosed Ω] hp [CharP Ω p] in
theorem le_sup3 (E₀ : IntermediateField k Ω) (a b : Ω) : E₀ ≤ E₀ ⊔ k⟮a⟯ ⊔ k⟮b⟯ :=
  le_sup_left.trans le_sup_left

omit [IsAlgClosed Ω] hp [CharP Ω p] in
theorem mem_sup3_left (E₀ : IntermediateField k Ω) (a b : Ω) : a ∈ E₀ ⊔ k⟮a⟯ ⊔ k⟮b⟯ :=
  ((le_sup_right : k⟮a⟯ ≤ E₀ ⊔ k⟮a⟯).trans le_sup_left) (mem_adjoin_simple_self k a)

omit [IsAlgClosed Ω] hp [CharP Ω p] in
theorem mem_sup3_right (E₀ : IntermediateField k Ω) (a b : Ω) : b ∈ E₀ ⊔ k⟮a⟯ ⊔ k⟮b⟯ :=
  (le_sup_right : k⟮b⟯ ≤ E₀ ⊔ k⟮a⟯ ⊔ k⟮b⟯) (mem_adjoin_simple_self k b)

omit [IsAlgClosed Ω] hp [CharP Ω p] in
theorem sup3_le {E₀ N : IntermediateField k Ω} {a b : Ω} (h : E₀ ≤ N) (ha : a ∈ N) (hb : b ∈ N) :
    E₀ ⊔ k⟮a⟯ ⊔ k⟮b⟯ ≤ N :=
  sup_le (sup_le h (adjoin_simple_le_iff.2 ha)) (adjoin_simple_le_iff.2 hb)

omit hp [CharP Ω p] in
theorem le_hen (W : ValuationSubring Ω) (E : IntermediateField k Ω) :
    E ≤ henselization W.valuation E :=
  (isHenselizationIn_henselization W.valuation E).le

omit hp [CharP Ω p] in
theorem hen_le {E N : IntermediateField k Ω} (hN : IsHenselianIn W.valuation N) (h : E ≤ N) :
    henselization W.valuation E ≤ N :=
  (isHenselizationIn_henselization W.valuation E).le_of_isHenselianIn N hN h

omit hp [CharP Ω p] in
theorem isHenselianIn_hen (W : ValuationSubring Ω) (E : IntermediateField k Ω) :
    IsHenselianIn W.valuation (henselization W.valuation E) :=
  (isHenselizationIn_henselization W.valuation E).isHenselianIn

omit [IsAlgClosed Ω] hp [CharP Ω p] in
/-- The degree of `A(x) = A ⊔ k(x)` over `A` is the degree of the minimal polynomial of `x`. -/
theorem relfinrank_sup_adjoin {A : IntermediateField k Ω} {x : Ω} (hx : IsIntegral A x) :
    relfinrank A (A ⊔ k⟮x⟯) = (minpoly A x).natDegree := by
  have h : A ≤ restrictScalars k (adjoin A {x}) := by
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_left
  have he : extendScalars h = adjoin A {x} := by
    ext y
    rw [mem_extendScalars, mem_restrictScalars]
  rw [← restrictScalars_adjoin_eq_sup, relfinrank_eq_finrank_of_le h, he, adjoin.finrank hx]

/-- **Theorem P2.8, (a) implies (b), explicitly.** Let `N` be henselian, `g ∈ N` and `℘(θ) = g`. Let `c ∈ N` and `N = h(E₀(g - ℘(c), z))`. Then `N(θ) = h(E₀(θ - c, z))`. -/
theorem sup_adjoin_eq_hen_of_eq_hen {E₀ N : IntermediateField k Ω} {g θ c z : Ω}
    (hN : IsHenselianIn W.valuation N) (hg : g ∈ N) (hθ : θ ^ p - θ = g) (hc : c ∈ N)
    (hNeq : N = henselization W.valuation (E₀ ⊔ k⟮g - (c ^ p - c)⟯ ⊔ k⟮z⟯)) :
    N ⊔ k⟮θ⟯ = henselization W.valuation (E₀ ⊔ k⟮θ - c⟯ ⊔ k⟮z⟯) := by
  have hE₀N : E₀ ≤ N := by
    rw [hNeq]
    exact (le_sup3 _ _ _).trans (le_hen W _)
  have hzN : z ∈ N := by
    rw [hNeq]
    exact le_hen W _ (mem_sup3_right _ _ _)
  have hNθ := isHenselianIn_sup_adjoin W.valuation hN (isAlgebraic_of_artinSchreier_eq hg hθ)
  have hθN : θ ∈ N ⊔ k⟮θ⟯ := (le_sup_right : k⟮θ⟯ ≤ N ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ)
  have hNle : N ≤ N ⊔ k⟮θ⟯ := le_sup_left
  have hθc : θ - c ∈ henselization W.valuation (E₀ ⊔ k⟮θ - c⟯ ⊔ k⟮z⟯) :=
    le_hen W _ (mem_sup3_left _ _ _)
  have hNM : N ≤ henselization W.valuation (E₀ ⊔ k⟮θ - c⟯ ⊔ k⟮z⟯) := by
    have hy : g - (c ^ p - c) ∈ henselization W.valuation (E₀ ⊔ k⟮θ - c⟯ ⊔ k⟮z⟯) := by
      have : g - (c ^ p - c) = (θ - c) ^ p - (θ - c) := by
        rw [sub_pow_char, ← hθ]
        ring
      rw [this]
      exact sub_mem (pow_mem hθc p) hθc
    calc N = henselization W.valuation (E₀ ⊔ k⟮g - (c ^ p - c)⟯ ⊔ k⟮z⟯) := hNeq
      _ ≤ _ := hen_le (isHenselianIn_hen W _)
        (sup3_le ((le_sup3 _ _ _).trans (le_hen W _)) hy (le_hen W _ (mem_sup3_right _ _ _)))
  apply le_antisymm
  · refine sup_le hNM (adjoin_simple_le_iff.2 ?_)
    have hsum := add_mem hθc (hNM hc)
    rwa [sub_add_cancel] at hsum
  · exact hen_le hNθ (sup3_le (hE₀N.trans hNle) (sub_mem hθN (hNle hc)) (hNle hzN))

/-- **Theorem P2.8, (a) implies (b).** Let `N` be henselian, `g ∈ N` and `℘(θ) = g`. If `[g]_N` meets `Gen(N)`, then `N(θ) = h(E₀(θ', z))` with `θ' - θ ∈ N` and `z ∈ N`. -/
theorem isExchangedGen_of_meetsGen {E₀ N : IntermediateField k Ω} {g θ : Ω}
    (hN : IsHenselianIn W.valuation N) (hg : g ∈ N) (hθ : θ ^ p - θ = g)
    (h : MeetsGen W p E₀ N g) : IsExchangedGen W E₀ N θ := by
  obtain ⟨c, hc, -, z, hz, hNeq⟩ := h
  refine ⟨θ - c, z, ?_, hz, sup_adjoin_eq_hen_of_eq_hen hN hg hθ hc hNeq⟩
  rw [show θ - c - θ = -c by ring]
  exact neg_mem hc

omit [IsAlgClosed Ω] in
/-- Over a field `N` of characteristic `p`, the polynomial `X ^ p - X - g` is the minimal polynomial of each of its roots `θ`, if `g` is not in `℘(N)`. -/
theorem minpoly_eq_artinSchreierPoly {N : IntermediateField k Ω} {g θ : Ω} (hg : g ∈ N)
    (hθ : θ ^ p - θ = g) (hdef : ∀ x ∈ N, x ^ p - x ≠ g) :
    minpoly N θ = artinSchreierPoly p (⟨g, hg⟩ : N) := by
  have : CharP N p := ((algebraMap N Ω).charP_iff_charP p).mpr inferInstance
  refine (minpoly.eq_of_irreducible_of_monic (artinSchreierPoly_irreducible p fun x hx => ?_) ?_
    (artinSchreierPoly_monic p _)).symm
  · apply hdef x x.2
    have h' := congrArg (algebraMap N Ω) hx
    simp only [map_sub, map_pow, map_zero, IntermediateField.algebraMap_apply] at h'
    linear_combination h'
  · simp only [artinSchreierPoly_eq, map_sub, map_add, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply]
    linear_combination hθ

/-- **Theorem P2.8, (b) implies (a).** Let `N` be henselian with `E₀ ≤ N`, let `g ∈ N` with `g ∉ ℘(N)`, and let `℘(θ) = g`, so that `N(θ)/N` is a step of degree `p`. Let `N(θ) = h(E₀(θ', z))` with `θ' - θ ∈ N` and `z ∈ N`. Then `y = ℘(θ') = g - ℘(θ - θ')` lies in `Gen(N)` with the partner `z`. The proof is the degree count `p ≥ [M(θ') : M] = [M(θ') : N] [N : M] = p [N : M]` for `M = h(E₀(y, z))`. -/
theorem eq_hen_of_sup_adjoin_eq {E₀ N : IntermediateField k Ω} {g θ θ' z : Ω}
    (hN : IsHenselianIn W.valuation N) (hE₀ : E₀ ≤ N) (hg : g ∈ N) (hθ : θ ^ p - θ = g)
    (hdef : ∀ x ∈ N, x ^ p - x ≠ g) (hθ'N : θ' - θ ∈ N) (hz : z ∈ N)
    (heq : N ⊔ k⟮θ⟯ = henselization W.valuation (E₀ ⊔ k⟮θ'⟯ ⊔ k⟮z⟯)) :
    N = henselization W.valuation (E₀ ⊔ k⟮θ' ^ p - θ'⟯ ⊔ k⟮z⟯) := by
  set y := θ' ^ p - θ' with hy
  set M := henselization W.valuation (E₀ ⊔ k⟮y⟯ ⊔ k⟮z⟯) with hM
  have hyN : y ∈ N := by
    have : y = g + ((θ' - θ) ^ p - (θ' - θ)) := by
      rw [hy, sub_pow_char, ← hθ]
      ring
    rw [this]
    exact add_mem hg (sub_mem (pow_mem hθ'N p) hθ'N)
  have hMN : M ≤ N := hen_le hN (sup3_le hE₀ hyN hz)
  have hyM : y ∈ M := le_hen W _ (mem_sup3_left _ _ _)
  have hθ'alg : IsAlgebraic M θ' := isAlgebraic_of_artinSchreier_eq hyM hy.symm
  have hMθ' := isHenselianIn_sup_adjoin W.valuation (isHenselianIn_hen W _) hθ'alg
  have hθ'M : θ' ∈ M ⊔ k⟮θ'⟯ := (le_sup_right : k⟮θ'⟯ ≤ M ⊔ k⟮θ'⟯) (mem_adjoin_simple_self k θ')
  have hθ'Nθ : θ' ∈ N ⊔ k⟮θ⟯ := by
    rw [show θ' = (θ' - θ) + θ by ring]
    exact add_mem ((le_sup_left : N ≤ N ⊔ k⟮θ⟯) hθ'N)
      ((le_sup_right : k⟮θ⟯ ≤ N ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ))
  have hsup : M ⊔ k⟮θ'⟯ = N ⊔ k⟮θ⟯ := by
    apply le_antisymm
    · exact sup_le (hMN.trans le_sup_left) (adjoin_simple_le_iff.2 hθ'Nθ)
    · rw [heq]
      exact hen_le hMθ' (sup3_le ((le_sup3 _ _ _).trans ((le_hen W _).trans le_sup_left)) hθ'M
        ((le_sup_left : M ≤ M ⊔ k⟮θ'⟯) (le_hen W _ (mem_sup3_right _ _ _))))
  have : CharP M p := ((algebraMap M Ω).charP_iff_charP p).mpr inferInstance
  have hdegN : relfinrank N (N ⊔ k⟮θ⟯) = p := by
    rw [relfinrank_sup_adjoin (isAlgebraic_of_artinSchreier_eq hg hθ).isIntegral,
      minpoly_eq_artinSchreierPoly hg hθ hdef]
    have : CharP N p := ((algebraMap N Ω).charP_iff_charP p).mpr inferInstance
    exact artinSchreierPoly_natDegree p _
  have hdegM : relfinrank M (M ⊔ k⟮θ'⟯) ≤ p := by
    rw [relfinrank_sup_adjoin hθ'alg.isIntegral]
    have hroot : aeval θ' (artinSchreierPoly p (⟨y, hyM⟩ : M)) = 0 := by
      simp only [artinSchreierPoly_eq, map_sub, map_add, map_pow, aeval_X, aeval_C,
        IntermediateField.algebraMap_apply]
      rw [hy]
      ring
    calc (minpoly M θ').natDegree ≤ (artinSchreierPoly p (⟨y, hyM⟩ : M)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd M θ' hroot) (artinSchreierPoly_monic p _).ne_zero
      _ = p := artinSchreierPoly_natDegree p _
  have hpos : 0 < relfinrank M (M ⊔ k⟮θ'⟯) := by
    rw [relfinrank_sup_adjoin hθ'alg.isIntegral]
    exact minpoly.natDegree_pos hθ'alg.isIntegral
  have hmul := relfinrank_mul_relfinrank hMN (le_sup_left : N ≤ N ⊔ k⟮θ⟯)
  rw [← hsup] at hmul
  rw [hsup] at hdegM hpos hmul
  rw [hdegN] at hmul
  have h1 : relfinrank M N = 1 := by
    have hle : relfinrank M N * p ≤ 1 * p := by rw [one_mul, hmul]; exact hdegM
    have hle1 := Nat.le_of_mul_le_mul_right hle hp.out.pos
    have hne : relfinrank M N ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      omega
    omega
  exact le_antisymm (relfinrank_eq_one_iff.1 h1) hMN

/-- **Theorem P2.8, (a) is equivalent to (b)** (the three alternatives reduce to one). Let `θ` be a root of `℘(X) = g` over the henselian field `N`, with `E₀ ≤ N` and `g ∉ ℘(N)`. Then `[g]_N` meets `Gen(N)` if and only if `N(θ) = h(E₀(θ', z))` for some `θ'` with `θ' - θ ∈ N` and some `z ∈ N`. -/
theorem meetsGen_iff_isExchangedGen {E₀ N : IntermediateField k Ω} {g θ : Ω}
    (hN : IsHenselianIn W.valuation N) (hE₀ : E₀ ≤ N) (hg : g ∈ N) (hθ : θ ^ p - θ = g)
    (hdef : ∀ x ∈ N, x ^ p - x ≠ g) : MeetsGen W p E₀ N g ↔ IsExchangedGen W E₀ N θ := by
  refine ⟨isExchangedGen_of_meetsGen hN hg hθ, fun ⟨θ', z, hθ'N, hz, heq⟩ => ?_⟩
  have hNeq := eq_hen_of_sup_adjoin_eq hN hE₀ hg hθ hdef hθ'N hz heq
  have hc : θ - θ' ∈ N := by
    rw [show θ - θ' = -(θ' - θ) by ring]
    exact neg_mem hθ'N
  have hy : g - ((θ - θ') ^ p - (θ - θ')) = θ' ^ p - θ' := by
    rw [sub_pow_char, ← hθ]
    ring
  refine ⟨θ - θ', hc, ?_, z, hz, ?_⟩
  · rw [hy, hNeq]
    exact le_hen W _ (mem_sup3_left _ _ _)
  · rw [hy]
    exact hNeq

omit hp [CharP Ω p] in
/-- **Theorem P2.8, (a) is equivalent to (c).** Let `N` be henselian. Then `[g]_N` meets `Gen(N)` if and only if (Alt3) holds. -/
theorem meetsGen_iff_alt3 {E₀ N : IntermediateField k Ω} {g : Ω}
    (hN : IsHenselianIn W.valuation N) : MeetsGen W p E₀ N g ↔ Alt3 W p E₀ N g := by
  constructor
  · rintro ⟨c, hc, hy, z, hz, hNeq⟩
    exact ⟨_, hy, z, hz, hNeq, 1, one_mem _, 0, zero_mem _, one_ne_zero, c, hc, by ring⟩
  · rintro ⟨t₁, ht₁, t₂, ht₂, hNeq, u, hu, v, hv, hu0, c, hc, huv⟩
    have hE₀N : E₀ ≤ N := by
      rw [hNeq]
      exact (le_sup3 _ _ _).trans (le_hen W _)
    have hhen : henselization W.valuation (E₀ ⊔ k⟮t₂⟯) ≤ N :=
      hen_le hN (sup_le hE₀N (adjoin_simple_le_iff.2 ht₂))
    have hyN : g - (c ^ p - c) ∈ N := by
      rw [← huv]
      exact add_mem (mul_mem (hhen hu) ht₁) (hhen hv)
    refine ⟨c, hc, hyN, t₂, ht₂, le_antisymm ?_ (hen_le hN (sup3_le hE₀N hyN ht₂))⟩
    set M := henselization W.valuation (E₀ ⊔ k⟮g - (c ^ p - c)⟯ ⊔ k⟮t₂⟯)
    have hE₀M : E₀ ≤ M := (le_sup3 _ _ _).trans (le_hen W _)
    have ht₂M : t₂ ∈ M := le_hen W _ (mem_sup3_right _ _ _)
    have hyM : g - (c ^ p - c) ∈ M := le_hen W _ (mem_sup3_left _ _ _)
    have hhenM : henselization W.valuation (E₀ ⊔ k⟮t₂⟯) ≤ M :=
      hen_le (isHenselianIn_hen W _) (sup_le hE₀M (adjoin_simple_le_iff.2 ht₂M))
    have ht₁M : t₁ ∈ M := by
      have : t₁ = (g - (c ^ p - c) - v) / u := by
        rw [← huv, add_sub_cancel_right, mul_div_cancel_left₀ _ hu0]
      rw [this]
      exact div_mem (sub_mem hyM (hhenM hv)) (hhenM hu)
    rw [hNeq]
    exact hen_le (isHenselianIn_hen W _) (sup3_le hE₀M ht₁M ht₂M)

/-- **Proposition P2.9 (a first level criterion for (a)).** Let `N₁ = h(E₀(T₁))` and `N₂ = h(E₀(T₁, T₂))`. Let `g = D + E` with `D ∈ N₁` and `E ∈ h(E₀(T₂))`, and let `℘(θ) = g`. If `N₁ = h(E₀(D - ℘(c)))` for some `c ∈ N₁`, then `g - ℘(c)` lies in `Gen(N₂)` with the partner `T₂`, and `N₂(θ) = h(E₀(θ - c, T₂))`. In the second level application `E₀ = k(x)`, `T₁ = t₁` and `T₂ = t₂`; the case `D = t₁`, `c = 0` covers the counterexample of Theorem 9.28.23 of the handbook. -/
theorem isGen_and_sup_adjoin_eq {E₀ : IntermediateField k Ω} {T₁ T₂ D E c θ : Ω}
    (hD : D ∈ henselization W.valuation (E₀ ⊔ k⟮T₁⟯))
    (hE : E ∈ henselization W.valuation (E₀ ⊔ k⟮T₂⟯))
    (hc : c ∈ henselization W.valuation (E₀ ⊔ k⟮T₁⟯))
    (hgen : henselization W.valuation (E₀ ⊔ k⟮T₁⟯) =
      henselization W.valuation (E₀ ⊔ k⟮D - (c ^ p - c)⟯))
    (hθ : θ ^ p - θ = D + E) :
    IsGen W E₀ (henselization W.valuation (E₀ ⊔ k⟮T₁⟯ ⊔ k⟮T₂⟯)) (D + E - (c ^ p - c)) ∧
      henselization W.valuation (E₀ ⊔ k⟮T₁⟯ ⊔ k⟮T₂⟯) ⊔ k⟮θ⟯ =
        henselization W.valuation (E₀ ⊔ k⟮θ - c⟯ ⊔ k⟮T₂⟯) := by
  set N₁ := henselization W.valuation (E₀ ⊔ k⟮T₁⟯)
  set N₂ := henselization W.valuation (E₀ ⊔ k⟮T₁⟯ ⊔ k⟮T₂⟯)
  have hN₂ := isHenselianIn_hen W (E₀ ⊔ k⟮T₁⟯ ⊔ k⟮T₂⟯)
  have hE₀N₂ : E₀ ≤ N₂ := (le_sup3 _ _ _).trans (le_hen W _)
  have hT₁N₂ : T₁ ∈ N₂ := le_hen W _ (mem_sup3_left _ _ _)
  have hT₂N₂ : T₂ ∈ N₂ := le_hen W _ (mem_sup3_right _ _ _)
  have hN₁N₂ : N₁ ≤ N₂ := hen_le hN₂ (sup_le hE₀N₂ (adjoin_simple_le_iff.2 hT₁N₂))
  have hEN₂ : henselization W.valuation (E₀ ⊔ k⟮T₂⟯) ≤ N₂ :=
    hen_le hN₂ (sup_le hE₀N₂ (adjoin_simple_le_iff.2 hT₂N₂))
  have hyN₂ : D + E - (c ^ p - c) ∈ N₂ :=
    sub_mem (add_mem (hN₁N₂ hD) (hEN₂ hE)) (sub_mem (pow_mem (hN₁N₂ hc) p) (hN₁N₂ hc))
  have hNeq : N₂ = henselization W.valuation (E₀ ⊔ k⟮D + E - (c ^ p - c)⟯ ⊔ k⟮T₂⟯) := by
    refine le_antisymm ?_ (hen_le hN₂ (sup3_le hE₀N₂ hyN₂ hT₂N₂))
    set M := henselization W.valuation (E₀ ⊔ k⟮D + E - (c ^ p - c)⟯ ⊔ k⟮T₂⟯)
    have hM := isHenselianIn_hen W (E₀ ⊔ k⟮D + E - (c ^ p - c)⟯ ⊔ k⟮T₂⟯)
    have hE₀M : E₀ ≤ M := (le_sup3 _ _ _).trans (le_hen W _)
    have hT₂M : T₂ ∈ M := le_hen W _ (mem_sup3_right _ _ _)
    have hyM : D + E - (c ^ p - c) ∈ M := le_hen W _ (mem_sup3_left _ _ _)
    have hEM : E ∈ M := hen_le hM (sup_le hE₀M (adjoin_simple_le_iff.2 hT₂M)) hE
    have hwM : D - (c ^ p - c) ∈ M := by
      rw [show D - (c ^ p - c) = D + E - (c ^ p - c) - E by ring]
      exact sub_mem hyM hEM
    have hN₁M : N₁ ≤ M := by
      rw [hgen]
      exact hen_le hM (sup_le hE₀M (adjoin_simple_le_iff.2 hwM))
    exact hen_le hM (sup3_le hE₀M (hN₁M (le_hen W _ ((le_sup_right : k⟮T₁⟯ ≤ E₀ ⊔ k⟮T₁⟯)
      (mem_adjoin_simple_self k T₁)))) hT₂M)
  refine ⟨⟨hyN₂, T₂, hT₂N₂, hNeq⟩, ?_⟩
  exact sup_adjoin_eq_hen_of_eq_hen hN₂ (add_mem (hN₁N₂ hD) (hEN₂ hE)) hθ (hN₁N₂ hc) hNeq

/-- **Lemma P2.10 (Alt3 along the chain).** Let `L 0 ≤ L 1 ≤ ⋯ ≤ L n` be henselian fields with `L (i + 1) = L i (θ i)` and `℘(θ i) = g i ∈ L i`. Let `L 0 = h(E₀(s₁, s₂))` (Proposition 9.6.7, part 2, of the handbook, with `E₀ = k(y)`), and let each step satisfy (a) of Theorem P2.8: the class `[g i]_{L i}` meets `Gen(L i)`. Then each `L i` with `i ≤ n` is `h(E₀(s₁, s₂))` for some `s₁, s₂`, and each `L (i + 1)` with `i < n` is `h(E₀(θ', z))` with `θ' - θ i ∈ L i` and `z ∈ L i`. -/
theorem exists_gen_of_chain {E₀ : IntermediateField k Ω} {L : ℕ → IntermediateField k Ω}
    {θ g : ℕ → Ω} {n : ℕ} (hL : ∀ i < n, IsHenselianIn W.valuation (L i))
    (hg : ∀ i < n, g i ∈ L i) (hθ : ∀ i < n, θ i ^ p - θ i = g i)
    (hstep : ∀ i < n, L (i + 1) = L i ⊔ k⟮θ i⟯) (hmeets : ∀ i < n, MeetsGen W p E₀ (L i) (g i))
    (h0 : ∃ s₁ s₂ : Ω, L 0 = henselization W.valuation (E₀ ⊔ k⟮s₁⟯ ⊔ k⟮s₂⟯)) :
    (∀ i < n, IsExchangedGen W E₀ (L i) (θ i)) ∧
      ∀ i ≤ n, ∃ s₁ s₂ : Ω, L i = henselization W.valuation (E₀ ⊔ k⟮s₁⟯ ⊔ k⟮s₂⟯) := by
  have hex : ∀ i < n, IsExchangedGen W E₀ (L i) (θ i) := fun i hi =>
    isExchangedGen_of_meetsGen (hL i hi) (hg i hi) (hθ i hi) (hmeets i hi)
  refine ⟨hex, fun i hi => ?_⟩
  rcases i with _ | i
  · exact h0
  · obtain ⟨θ', z, -, -, heq⟩ := hex i (by omega)
    exact ⟨θ', z, (hstep i (by omega)).trans heq⟩

end Generators

end T5DominantCounterexample

end Singularity
