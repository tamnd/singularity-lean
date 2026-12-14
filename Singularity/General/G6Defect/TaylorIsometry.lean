/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Valuation.Basic


/-!
# The Taylor isometry (Lemma 2.2 of note 44)

Let `v` be a valuation of an algebraically closed field `Ω`, let `K` be a field with `Ω` a `K`-algebra, and let `a` be a value. Let `η ∈ Ω` have `v(η - b) > a` in multiplicative notation for each `b ∈ Ω` algebraic over `K` (in additive notation `ν(η - b) < α`), and let `v(τ) < a` (in additive notation `ν(τ) > α`). This file proves Lemma 2.2 of note 44 in this abstract form.

* `transcendental_of_forall_lt` and `transcendental_add_of_forall_lt`: `η` and `η + τ` are transcendental over `K`.
* `valuation_aeval_hasseDeriv_mul_pow_lt`: Lemma 2.2(1) for polynomials, the Hasse derivative bound `ν(∂^[n] f (η)) > ν(f(η)) - n α` for `n ≥ 1`.
* `aeval_add_eq_sum_hasseDeriv`: Lemma 2.2(2) for polynomials, the Taylor formula `f(η + τ) = Σ_n ∂^[n] f (η) τ^n`. `valuation_aeval_hasseDeriv_mul_pow_lt'` bounds each term with `n ≥ 1`.
* `valuation_aeval_add_sub_lt`: Lemma 2.2(3) for polynomials, `ν(f(η + τ) - f(η)) > ν(f(η))`.
* `valuation_div_aeval_sub_lt`: Lemma 2.2(3) for quotients `f / g` of polynomials.
* `taylor_isometry`: Lemma 2.2(4). The map `y(η) ↦ y(η + τ)` is a `K`-isomorphism `K(η) → K(η + τ)` that preserves `v`, and `ν(y(η + τ) - y(η)) > ν(y(η))` for `y ≠ 0`.

The proof factors `f` over `Ω` into linear factors `X - b`. Each root `b` is algebraic over `K`, so `v(τ) < a < v(η - b)`, and `v((η + τ - b) - (η - b)) < v(η - b)`. The product of the factors gives the bound for `f`. For the Hasse derivative, the coefficient of `X ^ n` in `Π (X + (η - b))` is an elementary symmetric function of the `η - b`, and each of its terms omits `n` factors of value larger than `a`.

* Target: G6 (note 44, Section 2).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 6 (Defect).
* Status: proved. The hypothesis `[IsAlgClosed Ω]` is necessary: 44a, Section 8.3 gives a counterexample without it (`Ω = ℚ(η) ⊆ ℚ(√2)((y))`, `η = √2 + y`, `f = X ^ 2 - 2`). In note 44, `Ω` is an algebraic closure of `k((x^Γ))`. The Hasse derivative bound and the Taylor formula are proved for polynomials; the case of a rational function `y` with the series of Lemma 2.2(2) is not formalized. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 44, Lemma 2.2, and the referee report 44a, Section 2 and Section 8.3; tracking issue #1237; issue #1363.
-/

open Polynomial

namespace Singularity.General.G6Defect

section Taylor

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation Ω Γ₀)

/-- **A product of close factors.** If `v(f i - g i) < v(g i)` for each `i ∈ s`, then `v(Π f - Π g) < v(Π g)`. -/
theorem valuation_multiset_prod_sub_lt {ι : Type*} (s : Multiset ι) (f g : ι → Ω)
    (h : ∀ i ∈ s, v (f i - g i) < v (g i)) :
    v ((s.map f).prod - (s.map g).prod) < v ((s.map g).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hXY : v (s.map f).prod = v (s.map g).prod := Valuation.map_eq_of_sub_lt v hs
    have hY : 0 < v (s.map g).prod := lt_of_le_of_lt zero_le hs
    have hga : 0 < v (g a) := lt_of_le_of_lt zero_le ha
    have e : f a * (s.map f).prod - g a * (s.map g).prod =
        (f a - g a) * (s.map f).prod + g a * ((s.map f).prod - (s.map g).prod) := by ring
    rw [e]
    refine Valuation.map_add_lt v ?_ ?_
    · rw [map_mul, map_mul, hXY]
      exact mul_lt_mul_of_pos_right ha hY
    · rw [map_mul, map_mul]
      exact mul_lt_mul_of_pos_left hs hga

/-- **A sum of small terms.** If `v x < g` for each `x ∈ s` and `g ≠ 0`, then `v(Σ s) < g`. -/
theorem valuation_multiset_sum_lt (s : Multiset Ω) {g : Γ₀} (hg : g ≠ 0)
    (h : ∀ x ∈ s, v x < g) : v s.sum < g := by
  induction s using Multiset.induction_on with
  | empty => simpa using zero_lt_iff.mpr hg
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact Valuation.map_add_lt v (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- **A product of large factors.** If `a < v x` for each `x` in the nonempty multiset `u`, then `a ^ card u < v(Π u)`. -/
theorem pow_card_lt_valuation_prod {a : Γ₀} (u : Multiset Ω) (hu : ∀ x ∈ u, a < v x)
    (h1 : u ≠ 0) : a ^ Multiset.card u < v u.prod := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h1
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hr : a ^ Multiset.card r ≤ v r.prod := by
    rw [map_multiset_prod v r]
    have := Multiset.pow_card_le_prod (s := r.map v) (a := a)
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        exact (hu z (Multiset.mem_cons_of_mem hz)).le)
    simpa using this
  have hr0 : 0 < v r.prod := by
    rw [map_multiset_prod v r]
    refine zero_lt_iff.mpr (Multiset.prod_ne_zero fun h0 => ?_)
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.mp h0
    have := hu z (Multiset.mem_cons_of_mem hz)
    rw [hz0] at this
    exact not_lt.mpr zero_le this
  rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, map_mul, mul_comm (v x)]
  calc a ^ Multiset.card r * a ≤ v r.prod * a := by gcongr
    _ < v r.prod * v x := mul_lt_mul_of_pos_left (hu x (Multiset.mem_cons_self x r)) hr0

variable {v}

/-- **`η` is transcendental** (note 44, Lemma 2.1). If `a < v(η - b)` for each `b` algebraic over `K`, then `η` is transcendental over `K`: otherwise `b = η` gives `v 0 = 0 > a`. -/
theorem transcendental_of_forall_lt {η : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) : Transcendental K η := fun h => by
  have := hη η h
  rw [sub_self, map_zero] at this
  exact not_lt.mpr zero_le this

/-- **A root is algebraic.** A root in `Ω` of a nonzero polynomial over `K` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_roots_map {f : K[X]} (hf : f ≠ 0) {b : Ω}
    (hb : b ∈ (f.map (algebraMap K Ω)).roots) : IsAlgebraic K b :=
  ⟨f, hf, by rw [aeval_def, ← eval_map]; exact (mem_roots (map_ne_zero hf)).mp hb⟩

variable [IsAlgClosed Ω]

/-- **The factorization over `Ω`.** `f(x) = c Π (x - b)`, with `c` the leading coefficient and `b` the roots of `f` in the algebraically closed field `Ω`. -/
theorem aeval_eq_leadingCoeff_mul_prod (f : K[X]) (x : Ω) :
    aeval x f = (f.map (algebraMap K Ω)).leadingCoeff *
      ((f.map (algebraMap K Ω)).roots.map fun b => x - b).prod := by
  have hg := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f.map (algebraMap K Ω)))
  rw [aeval_def, ← eval_map]
  conv_lhs => rw [← hg]
  simp [eval_multiset_prod, Multiset.map_map]

/-- **Lemma 2.2(3) of note 44 for polynomials, the Taylor isometry.** Let `Ω` be algebraically closed, let `a < v(η - b)` for each `b ∈ Ω` algebraic over `K`, and let `v τ < a`. Then `v(f(η + τ) - f(η)) < v(f(η))` for each nonzero `f ∈ K[X]`. In additive notation `ν(f(η + τ) - f(η)) > ν(f(η))`, so `ν(f(η + τ)) = ν(f(η))`. -/
theorem valuation_aeval_add_sub_lt {η τ : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) (hτ : v τ < a) {f : K[X]} (hf : f ≠ 0) :
    v (aeval (η + τ) f - aeval η f) < v (aeval η f) := by
  have hlc : (f.map (algebraMap K Ω)).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (map_ne_zero hf)
  rw [aeval_eq_leadingCoeff_mul_prod, aeval_eq_leadingCoeff_mul_prod, ← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hlc))
  refine valuation_multiset_prod_sub_lt v _ _ _ fun b hb => ?_
  rw [show η + τ - b - (η - b) = τ by ring]
  exact hτ.trans (hη b (isAlgebraic_of_mem_roots_map hf hb))

/-- **`η + τ` is transcendental** (note 44, Lemma 2.2(4)). Under the hypotheses of `valuation_aeval_add_sub_lt`, `η + τ` is transcendental over `K`. -/
theorem transcendental_add_of_forall_lt {η τ : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) (hτ : v τ < a) : Transcendental K (η + τ) := by
  rintro ⟨f, hf, h0⟩
  have := valuation_aeval_add_sub_lt hη hτ hf
  rw [h0, zero_sub, Valuation.map_neg] at this
  exact lt_irrefl _ this

omit [IsAlgClosed Ω] in
/-- **The Hasse derivative as a Taylor coefficient.** `∂^[n] f (x)` is the coefficient of `X ^ n` in `f(X + x)`. -/
theorem aeval_hasseDeriv_eq_coeff_taylor (f : K[X]) (x : Ω) (n : ℕ) :
    aeval x (hasseDeriv n f) = (taylor x (f.map (algebraMap K Ω))).coeff n := by
  rw [taylor_coeff, hasseDeriv_map, eval_map, aeval_def]

omit [IsAlgClosed Ω] in
/-- **Lemma 2.2(2) of note 44 for polynomials, the Taylor formula.** `f(x + y) = Σ_{n ≤ deg f} ∂^[n] f (x) y ^ n`. -/
theorem aeval_add_eq_sum_hasseDeriv (f : K[X]) (x y : Ω) :
    aeval (x + y) f = ∑ i ∈ Finset.range (f.natDegree + 1), aeval x (hasseDeriv i f) * y ^ i := by
  rw [aeval_def, ← eval_map, add_comm x y, ← taylor_eval, eval_eq_sum_range, natDegree_taylor,
    natDegree_map]
  simp only [aeval_hasseDeriv_eq_coeff_taylor]

/-- **The Taylor shift of the factorization.** Over the algebraically closed field `Ω`, `f(X + x) = c Π (X - (b - x))`, with `c` the leading coefficient and `b` the roots of `f`. -/
theorem taylor_map_eq (f : K[X]) (x : Ω) :
    taylor x (f.map (algebraMap K Ω)) = C (f.map (algebraMap K Ω)).leadingCoeff *
      (((f.map (algebraMap K Ω)).roots.map fun b => b - x).map fun c => X - C c).prod := by
  have hg := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f.map (algebraMap K Ω)))
  conv_lhs => rw [← hg]
  rw [taylor_apply, mul_comp, C_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun b _ => ?_
  simp only [Function.comp_apply, sub_comp, X_comp, C_comp, map_sub]
  ring

/-- **Lemma 2.2(1) of note 44 for polynomials, the Hasse derivative bound.** Let `Ω` be algebraically closed and let `a < v(η - b)` for each `b ∈ Ω` algebraic over `K`. Then `v(∂^[n] f (η)) a ^ n < v(f(η))` for each nonzero `f ∈ K[X]` and `n ≥ 1`. In additive notation `ν(∂^[n] f (η)) > ν(f(η)) - n α`. -/
theorem valuation_aeval_hasseDeriv_mul_pow_lt {η : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) {f : K[X]} (hf : f ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) : v (aeval η (hasseDeriv n f)) * a ^ n < v (aeval η f) := by
  classical
  set g := f.map (algebraMap K Ω) with hg_def
  set s := g.roots.map fun b => b - η with hs_def
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (map_ne_zero hf)
  have hs : ∀ c ∈ s, a < v c := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hc
    rw [Valuation.map_sub_swap]
    exact hη b (isAlgebraic_of_mem_roots_map hf hb)
  have hs0 : ∀ c ∈ s, c ≠ 0 := fun c hc h0 => by
    have := hs c hc
    rw [h0, map_zero] at this
    exact not_lt.mpr zero_le this
  have hval : v (aeval η f) = v g.leadingCoeff * v s.prod := by
    rw [aeval_eq_leadingCoeff_mul_prod, map_mul]
    congr 1
    rw [map_multiset_prod, map_multiset_prod, hs_def, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun b _ => Valuation.map_sub_swap v η b
  have hsprod : 0 < v s.prod := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
    (Multiset.prod_ne_zero fun h0 => hs0 0 h0 rfl))
  have hlcpos : 0 < v g.leadingCoeff := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hlc)
  rw [aeval_hasseDeriv_eq_coeff_taylor, taylor_map_eq, coeff_C_mul, hval, map_mul, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hlcpos
  by_cases hnc : n ≤ Multiset.card s
  · rw [Multiset.prod_X_sub_C_coeff s hnc]
    simp only [map_mul, map_pow, Valuation.map_neg, Valuation.map_one, one_pow, one_mul]
    by_cases ha : a = 0
    · rw [ha, zero_pow (by omega), mul_zero]
      exact hsprod
    have ha' : 0 < a ^ n := zero_lt_iff.mpr (pow_ne_zero n ha)
    rw [← lt_mul_inv_iff₀ ha', Multiset.esymm]
    refine valuation_multiset_sum_lt v _ (mul_ne_zero hsprod.ne' (inv_ne_zero ha'.ne'))
      fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
    rw [Multiset.mem_powersetCard] at ht
    obtain ⟨hts, htc⟩ := ht
    rw [lt_mul_inv_iff₀ ha']
    have hsplit : s = t + (s - t) := (add_tsub_cancel_of_le hts).symm
    have hcard : Multiset.card (s - t) = n := by
      rw [Multiset.card_sub hts, htc]
      omega
    have hne : s - t ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    have hlt := pow_card_lt_valuation_prod v (s - t)
      (fun c hc => hs c (Multiset.mem_of_le (Multiset.sub_le_self s t) hc)) hne
    rw [hcard] at hlt
    have ht0 : 0 < v t.prod := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (Multiset.prod_ne_zero fun h0 => hs0 0 (Multiset.mem_of_le hts h0) rfl))
    calc v t.prod * a ^ n < v t.prod * v (s - t).prod := mul_lt_mul_of_pos_left hlt ht0
      _ = v s.prod := by rw [← map_mul, ← Multiset.prod_add, ← hsplit]
  · push Not at hnc
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card]),
      map_zero, zero_mul]
    exact hsprod

/-- **The terms of the Taylor formula.** Under the hypotheses of `valuation_aeval_hasseDeriv_mul_pow_lt` and `v τ ≤ a`, each term `∂^[n] f (η) τ ^ n` with `n ≥ 1` has `v(∂^[n] f (η) τ ^ n) < v(f(η))`. -/
theorem valuation_aeval_hasseDeriv_mul_pow_lt' {η τ : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) (hτ : v τ ≤ a) {f : K[X]} (hf : f ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) : v (aeval η (hasseDeriv n f) * τ ^ n) < v (aeval η f) := by
  rw [map_mul, map_pow]
  calc v (aeval η (hasseDeriv n f)) * v τ ^ n ≤ v (aeval η (hasseDeriv n f)) * a ^ n := by
        gcongr
    _ < _ := valuation_aeval_hasseDeriv_mul_pow_lt hη hf hn

/-- **Lemma 2.2(3) of note 44 for rational functions.** Under the hypotheses of `valuation_aeval_add_sub_lt`, for nonzero `P`, `Q ∈ K[X]`, `v(P(η + τ)/Q(η + τ) - P(η)/Q(η)) < v(P(η)/Q(η))`. -/
theorem valuation_div_aeval_sub_lt {η τ : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) (hτ : v τ < a) {p q : K[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    v (aeval (η + τ) p / aeval (η + τ) q - aeval η p / aeval η q) <
      v (aeval η p / aeval η q) := by
  have ht := transcendental_of_forall_lt hη
  have hP := valuation_aeval_add_sub_lt hη hτ hp
  have hQ := valuation_aeval_add_sub_lt hη hτ hq
  have hQ0 : aeval η q ≠ 0 := fun h0 => ht ⟨q, hq, h0⟩
  have hP0 : aeval η p ≠ 0 := fun h0 => ht ⟨p, hp, h0⟩
  have hQ' : v (aeval (η + τ) q) = v (aeval η q) := Valuation.map_eq_of_sub_lt v hQ
  have hQ'0 : aeval (η + τ) q ≠ 0 := fun h0 =>
    (transcendental_add_of_forall_lt hη hτ) ⟨q, hq, h0⟩
  have hvQ : 0 < v (aeval η q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hQ0)
  have hvP : 0 < v (aeval η p) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hP0)
  have hnum : aeval (η + τ) p * aeval η q - aeval (η + τ) q * aeval η p =
      (aeval (η + τ) p - aeval η p) * aeval η q -
        aeval η p * (aeval (η + τ) q - aeval η q) := by ring
  have hN : v ((aeval (η + τ) p - aeval η p) * aeval η q -
      aeval η p * (aeval (η + τ) q - aeval η q)) < v (aeval η p) * v (aeval η q) := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right hP hvQ
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left hQ hvP
  rw [div_sub_div _ _ hQ'0 hQ0, hnum, map_div₀, map_div₀, map_mul, hQ',
    ← mul_div_mul_right (v (aeval η p)) (v (aeval η q)) hvQ.ne', div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hN (zero_lt_iff.mpr (inv_ne_zero (mul_ne_zero hvQ.ne' hvQ.ne')))

/-- **Lemma 2.2(4) of note 44, the Taylor isometry.** Let `Ω` be algebraically closed, let `a < v(η - b)` for each `b ∈ Ω` algebraic over `K`, and let `v τ < a`. In additive notation, `ν(η - b) < α` for each `b` algebraic over `K` and `ν(τ) > α`. Then there is a `K`-isomorphism `e : K(η) → K(η + τ)` with `e(η) = η + τ` (so `e(y(η)) = y(η + τ)`), `v(e y) = v(y)` for each `y`, and `v(e y - y) < v(y)` for each `y ≠ 0`. So `e` is an isomorphism of valued fields. -/
theorem taylor_isometry {η τ : Ω} {a : Γ₀}
    (hη : ∀ b : Ω, IsAlgebraic K b → a < v (η - b)) (hτ : v τ < a) :
    ∃ e : IntermediateField.adjoin K {η} ≃ₐ[K] IntermediateField.adjoin K {η + τ},
      (e (IntermediateField.AdjoinSimple.gen K η) : Ω) = η + τ ∧
      ∀ y, v (e y : Ω) = v (y : Ω) ∧ (y ≠ 0 → v ((e y : Ω) - y) < v (y : Ω)) := by
  have ht := transcendental_of_forall_lt hη
  have ht' := transcendental_add_of_forall_lt hη hτ
  set A := RatFunc.algEquivOfTranscendental η ht
  set B := RatFunc.algEquivOfTranscendental (η + τ) ht'
  refine ⟨A.symm.trans B, ?_, fun y => ?_⟩
  · have hgen : IntermediateField.AdjoinSimple.gen K η = A RatFunc.X := by
      ext
      simp [A]
    rw [hgen, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    simp [B]
  · obtain ⟨r, rfl⟩ := A.surjective y
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    have hstrict : r ≠ 0 → v ((B r : Ω) - A r) < v (A r : Ω) := by
      intro hr
      rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply]
      exact valuation_div_aeval_sub_lt hη hτ (RatFunc.num_ne_zero hr) (RatFunc.denom_ne_zero r)
    refine ⟨?_, fun hy => hstrict fun hr => hy (by rw [hr, map_zero])⟩
    by_cases hr : r = 0
    · simp [hr]
    · exact Valuation.map_eq_of_sub_lt v (hstrict hr)

end Taylor

end Singularity.General.G6Defect
