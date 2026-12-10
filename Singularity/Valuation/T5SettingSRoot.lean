/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingS
import Singularity.Valuation.T1HenselExtension
import Singularity.Valuation.T1HenselizationDense

/-!
# The roots of `g` in Setting S

This file is Level 7 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678), box G2. It proves Proposition 3.59.4 of Volume 9 of the handbook: in Setting S (`Singularity.T5SettingS.SettingS`), the roots of `g` are limits of the pseudo Cauchy sequence (pCs), `g` is irreducible over the henselization `Eʰ` of `E`, the extension `Eʰ(η)/Eʰ` is immediate of degree `d = deg g`, and `d = p ^ e` with `e ≥ 1` from the theorem of Ostrowski.

The field `Ω` is algebraically closed, and `Eʰ` is `Singularity.henselization W.valuation E`. The values are in multiplicative notation.

1. **No limit in `Eʰ`** (part 1). An element `b ∈ Eʰ` that is a limit gives, by the density of `E` in `Eʰ` (`Singularity.exists_valuation_sub_lt_of_mem_henselization`) and the finite breadth, a limit in `E` (`SettingS.not_isPseudoLimit_of_mem_henselization`).
2. **Small degrees over `Eʰ`** (part 2). Each nonzero `f ∈ Eʰ[X]` of degree `< d` has an eventually constant value along `c` (`SettingS.isEventuallyConstValue_of_natDegree_lt`). The coefficients of `f` are approximated by elements of `E`. A lower bound for the value of `f` along `c` comes from the roots of `f`: a root that is a limit has the distance `v(t - c n)`, which is bounded below by the finite breadth, and the distance to another root is eventually constant (`exists_eventually_le_eval`).
3. **Irreducibility** (part 3). The polynomial `g` is irreducible over `Eʰ` (`SettingS.irreducible_mapHenselization`), and `d ≥ 2` (`SettingS.two_le_natDegree`).
4. **The roots are limits** (part 4). Some root of `g` is a limit, because otherwise the value of `g` along `c` is eventually constant. Conjugates over the henselian field `Eʰ` have the same distances to the elements of `Eʰ` (`valuation_sub_eq_of_isConjRoot`), so each root of `g` is a limit (`SettingS.isPseudoLimit_of_aeval_eq_zero`). Then `v(g(c n)) = v(t - c n) ^ d` (`SettingS.valuation_aeval_eq_pow`), `v(b - η) = v(t - b)` for `b ∈ Eʰ` (`SettingS.valuation_sub_eq_of_mem_henselization`), `v(g(b)) = v(t - b) ^ d` (`SettingS.valuation_aeval_of_mem_henselization`), and `v(g(t)) < v(g(b))` (`SettingS.valuation_aeval_lt`).
5. **An immediate extension of degree `d`** (part 5). For each root `η` of `g`, the minimal polynomial of `η` over `Eʰ` is `g` (`SettingS.minpoly_eq`), so `[Eʰ(η) : Eʰ] = d` (`SettingS.finrank_adjoin`). For `f ∈ Eʰ[X]` nonzero of degree `< d` we have `v(f(η) - f(c n)) < v(f(c n))` for all large `n` (`SettingS.eventually_valuation_aeval_sub_lt`), so `Eʰ(η)/Eʰ` is immediate (`SettingS.isImmediateOver_adjoin`).
6. **The defect** (part 6). The theorem of Ostrowski is not in Mathlib. It is the named hypothesis `OstrowskiImmediate`, which holds when `Ω` is algebraically closed and `p` is the characteristic exponent of the residue field (`Singularity.T5SettingS.ostrowskiImmediate_holds` in `Singularity.Valuation.T5OstrowskiImmediate`). With it, `d = p ^ e` with `e ≥ 1` (`SettingS.exists_eq_prime_pow`). So `Eʰ(η)/Eʰ` is immediate of degree `p ^ e`, and its defect is `d`.

## Main results

* `SettingS.not_isPseudoLimit_of_mem_henselization`: part 1.
* `SettingS.isEventuallyConstValue_of_natDegree_lt`: part 2.
* `SettingS.irreducible_mapHenselization` and `SettingS.two_le_natDegree`: part 3.
* `SettingS.isPseudoLimit_of_aeval_eq_zero`, `SettingS.valuation_aeval_eq_pow`, `SettingS.valuation_sub_eq_of_mem_henselization`, `SettingS.valuation_aeval_of_mem_henselization`, `SettingS.valuation_aeval_lt_pow` and `SettingS.valuation_aeval_lt`: part 4.
* `SettingS.minpoly_eq`, `SettingS.finrank_adjoin`, `SettingS.eventually_valuation_aeval_sub_lt` and `SettingS.isImmediateOver_adjoin`: part 5.
* `SettingS.exists_eq_prime_pow`: part 6, from the hypothesis `OstrowskiImmediate`.

## What is not proved

* The theorem of Ostrowski (Volume 3, Theorem 3.1.4, of the handbook, quoted from [Kuh-book]) is not proved in this file. It is the hypothesis `OstrowskiImmediate`, and only part 6 uses it. The later file `Singularity.Valuation.T5OstrowskiImmediate` proves it (`ostrowskiImmediate_holds`).
* The file does not define the defect. Part 6 gives the degree `p ^ e` and the immediate extension, and the defect `d / (e f) = d` is the definition of Volume 3, Definition 3.2.1.

## References

* The handbook, Volume 9, Proposition 3.59.4 (the root of `g` and the defect).
* The handbook, Volume 9, Theorem 4.2.11, part 3 (density in the henselization), and fact (b) of Section 3.45 (unique extension of the valuation to a henselian field).
* The handbook, Volume 3, Theorem 3.1.4 (Ostrowski) and Definition 3.2.1 (the defect).
* The plan of Target T5 (issue #678): the box G2.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5SettingS

/-! ### Products of distances -/

section Products

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- **A lower bound for a product.** Let each `a ∈ s` have `y ≠ 0` with `v y ≤ v(c n - a)` for all large `n`. Then there is `y ≠ 0` with `v y ≤ v(∏ (c n - a))` for all large `n`. -/
theorem exists_eventually_le_prod {c : ℕ → Ω} (s : Multiset Ω)
    (h : ∀ a ∈ s, ∃ y : Ω, y ≠ 0 ∧ ∀ᶠ n in Filter.atTop, W.valuation y ≤ W.valuation (c n - a)) :
    ∃ y : Ω, y ≠ 0 ∧ ∀ᶠ n in Filter.atTop,
      W.valuation y ≤ W.valuation ((s.map fun a => c n - a).prod) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, Filter.Eventually.of_forall fun n => by simp⟩
  | cons a s ih =>
    obtain ⟨y₁, hy₁, h₁⟩ := h a (Multiset.mem_cons_self a s)
    obtain ⟨y₂, hy₂, h₂⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨y₁ * y₂, mul_ne_zero hy₁ hy₂, ?_⟩
    filter_upwards [h₁, h₂] with n hn₁ hn₂
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
    exact mul_le_mul' hn₁ hn₂

/-- **An eventually constant product.** Let `v(c n - a) = v(b a)` for all large `n`, for each `a ∈ s`. Then `v(∏ (c n - a)) = v(∏ b a)` for all large `n`. -/
theorem eventually_prod_eq {c : ℕ → Ω} (s : Multiset Ω) (b : Ω → Ω)
    (h : ∀ a ∈ s, ∀ᶠ n in Filter.atTop, W.valuation (c n - a) = W.valuation (b a)) :
    ∀ᶠ n in Filter.atTop,
      W.valuation ((s.map fun a => c n - a).prod) = W.valuation ((s.map b).prod) := by
  induction s using Multiset.induction_on with
  | empty => exact Filter.Eventually.of_forall fun n => by simp
  | cons a s ih =>
    filter_upwards [h a (Multiset.mem_cons_self a s),
      ih fun x hx => h x (Multiset.mem_cons_of_mem hx)] with n hn₁ hn₂
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, map_mul,
      map_mul, hn₁, hn₂]

/-- **A small change of the factors of a product.** If `v(x a - y a) < v(y a)` for each `a ∈ s`, then `v(∏ x a - ∏ y a) < v(∏ y a)`. -/
theorem valuation_prod_sub_prod_lt (s : Multiset Ω) (x y : Ω → Ω)
    (h : ∀ a ∈ s, W.valuation (x a - y a) < W.valuation (y a)) :
    W.valuation ((s.map x).prod - (s.map y).prod) < W.valuation ((s.map y).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hY : 0 < W.valuation ((s.map y).prod) := lt_of_le_of_lt zero_le hs
    have hya : 0 < W.valuation (y a) := lt_of_le_of_lt zero_le ha
    have hXY : W.valuation ((s.map x).prod) = W.valuation ((s.map y).prod) := by
      have h1 := W.valuation.map_add_eq_of_lt_right hs
      rwa [sub_add_cancel] at h1
    rw [show x a * (s.map x).prod - y a * (s.map y).prod =
        (x a - y a) * (s.map x).prod + y a * ((s.map x).prod - (s.map y).prod) by ring]
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul, map_mul, hXY]
      exact mul_lt_mul_of_pos_right ha hY
    · rw [map_mul, map_mul]
      exact mul_lt_mul_of_pos_left hs hya

/-- **A bound for a product.** If `v(x a) ≤ v r` for each `a ∈ s`, then `v(∏ x a) ≤ v(r) ^ |s|`. -/
theorem valuation_prod_le_pow (s : Multiset Ω) (x : Ω → Ω) {r : Ω}
    (h : ∀ a ∈ s, W.valuation (x a) ≤ W.valuation r) :
    W.valuation ((s.map x).prod) ≤ W.valuation r ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul' (h a (Multiset.mem_cons_self a s))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

/-- **A strict bound for a product.** If `s` is not empty, `r ≠ 0` and `v(x a) < v r` for each `a ∈ s`, then `v(∏ x a) < v(r) ^ |s|`. -/
theorem valuation_prod_lt_pow (s : Multiset Ω) (x : Ω → Ω) {r : Ω} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : ∀ a ∈ s, W.valuation (x a) < W.valuation r) :
    W.valuation ((s.map x).prod) < W.valuation r ^ Multiset.card s := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem ha
  have hr0 : 0 < W.valuation r := zero_lt_iff.2 (W.valuation.ne_zero_iff.2 hr)
  rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.card_cons, pow_succ']
  calc W.valuation (x a) * W.valuation ((s'.map x).prod)
      ≤ W.valuation (x a) * W.valuation r ^ Multiset.card s' :=
        mul_le_mul' le_rfl (valuation_prod_le_pow W s' x fun b hb =>
          (h b (Multiset.mem_cons_of_mem hb)).le)
    _ < W.valuation r * W.valuation r ^ Multiset.card s' :=
        mul_lt_mul_of_pos_right (h a (Multiset.mem_cons_self a s')) (pow_pos hr0 _)

/-- **The values of a pCs are bounded.** Let `t` be a limit of the sequence `c`. There is `m ≠ 0` with `1 ≤ v m` and `v(c n) ≤ v m` for each `n`. Indeed `v(c n) ≤ max (v(c 0)) (v(t - c 0))`, because `v(c n - c 0) = v(t - c 0)` for `n ≥ 1`. -/
theorem exists_valuation_le_of_isPseudoLimit {c : ℕ → Ω} {t : Ω} (ht : IsPseudoLimit W c t) :
    ∃ m : Ω, m ≠ 0 ∧ 1 ≤ W.valuation m ∧ ∀ n, W.valuation (c n) ≤ W.valuation m := by
  have hle : ∀ n, W.valuation (c n) ≤ max (W.valuation (c 0)) (W.valuation (t - c 0)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_max_left _ _
    · have h1 := W.valuation.map_add (c 0) (c n - c 0)
      rw [← ht 0 n hn, show c 0 + (c n - c 0) = c n by ring] at h1
      exact h1
  by_cases h1 : max (W.valuation (c 0)) (W.valuation (t - c 0)) ≤ 1
  · exact ⟨1, one_ne_zero, (map_one _).ge, fun n => (hle n).trans (h1.trans (map_one _).ge)⟩
  · push Not at h1
    have hm : ∃ m : Ω, W.valuation m = max (W.valuation (c 0)) (W.valuation (t - c 0)) := by
      rcases max_choice (W.valuation (c 0)) (W.valuation (t - c 0)) with h | h
      · exact ⟨c 0, h.symm⟩
      · exact ⟨t - c 0, h.symm⟩
    obtain ⟨m, hm⟩ := hm
    refine ⟨m, fun h0 => ?_, by rw [hm]; exact h1.le, fun n => by rw [hm]; exact hle n⟩
    rw [h0, map_zero] at hm
    rw [← hm] at h1
    exact absurd h1 (not_lt.2 zero_le)

/-- **A nonzero factor does not change the constancy.** If the value of `f * C r` along `a` is eventually constant and `r ≠ 0`, then the value of `f` along `a` is eventually constant. -/
theorem IsEventuallyConstValue.of_mul_C {R : Type*} [Field R] [Algebra R Ω] {a : ℕ → Ω}
    {f : R[X]} {r : R} (hr : r ≠ 0) (h : IsEventuallyConstValue W a (f * C r)) :
    IsEventuallyConstValue W a f := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [map_mul, aeval_C] at h1
  exact mul_right_cancel₀ (W.valuation.ne_zero_iff.2 ((map_ne_zero (algebraMap R Ω)).2 hr)) h1

end Products

/-! ### Roots and conjugates -/

section Roots

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **A monic polynomial is the product of its linear factors.** For a monic `P` over a field `R ⊆ Ω` and `x ∈ Ω`, `P(x) = ∏ (x - a)` over the roots `a` of `P` in `Ω`, with multiplicity. -/
theorem aeval_eq_prod_roots_of_monic {R : Type*} [Field R] [Algebra R Ω] {P : R[X]}
    (hP : P.Monic) (x : Ω) :
    aeval x P = ((P.map (algebraMap R Ω)).roots.map fun a => x - a).prod := by
  rw [T5Perturb.aeval_eq_eval_map, T5Perturb.eval_eq_prod_roots, (hP.map _).leadingCoeff,
    one_mul]

omit [IsAlgClosed Ω] in
/-- **The roots in `Ω`.** For `P ≠ 0` over a field `R ⊆ Ω`, an element `a ∈ Ω` is a root of `P` in `Ω` if and only if `P(a) = 0`. -/
theorem mem_roots_iff {R : Type*} [Field R] [Algebra R Ω] {P : R[X]} (hP : P ≠ 0) {a : Ω} :
    a ∈ (P.map (algebraMap R Ω)).roots ↔ aeval a P = 0 := by
  rw [mem_roots_map hP, aeval_def]

/-- **The number of roots.** A polynomial `P` over a field `R ⊆ Ω` has `deg P` roots in `Ω`, with multiplicity. -/
theorem card_roots_map {R : Type*} [Field R] [Algebra R Ω] (P : R[X]) :
    Multiset.card (P.map (algebraMap R Ω)).roots = P.natDegree := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

/-- **Equal distances to the roots.** Let `P` be monic over a field `R ⊆ Ω`, and let `v(x - a) = v r` for each root `a` of `P` in `Ω`. Then `v(P(x)) = v(r) ^ deg P`. -/
theorem valuation_aeval_eq_pow_of_roots {R : Type*} [Field R] [Algebra R Ω] {P : R[X]}
    (hP : P.Monic) (x : Ω) {r : Ω}
    (h : ∀ a ∈ (P.map (algebraMap R Ω)).roots, W.valuation (x - a) = W.valuation r) :
    W.valuation (aeval x P) = W.valuation r ^ P.natDegree := by
  rw [aeval_eq_prod_roots_of_monic hP, map_multiset_prod, Multiset.map_map]
  have hrep : (P.map (algebraMap R Ω)).roots.map (W.valuation ∘ fun a => x - a) =
      Multiset.replicate (Multiset.card (P.map (algebraMap R Ω)).roots) (W.valuation r) := by
    rw [Multiset.eq_replicate]
    refine ⟨Multiset.card_map _ _, fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    exact h a ha
  rw [hrep, Multiset.prod_replicate, card_roots_map]

/-- **A lower bound along a pCs** (the roots of a polynomial). Let `t` be a limit of the pCs `c`, let `y_b ≠ 0` bound the breadth: `v y_b ≤ v(t - c n)` for each `n`. Then for each nonzero `P` over `Ω` there is `y ≠ 0` with `v y ≤ v(P(c n))` for all large `n`. A root `a` of `P` that is a limit has `v(c n - a) = v(t - c n) ≥ v y_b`, and for another root `v(c n - a)` is eventually `v(t - a) ≠ 0`. -/
theorem exists_eventually_le_eval {c : ℕ → Ω} {t : Ω} (hc : IsPseudoCauchySeq W c)
    (ht : IsPseudoLimit W c t) {yb : Ω} (hyb : yb ≠ 0)
    (hb : ∀ n, W.valuation yb ≤ W.valuation (t - c n)) {P : Polynomial Ω} (hP : P ≠ 0) :
    ∃ y : Ω, y ≠ 0 ∧ ∀ᶠ n in Filter.atTop, W.valuation y ≤ W.valuation (P.eval (c n)) := by
  have hroots : ∀ a ∈ P.roots, ∃ y : Ω, y ≠ 0 ∧
      ∀ᶠ n in Filter.atTop, W.valuation y ≤ W.valuation (c n - a) := by
    intro a _
    by_cases ha : IsPseudoLimit W c a
    · refine ⟨yb, hyb, Filter.Eventually.of_forall fun n => ?_⟩
      rw [Valuation.map_sub_swap, IsPseudoLimit.valuation_sub_eq W ha ht n]
      exact hb n
    · obtain ⟨N, hN⟩ := eventually_valuation_sub_eq_of_not_isPseudoLimit W hc ht ha
      refine ⟨t - a, fun h0 => ?_, Filter.eventually_atTop.2 ⟨N, fun n hn => (hN n hn).1.ge⟩⟩
      obtain rfl := sub_eq_zero.1 h0
      exact ha ht
  obtain ⟨y, hy, h⟩ := exists_eventually_le_prod W P.roots hroots
  refine ⟨P.leadingCoeff * y, mul_ne_zero (leadingCoeff_ne_zero.2 hP) hy, ?_⟩
  filter_upwards [h] with n hn
  rw [T5Perturb.eval_eq_prod_roots, map_mul, map_mul]
  exact mul_le_mul' le_rfl hn

/-- **The field is in its henselization.** -/
theorem le_henselization (E : IntermediateField K Ω) : E ≤ henselization W.valuation E :=
  (isHenselizationIn_henselization W.valuation E).le

/-- **The henselization is henselian.** The valuation ring of `W` in `Eʰ` is a henselian local ring. -/
theorem henselianLocalRing_henselization (E : IntermediateField K Ω) :
    HenselianLocalRing (W.comap (algebraMap (henselization W.valuation E) Ω)) := by
  have h := (isHenselizationIn_henselization W.valuation E).isHenselianIn
  unfold IsHenselianIn at h
  rwa [ValuationSubring.valuationSubring_valuation] at h

/-- **Conjugates have the same distances** (fact (b) of Section 3.45 of Volume 9 of the handbook). Let `W ∩ H` be henselian, let `α` be integral over `H`, and let `α'` be a conjugate of `α` over `H`. Then `v(b - α') = v(b - α)` for each `b ∈ H`, because `α' - b` is a conjugate of `α - b`. -/
theorem valuation_sub_eq_of_isConjRoot {H : IntermediateField K Ω}
    [HenselianLocalRing (W.comap (algebraMap H Ω))] {α α' b : Ω} (hα : IsIntegral H α)
    (h : IsConjRoot H α α') (hb : b ∈ H) : W.valuation (b - α') = W.valuation (b - α) := by
  have h' := h.sub_algebraMap (⟨b, hb⟩ : H)
  have hint : IsIntegral H (α - algebraMap H Ω ⟨b, hb⟩) := hα.sub isIntegral_algebraMap
  have h2 := valuation_eq_of_isConjRoot_of_henselian W hint h'
  calc W.valuation (b - α') = W.valuation (α' - algebraMap H Ω ⟨b, hb⟩) :=
        W.valuation.map_sub_swap _ _
    _ = W.valuation (α - algebraMap H Ω ⟨b, hb⟩) := h2
    _ = W.valuation (b - α) := W.valuation.map_sub_swap _ _

omit [IsAlgClosed Ω] in
/-- **A polynomial over a smaller field.** For `E ≤ F` and `p ∈ E[X]`, the image of `p` in `F[X]` has the same values in `Ω`. -/
theorem aeval_map_inclusion {E F : IntermediateField K Ω} (h : E ≤ F) (p : E[X]) (x : Ω) :
    aeval x (p.map (inclusion h).toRingHom) = aeval x p := by
  have hcomp : (algebraMap F Ω).comp (inclusion h).toRingHom = algebraMap E Ω :=
    RingHom.ext fun _ => rfl
  rw [aeval_def, eval₂_map, hcomp, aeval_def]

omit [IsAlgClosed Ω] in
/-- **The roots over a smaller field.** For `E ≤ F` and `p ∈ E[X]`, the image of `p` in `F[X]` has the same roots in `Ω`. -/
theorem map_map_inclusion {E F : IntermediateField K Ω} (h : E ≤ F) (p : E[X]) :
    (p.map (inclusion h).toRingHom).map (algebraMap F Ω) = p.map (algebraMap E Ω) := by
  have hcomp : (algebraMap F Ω).comp (inclusion h).toRingHom = algebraMap E Ω :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.map_map, hcomp]

/-- **The polynomial `g` over the henselization.** The image of `g ∈ E[X]` in `Eʰ[X]`. -/
noncomputable abbrev mapHenselization {E : IntermediateField K Ω} (g : E[X]) :
    (henselization W.valuation E)[X] :=
  g.map (inclusion (le_henselization W E)).toRingHom

/-- **The degree over the henselization.** The image of `g` in `Eʰ[X]` has the degree of `g`. -/
theorem natDegree_mapHenselization {E : IntermediateField K Ω} (g : E[X]) :
    (mapHenselization W g).natDegree = g.natDegree :=
  natDegree_map _

end Roots

/-! ### The theorem of Ostrowski -/

/-- **The theorem of Ostrowski for immediate extensions** (Volume 3, Theorem 3.1.4, of the handbook, quoted from [Kuh-book]). Let `H` be a henselian intermediate field of `Ω/K` and let `x` be integral over `H` with `H(x)/H` immediate. Then `[H(x) : H] = p ^ e` for some `e`, where `p` is the characteristic exponent of the residue field. The degree is the product of the defect, the ramification index and the residue degree, and the last two are 1.

This is a hypothesis, not an axiom. The theorem is not in Mathlib. It holds when `Ω` is algebraically closed and `p` is the characteristic exponent of the residue field of `W` (`ostrowskiImmediate_holds` in `Singularity.Valuation.T5OstrowskiImmediate`, from Theorem 4.4.4 of Volume 10). Only part 6 of Proposition 3.59.4 (`SettingS.exists_eq_prime_pow`) uses it. -/
structure OstrowskiImmediate (p : ℕ) (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (W : ValuationSubring Ω) : Prop where
  /-- The degree of an immediate simple extension of a henselian field is a power of `p`. -/
  natDegree_minpoly : ∀ H : IntermediateField K Ω, IsHenselianIn W.valuation H → ∀ x : Ω,
    IsIntegral H x → IsImmediateOver W H ((adjoin H {x}).restrictScalars K) →
      ∃ e : ℕ, (minpoly H x).natDegree = p ^ e

/-! ### Proposition 3.59.4 -/

namespace SettingS

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {E : IntermediateField K Ω} {t : Ω} {c : ℕ → Ω} {g : E[X]}

/-- **The pCs lies in the henselization.** -/
theorem mem_henselization (S : SettingS W E t c g) (n : ℕ) :
    c n ∈ henselization W.valuation E :=
  le_henselization W E (S.mem n)

/-- **No limit in the henselization** (Volume 9, Proposition 3.59.4, part 1, of the handbook). In Setting S, no element of `Eʰ` is a limit of `c`. Let `b ∈ Eʰ` be a limit, and let `y ≠ 0` bound the breadth. By density there is `e ∈ E` with `v(b - e) < v y`. Then `v(t - e) ≤ v(t - c n)` for each `n`, so `e` is a limit in `E`. -/
theorem not_isPseudoLimit_of_mem_henselization (S : SettingS W E t c g) {b : Ω}
    (hb : b ∈ henselization W.valuation E) : ¬ IsPseudoLimit W c b := by
  intro hlim
  obtain ⟨y, hy0, hy⟩ := S.exists_bound
  obtain ⟨e, he, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W S.arch E hb hy0
  refine S.noLimit e he (isPseudoLimit_of_le W S.isPseudoCauchy S.isPseudoLimit fun n => ?_)
  rw [show t - e = (t - b) + (b - e) by ring]
  exact W.valuation.map_add_le
    (IsPseudoLimit.valuation_sub_lt W S.isPseudoCauchy hlim S.isPseudoLimit n).le
    (hlt.le.trans (hy n))

/-- **Small degrees over the henselization** (Volume 9, Proposition 3.59.4, part 2, of the handbook). In Setting S, each nonzero `f ∈ Eʰ[X]` of degree `< d` has an eventually constant value along `c`. Let `y₀ ≠ 0` be an eventual lower bound for `v(f(c n))` (`exists_eventually_le_eval`) and let `v(c n) ≤ v m` with `1 ≤ v m`. Approximate each coefficient of `f` by an element of `E` up to `y₀ m ^ (-deg f)`. The result `f_E ∈ E[X]` has degree `< d` and `v(f(c n) - f_E(c n)) < v y₀`, so `v(f_E(c n)) = v(f(c n))` for all large `n`. By the minimality of `d`, the value of `f_E` is eventually constant. -/
theorem isEventuallyConstValue_of_natDegree_lt (S : SettingS W E t c g)
    {f : (henselization W.valuation E)[X]} (hf : f ≠ 0) (hd : f.natDegree < g.natDegree) :
    IsEventuallyConstValue W c f := by
  classical
  obtain ⟨yb, hyb0, hyb⟩ := S.exists_bound
  obtain ⟨y₀, hy₀, hlow⟩ := exists_eventually_le_eval W S.isPseudoCauchy S.isPseudoLimit hyb0 hyb
    (Polynomial.map_ne_zero hf : f.map (algebraMap (henselization W.valuation E) Ω) ≠ 0)
  obtain ⟨m, hm0, hm1, hm⟩ := exists_valuation_le_of_isPseudoLimit W S.isPseudoLimit
  have hwm0 : W.valuation m ≠ 0 := W.valuation.ne_zero_iff.2 hm0
  have hε0 : y₀ * (m ^ f.natDegree)⁻¹ ≠ 0 := mul_ne_zero hy₀ (inv_ne_zero (pow_ne_zero _ hm0))
  have happrox : ∀ j : ℕ, ∃ e ∈ E,
      W.valuation ((f.coeff j : Ω) - e) < W.valuation (y₀ * (m ^ f.natDegree)⁻¹) := fun j =>
    exists_valuation_sub_lt_of_mem_henselization W S.arch E (f.coeff j).2 hε0
  choose e he hel using happrox
  set fE : E[X] := ∑ j ∈ Finset.range (f.natDegree + 1), C (⟨e j, he j⟩ : E) * X ^ j with hfE
  have hfEdeg : fE.natDegree < g.natDegree := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_) hd
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hdiff : ∀ n, W.valuation (aeval (c n) f - aeval (c n) fE) < W.valuation y₀ := by
    intro n
    have h1 : aeval (c n) f - aeval (c n) fE =
        ∑ j ∈ Finset.range (f.natDegree + 1), ((f.coeff j : Ω) - e j) * c n ^ j := by
      rw [aeval_eq_sum_range, hfE, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, sub_mul]
      rfl
    rw [h1]
    refine W.valuation.map_sum_lt (W.valuation.ne_zero_iff.2 hy₀) fun j hj => ?_
    have hj' : j ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [map_mul, map_pow]
    calc W.valuation ((f.coeff j : Ω) - e j) * W.valuation (c n) ^ j
        ≤ W.valuation ((f.coeff j : Ω) - e j) * W.valuation m ^ f.natDegree :=
          mul_le_mul' le_rfl ((pow_le_pow_left₀ zero_le (hm n) j).trans
            (pow_le_pow_right' hm1 hj'))
      _ < W.valuation (y₀ * (m ^ f.natDegree)⁻¹) * W.valuation m ^ f.natDegree :=
          mul_lt_mul_of_pos_right (hel j) (pow_pos (zero_lt_iff.2 hwm0) _)
      _ = W.valuation y₀ := by
          rw [map_mul, map_inv₀, map_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hwm0),
            mul_one]
  have hagree : ∀ᶠ n in Filter.atTop,
      W.valuation (aeval (c n) fE) = W.valuation (aeval (c n) f) := by
    filter_upwards [hlow] with n hn
    rw [eval_map_algebraMap] at hn
    have hlt := (hdiff n).trans_le hn
    rw [show aeval (c n) fE = -(aeval (c n) f - aeval (c n) fE) + aeval (c n) f by ring]
    exact W.valuation.map_add_eq_of_lt_right (by rwa [Valuation.map_neg])
  have hfE0 : fE ≠ 0 := by
    intro h0
    obtain ⟨n, hn1, hn2⟩ := (hagree.and hlow).exists
    rw [h0, map_zero, map_zero] at hn1
    rw [eval_map_algebraMap, ← hn1] at hn2
    exact hy₀ (W.valuation.zero_iff.1 (le_antisymm hn2 zero_le))
  have hconst : IsEventuallyConstValue W c fE :=
    IsEventuallyConstValue.of_mul_C W (inv_ne_zero (leadingCoeff_ne_zero.2 hfE0))
      (S.minimal _ (monic_mul_leadingCoeff_inv hfE0)
        (by rwa [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hfE0))]))
  obtain ⟨N₁, hN₁⟩ := hconst
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hagree
  have key : ∀ n, max N₁ N₂ ≤ n →
      W.valuation (aeval (c n) f) = W.valuation (aeval (c N₁) fE) := fun n hn =>
    (hN₂ n (le_of_max_le_right hn)).symm.trans (hN₁ n (le_of_max_le_left hn))
  exact ⟨max N₁ N₂, fun n hn => (key n hn).trans (key _ le_rfl).symm⟩

/-- **A root of small degree is not a limit.** In Setting S, let `f ∈ Eʰ[X]` be nonzero of degree `< d`. Then no root `a` of `f` is a limit of `c`. Otherwise each conjugate of `a` over `Eʰ` has the distance `v(t - c n)` to `c n`, so the minimal polynomial `m` of `a` over `Eʰ` has `v(m(c n)) = v(t - c n) ^ deg m`. This value decreases strictly, and this contradicts part 2. -/
theorem not_isPseudoLimit_of_aeval_eq_zero (S : SettingS W E t c g)
    {f : (henselization W.valuation E)[X]} (hf : f ≠ 0) (hd : f.natDegree < g.natDegree) {a : Ω}
    (ha : aeval a f = 0) : ¬ IsPseudoLimit W c a := by
  intro hlim
  have := henselianLocalRing_henselization W E
  have hint : IsIntegral (henselization W.valuation E) a := IsAlgebraic.isIntegral ⟨f, hf, ha⟩
  have hm0 := minpoly.ne_zero hint
  have hmdeg : (minpoly (henselization W.valuation E) a).natDegree < g.natDegree :=
    lt_of_le_of_lt (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hf ha)) hd
  obtain ⟨N, hN⟩ := S.isEventuallyConstValue_of_natDegree_lt hm0 hmdeg
  have hval : ∀ n, W.valuation (aeval (c n) (minpoly (henselization W.valuation E) a)) =
      W.valuation (t - c n) ^ (minpoly (henselization W.valuation E) a).natDegree := by
    intro n
    refine valuation_aeval_eq_pow_of_roots W (minpoly.monic hint) _ fun b hb => ?_
    have hconj := isConjRoot_of_aeval_eq_zero hint ((mem_roots_iff hm0).1 hb)
    rw [valuation_sub_eq_of_isConjRoot W hint hconj (S.mem_henselization n),
      Valuation.map_sub_swap]
    exact IsPseudoLimit.valuation_sub_eq W hlim S.isPseudoLimit n
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [hval, hval] at h1
  exact (pow_lt_pow_left₀ (S.isPseudoLimit.strictAnti S.isPseudoCauchy (Nat.lt_succ_self N))
    zero_le (minpoly.natDegree_pos hint).ne').ne h1

/-- **The values of `g` over the henselization.** The image of `g` in `Eʰ[X]` has the values of `g`. -/
theorem aeval_mapHenselization (x : Ω) : aeval x (mapHenselization W g) = aeval x g :=
  aeval_map_inclusion _ g x

/-- **Irreducibility over the henselization** (Volume 9, Proposition 3.59.4, part 3, of the handbook). In Setting S, `g` is irreducible over `Eʰ`. A factorization into two monic factors of positive degree gives two factors of degree `< d`, whose values are eventually constant by part 2. Then the value of `g` is eventually constant. -/
theorem irreducible_mapHenselization (S : SettingS W E t c g) :
    Irreducible (mapHenselization W g) := by
  refine ((S.monic.map _).irreducible_iff_natDegree).2
    ⟨fun h1 => ?_, fun f₁ f₂ hf₁ hf₂ hprod => ?_⟩
  · apply S.not_eventuallyConst
    refine ⟨0, fun n _ => ?_⟩
    rw [← aeval_mapHenselization (W := W) (g := g) (c n),
      ← aeval_mapHenselization (W := W) (g := g) (c 0)]
    dsimp only [mapHenselization]
    rw [h1]
    simp
  · by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    have hdeg := congrArg natDegree hprod
    rw [natDegree_mul hf₁.ne_zero hf₂.ne_zero, natDegree_mapHenselization] at hdeg
    obtain ⟨N₁, hN₁⟩ := S.isEventuallyConstValue_of_natDegree_lt hf₁.ne_zero (by omega)
    obtain ⟨N₂, hN₂⟩ := S.isEventuallyConstValue_of_natDegree_lt hf₂.ne_zero (by omega)
    apply S.not_eventuallyConst
    have key : ∀ n, max N₁ N₂ ≤ n → W.valuation (aeval (c n) g) =
        W.valuation (aeval (c N₁) f₁) * W.valuation (aeval (c N₂) f₂) := by
      intro n hn
      rw [← aeval_mapHenselization (W := W) (g := g) (c n)]
      dsimp only [mapHenselization]
      rw [← hprod, map_mul, map_mul, hN₁ n (le_of_max_le_left hn), hN₂ n (le_of_max_le_right hn)]
    exact ⟨max N₁ N₂, fun n hn => (key n hn).trans (key _ le_rfl).symm⟩

/-- **Some root of `g` is a limit.** In Setting S, there is a root `η` of `g` that is a limit of `c`. Otherwise `v(c n - a)` is eventually `v(t - a)` for each root `a`, and the value of `g` along `c` is eventually constant. -/
theorem exists_isPseudoLimit_root (S : SettingS W E t c g) :
    ∃ η : Ω, aeval η g = 0 ∧ IsPseudoLimit W c η := by
  by_contra hcon
  push Not at hcon
  apply S.not_eventuallyConst
  have hroots : ∀ a ∈ (g.map (algebraMap E Ω)).roots,
      ∀ᶠ n in Filter.atTop, W.valuation (c n - a) = W.valuation (t - a) := by
    intro a ha
    obtain ⟨N, hN⟩ := eventually_valuation_sub_eq_of_not_isPseudoLimit W S.isPseudoCauchy
      S.isPseudoLimit (hcon a ((mem_roots_iff S.monic.ne_zero).1 ha))
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => (hN n hn).1⟩
  rw [isEventuallyConstValue_iff]
  refine ⟨W.valuation (((g.map (algebraMap E Ω)).roots.map fun a => t - a).prod),
    (eventually_prod_eq W _ (fun a => t - a) hroots).mono fun n hn => ?_⟩
  rw [aeval_eq_prod_roots_of_monic S.monic, hn]

/-- **The degree is at least two** (Volume 9, Proposition 3.59.4, part 3, of the handbook). In Setting S, `d ≥ 2`. For `d = 0` the polynomial `g` is 1 and has no root. For `d = 1` the root of `g` lies in `E`, and some root is a limit. -/
theorem two_le_natDegree (S : SettingS W E t c g) : 2 ≤ g.natDegree := by
  obtain ⟨η, hη, hlim⟩ := S.exists_isPseudoLimit_root
  by_contra hlt
  rcases (by omega : g.natDegree = 0 ∨ g.natDegree = 1) with hd | hd
  · rw [(S.monic.natDegree_eq_zero).1 hd, map_one] at hη
    exact one_ne_zero hη
  · rw [S.monic.eq_X_add_C hd, map_add, aeval_X, aeval_C] at hη
    have hmem : η ∈ E := by
      rw [eq_neg_of_add_eq_zero_left hη]
      exact neg_mem (g.coeff 0).2
    exact S.noLimit η hmem hlim

/-- **The image of `g` is not 1.** -/
theorem mapHenselization_ne_one (S : SettingS W E t c g) : mapHenselization W g ≠ 1 := by
  intro h
  have h1 := congrArg natDegree h
  rw [natDegree_one, natDegree_mapHenselization] at h1
  have := S.two_le_natDegree
  omega

/-- **The minimal polynomial of a root** (Volume 9, Proposition 3.59.4, part 3, of the handbook). In Setting S, each root `a` of `g` has the minimal polynomial `g` over `Eʰ`. -/
theorem minpoly_eq (S : SettingS W E t c g) {a : Ω} (ha : aeval a g = 0) :
    minpoly (henselization W.valuation E) a = mapHenselization W g :=
  (minpoly.eq_of_irreducible_of_monic S.irreducible_mapHenselization
    (by rw [aeval_mapHenselization, ha]) (S.monic.map _)).symm

/-- **A root is integral over the henselization.** -/
theorem isIntegral_root (S : SettingS W E t c g) {a : Ω} (ha : aeval a g = 0) :
    IsIntegral (henselization W.valuation E) a :=
  ⟨mapHenselization W g, S.monic.map _, by rw [← aeval_def, aeval_mapHenselization, ha]⟩

/-- **Each root of `g` is a limit** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, each root `a` of `g` is a limit of `c`. Some root `η` is a limit, `a` is a conjugate of `η` over `Eʰ` by part 3, and `v(c n - a) = v(c n - η) = v(t - c n)` (`valuation_sub_eq_of_isConjRoot`). -/
theorem isPseudoLimit_of_aeval_eq_zero (S : SettingS W E t c g) {a : Ω} (ha : aeval a g = 0) :
    IsPseudoLimit W c a := by
  have := henselianLocalRing_henselization W E
  obtain ⟨η, hη, hlim⟩ := S.exists_isPseudoLimit_root
  have hconj : IsConjRoot (henselization W.valuation E) η a :=
    isConjRoot_of_aeval_eq_zero (S.isIntegral_root hη)
      (by rw [S.minpoly_eq hη, aeval_mapHenselization, ha])
  refine isPseudoLimit_of_eventually_eq W S.isPseudoCauchy S.isPseudoLimit (N := 0)
    fun n _ => ?_
  rw [Valuation.map_sub_swap, valuation_sub_eq_of_isConjRoot W (S.isIntegral_root hη) hconj
    (S.mem_henselization n), Valuation.map_sub_swap]
  exact IsPseudoLimit.valuation_sub_eq W hlim S.isPseudoLimit n

/-- **The value of `g` along the pCs** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, `v(g(c n)) = v(t - c n) ^ d` for each `n`. In additive notation, `ν(g(c_ρ)) = d γ_ρ`. -/
theorem valuation_aeval_eq_pow (S : SettingS W E t c g) (n : ℕ) :
    W.valuation (aeval (c n) g) = W.valuation (t - c n) ^ g.natDegree :=
  valuation_aeval_eq_pow_of_roots W S.monic (c n) fun a ha => by
    rw [Valuation.map_sub_swap]
    exact IsPseudoLimit.valuation_sub_eq W
      (S.isPseudoLimit_of_aeval_eq_zero ((mem_roots_iff S.monic.ne_zero).1 ha))
      S.isPseudoLimit n

/-- **The roots are near to `t`** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, `v(t - a) < v(t - c n)` for each root `a` of `g` and each `n`. In additive notation, `ν(t - η_j) ≥ δ`. -/
theorem valuation_sub_lt_of_aeval_eq_zero (S : SettingS W E t c g) {a : Ω}
    (ha : aeval a g = 0) (n : ℕ) : W.valuation (t - a) < W.valuation (t - c n) :=
  IsPseudoLimit.valuation_sub_lt W S.isPseudoCauchy (S.isPseudoLimit_of_aeval_eq_zero ha)
    S.isPseudoLimit n

/-- **The distance from the henselization to a root** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, `v(b - a) = v(t - b)` for each `b ∈ Eʰ` and each root `a` of `g`. The element `b` is not a limit (part 1), so `v(t - c n) < v(t - b)` for some `n`, and `v(t - a) < v(t - c n)`. -/
theorem valuation_sub_eq_of_mem_henselization (S : SettingS W E t c g) {b : Ω}
    (hb : b ∈ henselization W.valuation E) {a : Ω} (ha : aeval a g = 0) :
    W.valuation (b - a) = W.valuation (t - b) := by
  obtain ⟨n, hn⟩ := exists_lt_of_not_isPseudoLimit W S.isPseudoCauchy S.isPseudoLimit
    (S.not_isPseudoLimit_of_mem_henselization hb)
  have hlt : W.valuation (t - a) < W.valuation (b - t) := by
    rw [Valuation.map_sub_swap W.valuation b t]
    exact (S.valuation_sub_lt_of_aeval_eq_zero ha n).trans hn
  rw [show b - a = (b - t) + (t - a) by ring, W.valuation.map_add_eq_of_lt_left hlt,
    Valuation.map_sub_swap]

/-- **The value of `g` on the henselization** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, `v(g(b)) = v(t - b) ^ d` for each `b ∈ Eʰ`. -/
theorem valuation_aeval_of_mem_henselization (S : SettingS W E t c g) {b : Ω}
    (hb : b ∈ henselization W.valuation E) :
    W.valuation (aeval b g) = W.valuation (t - b) ^ g.natDegree :=
  valuation_aeval_eq_pow_of_roots W S.monic b fun _ ha =>
    S.valuation_sub_eq_of_mem_henselization hb ((mem_roots_iff S.monic.ne_zero).1 ha)

/-- **The value of `g(t)` is beyond the breadth** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, `v(g(t)) < v(t - c n) ^ d` for each `n`. In additive notation, `d δ ≤ ν(g(t))`. -/
theorem valuation_aeval_lt_pow (S : SettingS W E t c g) (n : ℕ) :
    W.valuation (aeval t g) < W.valuation (t - c n) ^ g.natDegree := by
  have hne : (g.map (algebraMap E Ω)).roots ≠ 0 := by
    rw [← Multiset.card_pos, card_roots_map]
    have := S.two_le_natDegree
    omega
  rw [aeval_eq_prod_roots_of_monic S.monic, ← card_roots_map (Ω := Ω) g]
  exact valuation_prod_lt_pow W _ _ (S.sub_ne_zero_of_mem (S.mem n)) hne fun a ha =>
    S.valuation_sub_lt_of_aeval_eq_zero ((mem_roots_iff S.monic.ne_zero).1 ha) n

/-- **The value of `g(t)` is smaller than on the henselization** (Volume 9, Proposition 3.59.4, part 4, of the handbook). In Setting S, `v(g(t)) < v(g(b))` for each `b ∈ Eʰ`. In additive notation, `ν(g(b)) = d ν(t - b) < d δ ≤ ν(g(t))`. -/
theorem valuation_aeval_lt (S : SettingS W E t c g) {b : Ω}
    (hb : b ∈ henselization W.valuation E) :
    W.valuation (aeval t g) < W.valuation (aeval b g) := by
  obtain ⟨n, hn⟩ := exists_lt_of_not_isPseudoLimit W S.isPseudoCauchy S.isPseudoLimit
    (S.not_isPseudoLimit_of_mem_henselization hb)
  rw [S.valuation_aeval_of_mem_henselization hb]
  exact (S.valuation_aeval_lt_pow n).trans_le (pow_le_pow_left₀ zero_le hn.le _)

/-- **The degree of `Eʰ(η)`** (Volume 9, Proposition 3.59.4, part 5, of the handbook). In Setting S, `[Eʰ(η) : Eʰ] = d` for each root `η` of `g`. -/
theorem finrank_adjoin (S : SettingS W E t c g) {η : Ω} (hη : aeval η g = 0) :
    Module.finrank (henselization W.valuation E) (adjoin (henselization W.valuation E) {η}) =
      g.natDegree := by
  rw [adjoin.finrank (S.isIntegral_root hη), S.minpoly_eq hη, natDegree_mapHenselization]

/-- **A polynomial of small degree at a limit** (Volume 9, Proposition 3.59.4, part 5, of the handbook). In Setting S, let `f ∈ Eʰ[X]` be nonzero of degree `< d` and let `η` be a limit of `c`. Then `v(f(η) - f(c n)) < v(f(c n))` for all large `n`, so `f(η) = f(c n) (1 + ε)` with `v ε < 1`. No root `a` of `f` is a limit, so eventually `v(η - c n) = v(t - c n) < v(t - a) = v(c n - a)`. -/
theorem eventually_valuation_aeval_sub_lt (S : SettingS W E t c g)
    {f : (henselization W.valuation E)[X]} (hf : f ≠ 0) (hd : f.natDegree < g.natDegree)
    {η : Ω} (hη : IsPseudoLimit W c η) :
    ∀ᶠ n in Filter.atTop, W.valuation (aeval η f - aeval (c n) f) < W.valuation (aeval (c n) f) := by
  classical
  have hroots : ∀ a ∈ (f.map (algebraMap (henselization W.valuation E) Ω)).roots,
      ∀ᶠ n in Filter.atTop, W.valuation ((η - a) - (c n - a)) < W.valuation (c n - a) := by
    intro a ha
    obtain ⟨N, hN⟩ := eventually_valuation_sub_eq_of_not_isPseudoLimit W S.isPseudoCauchy
      S.isPseudoLimit (S.not_isPseudoLimit_of_aeval_eq_zero hf hd ((mem_roots_iff hf).1 ha))
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    rw [sub_sub_sub_cancel_right, (hN n hn).1, IsPseudoLimit.valuation_sub_eq W hη S.isPseudoLimit n]
    exact (hN n hn).2
  filter_upwards [(Filter.eventually_all_finset _).2 fun a ha =>
    hroots a (Multiset.mem_toFinset.1 ha)] with n hn
  have h := valuation_prod_sub_prod_lt W _ (fun a => η - a) (fun a => c n - a) fun a ha =>
    hn a (Multiset.mem_toFinset.2 ha)
  rw [T5Perturb.aeval_eq_eval_map, T5Perturb.aeval_eq_eval_map, T5Perturb.eval_eq_prod_roots,
    T5Perturb.eval_eq_prod_roots, ← mul_sub, map_mul, map_mul]
  exact mul_lt_mul_of_pos_left h
    (zero_lt_iff.2 (W.valuation.ne_zero_iff.2 (leadingCoeff_ne_zero.2 (Polynomial.map_ne_zero hf))))

/-- **The extension `Eʰ(η)/Eʰ` is immediate** (Volume 9, Proposition 3.59.4, part 5, of the handbook). In Setting S, for each root `η` of `g`, the extension `Eʰ(η)/Eʰ` is immediate. Each element of `Eʰ(η)` is `f(η)` with `f ∈ Eʰ[X]` of degree `< d`, and for `f ≠ 0` we have `v(f(η) - f(c n)) < v(f(c n))` for some `n`, with `f(c n) ∈ Eʰ`. -/
theorem isImmediateOver_adjoin (S : SettingS W E t c g) {η : Ω} (hη : aeval η g = 0) :
    IsImmediateOver W (henselization W.valuation E)
      ((adjoin (henselization W.valuation E) {η}).restrictScalars K) := by
  have hlim := S.isPseudoLimit_of_aeval_eq_zero hη
  have hint := S.isIntegral_root hη
  have hrep : ∀ z ∈ (adjoin (henselization W.valuation E) {η}).restrictScalars K,
      ∃ f : (henselization W.valuation E)[X], f.natDegree < g.natDegree ∧ aeval η f = z := by
    intro z hz
    rw [mem_restrictScalars] at hz
    have hz' : z ∈ (adjoin (henselization W.valuation E) {η}).toSubalgebra := hz
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨f, rfl⟩ := hz'
    refine ⟨f %ₘ mapHenselization W g, ?_, ?_⟩
    · have h1 := natDegree_modByMonic_lt f (S.monic.map _) S.mapHenselization_ne_one
      rwa [natDegree_mapHenselization] at h1
    · exact aeval_modByMonic_eq_self_of_root (by rw [aeval_mapHenselization, hη])
  have hmemH : ∀ (f : (henselization W.valuation E)[X]) (n : ℕ),
      aeval (c n) f ∈ henselization W.valuation E := by
    intro f n
    have h1 : aeval (c n) f = algebraMap (henselization W.valuation E) Ω
        (f.eval ⟨c n, S.mem_henselization n⟩) :=
      aeval_algebraMap_apply_eq_algebraMap_eval (⟨c n, S.mem_henselization n⟩ : _) f
    rw [h1]
    exact (f.eval ⟨c n, S.mem_henselization n⟩).2
  have hval : ∀ f : (henselization W.valuation E)[X], f ≠ 0 → f.natDegree < g.natDegree →
      ∃ n, W.valuation (aeval η f) = W.valuation (aeval (c n) f) ∧
        W.valuation (aeval η f - aeval (c n) f) < W.valuation (aeval (c n) f) := by
    intro f hf hd
    obtain ⟨n, hn⟩ := (S.eventually_valuation_aeval_sub_lt hf hd hlim).exists
    refine ⟨n, ?_, hn⟩
    rw [show aeval η f = (aeval η f - aeval (c n) f) + aeval (c n) f by ring]
    exact W.valuation.map_add_eq_of_lt_right hn
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨f, hd, rfl⟩ := hrep z hz
    by_cases hf : f = 0
    · exact ⟨0, zero_mem _, by rw [hf, map_zero]⟩
    · obtain ⟨n, hn, -⟩ := hval f hf hd
      exact ⟨aeval (c n) f, hmemH f n, hn⟩
  · obtain ⟨f, hd, rfl⟩ := hrep z hz
    have hf : f ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hz1
      exact zero_ne_one hz1
    obtain ⟨n, hn, hlt⟩ := hval f hf hd
    refine ⟨aeval (c n) f, hmemH f n, ?_⟩
    rw [← hz1, hn]
    exact hlt

/-- **The degree is a power of `p`** (Volume 9, Proposition 3.59.4, part 6, of the handbook). In Setting S, assume the theorem of Ostrowski (`OstrowskiImmediate p K W`). Then `d = p ^ e` with `e ≥ 1`. The extension `Eʰ(η)/Eʰ` of a root `η` is immediate of degree `d` (part 5), so Ostrowski gives `d = p ^ e`, and `e ≥ 1` since `d ≥ 2`. So `Eʰ(η)/Eʰ` is a defect extension with the defect `d`. -/
theorem exists_eq_prime_pow (S : SettingS W E t c g) {p : ℕ} (hO : OstrowskiImmediate p K W) :
    ∃ e : ℕ, 1 ≤ e ∧ g.natDegree = p ^ e := by
  obtain ⟨η, hη, -⟩ := S.exists_isPseudoLimit_root
  obtain ⟨e, he⟩ := hO.natDegree_minpoly _
    (isHenselizationIn_henselization W.valuation E).isHenselianIn η (S.isIntegral_root hη)
    (S.isImmediateOver_adjoin hη)
  rw [S.minpoly_eq hη, natDegree_mapHenselization] at he
  refine ⟨e, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, he⟩
  have := S.two_le_natDegree
  rw [he, h0, pow_zero] at this
  omega

end SettingS

end T5SettingS

end Singularity
