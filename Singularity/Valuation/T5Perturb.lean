/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1HenselInvariance
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The descent by perturbation of one coordinate (Target T5)

This file is a step to Target T5 of the milestone HR3 (issue #678), Level 6, boxes E1 to E7. It formalizes Theorem P of Section 9.4 of the handbook, the descent by perturbation of one coordinate, with its Lemmas P1 to P5.

**Theorem P.** Let `(F, v)` be a valued function field over `k` of rank one, let `k ⊆ B ⊆ F` and let `η ∈ F^h` with `F ⊆ h(B(η))`. If `B(η)` has the property M and the distance `Λ` of `η` from the algebraic closure of `B` is finite, then `F` has the property M.

All fields are subfields of an algebraically closed field `Ω` with a valuation subring `W`, and all henselizations are taken in `Ω`, as in `Singularity.henselization`. We write `w` for the valuation of `W`, so that `w(a) < w(b)` means `v(a) > v(b)` in additive notation. The distance `Λ` is finite when there is `y ≠ 0` with `w(y) ≤ w(η - a)` for each `a` algebraic over `B`, that is `v(η - a) ≤ v(y)`.

## The boxes

* E1 (`aeval_add_eq_sum_hasseDeriv`): the Taylor formula `G(η + z) = Σ_l (∂^[l] G)(η) z^l` with the Hasse derivatives `∂^[l]` with respect to `η`, for `G ∈ B[X]`.
* E2 (`valuation_aeval_hasseDeriv_mul_pow_le`, Lemma P2): `v(∂^[l] G(η)) ≥ v(G(η)) - l v(y)`, for `G ∈ B[X]`.
* E3 (`exists_valuation_sub_lt_of_isTranscendentalType`, Lemma P1): let `t` be a limit of a pseudo Cauchy sequence `c` in `L` of transcendental type. For each `a` algebraic over `L` there is `n` with `v(t - c n) > v(t - a)`. So the distance of `t` from the algebraic closure of `L` is the distance from `L`, and it is not attained.
* E4 (`perturbationEquiv`, Lemma P3): let `v(η' - η) > v(y)`. Then `η` and `η'` are transcendental over `B`, and the `B`-isomorphism `φ : B(η) → B(η')` with `φ(η) = η'` keeps `v`, with `v(φ x - x) ≥ v(x) + v(η' - η) - v(y)`.
* E5 (`RelativePerturbation`, Lemma P4): let also `η' ∈ h(B(η))`. Then `h(B(η')) = h(B(η))`.
* E6 (`hasPropertyM_of_algEquiv`, Lemma P5): the property M is invariant under a valued `k`-isomorphism.
* E7 (`DescentByPerturbation`, Theorem P).

## The proof

The proof of E5 follows the proof of Lemma P4. Put `L = h(B(η))` and `M = h(B(η'))`.

1. `M ⊆ L`, because `η' ∈ L` and `L` is henselian.
2. `B(η')` is dense in `L`. For `e ∈ L` take `r ∈ B(η)` close to `e` (Lemma 4.5.1 of Volume 9 of the handbook, `Singularity.exists_valuation_sub_lt_of_mem_henselization`). Then `φ r ∈ B(η')` and `v(e - φ r) ≥ v(e) + ε` with `ε = v(η' - η) - v(y) > 0`. The iteration of this step and the archimedean value group give the density. This step does not need an extension of `φ` to `L`.
3. `η` is separable over `B(η')`. This is the named statement `PerturbationSeparable`.
4. `M` is henselian, `η` is separable over `M` and `η` is a limit of elements of `M`. Each conjugate `η₁` of `η` over `M` has `w(η₁ - c) = w(η - c)` for each `c ∈ M` (`Singularity.valuation_aeval_eq_of_isConjRoot`), so `η₁ = η` and `η ∈ M`. So `L ⊆ M`.

The proof of E7 follows the proof of Theorem P. The value group is archimedean, because `F` has rank one and `Ω` is algebraic over `F`. Take `η' ∈ F` close to `η`. E5 gives `F ⊆ h(B(η'))`. E4 and E6 give the property M for `B(η')`, which is a subfield of `F`. Then `F` is finite and separable over `B(η')`, and `B(η')` is dense in `F` (`Singularity.T2Assembly.finite_separable_dense_of_le_henselization`). The transfer of the property M (Volume 9, Theorem 5.10.3 of the handbook, `Singularity.T2Transfer.hasPropertyM_of_denseSubfield`) gives the property M for `F`.

## Main definitions

* `Singularity.T5Perturb.perturbationEquiv`: the `B`-isomorphism `B(η) ≃ B(η')` with `η ↦ η'`.
* `Singularity.T5Perturb.PerturbationSeparable`: Step 2 of the proof of Lemma P4, a named statement.
* `Singularity.T5Perturb.RelativePerturbation`: Lemma P4 (box E5).
* `Singularity.T5Perturb.DescentByPerturbation`: Theorem P (box E7).

## Main results

* `Singularity.T5Perturb.aeval_add_eq_sum_hasseDeriv` (E1), `Singularity.T5Perturb.valuation_aeval_hasseDeriv_mul_pow_le` (E2) and `Singularity.T5Perturb.exists_valuation_sub_lt_of_isTranscendentalType` (E3).
* `Singularity.T5Perturb.valuation_perturbationEquiv` and `Singularity.T5Perturb.valuation_perturbationEquiv_sub_le` (E4).
* `Singularity.T5Perturb.henselization_adjoin_eq_of_isSeparable`: E5 when `η` is separable over `B(η')`, and `Singularity.T5Perturb.relativePerturbation_of_perturbationSeparable`.
* `Singularity.T5Perturb.hasPropertyM_of_algEquiv` (E6).
* `Singularity.T5Perturb.descentByPerturbation_of_relativePerturbation` and `Singularity.T5Perturb.descentByPerturbation_of_perturbationSeparable` (E7).

## What is not proved

* `PerturbationSeparable` (Step 2 of the proof of Lemma P4) is not proved. The proof in the handbook extends the Hasse derivative `∂^[1]` from `B(η)` to the completion, with the bound of E2, and this is not in Lean. So E5 and E7 are proved from this named statement only.
* E1 and E2 are proved for polynomials `G ∈ B[X]`. The Taylor map on the field `B(η)` and the bound of E2 for rational functions are not formalized. The proofs of E4, E5 and E7 do not use them.
* E3 is stated for a pseudo Cauchy sequence indexed by `ℕ`, as in `Singularity.IsPseudoCauchySeq`.

## References

* Section 9.4 of the handbook (Lemmas P1 to P5 and Theorem P).
* Volume 9, Sections 3.45 and 3.52 of the handbook (Lemmas 3.45.5, 3.45.8, 3.52.1 and Theorem 3.52.6), Lemma 4.5.1 and Theorem 5.10.3.
-/

universe u

open Polynomial IntermediateField

namespace Singularity

namespace T5Perturb

/-! ### Products and sums of values -/

section Products

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)

/-- **A product of small perturbations.** If `w(f i - g i) ≤ δ w(g i)` for each `i` of a multiset `s`, with `δ ≤ 1`, then `w(∏ f - ∏ g) ≤ δ w(∏ g)`. -/
theorem valuation_prod_sub_prod_le {ι : Type*} (s : Multiset ι) (f g : ι → Ω) {δ : Γ₀}
    (hδ : δ ≤ 1) (h : ∀ i ∈ s, w (f i - g i) ≤ δ * w (g i)) :
    w ((s.map f).prod - (s.map g).prod) ≤ δ * w ((s.map g).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih := ih fun i hi => h i (Multiset.mem_cons_of_mem hi)
    have ha := h a (Multiset.mem_cons_self a s)
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set F := (s.map f).prod
    set G := (s.map g).prod
    have hF : w F ≤ w G := by
      have e : F = (F - G) + G := by ring
      rw [e]
      exact w.map_add_le (ih.trans (mul_le_of_le_one_left' hδ)) le_rfl
    have e : f a * F - g a * G = (f a - g a) * F + g a * (F - G) := by ring
    rw [e, map_mul]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]
      calc w (f a - g a) * w F ≤ (δ * w (g a)) * w G := mul_le_mul' ha hF
        _ = δ * (w (g a) * w G) := mul_assoc _ _ _
    · rw [map_mul]
      calc w (g a) * w (F - G) ≤ w (g a) * (δ * w G) := mul_le_mul' le_rfl ih
        _ = δ * (w (g a) * w G) := mul_left_comm _ _ _

/-- A sum of a multiset of elements `x` with `w(x) c ≤ d` has `w(Σ) c ≤ d`. -/
theorem valuation_multiset_sum_mul_le (s : Multiset Ω) {c d : Γ₀}
    (h : ∀ x ∈ s, w x * c ≤ d) : w s.sum * c ≤ d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.sum_cons]
    calc w (a + s.sum) * c ≤ max (w a) (w s.sum) * c := mul_le_mul' (w.map_add _ _) le_rfl
      _ ≤ d := by
        rcases max_choice (w a) (w s.sum) with hm | hm <;> rw [hm]
        · exact ha
        · exact ih

/-- A product of elements of value at least `g` has value at least `g ^ n`, with `n` the number of factors. -/
theorem pow_card_le_valuation_prod (s : Multiset Ω) {g : Γ₀} (h : ∀ x ∈ s, g ≤ w x) :
    g ^ Multiset.card s ≤ w s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ', map_mul]
    exact mul_le_mul' (h a (Multiset.mem_cons_self a s)) ih

/-- A product of values is monotone in each factor. -/
theorem prod_map_le_prod_map {ι : Type*} (s : Multiset ι) (f g : ι → Γ₀)
    (h : ∀ i ∈ s, f i ≤ g i) : (s.map f).prod ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul' (h a (Multiset.mem_cons_self a s))
      (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))

/-- If `w(a' - a) ≤ δ w(a)` with `δ < 1`, then `w(a') = w(a)`. -/
theorem valuation_eq_of_sub_le {a a' : Ω} {δ : Γ₀} (hδ : δ < 1) (h : w (a' - a) ≤ δ * w a) :
    w a' = w a := by
  by_cases ha : a = 0
  · subst ha
    rw [map_zero, mul_zero, sub_zero] at h
    rw [map_zero]
    exact le_antisymm h zero_le'
  · have hpos : 0 < w a := zero_lt_iff.2 ((w.ne_zero_iff).2 ha)
    exact w.map_eq_of_sub_lt (h.trans_lt (mul_lt_of_lt_one_left hpos hδ))

end Products

/-! ### The polynomial level: boxes E1 and E2 -/

section Polynomial

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- The value of `G ∈ K[X]` at `x ∈ Ω` is the value of the image of `G` in `Ω[X]`. -/
theorem aeval_eq_eval_map (G : K[X]) (x : Ω) : aeval x G = (G.map (algebraMap K Ω)).eval x := by
  rw [aeval_def, eval_map]

/-- **The Taylor formula** (box E1). For `G ∈ K[X]` and `η, z ∈ Ω`, `G(η + z) = Σ_l (∂^[l] G)(η) z^l`, with the Hasse derivatives `∂^[l]` and `l ≤ deg G`. -/
theorem aeval_add_eq_sum_hasseDeriv (G : K[X]) (η z : Ω) :
    aeval (η + z) G =
      ∑ l ∈ Finset.range (G.natDegree + 1), aeval η (hasseDeriv l G) * z ^ l := by
  rw [aeval_eq_eval_map, add_comm η z, ← taylor_eval, eval_eq_sum_range, natDegree_taylor,
    natDegree_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [taylor_coeff, aeval_eq_eval_map, hasseDeriv_map]

variable [IsAlgClosed Ω]

/-- A polynomial over an algebraically closed field is its leading coefficient times the product of `X - a` over its roots. -/
theorem eval_eq_prod_roots (P : Polynomial Ω) (x : Ω) :
    P.eval x = P.leadingCoeff * (P.roots.map fun a => x - a).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun a _ => by simp

/-- A root of the image of a nonzero `G ∈ K[X]` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_roots {G : K[X]} (hG : G ≠ 0) {a : Ω}
    (ha : a ∈ (G.map (algebraMap K Ω)).roots) : IsAlgebraic K a := by
  have hP : G.map (algebraMap K Ω) ≠ 0 := Polynomial.map_ne_zero hG
  refine ⟨G, hG, ?_⟩
  rw [aeval_eq_eval_map]
  exact (mem_roots hP).1 ha

variable (W : ValuationSubring Ω)

/-- **The Hasse bound** (box E2, Lemma P2 of the handbook, for polynomials). Let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`. Then `w(∂^[l] G(η)) w(y)^l ≤ w(G(η))` for each `G ∈ K[X]`. In additive notation, `v(∂^[l] G(η)) ≥ v(G(η)) - l v(y)`. -/
theorem valuation_aeval_hasseDeriv_mul_pow_le {η y : Ω}
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a)) (G : K[X]) (l : ℕ) :
    W.valuation (aeval η (hasseDeriv l G)) * W.valuation y ^ l ≤ W.valuation (aeval η G) := by
  classical
  by_cases hG : G = 0
  · simp [hG]
  set P := G.map (algebraMap K Ω) with hPdef
  set s := P.roots with hs
  have hP : P ≠ 0 := Polynomial.map_ne_zero hG
  have hcard : Multiset.card s = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  -- the case `l > deg G`
  by_cases hl : P.natDegree < l
  · rw [aeval_eq_eval_map, ← hasseDeriv_map, ← hPdef, hasseDeriv_eq_zero_of_lt_natDegree P l hl,
      eval_zero, map_zero, zero_mul]
    exact zero_le'
  push_neg at hl
  -- the Taylor expansion of the product
  have hprod : ∀ m : Multiset Ω, taylor η (m.map fun a => X - C a).prod =
      (m.map fun a => X + C (η - a)).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons b m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, taylor_mul, ih, Multiset.map_cons,
        Multiset.prod_cons, map_sub, taylor_X, taylor_C, C_sub]
      ring
  have htaylor : taylor η P = C P.leadingCoeff * (s.map fun a => X + C (η - a)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [taylor_mul, taylor_C, hprod]
  have hl' : l ≤ Multiset.card s := by rw [hcard]; exact hl
  have hcoeff : aeval η (hasseDeriv l G) =
      P.leadingCoeff * (s.map fun a => η - a).esymm (Multiset.card s - l) := by
    have hX := Multiset.prod_X_add_C_coeff' s (fun a => η - a) hl'
    rw [aeval_eq_eval_map, ← hasseDeriv_map, ← hPdef, ← taylor_coeff, htaylor, coeff_C_mul, hX]
  have heval : aeval η G = P.leadingCoeff * (s.map fun a => η - a).prod := by
    rw [aeval_eq_eval_map, ← hPdef, eval_eq_prod_roots]
  rw [hcoeff, heval, map_mul, map_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  -- the bound for each term of the elementary symmetric function
  set s' := s.map fun a => η - a
  have hs' : ∀ x ∈ s', W.valuation y ≤ W.valuation x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact hdist a (isAlgebraic_of_mem_roots hG ha)
  rw [Multiset.esymm]
  refine valuation_multiset_sum_mul_le W.valuation _ fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hts, htc⟩ := Multiset.mem_powersetCard.1 ht
  have hsplit : s' = t + (s' - t) := by rw [add_comm, Multiset.sub_add_cancel hts]
  have hcard' : Multiset.card (s' - t) = l := by
    have h1 := congrArg Multiset.card hsplit
    rw [Multiset.card_add, htc] at h1
    have h2 : Multiset.card s' = Multiset.card s := Multiset.card_map _ _
    omega
  conv_rhs => rw [hsplit, Multiset.prod_add, map_mul]
  refine mul_le_mul' le_rfl ?_
  rw [← hcard']
  exact pow_card_le_valuation_prod W.valuation _ fun x hx =>
    hs' x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)

end Polynomial

/-! ### The distance from the algebraic closure: box E3 -/

section Distance

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **Lemma P1 of the handbook** (box E3). Let `t ∈ Ω` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type. Then for each `a ∈ Ω` algebraic over `K` there is `n` with `w(t - c n) < w(t - a)`, that is `v(t - c n) > v(t - a)`. So the distance of `t` from the algebraic closure of `K` is the distance of `t` from `K`, and it is not attained. -/
theorem exists_valuation_sub_lt_of_isTranscendentalType {c : ℕ → K} {t : Ω}
    (hc : IsPseudoCauchySeq W fun n => algebraMap K Ω (c n))
    (ht : IsPseudoLimit W (fun n => algebraMap K Ω (c n)) t) (htt : IsTranscendentalType W c)
    {a : Ω} (ha : IsAlgebraic K a) :
    ∃ n : ℕ, W.valuation (t - algebraMap K Ω (c n)) < W.valuation (t - a) := by
  classical
  by_contra hcon
  push_neg at hcon
  set w := W.valuation
  set γ := fun n : ℕ => w (t - algebraMap K Ω (c n)) with hγ
  have hanti : StrictAnti γ := ht.strictAnti hc
  have hγpos : ∀ n, 0 < γ n := fun n => lt_of_le_of_lt zero_le' (hanti (Nat.lt_succ_self n))
  -- the minimal polynomial of `a` and its roots
  set f := minpoly K a
  have hf0 : f ≠ 0 := minpoly.ne_zero ha.isIntegral
  set P := f.map (algebraMap K Ω)
  have hP : P ≠ 0 := Polynomial.map_ne_zero hf0
  have hPmonic : P.Monic := (minpoly.monic ha.isIntegral).map _
  set s := P.roots
  have has : a ∈ s := (mem_roots hP).2 (by rw [IsRoot, ← aeval_eq_eval_map]; exact minpoly.aeval K a)
  have hval : ∀ n, w (algebraMap K Ω (f.eval (c n))) =
      (s.map fun b => w (algebraMap K Ω (c n) - b)).prod := by
    intro n
    rw [← eval₂_at_apply, ← eval_map, eval_eq_prod_roots, hPmonic.leadingCoeff, one_mul,
      map_multiset_prod, Multiset.map_map]
    rfl
  -- the roots far from `t`
  set m : Ω → ℕ := fun b => if h : ∃ n, γ n < w (t - b) then Classical.choose h else 0
  set N₀ := s.toFinset.sup m
  have hfar : ∀ b ∈ s, (∃ n, γ n < w (t - b)) → ∀ n, N₀ ≤ n → γ n < w (t - b) := by
    intro b hb h n hn
    have hm : γ (m b) < w (t - b) := by
      simp only [m, dif_pos h]
      exact Classical.choose_spec h
    have hle : m b ≤ N₀ := Finset.le_sup (Multiset.mem_toFinset.2 hb)
    exact (hanti.antitone (hle.trans hn)).trans_lt hm
  -- the factors at `n + 1` and at `n`
  have hfac : ∀ b ∈ s, ∀ n, N₀ ≤ n →
      w (algebraMap K Ω (c (n + 1)) - b) ≤ w (algebraMap K Ω (c n) - b) ∧
        0 < w (algebraMap K Ω (c (n + 1)) - b) ∧
        ((∀ k, w (t - b) ≤ γ k) → w (algebraMap K Ω (c (n + 1)) - b) < w (algebraMap K Ω (c n) - b)) := by
    intro b hb n hn
    have hsplit : ∀ k, algebraMap K Ω (c k) - b = (t - b) - (t - algebraMap K Ω (c k)) := fun k => by
      ring
    by_cases hclose : ∀ k, w (t - b) ≤ γ k
    · have hlt : ∀ k, w (t - b) < γ k := fun k =>
        (hclose (k + 1)).trans_lt (hanti (Nat.lt_succ_self k))
      have heq : ∀ k, w (algebraMap K Ω (c k) - b) = γ k := fun k => by
        rw [hsplit, w.map_sub_eq_of_lt_right (hlt k)]
      rw [heq, heq]
      exact ⟨(hanti (Nat.lt_succ_self n)).le, hγpos _, fun _ => hanti (Nat.lt_succ_self n)⟩
    · push_neg at hclose
      have hlt := hfar b hb hclose
      have heq : ∀ k, N₀ ≤ k → w (algebraMap K Ω (c k) - b) = w (t - b) := fun k hk => by
        rw [hsplit, w.map_sub_eq_of_lt_left (hlt k hk)]
      rw [heq n hn, heq (n + 1) (hn.trans (Nat.le_succ n))]
      refine ⟨le_rfl, (hγpos n).trans (hlt n hn), fun h => ?_⟩
      obtain ⟨k, hk⟩ := hclose
      exact absurd (h k) (not_le.2 hk)
  -- the values of `f(c n)` decrease strictly from `N₀` on
  have hdec : ∀ n, N₀ ≤ n →
      w (algebraMap K Ω (f.eval (c (n + 1)))) < w (algebraMap K Ω (f.eval (c n))) := by
    intro n hn
    rw [hval, hval]
    obtain ⟨s₀, hs₀⟩ := Multiset.exists_cons_of_mem has
    rw [hs₀, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    have hmem : ∀ b ∈ s₀, b ∈ s := fun b hb => hs₀ ▸ Multiset.mem_cons_of_mem hb
    have h1 := (hfac a has n hn).2.2 hcon
    have h2 := prod_map_le_prod_map s₀ (fun b => w (algebraMap K Ω (c (n + 1)) - b))
      (fun b => w (algebraMap K Ω (c n) - b)) fun b hb => (hfac b (hmem b hb) n hn).1
    have h3 : 0 < (s₀.map fun b => w (algebraMap K Ω (c (n + 1)) - b)).prod := by
      refine zero_lt_iff.2 (Multiset.prod_ne_zero fun h0 => ?_)
      obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 h0
      have := (hfac b (hmem b hb) n hn).2.1
      rw [hb0] at this
      exact lt_irrefl _ this
    calc _ < w (algebraMap K Ω (c n) - a) *
          (s₀.map fun b => w (algebraMap K Ω (c (n + 1)) - b)).prod :=
          mul_lt_mul_of_pos_right h1 h3
      _ ≤ _ := mul_le_mul' le_rfl h2
  obtain ⟨N, hN⟩ := htt f
  set n := max N N₀
  have e1 := hN (n + 1) ((le_max_left N N₀).trans (Nat.le_succ n))
  have e2 := hN n (le_max_left N N₀)
  have := hdec n (le_max_right N N₀)
  rw [e1, e2] at this
  exact lt_irrefl _ this

end Distance

/-! ### The perturbation: box E4 -/

section Perturbation

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)
  {η η' y : Ω}

/-- The quotient `δ = w((η' - η) / y)` is less than 1. -/
theorem valuation_div_lt_one (hz : W.valuation (η' - η) < W.valuation y) :
    W.valuation ((η' - η) / y) < 1 := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact not_lt_zero' hz
  by_contra h
  push_neg at h
  have e : W.valuation (η' - η) = W.valuation ((η' - η) / y) * W.valuation y := by
    rw [← map_mul, div_mul_cancel₀ _ hy]
  rw [e] at hz
  exact absurd hz (not_lt.2 (le_mul_of_one_le_left' h))

/-- **The perturbation of a polynomial** (Lemma P3 of the handbook, the main estimate). Let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, and let `w(η' - η) < w(y)`. Then `w(G(η') - G(η)) ≤ δ w(G(η))` with `δ = w((η' - η) / y)`, for each `G ∈ K[X]`. In additive notation, `v(G(η') - G(η)) ≥ v(G(η)) + v(η' - η) - v(y)`. -/
theorem valuation_aeval_sub_aeval_le
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (G : K[X]) :
    W.valuation (aeval η' G - aeval η G) ≤
      W.valuation ((η' - η) / y) * W.valuation (aeval η G) := by
  by_cases hG : G = 0
  · simp [hG]
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact not_lt_zero' hz
  set P := G.map (algebraMap K Ω) with hPdef
  have hδ := valuation_div_lt_one W hz
  rw [aeval_eq_eval_map, aeval_eq_eval_map, ← hPdef, eval_eq_prod_roots, eval_eq_prod_roots,
    ← mul_sub, map_mul, map_mul, mul_left_comm]
  refine mul_le_mul' le_rfl (valuation_prod_sub_prod_le W.valuation _ _ _ hδ.le fun a ha => ?_)
  rw [sub_sub_sub_cancel_right]
  calc W.valuation (η' - η) = W.valuation ((η' - η) / y) * W.valuation y := by
        rw [← map_mul, div_mul_cancel₀ _ hy]
    _ ≤ W.valuation ((η' - η) / y) * W.valuation (η - a) :=
        mul_le_mul' le_rfl (hdist a (isAlgebraic_of_mem_roots hG ha))

omit [IsAlgClosed Ω] in
/-- A finite distance from the algebraic closure of `K` makes `η` transcendental over `K` (Lemma P3 (1) of the handbook). -/
theorem transcendental_of_valuation_le (hy : y ≠ 0)
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a)) :
    Transcendental K η := fun h => by
  have := hdist η h
  rw [sub_self, map_zero] at this
  exact hy ((W.valuation.zero_iff).1 (le_antisymm this zero_le'))

omit [IsAlgClosed Ω] in
/-- **The perturbation is transcendental** (Lemma P3 (1) of the handbook). If `w(y) ≤ w(η - a)` for each `a` algebraic over `K` and `w(η' - η) < w(y)`, then `η'` is transcendental over `K`. -/
theorem transcendental_of_valuation_sub_lt
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) : Transcendental K η' := fun h => by
  have := hdist η' h
  rw [Valuation.map_sub_swap] at this
  exact absurd hz (not_lt.2 this)

omit [IsAlgClosed Ω] in
/-- `w(y) ≠ 0` when `w(η' - η) < w(y)`. -/
theorem ne_zero_of_valuation_sub_lt (hz : W.valuation (η' - η) < W.valuation y) : y ≠ 0 := by
  rintro rfl
  rw [map_zero] at hz
  exact not_lt_zero' hz

variable (K) in
/-- **The perturbation isomorphism** (Lemma P3 of the handbook). For `η` and `η'` transcendental over `K`, the `K`-isomorphism `K(η) ≃ K(η')` with `η ↦ η'`. -/
noncomputable def perturbationEquiv (hη : Transcendental K η) (hη' : Transcendental K η') :
    K⟮η⟯ ≃ₐ[K] K⟮η'⟯ :=
  (RatFunc.algEquivOfTranscendental η hη).symm.trans (RatFunc.algEquivOfTranscendental η' hη')

omit [IsAlgClosed Ω] in
/-- The perturbation isomorphism maps `η` to `η'`. -/
theorem perturbationEquiv_gen (hη : Transcendental K η) (hη' : Transcendental K η') :
    (perturbationEquiv K hη hη' (AdjoinSimple.gen K η) : Ω) = η' := by
  simp [perturbationEquiv]

/-- **The perturbation is close to the identity** (Lemma P3 (3) of the handbook, box E4). Let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, and let `w(η' - η) < w(y)`. Then `w(φ x - x) ≤ δ w(x)` with `δ = w((η' - η) / y) < 1`, for each `x ∈ K(η)`. In additive notation, `v(φ x - x) ≥ v(x) + v(η' - η) - v(y)`. -/
theorem valuation_perturbationEquiv_sub_le
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (hη : Transcendental K η)
    (hη' : Transcendental K η') (x : K⟮η⟯) :
    W.valuation ((perturbationEquiv K hη hη' x : Ω) - x) ≤
      W.valuation ((η' - η) / y) * W.valuation (x : Ω) := by
  set w := W.valuation
  set δ := w ((η' - η) / y)
  have hδ : δ < 1 := valuation_div_lt_one W hz
  set u := (RatFunc.algEquivOfTranscendental η hη).symm x
  have hx : (x : Ω) = aeval η u.num / aeval η u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply η hη u, AlgEquiv.apply_symm_apply]
  have hφx : (perturbationEquiv K hη hη' x : Ω) = aeval η' u.num / aeval η' u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply η' hη' u]
    rfl
  set A := aeval η u.num
  set A' := aeval η' u.num
  set C := aeval η u.denom
  set C' := aeval η' u.denom
  have hC0 : C ≠ 0 := fun h => hη ⟨u.denom, u.denom_ne_zero, h⟩
  have hC'0 : C' ≠ 0 := fun h => hη' ⟨u.denom, u.denom_ne_zero, h⟩
  have hA := valuation_aeval_sub_aeval_le W hdist hz u.num
  have hC := valuation_aeval_sub_aeval_le W hdist hz u.denom
  have hwC : w C' = w C := valuation_eq_of_sub_le w hδ hC
  have hwC0 : w C ≠ 0 := (w.ne_zero_iff).2 hC0
  have hAx : A = (x : Ω) * C := by
    rw [hx, div_mul_cancel₀ _ hC0]
  have hdiff : (perturbationEquiv K hη hη' x : Ω) - x =
      ((A' - A) - (x : Ω) * (C' - C)) * C'⁻¹ := by
    rw [hφx, hAx, div_eq_mul_inv]
    field_simp
    ring
  have hnum : w ((A' - A) - (x : Ω) * (C' - C)) ≤ δ * (w (x : Ω) * w C) := by
    refine w.map_sub_le ?_ ?_
    · rw [← map_mul, ← hAx]
      exact hA
    · rw [map_mul]
      calc w (x : Ω) * w (C' - C) ≤ w (x : Ω) * (δ * w C) := mul_le_mul' le_rfl hC
        _ = δ * (w (x : Ω) * w C) := mul_left_comm _ _ _
  rw [hdiff, map_mul, map_inv₀, hwC]
  calc w ((A' - A) - (x : Ω) * (C' - C)) * (w C)⁻¹ ≤ δ * (w (x : Ω) * w C) * (w C)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = δ * w (x : Ω) := by rw [← mul_assoc, mul_inv_cancel_right₀ hwC0]

/-- **The perturbation keeps the valuation** (Lemma P3 (2) of the handbook, box E4). Under the hypotheses of `valuation_perturbationEquiv_sub_le`, `w(φ x) = w(x)` for each `x ∈ K(η)`. -/
theorem valuation_perturbationEquiv
    (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (hη : Transcendental K η)
    (hη' : Transcendental K η') (x : K⟮η⟯) :
    W.valuation (perturbationEquiv K hη hη' x : Ω) = W.valuation (x : Ω) :=
  valuation_eq_of_sub_le W.valuation (valuation_div_lt_one W hz)
    (valuation_perturbationEquiv_sub_le W hdist hz hη hη' x)

end Perturbation

/-! ### The relative perturbation: box E5 -/

section Krasner

variable {E Ω Γ₀ : Type*} [Field E] [Field Ω] [Algebra E Ω] [IsAlgClosed Ω]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **A separable limit lies in a henselian field** (Volume 9, Lemma 3.45.11 of the handbook, in the form of Step 3 of the proof of Lemma P4). Let `E` be henselian for `w`, let `x ∈ Ω` be separable over `E`, and let `x` be a limit of elements of `E`. Then `x ∈ E`. -/
theorem mem_bot_of_isSeparable_of_limit (w : Valuation Ω Γ₀)
    [HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω))] {x : Ω}
    (hx : IsSeparable E x)
    (hlim : ∀ y : Ω, y ≠ 0 → ∃ c : E, w (x - algebraMap E Ω c) < w y) :
    x ∈ (⊥ : Subalgebra E Ω) := by
  by_contra hbot
  have hsp : ((minpoly E x).map (algebraMap E Ω)).Splits := IsAlgClosed.splits _
  obtain ⟨x', hne, hconj⟩ := (notMem_iff_exists_ne_and_isConjRoot hx hsp).1 hbot
  obtain ⟨c, hc⟩ := hlim (x' - x) (sub_ne_zero.2 (Ne.symm hne))
  have h1 := valuation_aeval_eq_of_isConjRoot w hx hsp hconj (X - C c)
  simp only [map_sub, aeval_X, aeval_C] at h1
  have h2 : w (x' - x) ≤ max (w (x' - algebraMap E Ω c)) (w (x - algebraMap E Ω c)) := by
    have := w.map_sub (x' - algebraMap E Ω c) (x - algebraMap E Ω c)
    rwa [sub_sub_sub_cancel_right] at this
  rw [h1, max_self] at h2
  exact lt_irrefl _ (h2.trans_lt hc)

end Krasner

section Relative

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- **The relative perturbation for a separable `η`** (Lemma P4 of the handbook, box E5, Steps 0, 1 and 3). Let the value group of `W` be archimedean, let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, let `w(η' - η) < w(y)` and let `η' ∈ K(η)^h`. If `η` is separable over `K(η')`, then `K(η')^h = K(η)^h`. -/
theorem henselization_adjoin_eq_of_isSeparable
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {η η' y : Ω} (hdist : ∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a))
    (hz : W.valuation (η' - η) < W.valuation y) (hη' : η' ∈ henselization W.valuation K⟮η⟯)
    (hsep : IsSeparable K⟮η'⟯ η) :
    henselization W.valuation K⟮η'⟯ = henselization W.valuation K⟮η⟯ := by
  rcases eq_or_ne η' η with h | hne
  · rw [h]
  set w := W.valuation
  set L := henselization w K⟮η⟯
  set M := henselization w K⟮η'⟯
  have hL := isHenselizationIn_henselization w K⟮η⟯
  have hM := isHenselizationIn_henselization w K⟮η'⟯
  have hy0 : y ≠ 0 := ne_zero_of_valuation_sub_lt W hz
  have hz0 : η' - η ≠ 0 := sub_ne_zero.2 hne
  have hη := transcendental_of_valuation_le W hy0 hdist
  have hη'' := transcendental_of_valuation_sub_lt W hdist hz
  set φ := perturbationEquiv K hη hη''
  set δ := w ((η' - η) / y)
  have hδ : δ < 1 := valuation_div_lt_one W hz
  -- Step 0: `M ⊆ L`
  have hK'L : K⟮η'⟯ ≤ L := adjoin_simple_le_iff.2 hη'
  have hML : M ≤ L := hM.le_of_isHenselianIn L hL.isHenselianIn hK'L
  -- Step 1: one step of the approximation
  have step : ∀ e ∈ L, ∃ m ∈ K⟮η'⟯, w (e - m) ≤ δ * w e := by
    intro e he
    by_cases he0 : e = 0
    · exact ⟨0, zero_mem _, by simp [he0]⟩
    obtain ⟨r, hr, hre⟩ := exists_valuation_sub_lt_of_mem_henselization W harch K⟮η⟯ he
      (mul_ne_zero (div_ne_zero hz0 hy0) he0)
    rw [map_mul] at hre
    have hepos : 0 < w e := zero_lt_iff.2 ((w.ne_zero_iff).2 he0)
    have hre' : w (e - r) < w e := hre.trans (mul_lt_of_lt_one_left hepos hδ)
    have hrr : w r = w e := by
      have := w.map_eq_of_sub_lt (x := e) (y := r) (by rwa [Valuation.map_sub_swap])
      exact this
    set r' : K⟮η⟯ := ⟨r, hr⟩
    refine ⟨φ r', (φ r').2, ?_⟩
    have hφ := valuation_perturbationEquiv_sub_le W hdist hz hη hη'' r'
    have e1 : e - (φ r' : Ω) = (e - r) - ((φ r' : Ω) - r) := by ring
    rw [e1]
    refine w.map_sub_le hre.le ?_
    calc w ((φ r' : Ω) - r) ≤ δ * w r := hφ
      _ = δ * w e := by rw [hrr]
  -- Step 1: the iteration
  have iter : ∀ n : ℕ, ∀ e ∈ L, ∃ m ∈ K⟮η'⟯, w (e - m) ≤ δ ^ n * w e := by
    intro n
    induction n with
    | zero => exact fun e _ => ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      intro e he
      obtain ⟨m₁, hm₁, h₁⟩ := ih e he
      obtain ⟨m₂, hm₂, h₂⟩ := step (e - m₁) (sub_mem he (hK'L hm₁))
      refine ⟨m₁ + m₂, add_mem hm₁ hm₂, ?_⟩
      rw [show e - (m₁ + m₂) = e - m₁ - m₂ by ring]
      calc w (e - m₁ - m₂) ≤ δ * w (e - m₁) := h₂
        _ ≤ δ * (δ ^ n * w e) := mul_le_mul' le_rfl h₁
        _ = δ ^ (n + 1) * w e := by rw [pow_succ', mul_assoc]
  -- Step 1: `η` is a limit of elements of `K(η')`
  have hlim : ∀ y₀ : Ω, y₀ ≠ 0 → ∃ m ∈ K⟮η'⟯, w (η - m) < w y₀ := by
    intro y₀ hy₀
    by_cases hη0 : η = 0
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hη0, sub_zero, map_zero]
      exact zero_lt_iff.2 ((w.ne_zero_iff).2 hy₀)
    obtain ⟨n, hn⟩ := harch ((η' - η) / y) (y₀ / η) hδ (div_ne_zero hy₀ hη0)
    obtain ⟨m, hm, hle⟩ := iter n η (hL.le (mem_adjoin_simple_self K η))
    refine ⟨m, hm, hle.trans_lt ?_⟩
    have hpos : 0 < w η := zero_lt_iff.2 ((w.ne_zero_iff).2 hη0)
    calc δ ^ n * w η < w (y₀ / η) * w η := mul_lt_mul_of_pos_right hn hpos
      _ = w y₀ := by rw [← map_mul, div_mul_cancel₀ _ hη0]
  -- Step 3: `η ∈ M`
  have hK'M : K⟮η'⟯ ≤ M := hM.le
  have hηM : η ∈ M := by
    set M' := extendScalars hK'M
    have : HenselianLocalRing (w.valuationSubring.comap (algebraMap M' Ω)) := hM.isHenselianIn
    have hsep' : IsSeparable M' η := hsep.tower_top M'
    have hmem := mem_bot_of_isSeparable_of_limit w hsep' fun y₀ hy₀ => by
      obtain ⟨m, hm, h⟩ := hlim y₀ hy₀
      exact ⟨⟨m, hK'M hm⟩, h⟩
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 hmem
    rw [← hc]
    exact c.2
  have hLM : L ≤ M := hL.le_of_isHenselianIn M hM.isHenselianIn (adjoin_simple_le_iff.2 hηM)
  exact le_antisymm hML hLM

end Relative

/-! ### The named statements -/

/-- **The separability of `η` over `K(η')`** (Step 2 of the proof of Lemma P4 of the handbook). Let `Ω` be algebraically closed with an archimedean value group, let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, let `w(η' - η) < w(y)` and let `η' ∈ K(η)^h`. Then `η` is separable over `K(η')`.

This is a definition of a proposition, not an axiom. It is not proved in Lean. The proof in the handbook extends the Hasse derivative `∂^[1]` of `K(η)` to `K(η)^h` with the bound of Lemma P2, and uses `∂^[1](η') ≠ 0`. -/
def PerturbationSeparable : Prop :=
  ∀ (K Ω : Type u) [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω),
    (∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) →
    ∀ η η' y : Ω, (∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a)) →
      W.valuation (η' - η) < W.valuation y → η' ∈ henselization W.valuation K⟮η⟯ →
      IsSeparable K⟮η'⟯ η

/-- **The relative perturbation** (Lemma P4 of the handbook, box E5, the relative form of Volume 9, Theorem 3.52.6). Let `Ω` be algebraically closed with an archimedean value group, let `w(y) ≤ w(η - a)` for each `a` algebraic over `K`, let `w(η' - η) < w(y)` and let `η' ∈ K(η)^h`. Then `K(η')^h = K(η)^h`.

This is a definition of a proposition, not an axiom. It follows from `PerturbationSeparable` (`relativePerturbation_of_perturbationSeparable`). -/
def RelativePerturbation : Prop :=
  ∀ (K Ω : Type u) [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] (W : ValuationSubring Ω),
    (∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) →
    ∀ η η' y : Ω, (∀ a : Ω, IsAlgebraic K a → W.valuation y ≤ W.valuation (η - a)) →
      W.valuation (η' - η) < W.valuation y → η' ∈ henselization W.valuation K⟮η⟯ →
      henselization W.valuation K⟮η'⟯ = henselization W.valuation K⟮η⟯

/-- **Theorem P of the handbook** (box E7, the descent by perturbation of one coordinate). Let `F` be a function field over `k` in an algebraically closed field `Ω` algebraic over `F`, and let `W ∩ F` have rank one. Let `k ⊆ B ⊆ F`, let `η ∈ F^h` with `F ⊆ B(η)^h`, and let the distance of `η` from the algebraic closure of `B` be finite: there is `y ≠ 0` with `w(y) ≤ w(η - a)` for each `a` algebraic over `B`. If `B(η)` has the property M, then `F` has the property M.

This is a definition of a proposition, not an axiom. It follows from `RelativePerturbation` (`descentByPerturbation_of_relativePerturbation`), so from `PerturbationSeparable`. -/
def DescentByPerturbation : Prop :=
  ∀ (k Ω : Type u) [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (W : ValuationSubring Ω)
    (F B : IntermediateField k Ω), IsFunctionField k F →
    ringKrullDim (W.comap (algebraMap F Ω)) = 1 → Algebra.IsAlgebraic F Ω → B ≤ F →
    ∀ η : Ω, η ∈ henselization W.valuation F →
      (∀ x ∈ F, x ∈ henselization W.valuation B⟮η⟯) →
      (∃ y : Ω, y ≠ 0 ∧ ∀ a : Ω, IsAlgebraic B a → W.valuation y ≤ W.valuation (η - a)) →
      HasPropertyM k (W.comap (algebraMap B⟮η⟯ Ω)) → HasPropertyM k (W.comap (algebraMap F Ω))

/-- **Lemma P4 from the separability** (box E5). `PerturbationSeparable` gives `RelativePerturbation`. -/
theorem relativePerturbation_of_perturbationSeparable (h : PerturbationSeparable.{u}) :
    RelativePerturbation.{u} := by
  intro K Ω _ _ _ _ W harch η η' y hdist hz hη'
  exact henselization_adjoin_eq_of_isSeparable W harch hdist hz hη'
    (h K Ω W harch η η' y hdist hz hη')

/-! ### The invariance of the property M: box E6 -/

section Transport

variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  (e : K ≃ₐ[k] K')

/-- The value of a valuation subring is less than 1 at `x` if and only if `x = 0` or `x⁻¹ ∉ V`. -/
theorem valuation_lt_one_iff_inv_notMem (V : ValuationSubring K) (x : K) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [V.valuation.val_lt_one_iff hx, ← not_le, V.valuation_le_one_iff]
    simp [hx]

/-- The image of a finite subset `D` of `A` in `e(A)`. -/
noncomputable def mapFinset (A : Subalgebra k K) (D : Finset A) :
    Finset (A.map (e : K →ₐ[k] K')) :=
  D.map (e.subalgebraMap A).toRingEquiv.toEquiv.toEmbedding

theorem coe_subalgebraMap (A : Subalgebra k K) (x : A) :
    ((e.subalgebraMap A x : A.map (e : K →ₐ[k] K')) : K') = e x :=
  rfl

theorem coe_eq_subalgebraMap_symm (A : Subalgebra k K) (a : A.map (e : K →ₐ[k] K')) :
    (a : K') = e ((e.subalgebraMap A).symm a : K) := by
  rw [← coe_subalgebraMap, AlgEquiv.apply_symm_apply]

theorem mem_mapFinset {A : Subalgebra k K} {D : Finset A} {x : A} (hx : x ∈ D) :
    e.subalgebraMap A x ∈ mapFinset e A D :=
  Finset.mem_map_of_mem _ hx

/-- A part of a regular system of parameters is mapped to a part of a regular system of parameters by a ring isomorphism. -/
theorem isPartOfRegularSystemOfParameters_map {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R ≃+* S) {t : Finset R}
    (h : IsPartOfRegularSystemOfParameters t) :
    IsPartOfRegularSystemOfParameters (t.map f.toEquiv.toEmbedding) := by
  classical
  obtain ⟨s, hd, hspan, hcard⟩ := h
  refine ⟨s.map f.toEquiv.toEmbedding, (Finset.disjoint_map _).2 hd, ?_, ?_⟩
  · rw [← Finset.map_union, Finset.coe_map]
    have : (f.toEquiv.toEmbedding : R → S) = f := rfl
    rw [this, ← Ideal.map_span, hspan, IsLocalRing.map_ringEquiv_maximalIdeal]
  · rw [← Finset.map_union, Finset.card_map, hcard, ringKrullDim_eq_of_ringEquiv f]

variable {V : ValuationSubring K} {V' : ValuationSubring K'}

/-- The condition on the valuation subrings gives the same condition for the values less than 1. -/
theorem valuation_lt_one_iff_of_algEquiv (hV : ∀ x, e x ∈ V' ↔ x ∈ V) (x : K) :
    V'.valuation (e x) < 1 ↔ V.valuation x < 1 := by
  rw [valuation_lt_one_iff_inv_notMem, valuation_lt_one_iff_inv_notMem, ← map_inv₀, hV,
    map_eq_zero_iff e e.injective]

/-- **States are mapped to states** (Lemma P5 of the handbook). -/
theorem IsState.map (hV : ∀ x, e x ∈ V' ↔ x ∈ V) {A : Subalgebra k K} {D : Finset A}
    (h : IsState V A D) : IsState V' (A.map (e : K →ₐ[k] K')) (mapFinset e A D) := by
  obtain ⟨hreg, hess, hfrac, hmem, hlt, hpart⟩ := h
  set eA := e.subalgebraMap A
  have : IsRegularLocalRing (A.map (e : K →ₐ[k] K')) :=
    IsRegularLocalRing.of_ringEquiv eA.toRingEquiv
  refine ⟨this, Algebra.EssFiniteType.of_surjective eA.toAlgHom eA.surjective, ?_, ?_, ?_, ?_⟩
  · refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := A) (e.symm z)
    refine ⟨eA a, eA b, ?_⟩
    change z = e a / e b
    rw [← map_div₀]
    change z = e (algebraMap A K a / algebraMap A K b)
    rw [hab, AlgEquiv.apply_symm_apply]
  · intro a
    rw [coe_eq_subalgebraMap_symm e A a]
    exact (hV _).2 (hmem _)
  · intro a ha
    rw [coe_eq_subalgebraMap_symm e A a, valuation_lt_one_iff_of_algEquiv e hV]
    refine hlt _ fun hu => ha ?_
    have := hu.map eA
    rwa [AlgEquiv.apply_symm_apply] at this
  · exact isPartOfRegularSystemOfParameters_map eA.toRingEquiv hpart

/-- **Monomials are mapped to monomials.** -/
theorem IsMonomial.map {A : Subalgebra k K} {D : Finset A} {s : K} (h : IsMonomial A D s) :
    IsMonomial (A.map (e : K →ₐ[k] K')) (mapFinset e A D) (e s) := by
  obtain ⟨u, hu, a, rfl⟩ := h
  set eA := e.subalgebraMap A
  refine ⟨eA u, hu.map eA, fun x => a (eA.symm x), ?_⟩
  rw [map_mul, map_prod, mapFinset, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [eA, map_zpow₀, coe_subalgebraMap]

/-- **Divisibility is mapped to divisibility.** -/
theorem DividesIn.map {A : Subalgebra k K} {s' s : K} (h : DividesIn A s' s) :
    DividesIn (A.map (e : K →ₐ[k] K')) (e s') (e s) := by
  unfold DividesIn at *
  rw [← map_div₀]
  exact Subalgebra.mem_map.2 ⟨_, h, rfl⟩

/-- **The property M is invariant under a valued isomorphism** (Lemma P5 of the handbook, box E6). Let `e : K ≃ K'` be a `k`-isomorphism with `e x ∈ V' ↔ x ∈ V`. If `K` has the property M for `V`, then `K'` has the property M for `V'`. -/
theorem hasPropertyM_of_algEquiv (hV : ∀ x, e x ∈ V' ↔ x ∈ V) (hM : HasPropertyM k V) :
    HasPropertyM k V' := by
  have hV' : ∀ x, e.symm x ∈ V ↔ x ∈ V' := fun x => by rw [← hV, AlgEquiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · obtain ⟨A, D, hAD⟩ := hM.1
    exact ⟨_, _, IsState.map e hV hAD⟩
  intro A₀ D₀ h₀ S hS
  have h₀' := IsState.map e.symm hV' h₀
  obtain ⟨A₁, D₁, ⟨h₁, hle, hmon⟩, hSmon, htot⟩ :=
    hM.2 _ _ h₀' (S.map e.symm.toEquiv.toEmbedding) fun s hs => by
      obtain ⟨s', hs', rfl⟩ := Finset.mem_map.1 hs
      exact (map_ne_zero_iff _ e.symm.injective).2 (hS s' hs')
  have hmemS : ∀ s ∈ S, e.symm s ∈ S.map e.symm.toEquiv.toEmbedding := fun s hs =>
    Finset.mem_map_of_mem _ hs
  refine ⟨A₁.map (e : K →ₐ[k] K'), mapFinset e A₁ D₁, ⟨IsState.map e hV h₁, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    refine Subalgebra.mem_map.2 ⟨e.symm x, hle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
    exact AlgEquiv.apply_symm_apply e x
  · intro x hx
    have := IsMonomial.map e (hmon _ (mem_mapFinset e.symm hx))
    rwa [coe_subalgebraMap, AlgEquiv.apply_symm_apply] at this
  · intro s hs
    have := IsMonomial.map e (hSmon _ (hmemS s hs))
    rwa [AlgEquiv.apply_symm_apply] at this
  · intro s hs s' hs'
    rcases htot _ (hmemS s hs) _ (hmemS s' hs') with h | h
    · left
      have := DividesIn.map e h
      rwa [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at this
    · right
      have := DividesIn.map e h
      rwa [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at this

end Transport

/-! ### Theorem P: box E7 -/

section Descent

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The henselization over `B` of an intermediate field `S` of `Ω/B` is contained in the henselization over `k` of `S`. -/
theorem henselization_le_restrictScalars [IsAlgClosed Ω] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀) {B : IntermediateField k Ω}
    (S : IntermediateField B Ω) {x : Ω} (hx : x ∈ henselization w S) :
    x ∈ henselization w (S.restrictScalars k) := by
  have hk := isHenselizationIn_henselization w (S.restrictScalars k)
  have hBH : B ≤ henselization w (S.restrictScalars k) := fun b hb =>
    hk.le (S.algebraMap_mem (⟨b, hb⟩ : B))
  have hH : IsHenselianIn w (extendScalars hBH) := hk.isHenselianIn
  exact (isHenselizationIn_henselization w S).le_of_isHenselianIn (extendScalars hBH) hH
    (fun z hz => hk.le hz) hx

/-- **Theorem P from Lemma P4** (box E7). `RelativePerturbation` gives `DescentByPerturbation`. -/
theorem descentByPerturbation_of_relativePerturbation (h : RelativePerturbation.{u}) :
    DescentByPerturbation.{u} := by
  intro k Ω _ _ _ _ W F B hFF hrank halg hBF η hηF hFL hdist hM
  obtain ⟨y, hy0, hdist⟩ := hdist
  set w := W.valuation
  -- the value group is archimedean
  have harch : ∀ e y : Ω, w e < 1 → y ≠ 0 → ∃ n : ℕ, w e ^ n < w y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq (K := F) rfl hrank he hy
  -- Step 2: a perturbation `η' ∈ F`
  obtain ⟨η', hη'F, hη'⟩ := exists_valuation_sub_lt_of_mem_henselization W harch F hηF hy0
  have hz : w (η' - η) < w y := by rwa [Valuation.map_sub_swap]
  -- Step 3: `B(η')^h = B(η)^h`
  have hhens : henselization w B⟮η'⟯ = henselization w B⟮η⟯ :=
    h B Ω W harch η η' y hdist hz (hFL η' hη'F)
  -- Step 4: the property M for `B(η')`
  have hη := transcendental_of_valuation_le W hy0 hdist
  have hη'' := transcendental_of_valuation_sub_lt W hdist hz
  set φ := perturbationEquiv B hη hη''
  set K' : IntermediateField k Ω := B⟮η'⟯.restrictScalars k
  have hK'F : K' ≤ F := fun x hx =>
    (adjoin_simple_le_iff (K := extendScalars hBF)).2 hη'F hx
  set E : IntermediateField k F := restrict hK'F
  set ι := IsScalarTower.toAlgHom k F Ω
  have hmap : E.map ι = K' := by
    have hι : ι = F.val := AlgHom.ext fun _ => rfl
    rw [hι]
    exact lift_restrict hK'F
  -- the isomorphism `B(η) ≃ E`
  let e₁ : B⟮η'⟯ ≃ₐ[k] K' :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let e : B⟮η⟯ ≃ₐ[k] E := ((φ.restrictScalars k).trans e₁).trans (restrictAlgEquiv hK'F)
  have he : ∀ x, ((e x : F) : Ω) = (φ x : Ω) := fun _ => rfl
  have hME : HasPropertyM k ((W.comap (algebraMap F Ω)).comap (algebraMap E F)) := by
    refine hasPropertyM_of_algEquiv e (fun x => ?_) hM
    simp only [ValuationSubring.mem_comap]
    change ((e x : F) : Ω) ∈ W ↔ (x : Ω) ∈ W
    rw [he, ← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff,
      valuation_perturbationEquiv W hdist hz hη hη'' x]
  -- Step 5: the transfer
  have hle : ι.fieldRange ≤ henselization w (E.map ι) := by
    rw [hmap]
    intro z hz'
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz'
    refine henselization_le_restrictScalars w B⟮η'⟯ ?_
    rw [hhens]
    exact hFL x x.2
  have hdense : ∀ z y : Ω, z ∈ henselization w (E.map ι) → y ≠ 0 →
      ∃ c ∈ E.map ι, w (z - c) < w y := fun z y hz hy =>
    exists_valuation_sub_lt_of_mem_henselization W harch (E.map ι) hz hy
  obtain ⟨hfin, hsep, hdense'⟩ :=
    T2Assembly.finite_separable_dense_of_le_henselization (W := W)
      (V := W.comap (algebraMap F Ω)) rfl hFF hle hdense
  exact T2Transfer.hasPropertyM_of_denseSubfield hdense' hME

/-- **Theorem P from the separability** (box E7). `PerturbationSeparable` gives `DescentByPerturbation`. -/
theorem descentByPerturbation_of_perturbationSeparable (h : PerturbationSeparable.{u}) :
    DescentByPerturbation.{u} :=
  descentByPerturbation_of_relativePerturbation (relativePerturbation_of_perturbationSeparable h)

end Descent

end T5Perturb

end Singularity
