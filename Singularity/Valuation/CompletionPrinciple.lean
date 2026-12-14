/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PolynomialState
import Singularity.Valuation.T9TaylorBound

/-!
# The purely transcendental step of the completion principle

This file is a step to Target T4 of the milestone S12 (issue #676). It proves Volume 9, Proposition 3.45.10 of the handbook (the purely transcendental step of the completion principle, Theorem 3.45.12) for the property M. Let `E` be a subfield of `K` that contains `k` and is dense in `K` for `V`. Let `Y ⊆ K` be a finite set that is algebraically independent over `E`. If `E` has the property M for `V ∩ E`, then `E(Y)` has the property M for `V ∩ E(Y)`. With the transfer `Singularity.T2Transfer.hasPropertyM_of_denseSubfield` (Theorem 5.10.3), this gives the completion principle. The file `Singularity/Valuation/T4CompletionPrinciple.lean` does this for the named statements of `Singularity.T4Assembly`.

## The proof

Write `w` for the valuation of `V`.

1. **The Taylor bound** (Lemma 3.45.9 for one variable). Let `E ⊆ L = E(y)` with `y` transcendental over `E` and `E` dense in `L`. Let `Z` be a finite set of nonzero polynomials over `E`. Then there are `c, μ ∈ E` with `μ ≠ 0` such that `t = (y - c)/μ` has `w(t) < 1`, and for each `g ∈ Z` we have `g(c) ≠ 0`, `w(g(c)) = w(g(y))` and `w(g⁽ⁿ⁾(c) μⁿ) ≤ w(g(c))` for each Hasse derivative `g⁽ⁿ⁾`. First choose `μ` with a small value, then `c` close to `y`, and use Taylor's formula `h(c) = Σ h⁽ⁿ⁾(y) (c - y)ⁿ` (`Singularity.T9Kaplansky.aeval_eq_sum_hasseDeriv`).
2. **One variable** (Proposition 3.45.10 for one variable). With `L = E(y)` as in Step 1, M(`E`) gives M(`L`). Let `Σ` be a finite subset of `L`. Write each `s ∈ Σ` as `a_s(y)/b_s(y)`, and take `c`, `μ` and `t` of Step 1 for the set of the `a_s` and `b_s`. Then `g(y)/g(c) = Σ rₙ tⁿ` with `rₙ = g⁽ⁿ⁾(c) μⁿ / g(c)`. One use of M(`E`) gives a state `(A, D)` of `E` in which the elements `e_s = a_s(c)/b_s(c)` and the nonzero `rₙ` are monomials and are totally ordered by divisibility. Rule (C) gives `rₙ ∈ A`. The polynomial extension `Singularity.PolynomialState.exists_isState_polynomial` gives a state `(R, D)` of `L` with `A ⊆ R` and `t ∈ R`. So `g(y)/g(c)` is in `R` and has value `1`, so it is a unit of `R`. Thus `s = e_s` times a unit of `R`, and `Σ` is totally ordered by divisibility in `R` because the `e_s` are.
3. **The induction** (Proposition 3.45.10). Add the elements of `Y` one at a time. Each field `E(Y')` with `Y' ⊆ Y` contains `E`, so it is dense in `K`, and Step 2 gives M(`E(Y' ∪ {a})`) from M(`E(Y')`).

## Main results

* `Singularity.CompletionPrinciple.exists_taylor_center`: the Taylor bound (Lemma 3.45.9 for one variable).
* `Singularity.CompletionPrinciple.hasPropertyM_of_transcendental`: M goes up along a dense simple transcendental extension (Proposition 3.45.10 for one variable).
* `Singularity.CompletionPrinciple.hasPropertyM_adjoin_insert`: the same statement for subfields of `K`.
* `Singularity.hasPropertyM_adjoin_of_algebraicIndependent`: the purely transcendental step (Proposition 3.45.10).

## Comparison with the handbook

The handbook asks for rank one, and it uses real numbers for the bounds in Lemma 3.45.9. The proof here takes the minimum of a finite set of values in the value group, so it does not need rank one. The proof does not use that `K` is a function field, but it asks that `Y` is finite. The handbook puts the products `a b'` in the finite set of Step 5 of Proposition 3.45.10. The proof here puts the quotients `a_s(c)/b_s(c)` in the finite set.

## What is not proved

* Lemmas 3.45.9 and 3.45.17 are proved for one variable. The case of several variables is not stated. The proof of Proposition 3.45.10 does the induction on the variables.
* The file does not give the embedding of `K` in the henselization of `E(Y)`.

## References

* The handbook, Volume 9, Section 3.45: Lemma 3.45.9, Proposition 3.45.10, Theorem 3.45.12, Lemma 3.45.17, and Definition 3.45.2 with the rules (U), (C) and (D).
* H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009).
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace CompletionPrinciple

/-! ### Values -/

section Values

variable {L : Type*} [Field L] {W : ValuationSubring L}

/-- The value of `d bⁿ` is at most the value of `d b` if `w(b) ≤ 1` and `n ≠ 0`. -/
theorem valuation_mul_pow_le_mul {d b : L} (hb1 : W.valuation b ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    W.valuation (d * b ^ n) ≤ W.valuation (d * b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [map_mul, map_mul, map_pow, pow_succ]
  gcongr
  exact mul_le_of_le_one_left' (pow_le_one' hb1 m)

/-- If `w(b) ≤ w(z/d)` with `d ≠ 0`, then `w(d b) ≤ w(z)`. -/
theorem valuation_mul_le_of_le_div {d b z : L} (hd : d ≠ 0)
    (hb : W.valuation b ≤ W.valuation (z / d)) : W.valuation (d * b) ≤ W.valuation z := by
  have hz : z = d * (z / d) := by field_simp
  conv_rhs => rw [hz]
  rw [map_mul, map_mul]
  gcongr

/-- If `w(b) < w(z/d)` with `d ≠ 0`, then `w(d b) < w(z)`. -/
theorem valuation_mul_lt_of_lt_div {d b z : L} (hd : d ≠ 0)
    (hb : W.valuation b < W.valuation (z / d)) : W.valuation (d * b) < W.valuation z := by
  have hz : z = d * (z / d) := by field_simp
  conv_rhs => rw [hz]
  rw [map_mul, map_mul]
  exact (mul_lt_mul_iff_right₀ ((Valuation.pos_iff _).mpr hd)).mpr hb

/-- Let `f : A → B` be a map of fields and let `b ≠ 0`. Then `a` has a smaller value than `b` for `W ∩ A` if and only if `f(a)` has a smaller value than `f(b)` for `W`. -/
theorem valuation_comap_lt_iff {A : Type*} [Field A] (W : ValuationSubring L) (f : A →+* L)
    {a b : A} (hb : b ≠ 0) :
    (W.comap f).valuation a < (W.comap f).valuation b ↔ W.valuation (f a) < W.valuation (f b) := by
  have hb' : f b ≠ 0 := (_root_.map_ne_zero f).mpr hb
  rw [← div_lt_one₀ ((Valuation.pos_iff _).mpr hb), ← map_div₀, valuation_comap_lt_one_iff,
    map_div₀, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr hb')]

end Values

/-! ### The Taylor bound -/

section Taylor

variable {E L : Type*} [Field E] [Field L] [Algebra E L] {W : ValuationSubring L}

/-- Let `m ∈ L` be nonzero with `w(m) < 1`, and let `X` be a finite set of nonzero elements of `L`. If `E` is dense in `L`, then there is a nonzero `μ ∈ E` with `w(μ) < 1` and `w(μ) ≤ w(x)` for each `x ∈ X`. -/
theorem exists_valuation_le (hE : DenseSubfield W.valuation (algebraMap E L).fieldRange)
    {m : L} (hm0 : m ≠ 0) (hm : W.valuation m < 1) (X : Finset L) (hX : ∀ x ∈ X, x ≠ 0) :
    ∃ μ : E, μ ≠ 0 ∧ W.valuation (algebraMap E L μ) < 1 ∧
      ∀ x ∈ X, W.valuation (algebraMap E L μ) ≤ W.valuation x := by
  obtain ⟨x₀, hx₀, hmin⟩ := (insert m X).exists_min_image W.valuation
    ⟨m, Finset.mem_insert_self _ _⟩
  have hx₀0 : x₀ ≠ 0 := by
    rcases Finset.mem_insert.mp hx₀ with rfl | h
    · exact hm0
    · exact hX _ h
  obtain ⟨c, hc, -, hv⟩ := DenseSubfield.exists_valuation_sub_lt hE hx₀0
  obtain ⟨μ, rfl⟩ := RingHom.mem_fieldRange.mp hc
  refine ⟨μ, fun h0 => hx₀0 ?_, ?_, fun x hx => ?_⟩
  · rw [h0, map_zero, Valuation.map_zero] at hv
    exact (Valuation.zero_iff _).mp hv.symm
  · rw [hv]
    exact (hmin m (Finset.mem_insert_self _ _)).trans_lt hm
  · rw [hv]
    exact hmin x (Finset.mem_insert_of_mem hx)

/-- Let `X` be a nonempty finite set of nonzero elements of `L`. If `E` is dense in `L`, then for each `y ∈ L` there is `c ∈ E` with `w(y - c) < w(x)` for each `x ∈ X`. -/
theorem exists_valuation_sub_lt_forall (hE : DenseSubfield W.valuation (algebraMap E L).fieldRange)
    (y : L) (X : Finset L) (hX : ∀ x ∈ X, x ≠ 0) (hne : X.Nonempty) :
    ∃ c : E, ∀ x ∈ X, W.valuation (y - algebraMap E L c) < W.valuation x := by
  obtain ⟨x₀, hx₀, hmin⟩ := X.exists_min_image W.valuation hne
  obtain ⟨c, hc, hlt⟩ := hE y x₀ (hX x₀ hx₀)
  obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.mp hc
  exact ⟨c, fun x hx => hlt.trans_le (hmin x hx)⟩

/-- The quotients `g(y) / g⁽ⁿ⁾(y)` for the nonzero Hasse derivatives `g⁽ⁿ⁾` of `g`. -/
noncomputable def ratios (y : L) (g : E[X]) : Finset L :=
  ((Finset.range (g.natDegree + 1)).filter fun n => hasseDeriv n g ≠ 0).image
    fun n => aeval y g / aeval y (hasseDeriv n g)

/-- The elements of `ratios y g` are not zero if `g(y) ≠ 0` and `y` is transcendental. -/
theorem ne_zero_of_mem_ratios {y : L} (hy : Transcendental E y) {g : E[X]} (hg : g ≠ 0) {x : L}
    (hx : x ∈ ratios y g) : x ≠ 0 := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
  have hn' := (Finset.mem_filter.mp hn).2
  exact div_ne_zero (fun h0 => hy ⟨g, hg, h0⟩) (fun h0 => hy ⟨_, hn', h0⟩)

/-- The quotient `g(y) / g⁽ⁿ⁾(y)` is in `ratios y g` if `g⁽ⁿ⁾ ≠ 0`. -/
theorem mem_ratios {y : L} {g : E[X]} {n : ℕ} (hn : hasseDeriv n g ≠ 0) :
    aeval y g / aeval y (hasseDeriv n g) ∈ ratios y g := by
  refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn⟩, rfl⟩
  by_contra h
  exact hn (hasseDeriv_eq_zero_of_lt_natDegree g n (by omega))

/-- **The Taylor bound** (Volume 9, Lemma 3.45.9 of the handbook, for one variable). Let `y ∈ L` be transcendental over `E`, with `E` dense in `L`. Let `Z` be a finite set of nonzero polynomials over `E`. Then there are `c, μ ∈ E` with `μ ≠ 0` such that `t = (y - c)/μ` has `w(t) < 1`, and for each `g ∈ Z`: `g(c) ≠ 0`, `w(g(y)) = w(g(c))`, and `w(g⁽ⁿ⁾(c) μⁿ) ≤ w(g(c))` for each `n`. -/
theorem exists_taylor_center {y : L} (hy : Transcendental E y)
    (hE : DenseSubfield W.valuation (algebraMap E L).fieldRange) (Z : Finset E[X])
    (hZ : ∀ g ∈ Z, g ≠ 0) :
    ∃ c μ : E, μ ≠ 0 ∧ W.valuation ((y - algebraMap E L c) / algebraMap E L μ) < 1 ∧
      ∀ g ∈ Z, eval c g ≠ 0 ∧
        W.valuation (aeval y g) = W.valuation (algebraMap E L (eval c g)) ∧
        ∀ n, W.valuation (algebraMap E L (eval c (hasseDeriv n g) * μ ^ n)) ≤
          W.valuation (algebraMap E L (eval c g)) := by
  have hne : ∀ h : E[X], h ≠ 0 → aeval y h ≠ 0 := fun h hh h0 => hy ⟨h, hh, h0⟩
  have hev : ∀ (h : E[X]) (c : E), algebraMap E L (eval c h) = aeval (algebraMap E L c) h :=
    fun h c => (aeval_algebraMap_apply_eq_algebraMap_eval c h).symm
  -- An element `m ≠ 0` of value less than `1`.
  obtain ⟨c₀, hc₀, hc₀v⟩ := hE y 1 one_ne_zero
  obtain ⟨e₀, rfl⟩ := RingHom.mem_fieldRange.mp hc₀
  rw [map_one] at hc₀v
  have hm0 : y - algebraMap E L e₀ ≠ 0 := fun h0 => hy (by
    rw [sub_eq_zero.mp h0]
    exact isAlgebraic_algebraMap e₀)
  -- The choice of `μ`.
  obtain ⟨μ, hμ0, hμ1, hμle⟩ := exists_valuation_le hE hm0 hc₀v (Z.biUnion (ratios y))
    (fun x hx => by
      obtain ⟨g, hg, hx⟩ := Finset.mem_biUnion.mp hx
      exact ne_zero_of_mem_ratios hy (hZ g hg) hx)
  -- The choice of `c`.
  set H : Finset E[X] := (Z.biUnion fun g =>
    (Finset.range (g.natDegree + 1)).image fun n => hasseDeriv n g).filter (· ≠ 0) with hH
  have hHmem : ∀ g ∈ Z, ∀ n, hasseDeriv n g ≠ 0 → hasseDeriv n g ∈ H := by
    intro g hg n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr ?_, rfl⟩⟩, hn⟩
    by_contra h
    exact hn (hasseDeriv_eq_zero_of_lt_natDegree g n (by omega))
  have hμL : algebraMap E L μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ0
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_forall hE y
    (insert 1 (insert (algebraMap E L μ) (H.biUnion (ratios y)))) (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact one_ne_zero
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hμL
      obtain ⟨h, hh, hx⟩ := Finset.mem_biUnion.mp hx
      exact ne_zero_of_mem_ratios hy (Finset.mem_filter.mp hh).2 hx) (Finset.insert_nonempty _ _)
  have hc1 : W.valuation (algebraMap E L c - y) < 1 := by
    rw [Valuation.map_sub_swap, ← map_one W.valuation]
    exact hc 1 (Finset.mem_insert_self _ _)
  have hcμ : W.valuation (y - algebraMap E L c) < W.valuation (algebraMap E L μ) :=
    hc _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hcH : ∀ h ∈ H, ∀ x ∈ ratios y h, W.valuation (algebraMap E L c - y) < W.valuation x := by
    intro h hh x hx
    rw [Valuation.map_sub_swap]
    exact hc x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨h, hh, hx⟩)))
  -- The main estimate: `w(h(c) - h(y)) < w(h(y))` for `h ∈ H`.
  have hclose : ∀ h ∈ H, W.valuation (aeval (algebraMap E L c) h - aeval y h) <
      W.valuation (aeval y h) := by
    intro h hh
    have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
    have hyh := hne h hh0
    have hexp := T9Kaplansky.aeval_eq_sum_hasseDeriv h y (algebraMap E L c)
    rw [hexp, Finset.sum_range_succ', hasseDeriv_zero', pow_zero, mul_one, add_sub_cancel_right]
    refine Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).mpr hyh) fun n _ => ?_
    by_cases hd : hasseDeriv (n + 1) h = 0
    · rw [hd, map_zero, zero_mul, Valuation.map_zero]
      exact (Valuation.pos_iff _).mpr hyh
    · refine (valuation_mul_pow_le_mul hc1.le (Nat.succ_ne_zero n)).trans_lt ?_
      exact valuation_mul_lt_of_lt_div (hne _ hd) (hcH h hh _ (mem_ratios hd))
  have hval : ∀ h ∈ H, W.valuation (algebraMap E L (eval c h)) = W.valuation (aeval y h) := by
    intro h hh
    rw [hev, ← sub_add_cancel (aeval (algebraMap E L c) h) (aeval y h),
      Valuation.map_add_eq_of_lt_right _ (hclose h hh)]
  have hval0 : ∀ h ∈ H, eval c h ≠ 0 := by
    intro h hh h0
    have := hval h hh
    rw [h0, map_zero, Valuation.map_zero] at this
    exact hne h (Finset.mem_filter.mp hh).2 ((Valuation.zero_iff _).mp this.symm)
  refine ⟨c, μ, hμ0, ?_, fun g hg => ?_⟩
  · rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr hμL)]
    exact hcμ
  have hg0 := hZ g hg
  have hgH : g ∈ H := by
    have := hHmem g hg 0 (by rwa [hasseDeriv_zero'])
    rwa [hasseDeriv_zero'] at this
  refine ⟨hval0 g hgH, (hval g hgH).symm, fun n => ?_⟩
  by_cases hd : hasseDeriv n g = 0
  · rw [hd, eval_zero, zero_mul, map_zero, Valuation.map_zero]
    exact zero_le ..
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hasseDeriv_zero', pow_zero, mul_one]
  rw [hval g hgH, map_mul, map_pow]
  refine (valuation_mul_pow_le_mul hμ1.le hn.ne').trans ?_
  rw [Valuation.map_mul, hval _ (hHmem g hg n hd), ← Valuation.map_mul]
  exact valuation_mul_le_of_le_div (hne _ hd)
    (hμle _ (Finset.mem_biUnion.mpr ⟨g, hg, mem_ratios hd⟩))

end Taylor

/-! ### One variable -/

section OneVariable

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] {W : ValuationSubring L}

/-- **M goes up along a dense simple transcendental extension** (Volume 9, Proposition 3.45.10 of the handbook, for one variable). Let `y ∈ L` be transcendental over `E`, such that each element of `L` is a quotient of two polynomials in `y` over `E`, and let `E` be dense in `L` for `W`. If `E` has the property M for `W ∩ E`, then `L` has the property M for `W`. -/
theorem hasPropertyM_of_transcendental {y : L} (hy : Transcendental E y)
    (hgen : ∀ z : L, ∃ p q : E[X], z = aeval y p / aeval y q)
    (hE : DenseSubfield W.valuation (algebraMap E L).fieldRange)
    (hM : HasPropertyM k (W.comap (algebraMap E L))) : HasPropertyM k W := by
  refine T2Transfer.hasPropertyM_of_forall_finset fun S hS => ?_
  set φ := algebraMap E L with hφdef
  choose pn pd hpq using hgen
  have hpn0 : ∀ s ∈ S, pn s ≠ 0 := fun s hs h0 =>
    hS s hs (by rw [hpq s, h0, map_zero, zero_div])
  have hpd0 : ∀ s ∈ S, pd s ≠ 0 := fun s hs h0 =>
    hS s hs (by rw [hpq s, h0, map_zero, div_zero])
  set Z : Finset E[X] := S.biUnion fun s => {pn s, pd s} with hZ
  have hnZ : ∀ s ∈ S, pn s ∈ Z := fun s hs => Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩
  have hdZ : ∀ s ∈ S, pd s ∈ Z := fun s hs => Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩
  have hZ0 : ∀ g ∈ Z, g ≠ 0 := by
    intro g hg
    obtain ⟨s, hs, hg⟩ := Finset.mem_biUnion.mp hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hpn0 s hs
    · rw [Finset.mem_singleton.mp hg]
      exact hpd0 s hs
  obtain ⟨c, μ, hμ0, htv, hZc⟩ := exists_taylor_center hy hE Z hZ0
  -- The new variable `t = (y - c)/μ`.
  set t : L := (y - φ c) / φ μ with ht_def
  have hμL : φ μ ≠ 0 := (_root_.map_ne_zero _).mpr hμ0
  have hyt : y = φ c + φ μ * t := by
    rw [ht_def]
    field_simp
    ring
  have htt : Transcendental E t := T9TaylorBound.transcendental_div hy c hμ0
  have htgen : ∀ z : L, ∃ p q : E[X], z = aeval t p / aeval t q := by
    intro z
    have hlin : aeval t (C c + C μ * X) = y := by
      rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, hyt]
    refine ⟨(pn z).comp (C c + C μ * X), (pd z).comp (C c + C μ * X), ?_⟩
    rw [aeval_comp, aeval_comp, hlin]
    exact hpq z
  have htaylor : ∀ g : E[X], aeval y g = ∑ n ∈ Finset.range (g.natDegree + 1),
      φ (eval c (hasseDeriv n g) * μ ^ n) * t ^ n :=
    fun g => T9TaylorBound.aeval_eq_sum_mul_pow g y c hμ0
  -- The finite set of `E` for one use of M(`E`).
  set e : L → E := fun s => eval c (pn s) / eval c (pd s) with he
  set r : E[X] → ℕ → E := fun g n => eval c (hasseDeriv n g) * μ ^ n / eval c g with hr
  set T : Finset E := S.image e ∪ ((Z.biUnion fun g =>
    (Finset.range (g.natDegree + 1)).image (r g)).filter (· ≠ 0)) ∪ {1} with hT
  have he0 : ∀ s ∈ S, e s ≠ 0 := fun s hs =>
    div_ne_zero (hZc _ (hnZ s hs)).1 (hZc _ (hdZ s hs)).1
  have hT0 : ∀ x ∈ T, x ≠ 0 := by
    intro x hx
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_singleton] at hx
    rcases hx with (⟨s, hs, rfl⟩ | ⟨-, hx⟩) | rfl
    · exact he0 s hs
    · exact hx
    · exact one_ne_zero
  have h1T : (1 : E) ∈ T := by simp [hT]
  have heT : ∀ s ∈ S, e s ∈ T := fun s hs => by
    simp only [hT, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
  obtain ⟨A₀, D₀, h₀⟩ := hM.exists_isState
  obtain ⟨A, D, ⟨hA, -, -⟩, hmono, hord⟩ := hM.2 A₀ D₀ h₀ T hT0
  -- The coefficients `r g n` lie in `A`, by rule (C).
  have hrA : ∀ g ∈ Z, ∀ n ∈ Finset.range (g.natDegree + 1), r g n ∈ A := by
    intro g hg n hn
    by_cases h0 : r g n = 0
    · rw [h0]
      exact zero_mem A
    have hrT : r g n ∈ T := by
      simp only [hT, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
      exact Or.inl (Or.inr ⟨⟨g, hg, n, hn, rfl⟩, h0⟩)
    obtain ⟨hgc, -, hbound⟩ := hZc g hg
    refine hA.mem_of_dividesIn ?_ h0 (hord _ hrT 1 h1T)
    rw [ValuationSubring.mem_comap, ← W.valuation_le_one_iff, hr, map_div₀, map_div₀,
      div_le_one₀ ((Valuation.pos_iff _).mpr ((_root_.map_ne_zero _).mpr hgc))]
    exact hbound n
  -- The polynomial extension of the state `(A, D)`.
  obtain ⟨R, ι, htR, hι, hR⟩ := PolynomialState.exists_isState_polynomial htt htgen htv hA
  have hR' : IsState W R (D.image ι) := hR.mono (Finset.subset_insert _ _)
  have hιinj : Function.Injective ι := fun a b hab => by
    have h := congrArg (fun x : R => (x : L)) hab
    simp only [hι] at h
    exact Subtype.ext (φ.injective h)
  have hιR : ∀ x : E, x ∈ A → φ x ∈ R := fun x hx => by
    have := (ι ⟨x, hx⟩).2
    rwa [hι] at this
  -- Each `g(y)/g(c)` is in `R` and has value `1`.
  have huR : ∀ g ∈ Z, aeval y g / φ (eval c g) ∈ R := by
    intro g hg
    rw [htaylor g, Finset.sum_div]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    have : φ (eval c (hasseDeriv n g) * μ ^ n) * t ^ n / φ (eval c g) = φ (r g n) * t ^ n := by
      rw [hr, map_div₀]
      ring
    rw [this]
    exact mul_mem (hιR _ (hrA g hg n hn)) (pow_mem htR n)
  have hu1 : ∀ g ∈ Z, W.valuation (aeval y g / φ (eval c g)) = 1 := by
    intro g hg
    obtain ⟨hgc, hv, -⟩ := hZc g hg
    rw [map_div₀, hv, div_self ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hgc))]
  -- Each `s / e s` is a unit of `R`.
  have hw : ∀ s ∈ S, s / φ (e s) =
      aeval y (pn s) / φ (eval c (pn s)) * (aeval y (pd s) / φ (eval c (pd s)))⁻¹ := by
    intro s hs
    have he' : φ (e s) = φ (eval c (pn s)) / φ (eval c (pd s)) := map_div₀ _ _ _
    calc s / φ (e s) = aeval y (pn s) / aeval y (pd s) /
          (φ (eval c (pn s)) / φ (eval c (pd s))) := by rw [he', ← hpq s]
      _ = _ := by rw [div_div_div_comm, div_eq_mul_inv]
  have hwR : ∀ s ∈ S, s / φ (e s) ∈ R := by
    intro s hs
    rw [hw s hs]
    exact mul_mem (huR _ (hnZ s hs)) (hR'.inv_mem (huR _ (hdZ s hs)) (hu1 _ (hdZ s hs)))
  have hw1 : ∀ s ∈ S, W.valuation (s / φ (e s)) = 1 := by
    intro s hs
    rw [hw s hs, map_mul, map_inv₀, hu1 _ (hnZ s hs), hu1 _ (hdZ s hs), inv_one, mul_one]
  have hwinv : ∀ s ∈ S, (s / φ (e s))⁻¹ ∈ R := fun s hs => hR'.inv_mem (hwR s hs) (hw1 s hs)
  have he0' : ∀ s ∈ S, φ (e s) ≠ 0 := fun s hs => (_root_.map_ne_zero _).mpr (he0 s hs)
  refine ⟨R, D.image ι, hR', fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · -- The monomials.
    obtain ⟨w, hwu, a, ha⟩ := hmono (e s) (heT s hs)
    have hcK : φ (e s) = φ (w : E) * ∏ x ∈ D, φ (x : E) ^ a x := by
      have := congrArg φ ha
      simp only [map_mul, map_prod, map_zpow₀] at this
      exact this
    have hunit : IsUnit (⟨s / φ (e s), hwR s hs⟩ : R) :=
      hR'.isUnit_of_valuation_eq_one (a := ⟨s / φ (e s), hwR s hs⟩) (hw1 s hs)
    refine ⟨⟨s / φ (e s), hwR s hs⟩ * ι w, hunit.mul (hwu.map ι), a ∘ Function.invFun ι, ?_⟩
    rw [Finset.prod_image fun x _ y _ h => hιinj h]
    have hprod : ∏ x ∈ D, ((ι x : R) : L) ^ (a ∘ Function.invFun ι) (ι x) =
        ∏ x ∈ D, φ (x : E) ^ a x := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [Function.comp_apply, Function.leftInverse_invFun hιinj x, hι]
    rw [hprod, Subalgebra.coe_mul, hι, mul_assoc, ← hcK]
    change s = s / φ (e s) * φ (e s)
    rw [div_mul_cancel₀ _ (he0' s hs)]
  · -- The order by divisibility.
    have key : ∀ x ∈ S, ∀ z ∈ S, DividesIn A (e x) (e z) → DividesIn R x z := by
      intro x hx z hz hxz
      have hm : φ (e z / e x) ∈ R := hιR _ hxz
      have hx0 := hS x hx
      have hex := he0' x hx
      have hez := he0' z hz
      have heq : z / x = z / φ (e z) * (x / φ (e x))⁻¹ * φ (e z / e x) := by
        rw [map_div₀ φ (e z) (e x)]
        generalize φ (e z) = a at hez ⊢
        generalize φ (e x) = b at hex ⊢
        field_simp
      show z / x ∈ R
      rw [heq]
      exact mul_mem (mul_mem (hwR z hz) (hwinv x hx)) hm
    rcases hord (e s) (heT s hs) (e s') (heT s' hs') with h | h
    · exact Or.inl (key s hs s' hs' h)
    · exact Or.inr (key s' hs' s hs h)

end OneVariable

/-! ### One variable inside `K` -/

section Adjoin

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **M goes up along a dense simple transcendental extension, inside `K`** (Volume 9, Proposition 3.45.10 of the handbook, for one variable). Let `F` be a subfield of `K` that contains `k` and is dense in `K` for `V`, and let `x ∈ K` be transcendental over `F`. If `F` has the property M, then `F(x)` has the property M. -/
theorem hasPropertyM_adjoin_insert {F : IntermediateField k K} {x : K} (hx : Transcendental F x)
    (hF : DenseSubfield V.valuation F.toSubfield)
    (hM : HasPropertyM k (V.comap (algebraMap F K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k (insert x (F : Set K))) K)) := by
  set F' := IntermediateField.adjoin k (insert x (F : Set K)) with hF'
  have hle : F ≤ F' := fun z hz => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hz)
  have hxF' : x ∈ F' := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  let _ : Algebra F F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set x' : F' := ⟨x, hxF'⟩
  -- The transcendence of `x` over `F` inside `F'`.
  have hx' : Transcendental F x' := (transcendental_algebraMap_iff (A := K)
    (algebraMap F' K).injective).mp hx
  -- Each element of `F'` is a quotient of two polynomials in `x` over `F`.
  have hgen : ∀ z : F', ∃ p q : F[X], z = aeval x' p / aeval x' q := by
    intro z
    have hz : (z : K) ∈ IntermediateField.adjoin F {x} := by
      have h1 : F' = (IntermediateField.adjoin F {x}).restrictScalars k := by
        rw [IntermediateField.restrictScalars_adjoin, Set.union_singleton]
      have hsub : ∀ w : K, w ∈ F' → w ∈ IntermediateField.adjoin F {x} := by
        intro w hw
        rw [h1] at hw
        exact hw
      exact hsub _ z.2
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff F (z : K)).mp hz
    refine ⟨p, q, Subtype.ext ?_⟩
    rw [hpq, IntermediateField.coe_div]
    congr 1
    · exact aeval_algebraMap_apply K x' p
    · exact aeval_algebraMap_apply K x' q
  -- The density of `F` in `F'`.
  have hdense : DenseSubfield (V.comap (algebraMap F' K)).valuation
      (algebraMap F F').fieldRange := by
    intro z w hw
    have hw' : (w : K) ≠ 0 := fun h => hw (Subtype.ext h)
    obtain ⟨c, hc, hlt⟩ := hF z w hw'
    refine ⟨algebraMap F F' ⟨c, hc⟩, RingHom.mem_fieldRange.mpr ⟨_, rfl⟩, ?_⟩
    refine (valuation_comap_lt_iff V (algebraMap F' K) hw).mpr ?_
    rw [map_sub]
    exact hlt
  have hW : (V.comap (algebraMap F' K)).comap (algebraMap F F') = V.comap (algebraMap F K) := by
    rw [ValuationSubring.comap_comap]
    rfl
  exact hasPropertyM_of_transcendental hx' hgen hdense (by rw [hW]; exact hM)

end Adjoin

end CompletionPrinciple

/-! ### The purely transcendental step -/

section Main

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **The purely transcendental step** (Volume 9, Proposition 3.45.10 of the handbook). Let `E` be a subfield of `K` that contains `k` and is dense in `K` for `V`, and let `Y ⊆ K` be a finite set that is algebraically independent over `E`. If `E` has the property M for `V ∩ E`, then `E(Y) = k(E ∪ Y)` has the property M for `V ∩ E(Y)`. -/
theorem hasPropertyM_adjoin_of_algebraicIndependent {E : IntermediateField k K} {Y : Set K}
    (hYfin : Y.Finite) (hy : AlgebraicIndependent E ((↑) : Y → K))
    (hE : DenseSubfield V.valuation E.toSubfield)
    (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k ((E : Set K) ∪ Y)) K)) := by
  obtain ⟨T, rfl⟩ := hYfin.exists_finset_coe
  suffices h : ∀ T' : Finset K, T' ⊆ T → HasPropertyM k
      (V.comap (algebraMap (IntermediateField.adjoin k ((E : Set K) ∪ (T' : Set K))) K)) from
    h T subset_rfl
  intro T'
  refine Finset.induction_on T' (fun _ => ?_) ?_
  · have h0 : IntermediateField.adjoin k ((E : Set K) ∪ ((∅ : Finset K) : Set K)) = E := by
      rw [Finset.coe_empty, Set.union_empty]
      exact IntermediateField.adjoin_self k E
    rw [h0]
    exact hM
  intro a T' ha ih hT'
  have haT : a ∈ T := hT' (Finset.mem_insert_self a T')
  have hsub : T' ⊆ T := (Finset.subset_insert a T').trans hT'
  set F := IntermediateField.adjoin k ((E : Set K) ∪ (T' : Set K)) with hFdef
  have hEF : E ≤ F := fun z hz => IntermediateField.subset_adjoin k _ (Or.inl hz)
  have heq : IntermediateField.adjoin k ((E : Set K) ∪ ((insert a T' : Finset K) : Set K)) =
      IntermediateField.adjoin k (insert a (F : Set K)) := by
    rw [hFdef, IntermediateField.adjoin_insert_adjoin, Finset.coe_insert, Set.union_insert]
  -- The element `a` is transcendental over `F = E(T')`.
  have htr : Transcendental F a := by
    let s : Set (T : Set K) := {j | (j : K) ∈ T'}
    have hi : (⟨a, haT⟩ : (T : Set K)) ∉ s := ha
    have h1 := hy.transcendental_adjoin hi
    have hxs : ((↑) : ↥(T : Set K) → K) '' s = (T' : Set K) := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hz
        exact ⟨⟨z, hsub hz⟩, hz, rfl⟩
    rw [hxs, ← IntermediateField.transcendental_adjoin_iff] at h1
    have hle : ∀ z ∈ F, z ∈ IntermediateField.adjoin E (T' : Set K) := by
      intro z hz
      rw [hFdef, ← IntermediateField.restrictScalars_adjoin] at hz
      exact hz
    let f : F →+* IntermediateField.adjoin E (T' : Set K) :=
      { toFun := fun z => ⟨z, hle z z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact h1.of_ringHom_of_comp_eq f (RingHom.id K)
      (fun _ _ h => Subtype.ext (congrArg Subtype.val h :)) (RingHom.ext fun _ => rfl)
  rw [heq]
  exact CompletionPrinciple.hasPropertyM_adjoin_insert htr (hE.of_le fun _ hz => hEF hz)
    (ih hsub)

end Main

end Singularity
