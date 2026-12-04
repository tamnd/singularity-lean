/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3QuotedInputs

/-!
# The split disc and its coordinate

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Proposition 7.4.15 of Volume 9 of the handbook (Proposition 6.9.5) from the theorem of Temkin in the field form, which is the named statement `Singularity.T3QuotedInputs.TemkinSplitDisc`.

## Main definitions

* `Singularity.T3SplitDisc.limitField W A`: the subfield of the limits of the elements of a subfield `A`, that is, the closure of `A`.
* `Singularity.T3SplitDisc.hatK Kc p n`: the field `\hat K_n` of the `a ∈ Ω` with `a ^ p ^ n ∈ \hat K`.
* `Singularity.T3SplitDisc.hatF Fc Kc p n`: the field `\hat F_n` that `\hat F` and `\hat K_n` generate.

## Main results

* `Singularity.T3SplitDisc.exists_splitDisc`: Proposition 7.4.15. Let `F | K` be separable, and let `F ⊄ C_x`. Then there is `n₀` such that for each `n ≥ n₀` there are a field `l = \hat K_n(B)` with `\hat K_n ⊆ l ⊆ \hat F_n`, finite and separable over `\hat K_n`, and `T ∈ \hat F_n`, transcendental over `l`, such that `\hat F_n` is the closure of `l(T)` and `dist(T, \tilde l) < ∞`.
* `Singularity.T3SplitDisc.exists_splitDisc_over`: Proposition 7.4.15 from the corrected statement `TemkinSplitDiscOver`, for `K` that contains `k`. The statement `TemkinSplitDisc` is false as stated, so `exists_splitDisc` has a false hypothesis.
* `Singularity.T3SplitDisc.exists_splitDisc_of_temkinConclusion`: Steps 2 and 4 of the proof, from the conclusion of the theorem of Temkin.
* `Singularity.T3SplitDisc.isLimit_of_isIntegral`: let `A` be an algebraically closed subfield. An element that is algebraic over a field in the closure of `A` lies in the closure of `A`. So the closure of `A` is algebraically closed.
* `Singularity.T3SplitDisc.transcendental_and_not_isLimit`: Step 4 of the proof of Proposition 7.4.15.

## The proof

Step 2: the theorem of Temkin gives a finite set `S` of generators of `k'` with `a ^ p ^ e(a) ∈ \hat K`. Put `n₀ = max e(a)`. For `n ≥ n₀` each `a ^ p ^ n` lies in `\hat K`, so the field form of the theorem gives `l` and `T` over `\hat K_n`.

Step 4: let `C` be the closure of the algebraic closure `\tilde K` of `K` in `Ω`. An element `a` with `a ^ p ^ n ∈ \hat K` is a limit of elements of `\tilde K`: if `c ∈ K` is close to `a ^ p ^ n`, then the root `c ^ {1 / p ^ n}` is close to `a`, because `(a - c ^ {1 / p ^ n}) ^ p ^ n = a ^ p ^ n - c`. So `\hat K_n ⊆ C`. Next, let `z` be algebraic over a field `L ⊆ C`, with the minimal polynomial `f` of degree `d`. Take a monic polynomial `g` over `\tilde K` with coefficients close to those of `f`. Then `g(z)` is small. The polynomial `g` splits over `\tilde K`, so `g(z) = ∏ (z - c_i)` with `c_i ∈ \tilde K`, and some factor `z - c_i` is small. So `z ∈ C`. Thus `l ⊆ C`, and each element that is algebraic over `l`, or a limit of such elements, lies in `C`. If `T` were algebraic over `l`, or if `dist(T, \tilde l) = ∞`, then `T ∈ C`, so `l(T) ⊆ C`, and its closure `\hat F_n` lies in `C`. Then `F ⊆ C`, which is false.

## The scope

* The fields follow `TemkinSplitDisc`. The field `\hat K_n` is the field of the `a ∈ Ω` with `a ^ p ^ n ∈ \hat K`, and `\hat F_n` is the field that `\hat F` and `\hat K_n` generate. By Lemma 7.4.12, part 1, these are the fields `\hat K(u)` and `\hat F(u)` of the handbook when `K = k(x)` and `u = x ^ {1 / p ^ n}`. The proof does not use that `K = k(x)`.
* The field `l` is `\hat K_n(B)` for a finite set `B` of elements that are separable over `\hat K_n`. So it is finite and separable over `\hat K_n`.
* The condition `dist(T, \tilde l) < ∞` is the statement that `T` is not a limit of elements of `\tilde l`. The condition `F ⊄ C_x` is the statement that some element of `F` is not a limit of elements of `\tilde K`.
* Steps 1 and 3 of the proof are the field form of the theorem of Temkin with the facts (A1) to (A6). They are the named statement `TemkinSplitDiscOver`, which is not proved. The older statement `TemkinSplitDisc` does not ask that `K` contains `k`, and it is false.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.13, the facts (A1) to (A6) and Proposition 7.4.15.
* The handbook, Volume 9, Section 6.9: Theorem 6.9.2 and Proposition 6.9.5.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), 65-119, Theorem 3.2.6.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T3SplitDisc

open T3QuotedInputs

universe u

/-! ### Limits and closures -/

section Limits

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- **Division of a bound.** If `v(w) < v(z / u)` and `u ≠ 0`, then `v(w u) < v(z)`. -/
theorem valuation_mul_lt {w u z : Ω} (hu : u ≠ 0) (h : W.valuation w < W.valuation (z / u)) :
    W.valuation (w * u) < W.valuation z := by
  refine lt_of_not_ge fun hc => ?_
  have hvu : W.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  have h1 : W.valuation z * (W.valuation u)⁻¹ ≤ W.valuation (w * u) * (W.valuation u)⁻¹ := by
    gcongr
  rw [map_mul, mul_inv_cancel_right₀ hvu, ← map_inv₀, ← map_mul, ← div_eq_mul_inv] at h1
  exact absurd h (not_lt.2 h1)

/-- **Two bounds at once.** A limit of elements of `A` can be approached below two bounds. -/
theorem exists_lt_lt {A : Set Ω} {y : Ω} (h : IsLimit W A y) {z₁ z₂ : Ω} (h₁ : z₁ ≠ 0)
    (h₂ : z₂ ≠ 0) :
    ∃ a ∈ A, W.valuation (y - a) < W.valuation z₁ ∧ W.valuation (y - a) < W.valuation z₂ := by
  rcases le_total (W.valuation z₁) (W.valuation z₂) with hle | hle
  · obtain ⟨a, ha, h1⟩ := h z₁ h₁
    exact ⟨a, ha, h1, h1.trans_le hle⟩
  · obtain ⟨a, ha, h1⟩ := h z₂ h₂
    exact ⟨a, ha, h1.trans_le hle, h1⟩

/-- **A limit of limits is a limit.** If `y` is a limit of elements of `B`, and each element of `B` is a limit of elements of `A`, then `y` is a limit of elements of `A`. -/
theorem isLimit_trans {A B : Set Ω} {y : Ω} (h : IsLimit W B y) (hB : ∀ b ∈ B, IsLimit W A b) :
    IsLimit W A y := fun z hz => by
  obtain ⟨b, hb, h1⟩ := h z hz
  obtain ⟨a, ha, h2⟩ := hB b hb z hz
  refine ⟨a, ha, ?_⟩
  rw [show y - a = (y - b) + (b - a) by ring]
  exact Valuation.map_add_lt _ h1 h2

theorem eq_of_lt {y a : Ω} (h : W.valuation (y - a) < W.valuation y) :
    W.valuation a = W.valuation y :=
  Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])

theorem ne_zero_of_lt {y a : Ω} (hy : y ≠ 0) (h : W.valuation (y - a) < W.valuation y) : a ≠ 0 :=
  fun ha => hy ((Valuation.zero_iff _).1 (by rw [← eq_of_lt W h, ha, map_zero]))

/-- **The closure of a subfield.** The limits of the elements of a subfield `A` form a subfield. -/
def limitField (A : Subfield Ω) : Subfield Ω where
  carrier := {y | IsLimit W A y}
  zero_mem' := isLimit_of_mem W A.zero_mem
  one_mem' := isLimit_of_mem W A.one_mem
  add_mem' := by
    intro y₁ y₂ h₁ h₂ z hz
    obtain ⟨a₁, ha₁, e₁⟩ := h₁ z hz
    obtain ⟨a₂, ha₂, e₂⟩ := h₂ z hz
    refine ⟨a₁ + a₂, A.add_mem ha₁ ha₂, ?_⟩
    rw [show y₁ + y₂ - (a₁ + a₂) = (y₁ - a₁) + (y₂ - a₂) by ring]
    exact Valuation.map_add_lt _ e₁ e₂
  neg_mem' := by
    intro y h z hz
    obtain ⟨a, ha, e⟩ := h z hz
    refine ⟨-a, A.neg_mem ha, ?_⟩
    rw [show -y - -a = -(y - a) by ring, Valuation.map_neg]
    exact e
  mul_mem' := by
    intro y₁ y₂ h₁ h₂
    by_cases hy₁ : y₁ = 0
    · rw [hy₁, zero_mul]
      exact isLimit_of_mem W A.zero_mem
    by_cases hy₂ : y₂ = 0
    · rw [hy₂, mul_zero]
      exact isLimit_of_mem W A.zero_mem
    intro z hz
    obtain ⟨a₂, ha₂, e₂, e₂'⟩ := exists_lt_lt W h₂ (div_ne_zero hz hy₁) hy₂
    have ha₂0 : a₂ ≠ 0 := ne_zero_of_lt W hy₂ e₂'
    obtain ⟨a₁, ha₁, e₁⟩ := h₁ (z / a₂) (div_ne_zero hz ha₂0)
    refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, ?_⟩
    rw [show y₁ * y₂ - a₁ * a₂ = (y₂ - a₂) * y₁ + (y₁ - a₁) * a₂ by ring]
    exact Valuation.map_add_lt _ (valuation_mul_lt W hy₁ e₂) (valuation_mul_lt W ha₂0 e₁)
  inv_mem' := by
    intro y h
    by_cases hy0 : y = 0
    · rw [hy0, inv_zero]
      exact isLimit_of_mem W A.zero_mem
    intro z hz
    obtain ⟨a, ha, e₁, e₂⟩ := exists_lt_lt W h (mul_ne_zero (mul_ne_zero hz hy0) hy0) hy0
    have ha0 : a ≠ 0 := ne_zero_of_lt W hy0 e₂
    refine ⟨a⁻¹, A.inv_mem ha, ?_⟩
    rw [show y⁻¹ - a⁻¹ = (a - y) * (y * a)⁻¹ by field_simp]
    apply valuation_mul_lt W (inv_ne_zero (mul_ne_zero hy0 ha0))
    have hv : W.valuation (z / (y * a)⁻¹) = W.valuation (z * y * y) := by
      rw [div_inv_eq_mul, map_mul, map_mul, map_mul, map_mul, eq_of_lt W e₂, mul_assoc]
    rw [hv, Valuation.map_sub_swap]
    exact e₁

theorem mem_limitField {A : Subfield Ω} {y : Ω} : y ∈ limitField W A ↔ IsLimit W A y :=
  Iff.rfl

/-- **The closure of an algebraically closed field is algebraically closed.** Let `A` be an algebraically closed field in `Ω`, and let `L` be a subfield of `Ω` whose elements are limits of elements of `A`. Then each element `z` that is algebraic over `L` is a limit of elements of `A`. This is the fact that `C_x` is algebraically closed, in the form that Step 4 of the proof of Proposition 7.4.15 uses. -/
theorem isLimit_of_isIntegral {A : Type*} [Field A] [IsAlgClosed A] [Algebra A Ω] {L : Subfield Ω}
    (hL : ∀ a ∈ L, IsLimit W (Set.range (algebraMap A Ω)) a) {z : Ω} (hz : IsIntegral L z) :
    IsLimit W (Set.range (algebraMap A Ω)) z := by
  by_cases hz0 : z = 0
  · rw [hz0]
    exact isLimit_of_mem W ⟨0, map_zero _⟩
  intro z₀ hz₀
  set f := minpoly L z with hf
  have hfm : f.Monic := minpoly.monic hz
  set d := f.natDegree with hd
  have hb : ∀ j : ℕ, ∃ b : A, W.valuation (((f.coeff j : L) : Ω) - algebraMap A Ω b) <
      W.valuation (z₀ ^ d / z ^ j) := by
    intro j
    obtain ⟨a, ⟨b, rfl⟩, h⟩ :=
      hL _ (f.coeff j).2 _ (div_ne_zero (pow_ne_zero _ hz₀) (pow_ne_zero _ hz0))
    exact ⟨b, h⟩
  choose b hb using hb
  set g : A[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ) with hg
  have hgdeg : (∑ i : Fin d, C (b i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := degree_sum_fin_lt _
  have hgm : g.Monic := monic_X_pow_add hgdeg
  have hgn : g.natDegree = d := by
    rw [hg, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rwa [degree_X_pow]
  have hsplit : g.Splits := IsAlgClosed.splits g
  have hprod : aeval z g = (g.roots.map fun a => z - algebraMap A Ω a).prod := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hgm]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hsmall : W.valuation (aeval z g) < W.valuation (z₀ ^ d) := by
    have h1 : aeval z f = z ^ d + ∑ i : Fin d, ((f.coeff i : L) : Ω) * z ^ (i : ℕ) := by
      conv_lhs => rw [hfm.as_sum]
      rw [Finset.sum_range (fun i => C (f.coeff i) * X ^ i)]
      simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C]
      rfl
    have h2 : aeval z g = z ^ d + ∑ i : Fin d, algebraMap A Ω (b i) * z ^ (i : ℕ) := by
      simp [hg, map_add, map_sum]
    have e : aeval z g =
        ∑ i : Fin d, (algebraMap A Ω (b i) - ((f.coeff i : L) : Ω)) * z ^ (i : ℕ) := by
      have hf0 : aeval z f = 0 := minpoly.aeval L z
      rw [← sub_zero (aeval z g), ← hf0, h1, h2]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hz₀)) fun i _ => ?_
    refine valuation_mul_lt W (pow_ne_zero _ hz0) ?_
    rw [Valuation.map_sub_swap]
    exact hb i
  by_contra hcon0
  have hcon : ∀ a ∈ Set.range (algebraMap A Ω), W.valuation z₀ ≤ W.valuation (z - a) :=
    fun a ha => not_lt.1 fun h => hcon0 ⟨a, ha, h⟩
  have hle : ∀ w ∈ (g.roots.map fun a => z - algebraMap A Ω a).map W.valuation,
      W.valuation z₀ ≤ w := by
    intro w hw
    obtain ⟨w', hw', rfl⟩ := Multiset.mem_map.1 hw
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hw'
    exact hcon _ ⟨a, rfl⟩
  have hpow := Multiset.pow_card_le_prod hle
  rw [Multiset.card_map, Multiset.card_map, ← hsplit.natDegree_eq_card_roots, hgn,
    ← map_multiset_prod, ← hprod, ← map_pow] at hpow
  exact absurd hsmall (not_lt.2 hpow)

end Limits

/-! ### The fields over `\hat K_n` -/

section Fields

variable {Ω : Type*} [Field Ω]

/-- **The field `\hat K_n`.** The field of the `a ∈ Ω` with `a ^ p ^ n ∈ \hat K`. In the handbook it is `\hat K(u)` with `u = x ^ {1 / p ^ n}`. -/
def hatK (Kc : Subfield Ω) (p n : ℕ) [ExpChar Ω p] : Subfield Ω :=
  Kc.comap (iterateFrobenius Ω p n)

/-- **The field `\hat F_n`.** The field that `\hat F` and `\hat K_n` generate. -/
def hatF (Fc Kc : Subfield Ω) (p n : ℕ) [ExpChar Ω p] : Subfield Ω :=
  Subfield.closure ((Fc : Set Ω) ∪ hatK Kc p n)

theorem mem_hatK {Kc : Subfield Ω} {p n : ℕ} [ExpChar Ω p] {a : Ω} :
    a ∈ hatK Kc p n ↔ a ^ p ^ n ∈ Kc := by
  rw [hatK, Subfield.mem_comap, iterateFrobenius_def]

variable (W : ValuationSubring Ω)

/-- **The roots of `\hat K` are limits of algebraic elements** (Step 4 of the proof of Proposition 7.4.15). Let each element of `\hat K` be a limit of elements of `K`, and let `a ^ p ^ n ∈ \hat K`. Then `a` is a limit of elements of the algebraic closure `\tilde K` of `K` in `Ω`. So `\hat K_n ⊆ C_x`. -/
theorem isLimit_of_mem_hatK [IsAlgClosed Ω] {p : ℕ} (hp : p.Prime) [ExpChar Ω p]
    {K Kc : Subfield Ω} (hKd : ∀ y ∈ Kc, IsLimit W K y) {n : ℕ} {a : Ω} (ha : a ∈ hatK Kc p n) :
    IsLimit W {z | IsAlgebraic K z} a := by
  rw [mem_hatK] at ha
  intro z hz
  obtain ⟨c, hc, hlt⟩ := hKd _ ha (z ^ p ^ n) (pow_ne_zero _ hz)
  have hpn : 0 < p ^ n := pow_pos hp.pos n
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hpn
  refine ⟨r, ⟨X ^ (p ^ n) - C ⟨c, hc⟩, X_pow_sub_C_ne_zero hpn _, by
    simp only [map_sub, map_pow, aeval_X, aeval_C, hr]
    exact sub_self _⟩, ?_⟩
  rw [← hr, ← sub_pow_expChar_pow, map_pow, map_pow] at hlt
  exact lt_of_pow_lt_pow_left' _ hlt

/-- **Step 4 of the proof of Proposition 7.4.15.** Let `A` be an algebraically closed field in `Ω`, and let the elements of a subfield `L` be limits of elements of `A`. Let `B` be a finite set of elements that are algebraic over `L`, and put `l = L(B)`. Let `y` be a limit of elements of `l(T)` that is not a limit of elements of `A`. Then `T` is transcendental over `l`, and `T` is not a limit of elements that are algebraic over `l`, that is, `dist(T, \tilde l) < ∞`. -/
theorem transcendental_and_not_isLimit {A : Type*} [Field A] [IsAlgClosed A] [Algebra A Ω]
    {L : Subfield Ω} (hL : ∀ a ∈ L, IsLimit W (Set.range (algebraMap A Ω)) a) (B : Finset Ω)
    (hB : ∀ b ∈ B, IsIntegral L b) {T y : Ω}
    (hy : IsLimit W (Subfield.closure (insert T ((L : Set Ω) ∪ B))) y)
    (hyA : ¬ IsLimit W (Set.range (algebraMap A Ω)) y) :
    Transcendental (Subfield.closure ((L : Set Ω) ∪ B)) T ∧
      ¬ IsLimit W {z | IsAlgebraic (Subfield.closure ((L : Set Ω) ∪ B)) z} T := by
  set C := limitField W (algebraMap A Ω).fieldRange
  have hR : ((algebraMap A Ω).fieldRange : Set Ω) = Set.range (algebraMap A Ω) :=
    RingHom.coe_fieldRange _
  have hC : ∀ w, w ∈ C ↔ IsLimit W (Set.range (algebraMap A Ω)) w := fun w => by
    rw [mem_limitField, hR]
  have hl : Subfield.closure ((L : Set Ω) ∪ B) ≤ C := by
    rw [Subfield.closure_le]
    rintro w (hw | hw)
    · exact (hC w).2 (hL w hw)
    · exact (hC w).2 (isLimit_of_isIntegral W hL (hB w hw))
  have hal : ∀ w, IsAlgebraic (Subfield.closure ((L : Set Ω) ∪ B)) w → w ∈ C := fun w hw =>
    (hC w).2 (isLimit_of_isIntegral W (fun a ha => (hC a).1 (hl ha)) hw.isIntegral)
  have hT : T ∈ C → False := by
    intro hTC
    have h1 : Subfield.closure (insert T ((L : Set Ω) ∪ B)) ≤ C := by
      rw [Subfield.closure_le, Set.insert_subset_iff]
      refine ⟨hTC, ?_⟩
      exact (Subfield.subset_closure).trans (hl.trans le_rfl)
    exact hyA ((hC y).1 (isLimit_trans W hy fun b hb => (hC b).1 (h1 hb)))
  refine ⟨fun h => hT (hal T h), fun h => hT ((hC T).2 ?_)⟩
  rw [← hR]
  exact isLimit_trans W h fun w hw => by
    have := hal w hw
    rwa [hC, ← hR] at this

end Fields

/-! ### Proposition 7.4.15 -/

/-- The step of the proof of Proposition 7.4.15 of the handbook after the theorem of Temkin. From the conclusion of `TemkinSplitDisc` or `TemkinSplitDiscOver` for these fields, and from `F ⊄ C_x`, it gets the conclusion of `exists_splitDisc`. -/
theorem exists_splitDisc_of_temkinConclusion {p : ℕ} (hp : p.Prime) {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [ExpChar Ω p] (W : ValuationSubring Ω) {K Kc Fc : Subfield Ω}
    {F : IntermediateField K Ω} (hFFc : ∀ a ∈ F, a ∈ Fc) (hKd : ∀ y ∈ Kc, IsLimit W K y)
    (hFC : ∃ a ∈ F, ¬ IsLimit W {z | IsAlgebraic K z} a)
    (hS : ∃ S : Finset Ω, (∀ a ∈ S, ∃ e : ℕ, a ^ p ^ e ∈ Kc) ∧
      ∀ n : ℕ, (∀ a ∈ S, a ^ p ^ n ∈ Kc) →
        ∃ (B : Finset Ω) (T : Ω),
          (∀ b ∈ B, b ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)) ∧
            IsSeparable (Kc.comap (iterateFrobenius Ω p n)) b) ∧
          T ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)) ∧
          ∀ y ∈ Subfield.closure ((Fc : Set Ω) ∪ Kc.comap (iterateFrobenius Ω p n)),
            IsLimit W (Subfield.closure
              (insert T ((Kc.comap (iterateFrobenius Ω p n) : Set Ω) ∪ B))) y) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (B : Finset Ω) (T : Ω),
      (∀ b ∈ B, b ∈ hatF Fc Kc p n ∧ IsSeparable (hatK Kc p n) b) ∧
      Subfield.closure ((hatK Kc p n : Set Ω) ∪ B) ≤ hatF Fc Kc p n ∧
      T ∈ hatF Fc Kc p n ∧
      (∀ y ∈ hatF Fc Kc p n,
        IsLimit W (Subfield.closure (insert T ((hatK Kc p n : Set Ω) ∪ B))) y) ∧
      Transcendental (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) T ∧
      ¬ IsLimit W {z | IsAlgebraic (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) z} T := by
  obtain ⟨S, hSe, hconc⟩ := hS
  choose e he using hSe
  refine ⟨S.attach.sup fun a => e a.1 a.2, fun n hn => ?_⟩
  have hn' : ∀ a ∈ S, a ^ p ^ n ∈ Kc := by
    intro a ha
    have hle : e a ha ≤ n :=
      le_trans (Finset.le_sup (f := fun a : S => e a.1 a.2) (Finset.mem_attach _ ⟨a, ha⟩)) hn
    rw [show p ^ n = p ^ e a ha * p ^ (n - e a ha) by rw [← pow_add, Nat.add_sub_cancel' hle],
      pow_mul]
    exact Kc.pow_mem (he a ha) _
  obtain ⟨B, T, hB, hTm, hlim⟩ := hconc n hn'
  obtain ⟨a, haF, haC⟩ := hFC
  set A := algebraicClosure K Ω
  have hA : Set.range (algebraMap A Ω) = {z | IsAlgebraic K z} := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_algebraicClosure_iff.1 w.2
    · intro hz
      exact ⟨⟨z, mem_algebraicClosure_iff.2 hz⟩, rfl⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hL : ∀ b ∈ hatK Kc p n, IsLimit W (Set.range (algebraMap A Ω)) b := fun b hb => by
    rw [hA]
    exact isLimit_of_mem_hatK W hp hKd hb
  have haFc : a ∈ hatF Fc Kc p n := Subfield.subset_closure (Or.inl (hFFc a haF))
  have h4 := transcendental_and_not_isLimit W hL B (fun b hb => (hB b hb).2.isIntegral)
    (hlim a haFc) (by rwa [hA])
  refine ⟨B, T, hB, ?_, hTm, hlim, h4⟩
  rw [Subfield.closure_le]
  rintro w (hw | hw)
  · exact Subfield.subset_closure (Or.inr hw)
  · exact (hB w hw).1


/-- **The split disc** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5). Assume the theorem of Temkin in the field form, `TemkinSplitDisc p`, with its hypotheses: `k` and `Ω` are algebraically closed of characteristic `p`, `Ω` is complete for a valuation ring `W` of rank one that is trivial on `k` and has the residue field `k`, `K` is dense in the closed field `\hat K`, `F` is dense in the closed field `\hat F`, `F | K` is a separable function field of one variable, and `\hat F / \hat K` is transcendentally immediate. Assume that `F ⊄ C_x`: some element of `F` is not a limit of elements of the algebraic closure `\tilde K` of `K` in `Ω`.

Then there is `n₀` with this property. For each `n ≥ n₀` there are a finite set `B ⊆ \hat F_n` of elements that are separable over `\hat K_n` and an element `T ∈ \hat F_n` such that, for `l = \hat K_n(B)`: `l ⊆ \hat F_n`, each element of `\hat F_n` is a limit of elements of `l(T)`, `T` is transcendental over `l`, and `T` is not a limit of elements that are algebraic over `l`, that is, `dist(T, \tilde l) < ∞`. -/
theorem exists_splitDisc {p : ℕ} (hT : TemkinSplitDisc.{u} p) (hp : p.Prime) {k Ω : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [ExpChar Ω p] [Algebra k Ω]
    (W : ValuationSubring Ω) (hW : ringKrullDim W = 1) (hc : IsSeqComplete W)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    {K Kc Fc : Subfield Ω} {F : IntermediateField K Ω} {t : Ω}
    (hKKc : K ≤ Kc) (hKcFc : Kc ≤ Fc) (hFFc : ∀ a ∈ F, a ∈ Fc)
    (hKd : ∀ y ∈ Kc, IsLimit W K y) (hFd : ∀ y ∈ Fc, IsLimit W F y)
    (hKcl : IsClosedField W Kc) (hFcl : IsClosedField W Fc)
    (hFfg : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (htor : ∀ a ∈ Fc, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ b ∈ Kc, W.valuation (a ^ n) = W.valuation b)
    (hFC : ∃ a ∈ F, ¬ IsLimit W {z | IsAlgebraic K z} a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (B : Finset Ω) (T : Ω),
      (∀ b ∈ B, b ∈ hatF Fc Kc p n ∧ IsSeparable (hatK Kc p n) b) ∧
      Subfield.closure ((hatK Kc p n : Set Ω) ∪ B) ≤ hatF Fc Kc p n ∧
      T ∈ hatF Fc Kc p n ∧
      (∀ y ∈ hatF Fc Kc p n,
        IsLimit W (Subfield.closure (insert T ((hatK Kc p n : Set Ω) ∪ B))) y) ∧
      Transcendental (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) T ∧
      ¬ IsLimit W {z | IsAlgebraic (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) z} T := by
  exact exists_splitDisc_of_temkinConclusion hp W hFFc hKd hFC
    (hT hp k Ω W hW hc hk hres K Kc Fc F t hKKc hKcFc hFFc hKd hFd hKcl hFcl hFfg htF ht hsep htor)

/-- **The split disc, over `k`** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5). This is `exists_splitDisc` with the corrected theorem of Temkin, `TemkinSplitDiscOver p`, and the hypothesis that `K` contains `k`. Assume `TemkinSplitDiscOver p` with its hypotheses: `k` and `Ω` are algebraically closed of characteristic `p`, `Ω` is complete for a valuation ring `W` of rank one that is trivial on `k` and has the residue field `k`, `K` is dense in the closed field `\hat K`, `F` is dense in the closed field `\hat F`, `F | K` is a separable function field of one variable, and `\hat F / \hat K` is transcendentally immediate. Assume that `F ⊄ C_x`: some element of `F` is not a limit of elements of the algebraic closure `\tilde K` of `K` in `Ω`.

Then there is `n₀` with this property. For each `n ≥ n₀` there are a finite set `B ⊆ \hat F_n` of elements that are separable over `\hat K_n` and an element `T ∈ \hat F_n` such that, for `l = \hat K_n(B)`: `l ⊆ \hat F_n`, each element of `\hat F_n` is a limit of elements of `l(T)`, `T` is transcendental over `l`, and `T` is not a limit of elements that are algebraic over `l`, that is, `dist(T, \tilde l) < ∞`. -/
theorem exists_splitDisc_over {p : ℕ} (hT : TemkinSplitDiscOver.{u} p) (hp : p.Prime)
    {k Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [ExpChar Ω p]
    [Algebra k Ω]
    (W : ValuationSubring Ω) (hW : ringKrullDim W = 1) (hc : IsSeqComplete W)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1)
    {K Kc Fc : Subfield Ω} {F : IntermediateField K Ω} {t : Ω}
    (hkK : ∀ c : k, algebraMap k Ω c ∈ K)
    (hKKc : K ≤ Kc) (hKcFc : Kc ≤ Fc) (hFFc : ∀ a ∈ F, a ∈ Fc)
    (hKd : ∀ y ∈ Kc, IsLimit W K y) (hFd : ∀ y ∈ Fc, IsLimit W F y)
    (hKcl : IsClosedField W Kc) (hFcl : IsClosedField W Fc)
    (hFfg : F.FG) (htF : t ∈ F) (ht : Transcendental K t) (hsep : ∀ a ∈ F, IsSeparable K⟮t⟯ a)
    (htor : ∀ a ∈ Fc, a ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ b ∈ Kc, W.valuation (a ^ n) = W.valuation b)
    (hFC : ∃ a ∈ F, ¬ IsLimit W {z | IsAlgebraic K z} a) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (B : Finset Ω) (T : Ω),
      (∀ b ∈ B, b ∈ hatF Fc Kc p n ∧ IsSeparable (hatK Kc p n) b) ∧
      Subfield.closure ((hatK Kc p n : Set Ω) ∪ B) ≤ hatF Fc Kc p n ∧
      T ∈ hatF Fc Kc p n ∧
      (∀ y ∈ hatF Fc Kc p n,
        IsLimit W (Subfield.closure (insert T ((hatK Kc p n : Set Ω) ∪ B))) y) ∧
      Transcendental (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) T ∧
      ¬ IsLimit W {z | IsAlgebraic (Subfield.closure ((hatK Kc p n : Set Ω) ∪ B)) z} T := by
  exact exists_splitDisc_of_temkinConclusion hp W hFFc hKd hFC
    (hT hp k Ω W hW hc hk hres K Kc Fc F t hkK hKKc hKcFc hFFc hKd hFd hKcl hFcl hFfg htF ht hsep
      htor hFC)

end T3SplitDisc

end Singularity
