/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SecondLevelType

/-!
# The odd classes and the condition (P1) at the second level

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR. It formalizes the results of the research note on the condition (P1) of Question 9.6.11 of Volume 9 of the handbook (Section 9.6) that its referee report lists as ready for Lean, with the repairs of the report. The values are in multiplicative notation: a larger value means that the element is farther from `0`, and the additive value `ν < 0` of the note is a value `> 1` here. The map `℘(y) = y ^ p - y` is the Artin-Schreier map.

The condition (P1) asks that each maximizer `f` of a defect step `℘(θ) = g` over `N₂` with `μ* < 0` has the index `1` in its dominant set `M(f)`. The note reduces (P1) to a parity property of the classes `a + ℘(N₁)` of the base `N₁`: a class can contain an odd element, that is an element of the group `H_od` of the series with support in `Γ \ pΓ` (Setting H of Section 3.60 of the handbook).

## Main results

* **The parity conditions** (Definition P.4). `OddClasses p B O` is (Odd): each class `a + ℘(B)` with `a ∈ B` contains an element of the subgroup `O` of the odd elements. `OddRamifiedClasses W p B O` is (Odd*): each ramified class contains an odd element. (Odd) implies (Odd*) (`OddClasses.oddRamifiedClasses`). `IsPowValue W p L γ` says that the value `γ` is in `pΓ_L`.
* **Lemma P.1.** Part 4: `valuation_artinSchreier_of_one_lt`, `valuation_artinSchreier_le_one`, `valuation_artinSchreier_eq_pow` and `isPowValue_of_one_lt`. Part 1: `exists_artinSchreier_eq_of_le_one`, with Hensel's lemma `exists_artinSchreier_eq_of_lt_one`. Part 2: `le_valuation_sub_artinSchreier` (a reduced element) and `exists_valuation_sub_artinSchreier_lt` (the reduction of an element with a value in `pΓ`).
* **The additive polynomial `Φ`** (Section 2 of the note). `addPoly p E κ u = ∑_{e ∈ E} κ_e u ^ (p ^ (e + 1))` is additive (`addPoly_add`, `addPoly_sub`), and `Φ(u)` is odd for `u ∈ B` (`addPoly_mem_odd`).
* **Lemmas P.7 and P.8 and Theorem P.9 in the abstract form.** The structure `OddDominantData` collects the hypothesis (H_odd) in the abstract form of Theorem P.9, part 3: a base `B`, a field `L ⊇ B` in which the odd values are not in `pΓ_L`, an element `T ∈ L` with the algebraic point test over `B`, and the dominant terms `κ_e` of weight `μ < 0`. Then:
  * Lemma P.7, part 1: `OddDominantData.valuation_addPoly` (the index `J` dominates `Φ(u)`) and `OddDominantData.not_isPowValue_rho` (the value `ρ(T - b)` is not in `pΓ_L`);
  * Lemma P.7, part 2: `exists_eval_eq_add_addPoly`, the expansion `f(T) = f(b₁) + Φ(T - b₁) + Δ` with a small `Δ` for `b₁` near `T`;
  * Lemma P.8: `OddDominantData.dichotomy` and `OddDominantData.valuation_sub_artinSchreier`;
  * Theorem P.9, the main step: `OddDominantData.sub_artinSchreier_not_mem`. The class `a₁ + ℘(B)` of a representative with (H_odd) has no odd element. For a representative `f`, this is `OddDominantData.exists_forall_not_mem`;
  * Theorem P.9, part 1: `OddDominantData.isPowValue_of_oddRamifiedClasses`. Under (Odd*) the class is a defect class;
  * Theorem P.9, part 2: `OddDominantData.false_of_oddClasses` and `OddDominantData.false_of_oddClasses_of_eval`. Under (Odd) no representative satisfies (H_odd);
  * at the second level, `OddDominantData.of_secondLevel` gives the structural conditions for `B = N₁`, `L = N₂(θ)` and `T = t₂` from the algebraic point test of Lemma 9.6.1, part 3.
* **Proposition P.5.** `oddClasses_of_mono`: a henselian base whose elements are finite sums of monomials plus an element of value `≤ 1` has (Odd). The descent of one monomial is `exists_sub_artinSchreier_mem_of_mono`.
* **Lemma P.6 (peeling an even index), pointwise.** For the polynomial `Singularity.artinSchreierPeel` at the index `i = p ^ (b + 1)`: the index `i` leaves the dominant set (`hasseDeriv_artinSchreierPeel_pow_succ_eval`), the new term has the weight `μ / p > μ` (`lt_ev_peel`), and the index `p ^ b` keeps its value if it is dominant (`valuation_hasseDeriv_artinSchreierPeel_pow`) and does not become dominant otherwise (`hasseDeriv_artinSchreierPeel_pow_eval`). The other indices do not change (`Singularity.hasseDeriv_artinSchreierPeel_of_ne`).
* **Proposition P.12 (the exchange of `t₁` for `θ`).** `sup_adjoin_eq_henselization`: if `℘(θ + c) = u T₁ + v` with `u ≠ 0`, `u, v ∈ h(E₀)` and `c ∈ N₂ = h(E₀(T₁))`, then `N₂(θ) = h(E₀(θ + c))`. `transcendental_of_artinSchreier_eq` is the transcendence of `θ + c` over `E₀`.
* **Proposition P.15, parts 1 and 2 (the Frobenius conjugation).** Part 1: `pow_sub_mem` and `exists_artinSchreier_iff` (the class of `g` over `N ^ (1/q)` is the inverse image of the class of `g` over `N` under `u ↦ u ^ q`). Part 2: `expand_map_iterateFrobenius` (`P^φ(S ^ q) = P ^ q`), `eval_hasseDeriv_expand_map_iterateFrobenius` (the Hasse derivatives of orders prime to `q` vanish, and `F^[qi](r) = P^[i](r) ^ q`) and `valuation_hasseDeriv_expand_map_iterateFrobenius` (`β_{qi}(F) = q β_i(P)`).

## The repairs of the referee

* Theorem P.9, part 3, is about maximizers only: it excludes a representative with (H_odd), and by Lemma P.6 a maximizer with `1 ∉ M(f)` gives one. It does not recover the full Theorem 4.4.4 of the handbook. It generalizes Lemma X (Section 4.4 of the handbook, the block on the irrational case after Theorem 4.4.4; in Lean `Singularity.T1CaseOneIrrational.exists_valuation_eq_pow_of_cut` and `Singularity.T1CaseOneIrrational.valuation_eq_pow_of_not_isGLB`) from `M(f) = {J}` to (H_odd).
* Proposition P.5 cites Lemma 3.54.10, parts 1 and 2, of the handbook for the finite negative support. Here this input is the hypothesis `hacc` of `oddClasses_of_mono`.
* Proposition P.12 is the exchange for a representative linear in `t₁`, without a type hypothesis on `t₁`. The hypothesis `t₂ ∈ H` is not used anywhere in this file.

## The choices

* The real weight `ev` turns products into sums and reverses the order, as in `Singularity.T5SecondLevelType.isLeast_one_of_natDegree_lt`. The bound `Λ` of the weights `ev(v(T - b))` plays the role of `λ₂`.
* The odd elements are an abstract additive subgroup `O`. The two properties of `H_od` that the proofs use are fields of `OddDominantData`: a nonzero odd element has a value outside `pΓ_L`, and `O` is stable under the multiplication by `p`-th powers of elements of `B`.
* The point test of Lemma 9.6.1, part 3, replaces the sequence `a_r` of the note. Lemma P.7, part 2, gives an `ε` and holds for each `b₁` with `ev(v(T - b₁)) > Λ - ε`.
* Lemma P.6 is pointwise: the statement on maximizers needs the set `R` of representatives of Section 0 of the note, which has no Lean form yet.

## What is not proved

* Target T5 is not proved. Box H2 (`Singularity.T5TameSecondLevel.TameDescentSecondLevel`) and box A4 stay open. No box of issue #678 is closed by this file.
* (Odd) for `N₁` is not proved, except through the hypotheses of `oddClasses_of_mono`. So (P1) is proved only in the conditional form of Theorem P.9.
* Lemma P.10, Proposition P.11, Proposition P.13 and Conjecture P.13a are not formalized. They depend on the Section 4.2 machinery over the specific `t₁` and on open hypotheses. A later referee report shows that P.13 is vacuous.
* Proposition P.15, parts 3 and 4, are not formalized.

## References

* The handbook, Volume 9, Section 9.6 (Lemma 9.6.1, part 3, Question 9.6.11, the condition (P1)), Section 3.60 (Setting H), Lemma 3.54.10, Section 4.4 (Theorem 4.4.4 and Lemma X), Lemma 4.2.19.
* The research note on the condition (P) of Question 9.6.11 at the second level, Lemma P.1, Definition P.4, Proposition P.5, Lemma P.6, Lemmas P.7 and P.8, Theorem P.9, Proposition P.12 and Proposition P.15, and its referee report, sections 1.5, 1.7 and 6.
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5OddClasses

open T5TameSecondLevel T5SecondLevelType

/-! ### The parity conditions -/

section Defs

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **A `p`-th power value.** The value `γ` is the `p`-th power of a value of `L`: `γ = v(y) ^ p` for some `y ∈ L`. In the additive notation of the handbook, `γ ∈ pΓ_L`. -/
def IsPowValue (W : ValuationSubring Ω) (p : ℕ) (L : IntermediateField k Ω) (γ : W.ValueGroup) :
    Prop :=
  ∃ y ∈ L, W.valuation y ^ p = γ

/-- **The property (Odd)** (Definition P.4 of the research note). Each Artin-Schreier class `a + ℘(B)` of `B` contains an odd element: for each `a ∈ B` there is `c ∈ B` with `a - ℘(c) ∈ O`, where `℘(c) = c ^ p - c`. The odd elements are the elements of the additive subgroup `O` of `Ω`. In Setting H of Section 3.60 of the handbook, `O` is the group `H_od` of the series with support in `Γ \ pΓ`. -/
def OddClasses (p : ℕ) (B : IntermediateField k Ω) (O : AddSubgroup Ω) : Prop :=
  ∀ a ∈ B, ∃ c ∈ B, a - (c ^ p - c) ∈ O

/-- **The property (Odd*)** (Definition P.4 of the research note). Each ramified Artin-Schreier class of `B` contains an odd element. A class `a + ℘(B)` is ramified if it contains an element `a - ℘(c)` with a value `> 1` that is not the `p`-th power of a value of `B` (Lemma P.1, part 3). -/
def OddRamifiedClasses (W : ValuationSubring Ω) (p : ℕ) (B : IntermediateField k Ω)
    (O : AddSubgroup Ω) : Prop :=
  ∀ a ∈ B, ∀ c ∈ B, 1 < W.valuation (a - (c ^ p - c)) →
    ¬ IsPowValue W p B (W.valuation (a - (c ^ p - c))) → ∃ c' ∈ B, a - (c' ^ p - c') ∈ O

/-- (Odd) implies (Odd*). -/
theorem OddClasses.oddRamifiedClasses {W : ValuationSubring Ω} {p : ℕ} {B : IntermediateField k Ω}
    {O : AddSubgroup Ω} (h : OddClasses p B O) : OddRamifiedClasses W p B O :=
  fun a ha _ _ _ _ => h a ha

end Defs

/-! ### Real weights -/

section Weight

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {ev : Γ₀ → ℝ}

/-- A real weight has `ev(1) = 0`. -/
theorem ev_one (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b) : ev 1 = 0 := by
  have h := hev 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

/-- A real weight has `ev(a ^ n) = n ev(a)`. -/
theorem ev_pow (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b) {a : Γ₀} (ha : a ≠ 0)
    (n : ℕ) : ev (a ^ n) = n * ev a := by
  induction n with
  | zero => simp [ev_one hev]
  | succ n ih =>
    rw [pow_succ, hev _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

/-- A smaller weight is a larger value. -/
theorem lt_of_ev_lt (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) {a b : Γ₀} (ha : a ≠ 0)
    (h : ev a < ev b) : b < a := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd (hev' a b ha hab) (not_lt.2 h.le)
  · exact absurd h (lt_irrefl _)
  · exact hab

/-- A larger value has a weight that is not larger. -/
theorem ev_le_of_le (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) {a b : Γ₀} (ha : a ≠ 0)
    (h : a ≤ b) : ev b ≤ ev a := by
  rcases h.lt_or_eq with h | rfl
  · exact (hev' a b ha h).le
  · exact le_rfl

/-- A negative weight is a value `> 1`. -/
theorem one_lt_of_ev_neg (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) {a : Γ₀} (ha : a ≠ 0) (h : ev a < 0) : 1 < a :=
  lt_of_ev_lt hev' ha (by rw [ev_one hev]; exact h)

end Weight

/-! ### Lemma P.1, part 4: the values of `℘(y)` -/

section ArtinSchreierValue

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {p : ℕ}
  [Fact p.Prime] [CharP Ω p]

omit [CharP Ω p] in
/-- **Lemma P.1, part 4, the first half.** If `v(y) > 1`, then `v(y ^ p - y) = v(y) ^ p`. In additive notation, `ν(℘(y)) = pν(y)` for `ν(y) < 0`. -/
theorem valuation_artinSchreier_of_one_lt {y : Ω} (hy : 1 < W.valuation y) :
    W.valuation (y ^ p - y) = W.valuation y ^ p := by
  have hlt : W.valuation y < W.valuation (y ^ p) := by
    rw [map_pow]
    calc W.valuation y = W.valuation y ^ 1 := (pow_one _).symm
      _ < W.valuation y ^ p := pow_lt_pow_right₀ hy (Fact.out : p.Prime).one_lt
  rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), map_pow]

omit [Fact p.Prime] [CharP Ω p] in
/-- **Lemma P.1, part 4, the second half.** If `v(y) ≤ 1`, then `v(y ^ p - y) ≤ 1`. -/
theorem valuation_artinSchreier_le_one {y : Ω} (hy : W.valuation y ≤ 1) :
    W.valuation (y ^ p - y) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hy) hy)

omit [CharP Ω p] in
/-- **Lemma P.1, part 4.** If `v(y ^ p - y) > 1`, then `v(y ^ p - y) = v(y) ^ p`. -/
theorem valuation_artinSchreier_eq_pow {y : Ω} (h : 1 < W.valuation (y ^ p - y)) :
    W.valuation (y ^ p - y) = W.valuation y ^ p := by
  rcases le_or_gt (W.valuation y) 1 with hy | hy
  · exact absurd h (not_lt.2 (valuation_artinSchreier_le_one hy))
  · exact valuation_artinSchreier_of_one_lt hy

omit [CharP Ω p] in
/-- **Lemma P.1, part 4, for a field `L`.** Let `y ∈ L` with `v(y ^ p - y) > 1`. Then this value is the `p`-th power of a value of `L`. In additive notation, a negative value of `℘(y)` lies in `pΓ_L`. -/
theorem isPowValue_of_one_lt {L : IntermediateField k Ω} {y : Ω} (hy : y ∈ L)
    (h : 1 < W.valuation (y ^ p - y)) : IsPowValue W p L (W.valuation (y ^ p - y)) :=
  ⟨y, hy, (valuation_artinSchreier_eq_pow h).symm⟩

end ArtinSchreierValue

/-! ### The additive polynomial `Φ` -/

section AddPoly

variable {Ω : Type*} [Field Ω] {p : ℕ}

/-- **The additive polynomial `Φ`** (Section 2 of the research note). `Φ(u) = ∑_{e ∈ E} κ_e u ^ (p ^ (e + 1))`. The index `i = p ^ (e + 1)` runs over the dominant set `M(f)`, which under (H_odd) consists of powers `p ^ s` with `s ≥ 1`. -/
def addPoly (p : ℕ) (E : Finset ℕ) (κ : ℕ → Ω) (u : Ω) : Ω :=
  ∑ e ∈ E, κ e * u ^ p ^ (e + 1)

variable [Fact p.Prime] [CharP Ω p] {E : Finset ℕ} {κ : ℕ → Ω}

/-- `Φ` is additive. -/
theorem addPoly_add (u w : Ω) : addPoly p E κ (u + w) = addPoly p E κ u + addPoly p E κ w := by
  simp only [addPoly, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

/-- `Φ` is additive, for a difference. -/
theorem addPoly_sub (u w : Ω) : addPoly p E κ (u - w) = addPoly p E κ u - addPoly p E κ w := by
  simp only [addPoly, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]

omit [CharP Ω p] in
/-- `Φ(0) = 0`. -/
theorem addPoly_zero : addPoly p E κ 0 = 0 :=
  Finset.sum_eq_zero fun _ _ => by
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

variable {k : Type*} [Field k] [Algebra k Ω]

omit [Fact p.Prime] [CharP Ω p] in
/-- `Φ(u) ∈ B` for `u ∈ B` if the coefficients are in `B`. -/
theorem addPoly_mem {B : IntermediateField k Ω} (hκ : ∀ e ∈ E, κ e ∈ B) {u : Ω} (hu : u ∈ B) :
    addPoly p E κ u ∈ B :=
  sum_mem fun e he => mul_mem (hκ e he) (pow_mem hu _)

omit [Fact p.Prime] [CharP Ω p] in
/-- **`Φ(u)` is odd** (Section 2 of the research note). Let the coefficients be odd, and let the odd elements be stable under the multiplication by `p`-th powers of elements of `B`. Then `Φ(u)` is odd for `u ∈ B`, because `κ_e u ^ (p ^ (e + 1)) = κ_e (u ^ (p ^ e)) ^ p`. -/
theorem addPoly_mem_odd {B : IntermediateField k Ω} {O : AddSubgroup Ω}
    (hO : ∀ a ∈ O, ∀ u ∈ B, a * u ^ p ∈ O) (hκ : ∀ e ∈ E, κ e ∈ O) {u : Ω} (hu : u ∈ B) :
    addPoly p E κ u ∈ O :=
  sum_mem fun e he => by
    rw [pow_succ, pow_mul]
    exact hO _ (hκ e he) _ (pow_mem hu _)

end AddPoly

/-! ### Lemmas P.7 and P.8 and Theorem P.9 in the abstract form -/

section Abstract

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The value `ρ(u) = v(κ_J) v(u) ^ J` of the dominant term of `Φ(u)`, with `J = p ^ (eJ + 1)`. In additive notation, `ρ(u) = β_J + Jν(u)`. -/
noncomputable def rho (W : ValuationSubring Ω) (p : ℕ) (κ : ℕ → Ω) (eJ : ℕ) (u : Ω) : W.ValueGroup :=
  W.valuation (κ eJ) * W.valuation u ^ p ^ (eJ + 1)

theorem rho_def {W : ValuationSubring Ω} {p : ℕ} {κ : ℕ → Ω} {eJ : ℕ} (u : Ω) :
    rho W p κ eJ u = W.valuation (κ eJ) * W.valuation u ^ p ^ (eJ + 1) := rfl

/-- **The data of Lemmas P.7 and P.8** (the hypothesis (H_odd) of the research note, in the abstract form of Theorem P.9, part 3). The fields `B ⊆ L` are intermediate fields of `Ω/k`, and `T ∈ L`. In the application `B = N₁`, `L = N₂(θ)` and `T` is the image of `t₂`.

* `ev` is a real weight of the values, and `Λ` is an upper bound of the weights `ev(v(T - b))` with `b ∈ B`. In additive notation `Λ = λ₂ = dist(T, B)`.
* `T` passes the algebraic point test over `B` (Lemma 9.6.1, part 3, of the handbook): for each `a` algebraic over `B` some `b ∈ B` has `v(T - b) < v(T - a)`.
* `E` is a finite set of exponents with the largest element `eJ`. The coefficients `κ_e ∈ B` are odd and not zero, and `ev(v(κ_e)) + p ^ (e + 1) Λ = μ < 0`. So `M = {p ^ (e + 1) : e ∈ E}` is the dominant set, `J = p ^ (eJ + 1)`, and `κ_e` has the value `β_i` of the Hasse derivative of order `i = p ^ (e + 1)`.
* A nonzero odd element has a value that is not the `p`-th power of a value of `L`, and the odd elements are stable under the multiplication by `p`-th powers of elements of `B`. In Setting H of Section 3.60, `O = H_od`, and the first condition holds because `L` has the value group `Γ`. -/
structure OddDominantData (W : ValuationSubring Ω) (p : ℕ) (B L : IntermediateField k Ω)
    (O : AddSubgroup Ω) (ev : W.ValueGroup → ℝ) (Λ μ : ℝ) (E : Finset ℕ) (κ : ℕ → Ω) (eJ : ℕ)
    (T : Ω) : Prop where
  le : B ≤ L
  mem_L : T ∈ L
  ev_mul : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b
  ev_anti : ∀ a b, a ≠ 0 → a < b → ev b < ev a
  le_bound : ∀ b ∈ B, ev (W.valuation (T - b)) ≤ Λ
  pointTest : ∀ a : Ω, IsAlgebraic B a → ∃ b ∈ B, W.valuation (T - b) < W.valuation (T - a)
  mem_E : eJ ∈ E
  le_eJ : ∀ e ∈ E, e ≤ eJ
  mem_B : ∀ e ∈ E, κ e ∈ B
  mem_O : ∀ e ∈ E, κ e ∈ O
  ne_zero : ∀ e ∈ E, κ e ≠ 0
  weight : ∀ e ∈ E, ev (W.valuation (κ e)) + (p : ℝ) ^ (e + 1) * Λ = μ
  neg : μ < 0
  odd_val : ∀ a ∈ O, a ≠ 0 → ¬ IsPowValue W p L (W.valuation a)
  odd_mul : ∀ a ∈ O, ∀ u ∈ B, a * u ^ p ∈ O

namespace OddDominantData

variable {W : ValuationSubring Ω} {p : ℕ} {B L : IntermediateField k Ω} {O : AddSubgroup Ω}
  {ev : W.ValueGroup → ℝ} {Λ μ : ℝ} {E : Finset ℕ} {κ : ℕ → Ω} {eJ : ℕ} {T : Ω}
  [Fact p.Prime] (h : OddDominantData W p B L O ev Λ μ E κ eJ T)
include h

omit [Fact p.Prime] in
/-- `T` is not algebraic over `B`: `T - a ≠ 0` for `a` algebraic over `B`. -/
theorem sub_ne_zero {a : Ω} (ha : IsAlgebraic B a) : T - a ≠ 0 := by
  intro h0
  obtain ⟨b, -, hb⟩ := h.pointTest a ha
  rw [h0, map_zero] at hb
  exact not_lt_zero hb

omit [Fact p.Prime] in
/-- For `a` algebraic over `B`, the weight of `T - a` is `< Λ`. In additive notation, `ν(T - a) < λ₂`. -/
theorem ev_lt {a : Ω} (ha : IsAlgebraic B a) : ev (W.valuation (T - a)) < Λ := by
  obtain ⟨b, hb, hlt⟩ := h.pointTest a ha
  have hb0 : W.valuation (T - b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (h.sub_ne_zero (isAlgebraic_algebraMap (⟨b, hb⟩ : B)))
  exact (h.ev_anti _ _ hb0 hlt).trans_le (h.le_bound b hb)

omit [Fact p.Prime] in
/-- `ρ(u) ≠ 0` for `u ≠ 0`. -/
theorem rho_ne_zero {u : Ω} (hu : u ≠ 0) : rho W p κ eJ u ≠ 0 := by
  rw [rho_def]
  exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (h.ne_zero eJ h.mem_E))
    (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu))

omit [Fact p.Prime] in
/-- The weight of `ρ(u)` is `μ - J(Λ - ev(v(u)))`. -/
theorem ev_rho {u : Ω} (hu : u ≠ 0) :
    ev (rho W p κ eJ u) = μ - (p : ℝ) ^ (eJ + 1) * (Λ - ev (W.valuation u)) := by
  have hu' : W.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  rw [rho_def, h.ev_mul _ _ ((Valuation.ne_zero_iff _).2 (h.ne_zero eJ h.mem_E))
    (pow_ne_zero _ hu'), ev_pow h.ev_mul hu', ← h.weight eJ h.mem_E]
  push_cast
  ring

/-- **Lemma P.7, part 1, the bound.** For `u ≠ 0` with `ev(v(u)) < Λ`, the weight of `ρ(u)` is `< μ`. -/
theorem ev_rho_lt {u : Ω} (hu : u ≠ 0) (huΛ : ev (W.valuation u) < Λ) : ev (rho W p κ eJ u) < μ := by
  rw [h.ev_rho hu]
  have : 0 < (p : ℝ) ^ (eJ + 1) * (Λ - ev (W.valuation u)) :=
    mul_pos (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) (sub_pos.2 huΛ)
  linarith

/-- For `u ≠ 0` with `ev(v(u)) < Λ`, `ρ(u) > 1`. -/
theorem one_lt_rho {u : Ω} (hu : u ≠ 0) (huΛ : ev (W.valuation u) < Λ) : 1 < rho W p κ eJ u :=
  one_lt_of_ev_neg h.ev_mul h.ev_anti (h.rho_ne_zero hu) ((h.ev_rho_lt hu huΛ).trans h.neg)

/-- **`ρ` is monotone.** If `v(u) < v(w)`, then `ρ(u) < ρ(w)`. -/
theorem rho_lt_rho {u w : Ω} (hu : u ≠ 0) (hw : w ≠ 0) (h' : W.valuation u < W.valuation w) :
    rho W p κ eJ u < rho W p κ eJ w := by
  refine lt_of_ev_lt h.ev_anti (h.rho_ne_zero hw) ?_
  rw [h.ev_rho hu, h.ev_rho hw]
  have h1 := h.ev_anti _ _ ((Valuation.ne_zero_iff _).2 hu) h'
  have h2 : (0 : ℝ) < (p : ℝ) ^ (eJ + 1) := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  nlinarith

/-- **Lemma P.7, part 1.** For `u ≠ 0` with `ev(v(u)) < Λ`, the term of index `J` dominates: `v(Φ(u)) = v(κ_J) v(u) ^ J = ρ(u)`. In additive notation, `ν(Φ(u)) = β_J + Jν(u) < μ`. -/
theorem valuation_addPoly {u : Ω} (hu : u ≠ 0) (huΛ : ev (W.valuation u) < Λ) :
    W.valuation (addPoly p E κ u) = rho W p κ eJ u := by
  classical
  have hp := (Fact.out : p.Prime)
  have hvu : W.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  have hterm : ∀ e ∈ E, ev (W.valuation (κ e * u ^ p ^ (e + 1))) =
      μ - (p : ℝ) ^ (e + 1) * (Λ - ev (W.valuation u)) := by
    intro e he
    rw [map_mul, map_pow, h.ev_mul _ _ ((Valuation.ne_zero_iff _).2 (h.ne_zero e he))
      (pow_ne_zero _ hvu), ev_pow h.ev_mul hvu, ← h.weight e he]
    push_cast
    ring
  have hne : ∀ e ∈ E, W.valuation (κ e * u ^ p ^ (e + 1)) ≠ 0 := fun e he =>
    (Valuation.ne_zero_iff _).2 (mul_ne_zero (h.ne_zero e he) (pow_ne_zero _ hu))
  have hlt : ∀ e ∈ E.erase eJ, W.valuation (κ e * u ^ p ^ (e + 1)) <
      W.valuation (κ eJ * u ^ p ^ (eJ + 1)) := by
    intro e he
    obtain ⟨hne', he⟩ := Finset.mem_erase.1 he
    have hlt' : e < eJ := lt_of_le_of_ne (h.le_eJ e he) hne'
    have hpow : (p : ℝ) ^ (e + 1) < (p : ℝ) ^ (eJ + 1) :=
      pow_lt_pow_right₀ (by exact_mod_cast hp.one_lt) (by omega)
    refine lt_of_ev_lt h.ev_anti (hne eJ h.mem_E) ?_
    rw [hterm e he, hterm eJ h.mem_E]
    have := mul_lt_mul_of_pos_right hpow (sub_pos.2 huΛ)
    linarith
  rw [addPoly, ← Finset.add_sum_erase E _ h.mem_E,
    Valuation.map_add_eq_of_lt_left _ (Valuation.map_sum_lt _ (hne eJ h.mem_E) hlt), map_mul,
    map_pow, rho_def]

omit [Fact p.Prime] in
/-- **The value `ρ` is odd** (Lemma P.7, part 1, the last claim). For `w ∈ L` with `w ≠ 0`, `ρ(w)` is not the `p`-th power of a value of `L`. In additive notation, `β_J + Jν(w) ∉ pΓ`, because `J ν(w) ∈ pΓ` and `β_J ∉ pΓ`. -/
theorem not_isPowValue_rho {w : Ω} (hw : w ∈ L) (hw0 : w ≠ 0) :
    ¬ IsPowValue W p L (rho W p κ eJ w) := by
  rintro ⟨y, hy, hyv⟩
  refine h.odd_val _ (h.mem_O eJ h.mem_E) (h.ne_zero eJ h.mem_E)
    ⟨y / w ^ p ^ eJ, div_mem hy (pow_mem hw _), ?_⟩
  rw [map_div₀, div_pow, hyv, map_pow, ← pow_mul, ← pow_succ, rho_def]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hw0))

variable [CharP Ω p]

omit h in
/-- The equation of the dichotomy: `℘(θ' - c) = (a₁ + Φ(b - b₁) - ℘(c)) + Φ(T - b) + Δ`. -/
theorem artinSchreier_sub_eq {θ' a₁ b₁ Δ : Ω}
    (heq : θ' ^ p - θ' = a₁ + addPoly p E κ (T - b₁) + Δ) (b c : Ω) :
    (θ' - c) ^ p - (θ' - c) =
      (a₁ + addPoly p E κ (b - b₁) - (c ^ p - c)) + addPoly p E κ (T - b) + Δ := by
  have hT : addPoly p E κ (T - b₁) = addPoly p E κ (T - b) + addPoly p E κ (b - b₁) := by
    rw [← addPoly_add]
    congr 1
    ring
  rw [hT] at heq
  rw [sub_pow_char]
  linear_combination heq

/-- **Lemma P.8 (the dichotomy).** Let `θ' ∈ L` with `℘(θ') = a₁ + Φ(T - b₁) + Δ`, where `Δ = 0` or `ev(v(Δ)) > μ`. Let `b ∈ B` and `c ∈ L`, and put `C = a₁ + Φ(b - b₁) - ℘(c)`. Then `v(C) ≥ ρ(T - b)`, and if `v(C) > ρ(T - b)`, then `v(C)` is the `p`-th power of a value of `L`. In additive notation: `ν(C_b - ℘(c)) ≤ ρ_b`, and if `ν(C_b - ℘(c)) < ρ_b` then this value lies in `pΓ`. -/
theorem dichotomy {θ' a₁ b₁ Δ : Ω} (hθ' : θ' ∈ L)
    (heq : θ' ^ p - θ' = a₁ + addPoly p E κ (T - b₁) + Δ)
    (hΔ : Δ = 0 ∨ μ < ev (W.valuation Δ)) {b c : Ω} (hb : b ∈ B) (hc : c ∈ L) :
    rho W p κ eJ (T - b) ≤ W.valuation (a₁ + addPoly p E κ (b - b₁) - (c ^ p - c)) ∧
      (rho W p κ eJ (T - b) < W.valuation (a₁ + addPoly p E κ (b - b₁) - (c ^ p - c)) →
        IsPowValue W p L (W.valuation (a₁ + addPoly p E κ (b - b₁) - (c ^ p - c)))) := by
  set C := a₁ + addPoly p E κ (b - b₁) - (c ^ p - c)
  have hbB : IsAlgebraic B b := isAlgebraic_algebraMap (⟨b, hb⟩ : B)
  have hu := h.sub_ne_zero hbB
  have huΛ := h.ev_lt hbB
  have hΦ := h.valuation_addPoly hu huΛ
  have h1 := h.one_lt_rho hu huΛ
  have hΔlt : W.valuation Δ < rho W p κ eJ (T - b) := by
    by_cases hΔ0 : W.valuation Δ = 0
    · rw [hΔ0]
      exact zero_lt_one.trans h1
    rcases hΔ with rfl | hΔ
    · exact absurd (map_zero _) hΔ0
    · exact lt_of_ev_lt h.ev_anti (h.rho_ne_zero hu) ((h.ev_rho_lt hu huΛ).trans hΔ)
  have hθc : θ' - c ∈ L := sub_mem hθ' hc
  have hTb : T - b ∈ L := sub_mem h.mem_L (h.le hb)
  have heq' := artinSchreier_sub_eq heq b c
  constructor
  · by_contra hlt
    push Not at hlt
    have hv : W.valuation ((θ' - c) ^ p - (θ' - c)) = rho W p κ eJ (T - b) := by
      rw [heq', show C + addPoly p E κ (T - b) + Δ = addPoly p E κ (T - b) + (C + Δ) by ring,
        ← hΦ]
      exact Valuation.map_add_eq_of_lt_left _ (by rw [hΦ]; exact Valuation.map_add_lt _ hlt hΔlt)
    exact h.not_isPowValue_rho hTb hu
      (hv ▸ isPowValue_of_one_lt hθc (hv ▸ h1))
  · intro hlt
    have hv : W.valuation ((θ' - c) ^ p - (θ' - c)) = W.valuation C := by
      rw [heq', add_assoc]
      refine Valuation.map_add_eq_of_lt_left _ ?_
      rw [Valuation.map_add_eq_of_lt_left _ (hΦ ▸ hΔlt), hΦ]
      exact hlt
    exact hv ▸ isPowValue_of_one_lt hθc (hv ▸ h1.trans hlt)

/-- **Lemma P.8, the class of `a₁`.** In the setting of `dichotomy`, each element `a₁ - ℘(c)` with `c ∈ L` has the value `≥ ρ(T - b₁)`, and if its value is not the `p`-th power of a value of `L`, then its value is `ρ(T - b₁)`. In additive notation: the class is not trivial, its supremum is at most `ρ_{b₁}`, and if it is ramified, its supremum is `ρ_{b₁}`. -/
theorem valuation_sub_artinSchreier {θ' a₁ b₁ Δ : Ω} (hθ' : θ' ∈ L)
    (heq : θ' ^ p - θ' = a₁ + addPoly p E κ (T - b₁) + Δ)
    (hΔ : Δ = 0 ∨ μ < ev (W.valuation Δ)) (hb₁ : b₁ ∈ B) {c : Ω} (hc : c ∈ L) :
    rho W p κ eJ (T - b₁) ≤ W.valuation (a₁ - (c ^ p - c)) ∧
      (¬ IsPowValue W p L (W.valuation (a₁ - (c ^ p - c))) →
        W.valuation (a₁ - (c ^ p - c)) = rho W p κ eJ (T - b₁)) := by
  have hd := h.dichotomy hθ' heq hΔ hb₁ hc
  rw [sub_self, addPoly_zero, add_zero] at hd
  exact ⟨hd.1, fun hn => (le_antisymm hd.1 (not_lt.1 fun hlt => hn (hd.2 hlt))).symm⟩

/-- **Theorem P.9, the main step (the abstract form of part 3).** In the setting of `dichotomy`, with `a₁, b₁ ∈ B`, the class `a₁ + ℘(B)` contains no odd element: `a₁ - ℘(c) ∉ O` for each `c ∈ B`.

The proof. Let `A₁ = a₁ - ℘(c₁)` be odd. For `b ∈ B` the element `A₁ + Φ(b - b₁)` is odd, and by Lemma P.8 its value is `≥ ρ(T - b) > 1`, so it is not `0`, its value is not a `p`-th power, and so its value is `ρ(T - b)`. With `Φ(T - b₁) = Φ(T - b) + Φ(b - b₁)` this gives `v(A₁ + Φ(T - b₁)) ≤ ρ(T - b)` for each `b ∈ B`. Let `z` be a root of `Φ(Z) + A₁`. It is algebraic over `B`, and `Φ(T - b₁ - z) = A₁ + Φ(T - b₁)`. The algebraic point test gives `b ∈ B` with `v(T - b) < v(T - b₁ - z)`, and Lemma P.7, part 1, gives `v(Φ(T - b₁ - z)) = ρ(T - b₁ - z) > ρ(T - b)`. This is a contradiction. -/
theorem sub_artinSchreier_not_mem [IsAlgClosed Ω] {θ' a₁ b₁ Δ : Ω} (hθ' : θ' ∈ L)
    (heq : θ' ^ p - θ' = a₁ + addPoly p E κ (T - b₁) + Δ)
    (hΔ : Δ = 0 ∨ μ < ev (W.valuation Δ)) (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B) :
    ∀ c ∈ B, a₁ - (c ^ p - c) ∉ O := by
  classical
  intro c₁ hc₁ hA
  have hp := (Fact.out : p.Prime)
  set A₁ := a₁ - (c₁ ^ p - c₁) with hA₁
  have hA₁B : A₁ ∈ B := sub_mem ha₁ (sub_mem (pow_mem hc₁ p) hc₁)
  -- Step D: the bound `v(A₁ + Φ(T - b₁)) ≤ ρ(T - b)` for each `b ∈ B`.
  have hD : ∀ b ∈ B, W.valuation (A₁ + addPoly p E κ (T - b₁)) ≤ rho W p κ eJ (T - b) := by
    intro b hb
    have hbB : IsAlgebraic B b := isAlgebraic_algebraMap (⟨b, hb⟩ : B)
    have hu := h.sub_ne_zero hbB
    have huΛ := h.ev_lt hbB
    have hd := h.dichotomy hθ' heq hΔ hb (h.le hc₁)
    have hz : a₁ + addPoly p E κ (b - b₁) - (c₁ ^ p - c₁) = A₁ + addPoly p E κ (b - b₁) := by
      rw [hA₁]
      ring
    rw [hz] at hd
    have hzO : A₁ + addPoly p E κ (b - b₁) ∈ O :=
      add_mem hA (addPoly_mem_odd h.odd_mul h.mem_O (sub_mem hb hb₁))
    have hz0 : A₁ + addPoly p E κ (b - b₁) ≠ 0 := by
      intro h0
      have := hd.1
      rw [h0, map_zero] at this
      exact h.rho_ne_zero hu (le_antisymm this zero_le)
    have hzv : W.valuation (A₁ + addPoly p E κ (b - b₁)) = rho W p κ eJ (T - b) :=
      (le_antisymm hd.1 (not_lt.1 fun hlt => h.odd_val _ hzO hz0 (hd.2 hlt))).symm
    have hsum : A₁ + addPoly p E κ (T - b₁) =
        (A₁ + addPoly p E κ (b - b₁)) + addPoly p E κ (T - b) := by
      rw [add_assoc, ← addPoly_add]
      congr 2
      ring
    rw [hsum]
    exact (Valuation.map_add _ _ _).trans (max_le hzv.le (h.valuation_addPoly hu huΛ).le)
  -- Step E: a root `z` of `Φ(Z) + A₁`.
  let κB : ℕ → B := fun e => if he : e ∈ E then ⟨κ e, h.mem_B e he⟩ else 0
  have hκB : ∀ e ∈ E, (κB e : Ω) = κ e := fun e he => by simp [κB, he]
  let P : B[X] := C ⟨A₁, hA₁B⟩ + ∑ e ∈ E, C (κB e) * X ^ p ^ (e + 1)
  have hJ0 : p ^ (eJ + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcoeff : P.coeff (p ^ (eJ + 1)) = κB eJ := by
    simp only [P, coeff_add, coeff_C, ite_eq_right hJ0, zero_add, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single eJ (fun e _ he => ite_eq_right fun h' => he
      (by have := Nat.pow_right_injective hp.two_le h'; omega)) (fun h' => absurd h.mem_E h'),
      ite_eq_left rfl]
  have hκJ : κB eJ ≠ 0 := by
    intro h0
    apply h.ne_zero eJ h.mem_E
    rw [← hκB eJ h.mem_E, h0, ZeroMemClass.coe_zero]
  have hP0 : P ≠ 0 := fun h0 => hκJ (by rw [← hcoeff, h0, coeff_zero])
  have hdeg : P.degree ≠ 0 := by
    have hle := le_natDegree_of_ne_zero (hcoeff ▸ hκJ : P.coeff (p ^ (eJ + 1)) ≠ 0)
    exact (natDegree_pos_iff_degree_pos.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero hJ0) hle)).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P hdeg
  have hPz : aeval z P = A₁ + addPoly p E κ z := by
    simp only [P, map_add, aeval_C, map_sum, map_mul, map_pow, aeval_X, addPoly]
    congr 1
    exact Finset.sum_congr rfl fun e he => by rw [← hκB e he]; rfl
  have hzalg : IsAlgebraic B z := ⟨P, hP0, hz⟩
  have hbz : IsAlgebraic B (b₁ + z) := (isAlgebraic_algebraMap (⟨b₁, hb₁⟩ : B)).add hzalg
  obtain ⟨b', hb', hlt⟩ := h.pointTest _ hbz
  have hu := h.sub_ne_zero hbz
  have hb'0 := h.sub_ne_zero (isAlgebraic_algebraMap (⟨b', hb'⟩ : B))
  have hΦu : addPoly p E κ (T - (b₁ + z)) = A₁ + addPoly p E κ (T - b₁) := by
    have h1 : T - (b₁ + z) = (T - b₁) - z := by ring
    rw [h1, addPoly_sub]
    rw [hPz] at hz
    linear_combination -hz
  have hv := h.valuation_addPoly hu (h.ev_lt hbz)
  rw [hΦu] at hv
  have hD' := hD b' hb'
  rw [hv] at hD'
  exact lt_irrefl _ (hD'.trans_lt (h.rho_lt_rho hb'0 hu hlt))

/-- **Theorem P.9, part 2, in the abstract form.** If `B` has (Odd), then no representative satisfies (H_odd): the data of `sub_artinSchreier_not_mem` cannot exist. -/
theorem false_of_oddClasses [IsAlgClosed Ω] {θ' a₁ b₁ Δ : Ω} (hθ' : θ' ∈ L)
    (heq : θ' ^ p - θ' = a₁ + addPoly p E κ (T - b₁) + Δ)
    (hΔ : Δ = 0 ∨ μ < ev (W.valuation Δ)) (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B)
    (hodd : OddClasses p B O) : False := by
  obtain ⟨c, hc, hcO⟩ := hodd a₁ ha₁
  exact h.sub_artinSchreier_not_mem hθ' heq hΔ ha₁ hb₁ c hc hcO

/-- **Theorem P.9, part 1, in the abstract form.** If `B` has (Odd*), then the class `a₁ + ℘(B)` is a defect class with supremum at most `ρ(T - b₁)`: each element `a₁ - ℘(c)` with `c ∈ B` has a value `≥ ρ(T - b₁) > 1`, and this value is the `p`-th power of a value of `B`. -/
theorem isPowValue_of_oddRamifiedClasses [IsAlgClosed Ω] {θ' a₁ b₁ Δ : Ω} (hθ' : θ' ∈ L)
    (heq : θ' ^ p - θ' = a₁ + addPoly p E κ (T - b₁) + Δ)
    (hΔ : Δ = 0 ∨ μ < ev (W.valuation Δ)) (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B)
    (hodd : OddRamifiedClasses W p B O) {c : Ω} (hc : c ∈ B) :
    rho W p κ eJ (T - b₁) ≤ W.valuation (a₁ - (c ^ p - c)) ∧ 1 < W.valuation (a₁ - (c ^ p - c)) ∧
      IsPowValue W p B (W.valuation (a₁ - (c ^ p - c))) := by
  have hb₁B : IsAlgebraic B b₁ := isAlgebraic_algebraMap (⟨b₁, hb₁⟩ : B)
  have h1 := (h.valuation_sub_artinSchreier hθ' heq hΔ hb₁ (h.le hc)).1
  have h2 : 1 < W.valuation (a₁ - (c ^ p - c)) :=
    (h.one_lt_rho (h.sub_ne_zero hb₁B) (h.ev_lt hb₁B)).trans_le h1
  refine ⟨h1, h2, ?_⟩
  by_contra hn
  obtain ⟨c', hc', hO⟩ := hodd a₁ ha₁ c hc h2 hn
  exact h.sub_artinSchreier_not_mem hθ' heq hΔ ha₁ hb₁ c' hc' hO

end OddDominantData

end Abstract

/-! ### Lemma P.7, part 2: the expansion of `f(T)` -/

section Expansion

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {ev : W.ValueGroup → ℝ} {μ : ℝ}

/-- An element is small if it is `0` or has a weight `> μ`. A sum of two small elements is small. -/
theorem small_add (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) {x y : Ω}
    (hx : x = 0 ∨ μ < ev (W.valuation x)) (hy : y = 0 ∨ μ < ev (W.valuation y)) :
    x + y = 0 ∨ μ < ev (W.valuation (x + y)) := by
  by_cases hs : x + y = 0
  · exact Or.inl hs
  right
  have hs' : W.valuation (x + y) ≠ 0 := (Valuation.ne_zero_iff _).2 hs
  rcases hx with rfl | hx
  · rw [zero_add] at hs ⊢
    exact hy.resolve_left hs
  rcases hy with rfl | hy
  · rw [add_zero]
    exact hx
  rcases le_total (W.valuation x) (W.valuation y) with hle | hle
  · have := ev_le_of_le hev' hs' ((Valuation.map_add _ _ _).trans (max_le hle le_rfl))
    linarith
  · have := ev_le_of_le hev' hs' ((Valuation.map_add _ _ _).trans (max_le le_rfl hle))
    linarith

/-- A finite sum of small elements is small. -/
theorem small_sum (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a) {ι : Type*} (s : Finset ι)
    {g : ι → Ω} (hg : ∀ i ∈ s, g i = 0 ∨ μ < ev (W.valuation (g i))) :
    ∑ i ∈ s, g i = 0 ∨ μ < ev (W.valuation (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (Finset.sum_empty)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact small_add hev' (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- The negative of a small element is small. -/
theorem small_neg {x : Ω} (hx : x = 0 ∨ μ < ev (W.valuation x)) :
    -x = 0 ∨ μ < ev (W.valuation (-x)) := by
  rwa [neg_eq_zero, Valuation.map_neg]

/-- **A term of the Taylor expansion.** Let `x = 0` or `ev(v(x)) + iΛ > μ`. Then for `γ` near `Λ`, `x = 0` or `ev(v(x)) + iγ > μ`. -/
theorem eventually_small_term (x : Ω) (i : ℕ) {Λ : ℝ}
    (hx : x = 0 ∨ μ < ev (W.valuation x) + (i : ℝ) * Λ) :
    ∀ᶠ γ in nhds Λ, x = 0 ∨ μ < ev (W.valuation x) + (i : ℝ) * γ := by
  rcases hx with hx | hx
  · exact Filter.Eventually.of_forall fun _ => Or.inl hx
  · have ht : Filter.Tendsto (fun γ : ℝ => ev (W.valuation x) + (i : ℝ) * γ) (nhds Λ)
        (nhds (ev (W.valuation x) + (i : ℝ) * Λ)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto Λ)
    exact (ht.eventually_const_lt hx).mono fun _ h => Or.inr h

variable (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
  (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a)
include hev hev'

omit hev' in
/-- The weight of a term `x u ^ i` is `ev(v(x)) + i ev(v(u))`. -/
theorem small_mul_pow {x u : Ω} (hu : u ≠ 0) {i : ℕ}
    (hx : x = 0 ∨ μ < ev (W.valuation x) + (i : ℝ) * ev (W.valuation u)) :
    x * u ^ i = 0 ∨ μ < ev (W.valuation (x * u ^ i)) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul _)
  by_cases hx0 : x = 0
  · exact Or.inl (by rw [hx0, zero_mul])
  right
  have hvu : W.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  rw [map_mul, map_pow, hev _ _ ((Valuation.ne_zero_iff _).2 hx0) (pow_ne_zero _ hvu),
    ev_pow hev hvu]
  exact hx

variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **Lemma P.7, part 2 (the expansion).** Let `f ∈ Polynomial Ω` and `T ∈ Ω`, and let `ev` be a real weight. Let `E` be a finite set of exponents with `p ^ (e + 1) ≤ deg f` for `e ∈ E`, and let `κ_e ∈ Ω`. Assume:

* for `e ∈ E` and `i = p ^ (e + 1)`, the element `f_i(T) - κ_e` is `0` or has `ev(v(f_i(T) - κ_e)) + iΛ > μ`;
* for each other index `1 ≤ j ≤ deg f`, the element `f_j(T)` is `0` or has `ev(v(f_j(T))) + jΛ > μ`.

Then there is `ε > 0` such that for each `b₁` with `T - b₁ ≠ 0` and `|ev(v(T - b₁)) - Λ| < ε`, `f(T) = f(b₁) + Φ(T - b₁) + Δ` with `Δ = 0` or `ev(v(Δ)) > μ`. -/
theorem exists_eval_eq_add_addPoly {f : Polynomial Ω} {T : Ω} {Λ : ℝ} {E : Finset ℕ} {κ : ℕ → Ω}
    (hEd : ∀ e ∈ E, p ^ (e + 1) ≤ f.natDegree)
    (hκ : ∀ e ∈ E, (hasseDeriv (p ^ (e + 1)) f).eval T - κ e = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ (e + 1)) f).eval T - κ e)) +
        ((p ^ (e + 1) : ℕ) : ℝ) * Λ)
    (hj : ∀ j ∈ Finset.Ioc 0 f.natDegree, j ∉ E.image (fun e => p ^ (e + 1)) →
      (hasseDeriv j f).eval T = 0 ∨ μ < ev (W.valuation ((hasseDeriv j f).eval T)) + (j : ℝ) * Λ) :
    ∃ ε > 0, ∀ b₁ : Ω, T - b₁ ≠ 0 → |ev (W.valuation (T - b₁)) - Λ| < ε →
      ∃ Δ, f.eval T = f.eval b₁ + addPoly p E κ (T - b₁) + Δ ∧
        (Δ = 0 ∨ μ < ev (W.valuation Δ)) := by
  classical
  have hp := (Fact.out : p.Prime)
  set d := f.natDegree
  set M := E.image (fun e => p ^ (e + 1))
  have hinj : Set.InjOn (fun e => p ^ (e + 1)) (E : Set ℕ) := fun a _ b _ hab =>
    Nat.succ_injective (Nat.pow_right_injective hp.two_le hab)
  have hMsub : M ⊆ Finset.Ioc 0 d := by
    intro j hj'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hj'
    exact Finset.mem_Ioc.2 ⟨pow_pos hp.pos _, hEd e he⟩
  -- The eventual conditions.
  have h1 : ∀ᶠ γ in nhds Λ, ∀ e ∈ E, (hasseDeriv (p ^ (e + 1)) f).eval T - κ e = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ (e + 1)) f).eval T - κ e)) +
        ((p ^ (e + 1) : ℕ) : ℝ) * γ :=
    (Filter.eventually_all_finset E).2 fun e he => eventually_small_term _ _ (hκ e he)
  have h2 : ∀ᶠ γ in nhds Λ, ∀ j ∈ Finset.Ioc 0 d \ M, (hasseDeriv j f).eval T = 0 ∨
      μ < ev (W.valuation ((hasseDeriv j f).eval T)) + (j : ℝ) * γ :=
    (Filter.eventually_all_finset _).2 fun j hj' => eventually_small_term _ _
      (hj j (Finset.mem_sdiff.1 hj').1 (Finset.mem_sdiff.1 hj').2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ε, hε, fun b₁ hb₁ hγ => ?_⟩
  obtain ⟨hA, hB⟩ := hball (show dist (ev (W.valuation (T - b₁))) Λ < ε from hγ)
  set u := T - b₁
  have hb₁T : b₁ - T ≠ 0 := by
    rw [← neg_sub]
    exact neg_ne_zero.2 hb₁
  have hvneg : W.valuation (b₁ - T) = W.valuation u := by
    rw [← neg_sub, Valuation.map_neg]
  refine ⟨∑ e ∈ E, ((hasseDeriv (p ^ (e + 1)) f).eval T - κ e) * u ^ p ^ (e + 1) -
      ∑ j ∈ Finset.Ioc 0 d \ M, (hasseDeriv j f).eval T * (b₁ - T) ^ j, ?_, ?_⟩
  · have htaylor := Singularity.eval_eq_sum_hasseDeriv f le_rfl T b₁
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le d), Finset.sum_cons, hasseDeriv_zero,
      LinearMap.id_apply, pow_zero, mul_one, ← Finset.sum_sdiff hMsub,
      Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)] at htaylor
    have hneg : ∀ e ∈ E, (hasseDeriv (p ^ (e + 1)) f).eval T * (b₁ - T) ^ p ^ (e + 1) =
        -((hasseDeriv (p ^ (e + 1)) f).eval T * u ^ p ^ (e + 1)) := by
      intro e _
      rw [sub_pow_char_pow, show u = T - b₁ from rfl, sub_pow_char_pow]
      ring
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at htaylor
    rw [htaylor, addPoly]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  · rw [sub_eq_add_neg]
    refine small_add hev' (small_sum hev' E fun e he => ?_) (small_neg (small_sum hev' _
      fun j hj' => ?_))
    · refine small_mul_pow hev hb₁ ?_
      have := hA e he
      push_cast at this ⊢
      exact this
    · refine small_mul_pow hev hb₁T ?_
      rw [hvneg]
      exact hB j hj'

end Expansion

/-! ### Theorem P.9 for a representative `f` -/

section Representative

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {p : ℕ} [Fact p.Prime] [CharP Ω p] {B L : IntermediateField k Ω} {O : AddSubgroup Ω}
  {ev : W.ValueGroup → ℝ} {Λ μ : ℝ} {E : Finset ℕ} {κ : ℕ → Ω} {eJ : ℕ} {T : Ω}

/-- **Theorem P.9, part 3, for a representative.** Let `OddDominantData` hold, and let `f ∈ Polynomial Ω` have its coefficients in `B`, with `℘(θ') = f(T)` for some `θ' ∈ L`. Let `f` satisfy (H_odd) in the form of `exists_eval_eq_add_addPoly`: the indices `p ^ (e + 1)`, `e ∈ E`, carry the dominant terms `κ_e`, and all other indices `j ≥ 1` have a weight `> μ`. Then there is `ε > 0` such that for each `b₁ ∈ B` with `ev(v(T - b₁)) > Λ - ε` the class `f(b₁) + ℘(B)` has no odd element. In the notation of the research note: for `r` large, `Ξ_r` has no odd element. -/
theorem OddDominantData.exists_forall_not_mem (h : OddDominantData W p B L O ev Λ μ E κ eJ T)
    {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B) {θ' : Ω} (hθ' : θ' ∈ L) (heq : θ' ^ p - θ' = f.eval T)
    (hEd : ∀ e ∈ E, p ^ (e + 1) ≤ f.natDegree)
    (hκ : ∀ e ∈ E, (hasseDeriv (p ^ (e + 1)) f).eval T - κ e = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ (e + 1)) f).eval T - κ e)) +
        ((p ^ (e + 1) : ℕ) : ℝ) * Λ)
    (hj : ∀ j ∈ Finset.Ioc 0 f.natDegree, j ∉ E.image (fun e => p ^ (e + 1)) →
      (hasseDeriv j f).eval T = 0 ∨ μ < ev (W.valuation ((hasseDeriv j f).eval T)) + (j : ℝ) * Λ) :
    ∃ ε > 0, ∀ b₁ ∈ B, Λ - ε < ev (W.valuation (T - b₁)) →
      ∀ c ∈ B, f.eval b₁ - (c ^ p - c) ∉ O := by
  obtain ⟨ε, hε, hexp⟩ := exists_eval_eq_add_addPoly h.ev_mul h.ev_anti hEd hκ hj
  refine ⟨ε, hε, fun b₁ hb₁ hγ => ?_⟩
  have hb₁B : IsAlgebraic B b₁ := isAlgebraic_algebraMap (⟨b₁, hb₁⟩ : B)
  have hu := h.sub_ne_zero hb₁B
  have hle := h.le_bound b₁ hb₁
  obtain ⟨Δ, hΔ, hsmall⟩ := hexp b₁ hu (by rw [abs_lt]; constructor <;> linarith)
  have hfb : f.eval b₁ ∈ B := by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hf i) (pow_mem hb₁ _)
  exact h.sub_artinSchreier_not_mem hθ' (heq.trans hΔ) hsmall hfb hb₁

/-- **Theorem P.9, part 2, for a representative.** In the setting of `exists_forall_not_mem`, let `Λ` be the supremum of the weights `ev(v(T - b))`, `b ∈ B`. If `B` has (Odd), then no such representative `f` exists. -/
theorem OddDominantData.false_of_oddClasses_of_eval (h : OddDominantData W p B L O ev Λ μ E κ eJ T)
    (hsup : ∀ ε > 0, ∃ b ∈ B, Λ - ε < ev (W.valuation (T - b)))
    {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ B) {θ' : Ω} (hθ' : θ' ∈ L) (heq : θ' ^ p - θ' = f.eval T)
    (hEd : ∀ e ∈ E, p ^ (e + 1) ≤ f.natDegree)
    (hκ : ∀ e ∈ E, (hasseDeriv (p ^ (e + 1)) f).eval T - κ e = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ (e + 1)) f).eval T - κ e)) +
        ((p ^ (e + 1) : ℕ) : ℝ) * Λ)
    (hj : ∀ j ∈ Finset.Ioc 0 f.natDegree, j ∉ E.image (fun e => p ^ (e + 1)) →
      (hasseDeriv j f).eval T = 0 ∨ μ < ev (W.valuation ((hasseDeriv j f).eval T)) + (j : ℝ) * Λ)
    (hodd : OddClasses p B O) : False := by
  obtain ⟨ε, hε, hall⟩ := h.exists_forall_not_mem hf hθ' heq hEd hκ hj
  obtain ⟨b₁, hb₁, hγ⟩ := hsup ε hε
  have hfb : f.eval b₁ ∈ B := by
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hf i) (pow_mem hb₁ _)
  obtain ⟨c, hc, hO⟩ := hodd _ hfb
  exact hall b₁ hb₁ hγ c hc hO

end Representative

/-! ### Theorem P.9 at the second level -/

section SecondLevel

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω]
  [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
  {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- **The data of Theorem P.9 at the second level.** In the data of Part T5-R with `ringKrullDim V = 1`, let the approximation type of `t₂` over `E₁ = k(x, t₁)` be transcendental, and let `θ ∈ Ω`. Then `B = N₁`, `L = N₂(θ)` and `T = t₂` satisfy the structural conditions of `OddDominantData`: `N₁ ⊆ N₂(θ)`, `t₂ ∈ N₂(θ)`, and the algebraic point test over `N₁` (Lemma 9.6.1, part 3, of the handbook). The other conditions are the hypothesis (H_odd) on the representative. -/
theorem OddDominantData.of_secondLevel (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (h : IsRationalSecondLevel k V x t₁ t₂)
    (hnot : ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) (θ : Ω)
    {O : AddSubgroup Ω} {ev : W.ValueGroup → ℝ} {Λ μ : ℝ} {E : Finset ℕ} {κ : ℕ → Ω} {eJ : ℕ}
    (ev_mul : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    (ev_anti : ∀ a b, a ≠ 0 → a < b → ev b < ev a)
    (le_bound : ∀ b ∈ henselOne k Ω W x t₁, ev (W.valuation (algebraMap F Ω t₂ - b)) ≤ Λ)
    (mem_E : eJ ∈ E) (le_eJ : ∀ e ∈ E, e ≤ eJ) (mem_B : ∀ e ∈ E, κ e ∈ henselOne k Ω W x t₁)
    (mem_O : ∀ e ∈ E, κ e ∈ O) (ne_zero : ∀ e ∈ E, κ e ≠ 0)
    (weight : ∀ e ∈ E, ev (W.valuation (κ e)) + (p : ℝ) ^ (e + 1) * Λ = μ) (neg : μ < 0)
    (odd_val : ∀ a ∈ O, a ≠ 0 → ¬ IsPowValue W p (henselTwo k F Ω W ⊔ k⟮θ⟯) (W.valuation a))
    (odd_mul : ∀ a ∈ O, ∀ u ∈ henselOne k Ω W x t₁, a * u ^ p ∈ O) :
    OddDominantData W p (henselOne k Ω W x t₁) (henselTwo k F Ω W ⊔ k⟮θ⟯) O ev Λ μ E κ eJ
      (algebraMap F Ω t₂) where
  le := henselOne_le_henselTwo.trans le_sup_left
  mem_L := (le_sup_left : henselTwo k F Ω W ≤ _) (algebraMap_mem_henselTwo t₂)
  ev_mul := ev_mul
  ev_anti := ev_anti
  le_bound := le_bound
  pointTest _ ha := exists_valuation_sub_lt_of_isAlgebraic hW hV h hnot le_rfl
    (fun z hz => isAlgebraic_algebraMap (⟨z, hz⟩ : henselOne k Ω W x t₁)) ha
  mem_E := mem_E
  le_eJ := le_eJ
  mem_B := mem_B
  mem_O := mem_O
  ne_zero := ne_zero
  weight := weight
  neg := neg
  odd_val := odd_val
  odd_mul := odd_mul

end SecondLevel

/-! ### Lemma P.1, parts 1 and 2 -/

section Reduced

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {p : ℕ}
  [Fact p.Prime] [CharP Ω p] {B : IntermediateField k Ω}

/-- **Hensel's lemma for `℘`** (Volume 9, Lemma 4.2.19 of the handbook). Let `B` be henselian, and let `a ∈ B` with `v(a) < 1`. Then `a = ℘(c)` for some `c ∈ B`. -/
theorem exists_artinSchreier_eq_of_lt_one (hB : IsHenselianIn W.valuation B) {a : Ω} (ha : a ∈ B)
    (hv : W.valuation a < 1) : ∃ c ∈ B, c ^ p - c = a := by
  have hH : HenselianLocalRing (W.comap (algebraMap B Ω)).valuation.valuationSubring := by
    have hB' := hB
    unfold IsHenselianIn at hB'
    rw [ValuationSubring.valuationSubring_valuation] at hB'
    rwa [ValuationSubring.valuationSubring_valuation]
  have : CharP B p := ((algebraMap B Ω).charP_iff_charP p).mpr inferInstance
  obtain ⟨e, he⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.comap (algebraMap B Ω)).valuation (p := p) (E := ⟨a, ha⟩)
    (T1DominanceAtValue.valuation_comap_lt_one hv)
  exact ⟨e, e.2, congrArg Subtype.val he⟩

/-- **Lemma P.1, part 1.** Let `B` be henselian with the residue field `k`, in the form `hres`, and let `k` be algebraically closed. Then each `a ∈ B` with `v(a) ≤ 1` is `℘(c)` for some `c ∈ B`. In additive notation, `ν(a) ≥ 0` gives `a ∈ ℘(B)`. -/
theorem exists_artinSchreier_eq_of_le_one [IsAlgClosed k] (hB : IsHenselianIn W.valuation B)
    (hres : ∀ a ∈ B, W.valuation a ≤ 1 → ∃ ω : k, W.valuation (a - algebraMap k Ω ω) < 1)
    {a : Ω} (ha : a ∈ B) (hv : W.valuation a ≤ 1) : ∃ c ∈ B, c ^ p - c = a := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨ω, hω⟩ := hres a ha hv
  have h1 : ((X : k[X]) + C ω).degree < ((X : k[X]) ^ p).degree := by
    rw [degree_X_add_C, degree_X_pow]
    exact_mod_cast hp.one_lt
  have hdeg : ((X : k[X]) ^ p - (X + C ω)).degree ≠ 0 := by
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
    exact_mod_cast hp.ne_zero
  obtain ⟨ω', hω'⟩ := IsAlgClosed.exists_root _ hdeg
  have h2 : ω' ^ p - (ω' + ω) = 0 := by
    have := hω'.eq_zero
    simpa only [eval_sub, eval_pow, eval_X, eval_add, eval_C] using this
  have h3 : (algebraMap k Ω ω') ^ p - algebraMap k Ω ω' = algebraMap k Ω ω := by
    have := congrArg (algebraMap k Ω) h2
    rw [map_sub, map_pow, map_add, map_zero] at this
    linear_combination this
  obtain ⟨e, he, hee⟩ := exists_artinSchreier_eq_of_lt_one hB
    (sub_mem ha (IntermediateField.algebraMap_mem B ω)) hω
  refine ⟨algebraMap k Ω ω' + e, add_mem (IntermediateField.algebraMap_mem B ω') he, ?_⟩
  rw [add_pow_char]
  linear_combination h3 + hee

omit [CharP Ω p] in
/-- **Lemma P.1, part 2, a reduced element.** Let `a ∈ B` with `v(a) > 1`, and let `v(a)` not be the `p`-th power of a value of `B`. Then `v(a - ℘(c)) ≥ v(a)` for each `c ∈ B`. In additive notation, `ν(a) < 0` and `ν(a) ∉ pΓ` give `ν(a - ℘(c)) ≤ ν(a)`. -/
theorem le_valuation_sub_artinSchreier {a : Ω} (ha1 : 1 < W.valuation a)
    (hpow : ¬ IsPowValue W p B (W.valuation a)) {c : Ω} (hc : c ∈ B) :
    W.valuation a ≤ W.valuation (a - (c ^ p - c)) := by
  by_contra hlt
  push Not at hlt
  have heq : W.valuation (c ^ p - c) = W.valuation a := by
    have : c ^ p - c = a - (a - (c ^ p - c)) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ hlt]
  exact hpow (heq ▸ isPowValue_of_one_lt hc (heq ▸ ha1))

omit [CharP Ω p] in
/-- **Lemma P.1, part 2, the reduction.** Let the residue field be `k`, in the form `hres`, let `k` be algebraically closed and lie in the valuation ring. Let `a ∈ B` with `v(a) > 1`, and let `v(a) = v(y) ^ p` with `y ∈ B`. Then `v(a - ℘(c)) < v(a)` for some `c ∈ B`, namely `c = r y` with `r ∈ k` and `r ^ p` the residue of `a / y ^ p`. -/
theorem exists_valuation_sub_artinSchreier_lt [IsAlgClosed k]
    (hres : ∀ a ∈ B, W.valuation a ≤ 1 → ∃ ω : k, W.valuation (a - algebraMap k Ω ω) < 1)
    (hk : ∀ r : k, W.valuation (algebraMap k Ω r) ≤ 1) {a : Ω} (ha : a ∈ B)
    (ha1 : 1 < W.valuation a) (hpow : IsPowValue W p B (W.valuation a)) :
    ∃ c ∈ B, W.valuation (a - (c ^ p - c)) < W.valuation a := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨y, hy, hyv⟩ := hpow
  have hyv1 : 1 < W.valuation y := by
    by_contra hle
    push Not at hle
    exact absurd (hyv ▸ pow_le_one₀ zero_le hle) (not_le.2 ha1)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hyv1
    exact not_lt_zero hyv1
  have hyp : W.valuation (y ^ p) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hy0)
  have hq : W.valuation (a / y ^ p) = 1 := by
    rw [map_div₀, map_pow, hyv, div_self (hyv ▸ (map_pow W.valuation y p) ▸ hyp)]
  obtain ⟨ω, hω⟩ := hres _ (div_mem ha (pow_mem hy p)) hq.le
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ω hp.pos
  refine ⟨algebraMap k Ω r * y, mul_mem (IntermediateField.algebraMap_mem B r) hy, ?_⟩
  have h1 : a - (algebraMap k Ω r * y) ^ p = y ^ p * (a / y ^ p - algebraMap k Ω ω) := by
    rw [mul_pow, ← map_pow, hr, mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hy0)]
    ring
  have hv1 : W.valuation (a - (algebraMap k Ω r * y) ^ p) < W.valuation a := by
    rw [h1, map_mul, map_pow, hyv]
    calc W.valuation a * W.valuation (a / y ^ p - algebraMap k Ω ω)
        < W.valuation a * 1 := mul_lt_mul_of_pos_left hω (zero_lt_one.trans ha1)
      _ = W.valuation a := mul_one _
  have hv2 : W.valuation (algebraMap k Ω r * y) < W.valuation a := by
    rw [map_mul, ← hyv]
    calc W.valuation (algebraMap k Ω r) * W.valuation y ≤ 1 * W.valuation y :=
          mul_le_mul_of_nonneg_right (hk r) zero_le
      _ = W.valuation y ^ 1 := by rw [one_mul, pow_one]
      _ < W.valuation y ^ p := pow_lt_pow_right₀ hyv1 hp.one_lt
  have h2 : a - ((algebraMap k Ω r * y) ^ p - algebraMap k Ω r * y) =
      (a - (algebraMap k Ω r * y) ^ p) + algebraMap k Ω r * y := by ring
  rw [h2]
  exact Valuation.map_add_lt _ hv1 hv2

end Reduced

/-! ### Proposition P.5: bases inside the closure of `K₀` have (Odd) -/

section Parity

/-- **The `p`-adic decomposition of an exponent.** Each `γ ≠ 0` in `ℤ^m` is `p ^ n • γ'` with `γ'` not divisible by `p`. -/
theorem exists_eq_pow_smul_of_ne_zero {m p : ℕ} (hp : 1 < p) {γ : Fin m → ℤ} (hγ : γ ≠ 0) :
    ∃ (n : ℕ) (γ' : Fin m → ℤ), γ = (p ^ n : ℤ) • γ' ∧ ¬ ∃ δ, γ' = (p : ℤ) • δ := by
  induction hN : ∑ i, (γ i).natAbs using Nat.strong_induction_on generalizing γ with
  | _ N ih =>
    by_cases hd : ∃ δ, γ = (p : ℤ) • δ
    · obtain ⟨δ, rfl⟩ := hd
      have hδ : δ ≠ 0 := by
        rintro rfl
        exact hγ (smul_zero _)
      have hsum : ∑ i, (((p : ℤ) • δ) i).natAbs = p * ∑ i, (δ i).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 0 < ∑ i, (δ i).natAbs := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hδ
        exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨i, Finset.mem_univ _, Int.natAbs_pos.2 hi⟩
      have hlt : ∑ i, (δ i).natAbs < N := by
        rw [← hN, hsum]
        exact lt_mul_left hpos hp
      obtain ⟨n, γ', hγ', hnd⟩ := ih _ hlt hδ rfl
      refine ⟨n + 1, γ', ?_, hnd⟩
      rw [hγ', smul_smul, pow_succ']
    · exact ⟨0, γ, by simp, hd⟩

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime]
  [CharP Ω p] {B : IntermediateField k Ω} {O : AddSubgroup Ω} {m : ℕ}
  {mono : (Fin m → ℤ) → Ω}

/-- The monomial map turns multiples into powers. -/
theorem mono_nsmul (hadd : ∀ γ δ, mono (γ + δ) = mono γ * mono δ) (h0 : mono 0 = 1)
    (γ : Fin m → ℤ) (n : ℕ) : mono (n • γ) = mono γ ^ n := by
  induction n with
  | zero => rw [zero_smul, h0, pow_zero]
  | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]

/-- **The descent of one monomial** (the proof of Proposition P.5). Let `mono` be a multiplicative map from `ℤ^m` to `B`, and let the monomials `r x^γ` with `γ ∉ pℤ^m` and `r ∈ k` be odd. Then for each `r ∈ k` and `γ`, some `c ∈ B` has `r x^γ - ℘(c)` odd. -/
theorem exists_sub_artinSchreier_mem_of_mono (hadd : ∀ γ δ, mono (γ + δ) = mono γ * mono δ)
    (h0 : mono 0 = 1) (hmem : ∀ γ, mono γ ∈ B)
    (hodd : ∀ γ, (¬ ∃ δ, γ = (p : ℤ) • δ) → ∀ r : k, algebraMap k Ω r * mono γ ∈ O)
    (r : k) (γ : Fin m → ℤ) : ∃ c ∈ B, algebraMap k Ω r * mono γ - (c ^ p - c) ∈ O := by
  have hp := (Fact.out : p.Prime)
  by_cases hγ : γ = 0
  · -- A constant: `r = ℘(ω)` with `ω ∈ k`.
    subst hγ
    have h1 : ((X : k[X]) + C r).degree < ((X : k[X]) ^ p).degree := by
      rw [degree_X_add_C, degree_X_pow]
      exact_mod_cast hp.one_lt
    have hdeg : ((X : k[X]) ^ p - (X + C r)).degree ≠ 0 := by
      rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
      exact_mod_cast hp.ne_zero
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ hdeg
    have h2 : ω ^ p - (ω + r) = 0 := by
      have := hω.eq_zero
      simpa only [eval_sub, eval_pow, eval_X, eval_add, eval_C] using this
    refine ⟨algebraMap k Ω ω, IntermediateField.algebraMap_mem B ω, ?_⟩
    have h3 := congrArg (algebraMap k Ω) h2
    rw [map_sub, map_pow, map_add, map_zero] at h3
    rw [h0, mul_one, show algebraMap k Ω r - ((algebraMap k Ω ω) ^ p - algebraMap k Ω ω) = 0 by
      linear_combination -h3]
    exact zero_mem O
  obtain ⟨n, γ', rfl, hnd⟩ := exists_eq_pow_smul_of_ne_zero hp.one_lt hγ
  clear hγ
  induction n generalizing r with
  | zero => exact ⟨0, zero_mem B, by simpa [zero_pow hp.ne_zero] using hodd γ' hnd r⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r hp.pos
    obtain ⟨c₂, hc₂, hO⟩ := ih s
    set c₁ := algebraMap k Ω s * mono ((p ^ n : ℤ) • γ')
    have hc₁ : c₁ ^ p = algebraMap k Ω r * mono ((p ^ (n + 1) : ℤ) • γ') := by
      have hsm : ((p ^ (n + 1) : ℤ) • γ') = p • ((p ^ n : ℤ) • γ') := by
        rw [pow_succ', mul_smul, Nat.cast_smul_eq_nsmul ℤ]
      rw [mul_pow, ← map_pow, hs, hsm, mono_nsmul hadd h0]
    refine ⟨c₁ + c₂, add_mem (mul_mem (IntermediateField.algebraMap_mem B s) (hmem _)) hc₂, ?_⟩
    rw [add_pow_char, ← hc₁]
    convert hO using 1
    ring

/-- **Proposition P.5 (bases inside the closure of `K₀` have (Odd)).** Let `B` be henselian with the residue field `k`, in the form `hres`, and let `k` be algebraically closed of characteristic `p`. Let `mono` be a multiplicative map from `ℤ^m` to `B` (the monomials `x^γ`), and let the monomials `r x^γ` with `r ∈ k` and `γ ∉ pℤ^m` be odd. Let each `a ∈ B` be a finite sum of monomials `r_γ x^γ` plus an element of value `≤ 1`. By Lemma 3.54.10, parts 1 and 2, of the handbook this holds for each henselian `B` with `K₀ ⊆ B ⊆ \hat K₀`: an element of `\hat K₀` has only finitely many support points with a negative value. Then `B` has (Odd). -/
theorem oddClasses_of_mono {W : ValuationSubring Ω} (hB : IsHenselianIn W.valuation B)
    (hres : ∀ a ∈ B, W.valuation a ≤ 1 → ∃ ω : k, W.valuation (a - algebraMap k Ω ω) < 1)
    (hadd : ∀ γ δ, mono (γ + δ) = mono γ * mono δ) (h0 : mono 0 = 1) (hmem : ∀ γ, mono γ ∈ B)
    (hodd : ∀ γ, (¬ ∃ δ, γ = (p : ℤ) • δ) → ∀ r : k, algebraMap k Ω r * mono γ ∈ O)
    (hacc : ∀ a ∈ B, ∃ (s : Finset (Fin m → ℤ)) (r : (Fin m → ℤ) → k) (rest : Ω), rest ∈ B ∧
      W.valuation rest ≤ 1 ∧ a = ∑ γ ∈ s, algebraMap k Ω (r γ) * mono γ + rest) :
    OddClasses p B O := by
  classical
  intro a ha
  obtain ⟨s, r, rest, hrest, hv, rfl⟩ := hacc a ha
  clear ha
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_artinSchreier_eq_of_le_one hB hres hrest hv
  have hsum : ∃ c ∈ B, ∑ γ ∈ s, algebraMap k Ω (r γ) * mono γ - (c ^ p - c) ∈ O := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, zero_mem B, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩
    | insert γ s hγ ih =>
      obtain ⟨c₁, hc₁, hO₁⟩ := exists_sub_artinSchreier_mem_of_mono hadd h0 hmem hodd (r γ) γ
      obtain ⟨c₂, hc₂, hO₂⟩ := ih
      refine ⟨c₁ + c₂, add_mem hc₁ hc₂, ?_⟩
      rw [Finset.sum_insert hγ, add_pow_char]
      convert add_mem hO₁ hO₂ using 1
      ring
  obtain ⟨c, hc, hO⟩ := hsum
  refine ⟨c + c₀, add_mem hc hc₀, ?_⟩
  rw [add_pow_char]
  convert hO using 1
  rw [← hc₀']
  ring

end Parity

/-! ### Lemma P.6: peeling an even index -/

section Peeling

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {ev : W.ValueGroup → ℝ}

/-- **Lemma P.6, the index `i = p ^ (b + 1)`.** Let `f_i(T) ≠ 0` have the weight `μ`, and let `v(f_i(T) - δ ^ p) < v(f_i(T))`. Then the Hasse derivative of order `i` of the new polynomial `f_new = artinSchreierPeel p b δ f` is `0` at `T` or has a weight `> μ`: the index `i` leaves the dominant set. -/
theorem hasseDeriv_artinSchreierPeel_pow_succ_eval (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a)
    {f : Polynomial Ω} {T δ : Ω} {b : ℕ} {Λ μ : ℝ}
    (hi : ev (W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T)) + (p : ℝ) ^ (b + 1) * Λ = μ)
    (hδ : W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T - δ ^ p) <
      W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T)) :
    (hasseDeriv (p ^ (b + 1)) (artinSchreierPeel p b δ f)).eval T = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ (b + 1)) (artinSchreierPeel p b δ f)).eval T)) +
        (p : ℝ) ^ (b + 1) * Λ := by
  rw [hasseDeriv_artinSchreierPeel_pow_succ, eval_sub, eval_C]
  by_cases h0 : (hasseDeriv (p ^ (b + 1)) f).eval T - δ ^ p = 0
  · exact Or.inl h0
  · right
    have := hev' _ _ ((Valuation.ne_zero_iff _).2 h0) hδ
    linarith

omit [CharP Ω p] in
/-- **Lemma P.6, the new term.** In the setting of `hasseDeriv_artinSchreierPeel_pow_succ_eval`, with `μ < 0`, the new term `δ` at the index `p ^ b` is not `0` and has the weight `μ / p > μ`. -/
theorem lt_ev_peel (hev : ∀ a b, a ≠ 0 → b ≠ 0 → ev (a * b) = ev a + ev b)
    {f : Polynomial Ω} {T δ : Ω} {b : ℕ} {Λ μ : ℝ} (hμ : μ < 0)
    (hi : ev (W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T)) + (p : ℝ) ^ (b + 1) * Λ = μ)
    (hδ : W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T - δ ^ p) <
      W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T)) :
    δ ≠ 0 ∧ μ < ev (W.valuation δ) + (p : ℝ) ^ b * Λ := by
  have hp := (Fact.out : p.Prime)
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, sub_zero] at hδ
    exact lt_irrefl _ hδ
  have hv : W.valuation (δ ^ p) = W.valuation ((hasseDeriv (p ^ (b + 1)) f).eval T) := by
    have : δ ^ p = (hasseDeriv (p ^ (b + 1)) f).eval T -
        ((hasseDeriv (p ^ (b + 1)) f).eval T - δ ^ p) := by ring
    rw [this, Valuation.map_sub_eq_of_lt_left _ hδ]
  have he : (p : ℝ) * (ev (W.valuation δ) + (p : ℝ) ^ b * Λ) = μ := by
    rw [← hi, ← hv, map_pow, ev_pow hev ((Valuation.ne_zero_iff _).2 hδ0), pow_succ]
    ring
  refine ⟨hδ0, ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  nlinarith

/-- **Lemma P.6, the index `p ^ b` in the dominant set.** If `f_{p^b}(T) ≠ 0` has the weight `μ` and `δ` has a weight `> μ`, then the value of the Hasse derivative of order `p ^ b` does not change: `β_{p^b}(f_new) = β_{p^b}(f)`. -/
theorem valuation_hasseDeriv_artinSchreierPeel_pow (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a)
    {f : Polynomial Ω} {T δ : Ω} {b : ℕ} {Λ μ : ℝ}
    (hδμ : μ < ev (W.valuation δ) + (p : ℝ) ^ b * Λ)
    (h0 : (hasseDeriv (p ^ b) f).eval T ≠ 0)
    (hj : ev (W.valuation ((hasseDeriv (p ^ b) f).eval T)) + (p : ℝ) ^ b * Λ = μ) :
    W.valuation ((hasseDeriv (p ^ b) (artinSchreierPeel p b δ f)).eval T) =
      W.valuation ((hasseDeriv (p ^ b) f).eval T) := by
  rw [hasseDeriv_artinSchreierPeel_pow, eval_add, eval_C]
  refine Valuation.map_add_eq_of_lt_left _ (lt_of_ev_lt hev' ((Valuation.ne_zero_iff _).2 h0) ?_)
  linarith

/-- **Lemma P.6, the index `p ^ b` outside the dominant set.** If `f_{p^b}(T)` is `0` or has a weight `> μ`, and `δ` has a weight `> μ`, then the new Hasse derivative of order `p ^ b` is `0` at `T` or has a weight `> μ`: the index `p ^ b` does not enter the dominant set. -/
theorem hasseDeriv_artinSchreierPeel_pow_eval (hev' : ∀ a b, a ≠ 0 → a < b → ev b < ev a)
    {f : Polynomial Ω} {T δ : Ω} {b : ℕ} {Λ μ : ℝ}
    (hδμ : μ < ev (W.valuation δ) + (p : ℝ) ^ b * Λ)
    (hj : (hasseDeriv (p ^ b) f).eval T = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ b) f).eval T)) + (p : ℝ) ^ b * Λ) :
    (hasseDeriv (p ^ b) (artinSchreierPeel p b δ f)).eval T = 0 ∨
      μ < ev (W.valuation ((hasseDeriv (p ^ b) (artinSchreierPeel p b δ f)).eval T)) +
        (p : ℝ) ^ b * Λ := by
  rw [hasseDeriv_artinSchreierPeel_pow, eval_add, eval_C]
  set y := (hasseDeriv (p ^ b) f).eval T
  by_cases hs : y + δ = 0
  · exact Or.inl hs
  right
  have hs' : W.valuation (y + δ) ≠ 0 := (Valuation.ne_zero_iff _).2 hs
  rcases hj with hy | hy
  · rw [hy, zero_add]
    exact hδμ
  · by_cases hy0 : y = 0
    · rw [hy0, zero_add]
      exact hδμ
    rcases le_total (W.valuation y) (W.valuation δ) with hle | hle
    · have := ev_le_of_le hev' hs' ((Valuation.map_add _ _ _).trans (max_le hle le_rfl))
      linarith
    · have := ev_le_of_le hev' hs' ((Valuation.map_add _ _ _).trans (max_le le_rfl hle))
      linarith

end Peeling

/-! ### Proposition P.12: the exchange of `t₁` for `θ` -/

section Exchange

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime]
  [CharP Ω p] (W : ValuationSubring Ω)

omit [IsAlgClosed Ω] in
/-- An element of the henselization of `E` is algebraic over `E`. This is `Singularity.T5ExchangeBase.isAlgebraic_of_mem_henselization`, which this module does not import. -/
theorem isAlgebraic_of_mem_henselization {E : IntermediateField k Ω} {z : Ω}
    (hz : z ∈ henselization W.valuation E) : IsAlgebraic E z := by
  have hz' : z ∈ henselizationOver (F := E) W := by
    have h := hz
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at h
  exact (mem_separableClosure_iff.1
    (henselizationOver_le_separableClosure W hz')).isIntegral.isAlgebraic

omit [IsAlgClosed Ω] [CharP Ω p] in
/-- A root of `℘(X) = a` with `a ∈ N` is algebraic over `N`. -/
theorem isAlgebraic_of_artinSchreier_eq {N : IntermediateField k Ω} {θ a : Ω} (ha : a ∈ N)
    (h : θ ^ p - θ = a) : IsAlgebraic N θ := by
  have hp := (Fact.out : p.Prime)
  refine ⟨X ^ p - (X + C ⟨a, ha⟩), (monic_X_pow_sub (by
    rw [degree_X_add_C]
    exact_mod_cast hp.one_lt)).ne_zero, ?_⟩
  simp only [map_sub, map_add, map_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
  linear_combination h

omit [CharP Ω p] in
/-- **Proposition P.12 (the exchange of `t₁` for `θ`).** Let `E₀` be an intermediate field of `Ω/k`, `T₁ ∈ Ω`, and `N₂ = h(E₀(T₁))`. Let `θ ∈ Ω`, `c ∈ N₂`, and let `θ' = θ + c` satisfy `℘(θ') = u T₁ + v` with `u, v ∈ h(E₀)` and `u ≠ 0`. Then `N₂(θ) = h(E₀(θ'))`. In the second level application `E₀ = k(x, t₂)` and `T₁ = t₁`, so `N₂(θ) = h(k(x, θ', t₂))`. No hypothesis on the type of `t₁` is used. -/
theorem sup_adjoin_eq_henselization {E₀ : IntermediateField k Ω} {T₁ θ c u v : Ω}
    (hu : u ∈ henselization W.valuation E₀) (hv : v ∈ henselization W.valuation E₀)
    (hu0 : u ≠ 0) (hc : c ∈ henselization W.valuation (E₀ ⊔ k⟮T₁⟯))
    (hθ : (θ + c) ^ p - (θ + c) = u * T₁ + v) :
    henselization W.valuation (E₀ ⊔ k⟮T₁⟯) ⊔ k⟮θ⟯ =
      henselization W.valuation (E₀ ⊔ k⟮θ + c⟯) := by
  set N₂ := henselization W.valuation (E₀ ⊔ k⟮T₁⟯)
  set L' := henselization W.valuation (E₀ ⊔ k⟮θ + c⟯)
  have hN₂ := isHenselizationIn_henselization W.valuation (E₀ ⊔ k⟮T₁⟯)
  have hL' := isHenselizationIn_henselization W.valuation (E₀ ⊔ k⟮θ + c⟯)
  have hE := isHenselizationIn_henselization W.valuation E₀
  have hE₀N₂ : E₀ ≤ N₂ := le_sup_left.trans hN₂.le
  have hhN₂ : henselization W.valuation E₀ ≤ N₂ :=
    hE.le_of_isHenselianIn _ hN₂.isHenselianIn hE₀N₂
  have hT₁ : T₁ ∈ N₂ := hN₂.le ((le_sup_right : k⟮T₁⟯ ≤ E₀ ⊔ k⟮T₁⟯) (mem_adjoin_simple_self k T₁))
  apply le_antisymm
  · have hE₀L' : E₀ ≤ L' := le_sup_left.trans hL'.le
    have hhL' : henselization W.valuation E₀ ≤ L' :=
      hE.le_of_isHenselianIn _ hL'.isHenselianIn hE₀L'
    have hθcL' : θ + c ∈ L' :=
      hL'.le ((le_sup_right : k⟮θ + c⟯ ≤ E₀ ⊔ k⟮θ + c⟯) (mem_adjoin_simple_self k _))
    have hT₁L' : T₁ ∈ L' := by
      have : T₁ = ((θ + c) ^ p - (θ + c) - v) / u := by
        rw [hθ, add_sub_cancel_right, mul_div_cancel_left₀ _ hu0]
      rw [this]
      exact div_mem (sub_mem (sub_mem (pow_mem hθcL' p) hθcL') (hhL' hv)) (hhL' hu)
    have hN₂L' : N₂ ≤ L' := hN₂.le_of_isHenselianIn _ hL'.isHenselianIn
      (sup_le hE₀L' (adjoin_simple_le_iff.2 hT₁L'))
    refine sup_le hN₂L' (adjoin_simple_le_iff.2 ?_)
    have : θ = (θ + c) - c := by ring
    rw [this]
    exact sub_mem hθcL' (hN₂L' hc)
  · have hθc : θ + c ∈ N₂ ⊔ k⟮θ⟯ :=
      add_mem ((le_sup_right : k⟮θ⟯ ≤ N₂ ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ))
        ((le_sup_left : N₂ ≤ N₂ ⊔ k⟮θ⟯) hc)
    have halg : IsAlgebraic N₂ θ := by
      have h1 : IsAlgebraic N₂ (θ + c) := isAlgebraic_of_artinSchreier_eq
        (add_mem (mul_mem (hhN₂ hu) hT₁) (hhN₂ hv)) hθ
      have h2 := h1.sub (isAlgebraic_algebraMap (⟨c, hc⟩ : N₂))
      simpa using h2
    exact hL'.le_of_isHenselianIn _ (isHenselianIn_sup_adjoin W.valuation hN₂.isHenselianIn halg)
      (sup_le (hE₀N₂.trans le_sup_left) (adjoin_simple_le_iff.2 hθc))

omit [IsAlgClosed Ω] [Fact p.Prime] [CharP Ω p] in
/-- **Proposition P.12, the transcendence.** In the setting of `sup_adjoin_eq_henselization`, if `T₁` is transcendental over `E₀`, then `θ' = θ + c` is transcendental over `E₀`. In the second level application, `x, θ', t₂` are algebraically independent. -/
theorem transcendental_of_artinSchreier_eq {E₀ : IntermediateField k Ω} {T₁ θ' u v : Ω}
    (hu : u ∈ henselization W.valuation E₀) (hv : v ∈ henselization W.valuation E₀)
    (hu0 : u ≠ 0) (hθ : θ' ^ p - θ' = u * T₁ + v) (hT : Transcendental E₀ T₁) :
    Transcendental E₀ θ' := by
  intro hθ'
  apply hT
  have hmem : ∀ z, IsAlgebraic E₀ z → z ∈ algebraicClosure E₀ Ω := fun z hz =>
    mem_algebraicClosure_iff.2 hz
  have hu' := hmem u (isAlgebraic_of_mem_henselization W hu)
  have hv' := hmem v (isAlgebraic_of_mem_henselization W hv)
  have hθ'' := hmem θ' hθ'
  have : T₁ = (θ' ^ p - θ' - v) / u := by
    rw [hθ, add_sub_cancel_right, mul_div_cancel_left₀ _ hu0]
  rw [this]
  exact mem_algebraicClosure_iff.1
    (div_mem (sub_mem (sub_mem (pow_mem hθ'' p) hθ'') hv') hu')

end Exchange

/-! ### Proposition P.15, parts 1 and 2: the Frobenius conjugation -/

section FrobeniusClasses

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {N : IntermediateField k Ω} {θ g : Ω}

/-- **Proposition P.15, part 1, the root.** Let `θ ^ p - θ = g` with `g ∈ N`, `q = p ^ e`, and `ρ ^ q = θ`. Then `(ρ - θ) ^ q ∈ N`: `θ ^ (1/q) = θ + c₀` with `c₀ ∈ N ^ (1/q)`. -/
theorem pow_sub_mem (hg : g ∈ N) (hθ : θ ^ p - θ = g) {ρ : Ω} (e : ℕ) (hρ : ρ ^ p ^ e = θ) :
    (ρ - θ) ^ p ^ e ∈ N := by
  rw [sub_pow_char_pow, hρ, pow_pow_eq_add_sum hθ,
    show θ - (θ + ∑ j ∈ Finset.range e, g ^ p ^ j) = -∑ j ∈ Finset.range e, g ^ p ^ j by ring]
  exact neg_mem (sum_mem fun j _ => pow_mem hg _)

omit [Algebra k Ω] in
/-- **The telescoping identity.** `g ^ (p ^ e) = g + ℘(s)` with `s = ∑_{i < e} g ^ (p ^ i)`. -/
theorem pow_pow_eq_add_artinSchreier (g : Ω) (e : ℕ) :
    g ^ p ^ e = g + ((∑ i ∈ Finset.range e, g ^ p ^ i) ^ p - ∑ i ∈ Finset.range e, g ^ p ^ i) := by
  rw [sum_pow_char, ← Finset.sum_sub_distrib]
  have : ∀ i ∈ Finset.range e, (g ^ p ^ i) ^ p - g ^ p ^ i = g ^ p ^ (i + 1) - g ^ p ^ i :=
    fun i _ => by rw [← pow_mul, ← pow_succ]
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun i => g ^ p ^ i)]
  simp

/-- **Proposition P.15, part 1, the classes.** Let `Ω` be algebraically closed, `g ∈ N` and `q = p ^ e`. An element `y` lies in the class `g + ℘(N ^ (1/q))` if and only if `y ^ q` lies in the class `g + ℘(N)`. So `[g]_{N^{1/q}} = φ⁻¹([g]_N)` with `φ(u) = u ^ q`. -/
theorem exists_artinSchreier_iff [IsAlgClosed Ω] (hg : g ∈ N) (e : ℕ) (y : Ω) :
    (∃ c : Ω, c ^ p ^ e ∈ N ∧ y = g + (c ^ p - c)) ↔
      ∃ d ∈ N, y ^ p ^ e = g + (d ^ p - d) := by
  have hp := (Fact.out : p.Prime)
  set s := ∑ i ∈ Finset.range e, g ^ p ^ i with hs_def
  have hs : s ∈ N := sum_mem fun i _ => pow_mem hg _
  have key : ∀ c : Ω,
      (g + (c ^ p - c)) ^ p ^ e = g + ((s + c ^ p ^ e) ^ p - (s + c ^ p ^ e)) := by
    intro c
    rw [add_pow_char_pow, artinSchreier_pow, pow_pow_eq_add_artinSchreier g e, add_pow_char]
    ring
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨s + c ^ p ^ e, add_mem hs hc, key c⟩
  · rintro ⟨d, hd, hy⟩
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (d - s) (pow_pos hp.pos e)
    refine ⟨c, hc ▸ sub_mem hd hs, ?_⟩
    have h1 : y ^ p ^ e = (g + (c ^ p - c)) ^ p ^ e := by
      rw [key, hc, show s + (d - s) = d by ring]
      exact hy
    have h2 : (y - (g + (c ^ p - c))) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h1, sub_self]
    exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)).1 h2)

end FrobeniusClasses

section FrobeniusPolynomial

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **Proposition P.15, part 2, the polynomial.** For `P ∈ R[X]` and `q = p ^ e`, the polynomial `F(S) = P^φ(S ^ q)`, with the coefficients of `P` raised to the power `q`, is `P ^ q`. -/
theorem expand_map_iterateFrobenius (P : R[X]) (e : ℕ) :
    expand R (p ^ e) (P.map (iterateFrobenius R p e)) = P ^ p ^ e := by
  rw [← map_expand, map_iterateFrobenius_expand]

/-- **Proposition P.15, part 2, the value.** `F(r) = P(r) ^ q`. -/
theorem eval_expand_map_iterateFrobenius (P : R[X]) (e : ℕ) (r : R) :
    (expand R (p ^ e) (P.map (iterateFrobenius R p e))).eval r = P.eval r ^ p ^ e := by
  rw [expand_map_iterateFrobenius, eval_pow]

/-- **Proposition P.15, part 2, the Hasse derivatives.** The Hasse derivative of order `k` of `F = P ^ q` at `r` is `0` if `q` does not divide `k`, and it is `P^[k/q](r) ^ q` if `q` divides `k`. -/
theorem eval_hasseDeriv_expand_map_iterateFrobenius (P : R[X]) (e n : ℕ) (r : R) :
    (hasseDeriv n (expand R (p ^ e) (P.map (iterateFrobenius R p e)))).eval r =
      if p ^ e ∣ n then (hasseDeriv (n / p ^ e) P).eval r ^ p ^ e else 0 := by
  have hp := (Fact.out : p.Prime)
  rw [← taylor_coeff, taylor_apply, expand_map_iterateFrobenius, pow_comp,
    ← expand_map_iterateFrobenius, coeff_expand (pow_pos hp.pos e)]
  split_ifs
  · rw [coeff_map, iterateFrobenius_def, ← taylor_apply, taylor_coeff]
  · rfl

end FrobeniusPolynomial

section FrobeniusWeight

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **Proposition P.15, part 2, the values.** `β_{qi}(F) = q β_i(P)`: the value of the Hasse derivative of order `q i` of `F` at `r` is the `q`-th power of the value of the Hasse derivative of order `i` of `P` at `r`. With a real weight `ev`, the weights `β + j Λ` are multiplied by `q`, so `μ_F = q μ_P` and `M(F) = q M(P)`. -/
theorem valuation_hasseDeriv_expand_map_iterateFrobenius (P : Polynomial Ω) (e i : ℕ) (r : Ω) :
    W.valuation ((hasseDeriv (p ^ e * i) (expand Ω (p ^ e) (P.map (iterateFrobenius Ω p e)))).eval
      r) = W.valuation ((hasseDeriv i P).eval r) ^ p ^ e := by
  have hp := (Fact.out : p.Prime)
  rw [eval_hasseDeriv_expand_map_iterateFrobenius, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (pow_pos hp.pos e), map_pow]

end FrobeniusWeight

end T5OddClasses

end Singularity
