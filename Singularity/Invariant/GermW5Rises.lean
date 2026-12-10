/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.GermVRises

/-!
# The germ `W_5` with two rises for `p = 5`: the algebra of Section 3.61

This file proves the parts with the tag [P] of Section 3.61 of Volume 9 of the handbook (research
note 117). The section gives a germ `W_5` over `𝔽_5` and a branch
`ξ_0 → N → N_0 → N_1 → N_2 → N_3 → N_4 → N_5` with two rises of the residual slope `ω`, at
`ξ_0 → N` and at `N_3 → N_4`. The file does not prove that this sequence is a branch of Rule 61.9'.
It proves the identities of polynomials of the steps, the exponent maps, the `F`-return, the
cancellation, and it computes the slopes in the coordinates of the section. It follows the files
`Singularity.Invariant.TwoRises` (the germ `W`, `p = 3`) and `Singularity.Invariant.GermVRises`
(the germ `V`, `p = 3`).

## The germ

Let `F = x_0 x_1^5 x_2^4` and
`W_5 = (z^5 + F)^2 + x_0 x_1^10 x_2^8 z + x_0^27 x_2^5 z^4 + x_0^3 x_1^11 x_2^7` (`germW₅`), with
`E = {0, 2}` and `k = 𝔽_5`. Each strict transform is a monic polynomial of degree `10` in `z`. The
file gives it as a list of terms `n y_0^a y_1^b y_2^c z^(10 - i)` with natural coefficients
(`Term`, `evalTerms`). The lists after the steps are not typed by hand. They are computed by
functions on lists (`Term.expandA`, `translateList`, `normalize`, `Term.divY₀`, `Term.chartY₀`,
`Term.chartY₂`), and each function has a proof that it is correct (`evalTerms_expandA`,
`evalTerms_translateList`, `evalTerms_normalize`, `evalTerms_divY₀`, `evalTerms_chartY₀`,
`evalTerms_chartY₂`). The function `normalize` reduces the coefficients modulo `5`, so it is correct
in each commutative ring of characteristic `5`.

The steps of the branch are:
(a) the chart of `x_0` at `x_1' = 0`, `x_2' = λ`, with `x_1 = y_0 y_1`, `x_2 = y_0 (λ + y_2)` and
    `z = y_0 z'`, and then the translation `z' = Z + s y_0 y_1`, with `λ = 1`, `s = -1` at `N` and
    `λ = λ'`, `s = λ'^2` at `N_4`;
(b) the divisorial step `Z = y_0 z`;
(c) the origin of the chart of `y_0`: `y_1 ↦ y_0 y_1`, `y_2 ↦ y_0 y_2`, `z ↦ y_0 z`;
(d) the origin of the chart of `y_2`: `y_0 ↦ y_2 y_0`, `y_1 ↦ y_2 y_1`, `z ↦ y_2 z`;
(e) the origin of the chart of `y_0` again.
The branch is (a), (b), (c), (d), (e), then (a) at `λ'` and (b). The point `N_4` and `N_5` depend
on `λ' ∈ 𝔽_5^*`, and the file treats the four values.

## What is proved

1. **The charts.** For each step the previous strict transform in the chart, after the translation
   if there is one, is `y_0^10` or `y_2^10` times the next strict transform: `germW₅_chart_N` (the
   step to `N`), `germN_divisorial` (to `N_0`), `germN₀_chart` (to `N_1`), `germN₁_chart` (to
   `N_2`), `germN₂_chart` (to `N_3`), `germN₃_chart_N₄` (to `N_4`, each `λ'`) and
   `germN₄_divisorial` (to `N_5`, `λ' ∈ {1, 2, 3, 4}`). The steps (b) to (e) hold in each
   commutative ring. The steps (a) hold in each commutative ring of characteristic `5`. For the
   other points `x_2' = λ` of the first step there is `germW₅_chart_NAt`.
2. **The exponent maps (Lemma 3.61.2).** The step (a) maps a term to the expansion of Lemma 3.61.2
   (`Term.eval_expandA`). The composite of the steps (b) to (e) maps the exponent `f` of a term of
   `b_i` to `(2|f| + 2 f_1 + f_2 - 6i, f_1, |f| + f_1 + f_2 - 3i)` (`Term.exp_N₃`). For a fixed
   `i` the composite is injective (`Term.exp_N₃_injective`), and the sum of its entries is `3|f| + 4 f_1 + 2 f_2 - 9i`
   (`Term.exp_N₃_sum`).
3. **The `F`-return (Proposition 3.61.3).** For each prime `p` and each commutative ring of
   characteristic `p`, the five steps (a) to (e) map `z^p + c F` with `F = x_0 x_1^p x_2^(p-1)` and
   the translation `s^p = -c λ^(p-1)` to `(u_0^8 u_2^4)^p` times
   `w^p + c u_1^p ∑_(r=1)^(p-1) binom(p-1, r) λ^(p-1-r) u_0^(3r) u_2^(2r)` (`fReturn`). The weight
   `3r + p + 2r` of the piece `r` is divisible by `p` for some `1 ≤ r ≤ p - 1` if and only if
   `p = 5` (`fReturn_slope_int_iff`). On the branch, the part `a_5` at `N_3` is
   `3 F' + 2 (6, 5, 4) + 3 (9, 5, 6) + 2 (12, 5, 8)` with `F' = x_0^3 x_1^5 x_2^2` (`a₅_N₃`).
4. **The cancellation (Proposition 3.61.4 (1) and (3)).** In characteristic `5` the translation
   at `N` changes `a_5` to `a_5 + 2 c^5` and keeps `a_6` (`decic_translate`, the formula of the
   Setting). In a field of characteristic `5`, with `λ ≠ 0` and `s^5 = -λ^4`,
   `λ^7 (1 + λ s) = 0` if and only if `λ^9 = 1` (`gamma_eq_zero_iff`). Over `ZMod 5`, `λ^9 = 1`
   only for `λ = 1` (`pow_nine_eq_one_iff`). For the four points `λ ∈ 𝔽_5^*` the coefficient of
   `y_0^11 y_1^11` in `a_10` at `N` is `λ^7 (1 + λ s)` with `s = -1` (`coeff_NAt_γ`), so it is `0`
   only for `λ = 1` (`coeff_NAt_γ_eq_zero_iff`).
5. **The two solvable vertices.** Before the two translations, the parts of level `2` for the
   weight `(1, 1, 1)` are `(z + y_0 y_1)^10` (`vertex_Nz`) and `(z - λ'^2 y_0 y_1)^10`
   (`vertex_N₄z`) in characteristic `5`, and the slope for `(1, 1, 1)` is `2` (`phi_Nz`,
   `phi_N₄z`).
6. **The supports and the slopes in the given coordinate.** Over `ZMod 5` the support of each
   strict transform is the set of points of the live terms of its list (`ptsOf_toPoly`). From
   these supports the file computes `φ_z(w)` for `w = (1, 1, 1)` and the three `e_l` at the eight
   points (`zData_ξ₀`, ..., `zData_N₅`) and `ω` (`ω_ξ₀`, ..., `ω_N₅`). They are the rows of the
   table of Proposition 3.61.1, for each `λ'`. The values of `ω` are
   `107/90, 6/5, 6/5, 17/15, 16/15, 16/15, 6/5, 6/5`. The steps `ξ_0 → N` and `N_3 → N_4` are
   rises, and the other five steps are not rises (`branchData_two_rises`). The data at `N_0` and
   at `N_5` are the divisorial steps of the data at `N` and at `N_4` (`zData_N₀_eq_divStep`,
   `zData_N₅_eq_divStep`).
7. **The shadow and the rise.** The shadow slopes in the coordinate of the section are
   `σ_z = 20/9` at `N` and `σ_z = 11/5` at `N_4` (`sigma_N`, `sigma_N₄`). The values of `τ` are
   `197/90` and `31/15` (`tau_ξ₀_N`, `tau_N₃_N₄`), so the rises `δ' - τ` are `1/90` and `2/15`
   (`rise_ξ₀_N_eq`, `rise_N₃_N₄_eq`). At `N_2 → N_3`, `τ = δ(N_3) = 2` (`tau_N₂_N₃`).
8. **The breaker (Lemma 3.61.5 (2)).** The term `s^4 λ^5 (30, 4, 0)` of `a_10` at `N` has the
   coefficient `1` (`coeff_N_breaker`). It is `(14, 4, 8)` at `N_2` and `(16, 4, 8)` at `N_3`
   (`coeff_N₂_breaker`, `coeff_N₃_breaker`), and the slope for the weight `(0, 1, 1)` is `6/5` at
   `N_2` and at `N_3` (`delta₁₂_N₂`, `delta₁₂_N₃`).
9. **The link to `δ`.** If the coordinates of the section are prepared for `(1, 1, 1)` and the
   `e_l`, then the slope data of the handbook are the data of item 6. Then the two steps are rises
   (`rise_ξ₀_of_isPrepared`, `rise_N₃_of_isPrepared`). Preparedness is a hypothesis.

## What is not proved

* The preparedness of the coordinates of the section, and Lemma 3.44.1 (the vertex criterion). So
  the values of items 6 to 8 are slopes in these coordinates, and the file does not prove that they
  are the values `δ(w)` of the handbook. Item 9 takes preparedness as a hypothesis. Proposition
  3.61.4 (2) and the hypotheses of Lemma 3.61.5 are not formalized.
* The curve weights `1_01`, `1_02` and `1_12` (except the values `δ(1_12)` of item 8 in the
  coordinate of the section), the choice of the center by Rule 61.9' at each point, and the
  statement that the sequence of points is a branch of the rule. These parts of Proposition 3.61.1
  are [C].
* That no other translation of `z` occurs on the branch. The file uses only the two translations of
  item 1.
* That the points have multiplicity `10` and are the `𝔽_5`-rational points that the rule reaches,
  and the boundary `E` at each point. The file takes `E` from the section.
* Proposition 3.61.4 (1) for a general `λ` in a field: the file proves the equivalence
  `γ = 0 ↔ λ^9 = 1` for the formula `γ = λ^7 (1 + λ s)`, and it proves the formula for the
  coefficient only at the four points of `𝔽_5^*`. Part (3) is proved over `𝔽_5` only, and part (4)
  (the germ `W` for `p = 3`) is not formalized here.
* Lemma 3.61.5 (1) except the formula for `a_6` of item 4, and the other parts of (2).
* Propositions 3.61.6 to 3.61.9 (the computer searches), and Propositions 3.61.10 to 3.61.14 (the
  points that are not rational).

## References

* The handbook, Volume 9, Section 3.61, Proposition 3.61.1, Lemma 3.61.2, Propositions 3.61.3 and
  3.61.4, and Lemma 3.61.5.
* Research note 117 and its check, research note 117a.
-/

namespace Singularity.GermW5Rises

open MvPolynomial Singularity.SlopeData

/-! ### Lists of terms -/

section Terms

/-- A term `n y_0^a y_1^b y_2^c z^(10 - i)` of a monic polynomial of degree `10` in `z`. It is the
monomial `(a, b, c)` of the coefficient `a_i`, with the natural coefficient `n`. -/
structure Term where
  /-- The index `i` of the coefficient `a_i`. -/
  i : ℕ
  /-- The exponent of `y_0`. -/
  a : ℕ
  /-- The exponent of `y_1`. -/
  b : ℕ
  /-- The exponent of `y_2`. -/
  c : ℕ
  /-- The coefficient. -/
  n : ℕ
  deriving DecidableEq

variable {R : Type*} [CommRing R]

/-- The value `n y_0^a y_1^b y_2^c z^(10 - i)` of a term. -/
def Term.eval (m : Term) (y₀ y₁ y₂ z : R) : R :=
  (m.n : R) * y₀ ^ m.a * y₁ ^ m.b * y₂ ^ m.c * z ^ (10 - m.i)

/-- The sum of the values of a list of terms. -/
def sumTerms (y₀ y₁ y₂ z : R) : List Term → R
  | [] => 0
  | m :: L => m.eval y₀ y₁ y₂ z + sumTerms y₀ y₁ y₂ z L

/-- The monic polynomial `z^10 + ∑ n y_0^a y_1^b y_2^c z^(10 - i)` of a list of terms. -/
def evalTerms (L : List Term) (y₀ y₁ y₂ z : R) : R :=
  z ^ 10 + sumTerms y₀ y₁ y₂ z L

/-- The key `(i, a, b, c)` of a term. -/
def Term.key (m : Term) : ℕ × ℕ × ℕ × ℕ :=
  (m.i, m.a, m.b, m.c)

/-- A term is live if its coefficient is not divisible by `5`. -/
def Term.live (m : Term) : Bool :=
  m.n % 5 != 0

/-- The weight `w_0 a + w_1 b + w_2 c` of the exponent of a term. -/
def Term.wdot (m : Term) (w : ℕ × ℕ × ℕ) : ℕ :=
  w.1 * m.a + w.2.1 * m.b + w.2.2 * m.c

/-- The keys of a list of terms are pairwise distinct. -/
def keysDistinct : List Term → Bool
  | [] => true
  | m :: L => L.all (fun m' => m.key != m'.key) && keysDistinct L

/-- A list of terms is well formed if its keys are distinct and `1 ≤ i ≤ 10` for each term. -/
def wellFormed (L : List Term) : Bool :=
  L.all (fun m => 1 ≤ m.i && m.i ≤ 10) && keysDistinct L

/-- The check that `min w(α) / i = p / q` over the live terms of `L`: `q > 0`, some live term
has `q w(α) = p i`, and each live term has `p i ≤ q w(α)`. -/
def phiCheck (L : List Term) (w : ℕ × ℕ × ℕ) (p q : ℕ) : Bool :=
  0 < q && (L.filter Term.live).any (fun m => q * m.wdot w == p * m.i) &&
    (L.filter Term.live).all (fun m => p * m.i ≤ q * m.wdot w)

/-- The terms of slope `p / q` for the weight `(1, 1, 1)`: the terms with `q (a + b + c) = p i`.
With `z^10`, they give the part of level `p / q`. -/
def level (L : List Term) (p q : ℕ) : List Term :=
  L.filter fun m => q * m.wdot (1, 1, 1) == p * m.i

theorem Term.live_iff (m : Term) : m.live = true ↔ (m.n : ZMod 5) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff (ZMod 5) 5, Nat.dvd_iff_mod_eq_zero]
  simp [Term.live]

end Terms

/-! ### The steps as functions on lists -/

section Steps

variable {R : Type*} [CommRing R]

theorem sumTerms_append (y₀ y₁ y₂ z : R) (L L' : List Term) :
    sumTerms y₀ y₁ y₂ z (L ++ L') = sumTerms y₀ y₁ y₂ z L + sumTerms y₀ y₁ y₂ z L' := by
  induction L with
  | nil => simp [sumTerms]
  | cons m L ih => rw [List.cons_append, sumTerms, sumTerms, ih, add_assoc]

/-- The sum over a list `List.range k` of terms is a sum over `Finset.range k`. -/
theorem sumTerms_range (y₀ y₁ y₂ z : R) (f : ℕ → Term) (k : ℕ) :
    sumTerms y₀ y₁ y₂ z ((List.range k).map f) = ∑ r ∈ Finset.range k, (f r).eval y₀ y₁ y₂ z := by
  induction k with
  | zero => simp [sumTerms]
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumTerms_append, ih, Finset.sum_range_succ]
    simp [sumTerms]

/-- A map of terms that is correct on each term is correct on the list. -/
theorem sumTerms_map {Y₀ Y₁ Y₂ Z y₀ y₁ y₂ z u : R} (g : Term → Term) :
    ∀ L : List Term, (∀ m ∈ L, m.eval Y₀ Y₁ Y₂ Z = u * (g m).eval y₀ y₁ y₂ z) →
      sumTerms Y₀ Y₁ Y₂ Z L = u * sumTerms y₀ y₁ y₂ z (L.map g)
  | [], _ => by simp [sumTerms]
  | m :: L, h => by
    rw [List.map_cons, sumTerms, sumTerms, h m (by simp),
      sumTerms_map g L fun m' hm' => h m' (List.mem_cons_of_mem _ hm'), mul_add]

/-- A map from terms to lists of terms that is correct on each term is correct on the list. -/
theorem sumTerms_flatMap {Y₀ Y₁ Y₂ Z y₀ y₁ y₂ z u : R} (g : Term → List Term) :
    ∀ L : List Term, (∀ m ∈ L, m.eval Y₀ Y₁ Y₂ Z = u * sumTerms y₀ y₁ y₂ z (g m)) →
      sumTerms Y₀ Y₁ Y₂ Z L = u * sumTerms y₀ y₁ y₂ z (L.flatMap g)
  | [], _ => by simp [sumTerms]
  | m :: L, h => by
    rw [List.flatMap_cons, sumTerms_append, sumTerms, h m (by simp),
      sumTerms_flatMap g L fun m' hm' => h m' (List.mem_cons_of_mem _ hm'), mul_add]

/-- The step (b): the divisorial step `z ↦ y_0 z` divides `b_i` by `y_0^i`. -/
def Term.divY₀ (m : Term) : Term :=
  ⟨m.i, m.a - m.i, m.b, m.c, m.n⟩

/-- The steps (c) and (e): the origin of the chart of `y_0`. -/
def Term.chartY₀ (m : Term) : Term :=
  ⟨m.i, m.a + m.b + m.c - m.i, m.b, m.c, m.n⟩

/-- The step (d): the origin of the chart of `y_2`. -/
def Term.chartY₂ (m : Term) : Term :=
  ⟨m.i, m.a, m.b, m.a + m.b + m.c - m.i, m.n⟩

/-- The chart of step (a) at `x_2' = λ`: the term `x^e` of `a_i` goes to
`∑_r binom(e_2, r) λ^(e_2 - r) (|e| - i, e_1, r)` (Lemma 3.61.2). -/
def Term.expandA (lam : ℕ) (m : Term) : List Term :=
  (List.range (m.c + 1)).map fun r =>
    ⟨m.i, m.a + m.b + m.c - m.i, m.b, r, m.n * m.c.choose r * lam ^ (m.c - r)⟩

/-- The translation `z = Z + s y_0 y_1` of a term. -/
def Term.translate (s : ℕ) (m : Term) : List Term :=
  (List.range (10 - m.i + 1)).map fun k =>
    ⟨m.i + k, m.a + k, m.b + k, m.c, m.n * (10 - m.i).choose k * s ^ k⟩

/-- The translation `z = Z + s y_0 y_1` of `z^10`, without the term `Z^10`. -/
def leadTranslate (s : ℕ) : List Term :=
  (List.range 10).map fun k => ⟨k + 1, k + 1, k + 1, 0, (10).choose (k + 1) * s ^ (k + 1)⟩

/-- The translation `z = Z + s y_0 y_1` of a list. -/
def translateList (s : ℕ) (L : List Term) : List Term :=
  leadTranslate s ++ L.flatMap (Term.translate s)

/-- The terms of a list are divisible by `y_0^i`. -/
def divOK (L : List Term) : Bool :=
  L.all fun m => m.i ≤ m.a && m.i ≤ 10

/-- The terms of a list have `i ≤ a + b + c`. -/
def chartOK (L : List Term) : Bool :=
  L.all fun m => m.i ≤ m.a + m.b + m.c && m.i ≤ 10

theorem Term.eval_divY₀ (m : Term) (ha : m.i ≤ m.a) (hi : m.i ≤ 10) (y₀ y₁ y₂ z : R) :
    m.eval y₀ y₁ y₂ (y₀ * z) = y₀ ^ 10 * m.divY₀.eval y₀ y₁ y₂ z := by
  obtain ⟨i, a, b, c, n⟩ := m
  simp only [Term.divY₀, Term.eval] at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
  rw [show 10 - i = t by omega, show i + d - i = d by omega, ht]
  ring

theorem Term.eval_chartY₀ (m : Term) (h : m.i ≤ m.a + m.b + m.c) (hi : m.i ≤ 10)
    (y₀ y₁ y₂ z : R) :
    m.eval y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) = y₀ ^ 10 * m.chartY₀.eval y₀ y₁ y₂ z := by
  obtain ⟨i, a, b, c, n⟩ := m
  simp only [Term.chartY₀, Term.eval] at *
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
  rw [show 10 - i = t by omega, show a + b + c - i = d by omega, ht]
  have e : y₀ ^ a * y₀ ^ b * y₀ ^ c = y₀ ^ i * y₀ ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add, hd]
  linear_combination ((n : R) * y₁ ^ b * y₂ ^ c * y₀ ^ t * z ^ t) * e

theorem Term.eval_chartY₂ (m : Term) (h : m.i ≤ m.a + m.b + m.c) (hi : m.i ≤ 10)
    (y₀ y₁ y₂ z : R) :
    m.eval (y₂ * y₀) (y₂ * y₁) y₂ (y₂ * z) = y₂ ^ 10 * m.chartY₂.eval y₀ y₁ y₂ z := by
  obtain ⟨i, a, b, c, n⟩ := m
  simp only [Term.chartY₂, Term.eval] at *
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
  rw [show 10 - i = t by omega, show a + b + c - i = d by omega, ht]
  have e : y₂ ^ a * y₂ ^ b * y₂ ^ c = y₂ ^ i * y₂ ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add, hd]
  linear_combination ((n : R) * y₀ ^ a * y₁ ^ b * y₂ ^ t * z ^ t) * e

/-- The step (a) on one term (Lemma 3.61.2): with `x_1 = y_0 y_1`, `x_2 = y_0 (λ + y_2)` and
`z = y_0 z'`, the term `x^e z^(10 - i)` is `y_0^10` times the terms of `Term.expandA`. -/
theorem Term.eval_expandA (m : Term) (lam : ℕ) (h : m.i ≤ m.a + m.b + m.c) (hi : m.i ≤ 10)
    (y₀ y₁ y₂ z : R) :
    m.eval y₀ (y₀ * y₁) (y₀ * (lam + y₂)) (y₀ * z) =
      y₀ ^ 10 * sumTerms y₀ y₁ y₂ z (m.expandA lam) := by
  obtain ⟨i, a, b, c, n⟩ := m
  simp only [Term.expandA] at *
  rw [sumTerms_range]
  simp only [Term.eval, Nat.cast_mul, Nat.cast_pow]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
  rw [show 10 - i = t by omega, show a + b + c - i = d by omega, ht, mul_pow y₀ (_ + y₂),
    add_comm (lam : R) y₂, add_pow]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : y₀ ^ a * y₀ ^ b * y₀ ^ c = y₀ ^ i * y₀ ^ d := by
    rw [← pow_add, ← pow_add, ← pow_add, hd]
  linear_combination ((n : R) * (c.choose r : R) * (lam : R) ^ (c - r) * y₁ ^ b * y₂ ^ r *
    y₀ ^ t * z ^ t) * e

theorem Term.eval_translate (m : Term) (s : ℕ) (y₀ y₁ y₂ Z : R) :
    m.eval y₀ y₁ y₂ (Z + s * y₀ * y₁) = sumTerms y₀ y₁ y₂ Z (m.translate s) := by
  obtain ⟨i, a, b, c, n⟩ := m
  simp only [Term.translate]
  rw [sumTerms_range]
  simp only [Term.eval, Nat.cast_mul, Nat.cast_pow]
  rw [add_comm Z, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.sub_sub]
  ring

theorem pow_ten_translate (s : ℕ) (y₀ y₁ y₂ Z : R) :
    (Z + s * y₀ * y₁) ^ 10 = Z ^ 10 + sumTerms y₀ y₁ y₂ Z (leadTranslate s) := by
  rw [add_comm Z, add_pow, Finset.sum_range_succ', leadTranslate, sumTerms_range, add_comm]
  simp only [Term.eval, Nat.cast_mul, Nat.cast_pow, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, Nat.sub_zero, one_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The step (b) on a list. -/
theorem evalTerms_divY₀ {L : List Term} (h : divOK L = true) (y₀ y₁ y₂ z : R) :
    evalTerms L y₀ y₁ y₂ (y₀ * z) = y₀ ^ 10 * evalTerms (L.map Term.divY₀) y₀ y₁ y₂ z := by
  simp only [divOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [evalTerms, evalTerms, sumTerms_map Term.divY₀ L fun m hm =>
    m.eval_divY₀ (h m hm).1 (h m hm).2 y₀ y₁ y₂ z]
  ring

/-- The steps (c) and (e) on a list. -/
theorem evalTerms_chartY₀ {L : List Term} (h : chartOK L = true) (y₀ y₁ y₂ z : R) :
    evalTerms L y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) =
      y₀ ^ 10 * evalTerms (L.map Term.chartY₀) y₀ y₁ y₂ z := by
  simp only [chartOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [evalTerms, evalTerms, sumTerms_map Term.chartY₀ L fun m hm =>
    m.eval_chartY₀ (h m hm).1 (h m hm).2 y₀ y₁ y₂ z]
  ring

/-- The step (d) on a list. -/
theorem evalTerms_chartY₂ {L : List Term} (h : chartOK L = true) (y₀ y₁ y₂ z : R) :
    evalTerms L (y₂ * y₀) (y₂ * y₁) y₂ (y₂ * z) =
      y₂ ^ 10 * evalTerms (L.map Term.chartY₂) y₀ y₁ y₂ z := by
  simp only [chartOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [evalTerms, evalTerms, sumTerms_map Term.chartY₂ L fun m hm =>
    m.eval_chartY₂ (h m hm).1 (h m hm).2 y₀ y₁ y₂ z]
  ring

/-- The chart of step (a) on a list, before the translation. -/
theorem evalTerms_expandA {L : List Term} (h : chartOK L = true) (lam : ℕ) (y₀ y₁ y₂ z : R) :
    evalTerms L y₀ (y₀ * y₁) (y₀ * (lam + y₂)) (y₀ * z) =
      y₀ ^ 10 * evalTerms (L.flatMap (Term.expandA lam)) y₀ y₁ y₂ z := by
  simp only [chartOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [evalTerms, evalTerms, sumTerms_flatMap (Term.expandA lam) L fun m hm =>
    m.eval_expandA lam (h m hm).1 (h m hm).2 y₀ y₁ y₂ z]
  ring

/-- The translation `z = Z + s y_0 y_1` on a list. -/
theorem evalTerms_translateList (s : ℕ) (L : List Term) (y₀ y₁ y₂ Z : R) :
    evalTerms L y₀ y₁ y₂ (Z + s * y₀ * y₁) = evalTerms (translateList s L) y₀ y₁ y₂ Z := by
  rw [evalTerms, evalTerms, translateList, sumTerms_append, pow_ten_translate s y₀ y₁ y₂ Z,
    add_assoc, sumTerms_flatMap (u := 1) (Term.translate s) L fun m _ => by
      rw [one_mul, Term.eval_translate], one_mul]

end Steps

/-! ### The reduction modulo `5` -/

section Normalize

/-- Add a term to a list: add its coefficient to the term with the same key, modulo `5`, and
remove that term if the sum is `0` modulo `5`. If no term has the same key, append the term. -/
def insertTerm (m : Term) : List Term → List Term
  | [] => [⟨m.i, m.a, m.b, m.c, m.n % 5⟩]
  | m' :: L =>
    if m'.key = m.key then
      if (m'.n + m.n) % 5 = 0 then L else ⟨m'.i, m'.a, m'.b, m'.c, (m'.n + m.n) % 5⟩ :: L
    else m' :: insertTerm m L

/-- Add a term to a list, if its coefficient is not `0` modulo `5`. -/
def addTerm (m : Term) (L : List Term) : List Term :=
  if m.n % 5 = 0 then L else insertTerm m L

/-- The reduction of a list modulo `5`: the terms with the same key are added, the coefficients
are reduced modulo `5`, and the terms with the coefficient `0` are removed. -/
def normalize (L : List Term) : List Term :=
  L.foldr addTerm []

variable {R : Type*} [CommRing R] [CharP R 5]

theorem five_eq_zero : (5 : R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R 5

theorem natCast_mod_five (x : ℕ) : ((x % 5 : ℕ) : R) = x := by
  conv_rhs => rw [← Nat.mod_add_div x 5]
  push_cast
  rw [five_eq_zero]
  ring

theorem sumTerms_insertTerm (m : Term) (y₀ y₁ y₂ z : R) : ∀ L : List Term,
    sumTerms y₀ y₁ y₂ z (insertTerm m L) = m.eval y₀ y₁ y₂ z + sumTerms y₀ y₁ y₂ z L
  | [] => by
    simp only [insertTerm, sumTerms, Term.eval, natCast_mod_five, add_zero]
  | m' :: L => by
    by_cases hk : m'.key = m.key
    · rw [insertTerm, ite_eq_left hk]
      obtain ⟨i, a, b, c, n⟩ := m
      obtain ⟨i', a', b', c', n'⟩ := m'
      simp only [Term.key, Prod.mk.injEq] at hk
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hk
      subst i' a' b' c'
      dsimp only
      by_cases h0 : (n' + n) % 5 = 0
      · have h5 : ((n' + n : ℕ) : R) = 0 :=
          (CharP.cast_eq_zero_iff R 5 _).mpr (Nat.dvd_of_mod_eq_zero h0)
        push_cast at h5
        rw [ite_eq_left h0]
        simp only [sumTerms, Term.eval]
        linear_combination (-(y₀ ^ a * y₁ ^ b * y₂ ^ c * z ^ (10 - i))) * h5
      · rw [ite_eq_right h0]
        simp only [sumTerms, Term.eval, natCast_mod_five]
        push_cast
        ring
    · rw [insertTerm, ite_eq_right hk, sumTerms, sumTerms, sumTerms_insertTerm m y₀ y₁ y₂ z L]
      ring

theorem sumTerms_addTerm (m : Term) (L : List Term) (y₀ y₁ y₂ z : R) :
    sumTerms y₀ y₁ y₂ z (addTerm m L) = m.eval y₀ y₁ y₂ z + sumTerms y₀ y₁ y₂ z L := by
  unfold addTerm
  split_ifs with h
  · have h5 : (m.n : R) = 0 := (CharP.cast_eq_zero_iff R 5 _).mpr (Nat.dvd_of_mod_eq_zero h)
    simp [Term.eval, h5]
  · exact sumTerms_insertTerm m y₀ y₁ y₂ z L

theorem sumTerms_normalize (y₀ y₁ y₂ z : R) : ∀ L : List Term,
    sumTerms y₀ y₁ y₂ z (normalize L) = sumTerms y₀ y₁ y₂ z L
  | [] => rfl
  | m :: L => by
    show sumTerms y₀ y₁ y₂ z (addTerm m (normalize L)) = _
    rw [sumTerms_addTerm, sumTerms_normalize y₀ y₁ y₂ z L, sumTerms]

/-- The reduction modulo `5` does not change the polynomial in characteristic `5`. -/
theorem evalTerms_normalize (L : List Term) (y₀ y₁ y₂ z : R) :
    evalTerms (normalize L) y₀ y₁ y₂ z = evalTerms L y₀ y₁ y₂ z := by
  rw [evalTerms, evalTerms, sumTerms_normalize]

theorem keysDistinct_iff (L : List Term) : keysDistinct L = true ↔ (L.map Term.key).Nodup := by
  induction L with
  | nil => simp [keysDistinct]
  | cons m L ih =>
    simp only [keysDistinct, Bool.and_eq_true, ih, List.map_cons, List.nodup_cons,
      List.all_eq_true, bne_iff_ne, ne_eq, List.mem_map, not_exists, not_and]
    exact and_congr_left' ⟨fun h x hx he => h x hx he.symm, fun h x hx he => h x hx he.symm⟩

theorem key_of_mem_insertTerm (m : Term) : ∀ (L : List Term), ∀ x ∈ insertTerm m L,
    x.key = m.key ∨ x.key ∈ L.map Term.key
  | [], x, hx => by
    rw [insertTerm, List.mem_singleton] at hx
    exact Or.inl (by rw [hx]; rfl)
  | m' :: L, x, hx => by
    unfold insertTerm at hx
    split_ifs at hx with hk h0
    · exact Or.inr (List.mem_map_of_mem (List.mem_cons_of_mem _ hx))
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (show m'.key ∈ (m' :: L).map Term.key from
          List.mem_map_of_mem List.mem_cons_self)
      · exact Or.inr (List.mem_map_of_mem (List.mem_cons_of_mem _ hx))
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (List.mem_map_of_mem List.mem_cons_self)
      · rcases key_of_mem_insertTerm m L x hx with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem nodup_insertTerm (m : Term) : ∀ L : List Term, (L.map Term.key).Nodup →
    ((insertTerm m L).map Term.key).Nodup
  | [], _ => by simp [insertTerm]
  | m' :: L, h => by
    rw [List.map_cons, List.nodup_cons] at h
    unfold insertTerm
    split_ifs with hk h0
    · exact h.2
    · rw [List.map_cons, List.nodup_cons]
      exact h
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_insertTerm m L h.2⟩
      obtain ⟨x, hx, hxk⟩ := List.mem_map.1 hm
      rcases key_of_mem_insertTerm m L x hx with h' | h'
      · exact hk (hxk ▸ h')
      · exact h.1 (hxk ▸ h')

/-- The keys of a list made by `normalize` are distinct, for each list. -/
theorem keysDistinct_normalize (L : List Term) : keysDistinct (normalize L) = true := by
  rw [keysDistinct_iff]
  induction L with
  | nil => simp [normalize]
  | cons m L ih =>
    show ((addTerm m (normalize L)).map Term.key).Nodup
    unfold addTerm
    split_ifs
    · exact ih
    · exact nodup_insertTerm m _ ih

end Normalize

/-! ### The terms of the strict transforms -/

section Lists

/-- The 5 terms of the germ `W_5` at `ξ_0`. -/
def termsξ₀ : List Term :=
  [⟨5, 1, 5, 4, 2⟩, ⟨6, 27, 0, 5, 1⟩, ⟨9, 1, 10, 8, 1⟩, ⟨10, 2, 10, 8, 1⟩, ⟨10, 3, 11, 7, 1⟩]

/-- The terms of the strict transform of `W_5` in the chart of step (a) at `x_2' = λ`, before the
translation, over `𝔽_5`. -/
def termsNzAt (lam : ℕ) : List Term :=
  normalize (termsξ₀.flatMap (Term.expandA lam))

/-- The terms of the strict transform of `W_5` at the point `x_1' = 0`, `x_2' = λ` after the
translation `z' = Z - y_0 y_1`, over `𝔽_5`. -/
def termsNAt (lam : ℕ) : List Term :=
  normalize (translateList 4 (termsNzAt lam))

/-- The 29 terms of the strict transform in the chart of step (a) at `x_2' = 1`, before the
translation, over `𝔽_5`. -/
def termsNz : List Term :=
  [⟨10, 11, 11, 7, 1⟩, ⟨10, 11, 11, 6, 2⟩, ⟨10, 11, 11, 5, 1⟩, ⟨10, 11, 11, 2, 1⟩,
   ⟨10, 11, 11, 1, 2⟩, ⟨10, 11, 11, 0, 1⟩, ⟨10, 10, 10, 8, 1⟩, ⟨10, 10, 10, 7, 3⟩,
   ⟨10, 10, 10, 6, 3⟩, ⟨10, 10, 10, 5, 1⟩, ⟨10, 10, 10, 3, 1⟩, ⟨10, 10, 10, 2, 3⟩,
   ⟨10, 10, 10, 1, 3⟩, ⟨10, 10, 10, 0, 1⟩, ⟨9, 10, 10, 8, 1⟩, ⟨9, 10, 10, 7, 3⟩,
   ⟨9, 10, 10, 6, 3⟩, ⟨9, 10, 10, 5, 1⟩, ⟨9, 10, 10, 3, 1⟩, ⟨9, 10, 10, 2, 3⟩,
   ⟨9, 10, 10, 1, 3⟩, ⟨9, 10, 10, 0, 1⟩, ⟨6, 26, 0, 5, 1⟩, ⟨6, 26, 0, 0, 1⟩,
   ⟨5, 5, 5, 4, 2⟩, ⟨5, 5, 5, 3, 3⟩, ⟨5, 5, 5, 2, 2⟩, ⟨5, 5, 5, 1, 3⟩, ⟨5, 5, 5, 0, 2⟩]

/-- The 35 terms of the strict transform at `N` over `𝔽_5`. -/
def termsN : List Term :=
  [⟨5, 5, 5, 1, 3⟩, ⟨10, 10, 10, 2, 1⟩, ⟨5, 5, 5, 2, 2⟩, ⟨10, 10, 10, 3, 3⟩,
   ⟨5, 5, 5, 3, 3⟩, ⟨10, 10, 10, 4, 3⟩, ⟨5, 5, 5, 4, 2⟩, ⟨10, 30, 4, 0, 1⟩,
   ⟨9, 29, 3, 0, 1⟩, ⟨8, 28, 2, 0, 1⟩, ⟨7, 27, 1, 0, 1⟩, ⟨6, 26, 0, 0, 1⟩,
   ⟨10, 30, 4, 5, 1⟩, ⟨9, 29, 3, 5, 1⟩, ⟨8, 28, 2, 5, 1⟩, ⟨7, 27, 1, 5, 1⟩,
   ⟨6, 26, 0, 5, 1⟩, ⟨9, 10, 10, 0, 1⟩, ⟨10, 11, 11, 1, 4⟩, ⟨9, 10, 10, 1, 3⟩,
   ⟨10, 11, 11, 2, 3⟩, ⟨9, 10, 10, 2, 3⟩, ⟨10, 11, 11, 3, 4⟩, ⟨9, 10, 10, 3, 1⟩,
   ⟨9, 10, 10, 5, 1⟩, ⟨10, 11, 11, 6, 4⟩, ⟨9, 10, 10, 6, 3⟩, ⟨10, 11, 11, 7, 3⟩,
   ⟨9, 10, 10, 7, 3⟩, ⟨10, 11, 11, 8, 4⟩, ⟨9, 10, 10, 8, 1⟩, ⟨10, 10, 10, 5, 1⟩,
   ⟨10, 10, 10, 6, 3⟩, ⟨10, 10, 10, 7, 3⟩, ⟨10, 10, 10, 8, 1⟩]

theorem termsNzAt_one : termsNzAt 1 = termsNz := by
  decide +kernel

theorem termsNAt_one : termsNAt 1 = termsN := by
  rw [termsNAt, termsNzAt_one]
  decide +kernel

/-- The terms at `N_0`: the step (b) of the terms at `N`. -/
def termsN₀ : List Term := termsN.map Term.divY₀

/-- The terms at `N_1`: the step (c) of the terms at `N_0`. -/
def termsN₁ : List Term := termsN₀.map Term.chartY₀

/-- The terms at `N_2`: the step (d) of the terms at `N_1`. -/
def termsN₂ : List Term := termsN₁.map Term.chartY₂

/-- The terms at `N_3`: the step (e) of the terms at `N_2`. -/
def termsN₃ : List Term := termsN₂.map Term.chartY₀

/-- The terms of the strict transform over `N_3` in the chart of step (a) at `y_2' = λ'`, before
the translation, over `𝔽_5`. -/
def termsN₄z (l : ℕ) : List Term :=
  normalize (termsN₃.flatMap (Term.expandA l))

/-- The terms of the strict transform at `N_4`, after the translation `z' = Z + λ'^2 y_0 y_1`, over
`𝔽_5`. -/
def termsN₄ (l : ℕ) : List Term :=
  normalize (translateList (l ^ 2 % 5) (termsN₄z l))

/-- The terms at `N_5`: the step (b) of the terms at `N_4`. -/
def termsN₅ (l : ℕ) : List Term := (termsN₄ l).map Term.divY₀

/-- The four values of `λ' ∈ 𝔽_5^*`. -/
def lams : Finset ℕ := {1, 2, 3, 4}

theorem mem_lams {l : ℕ} : l ∈ lams ↔ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by
  simp [lams]

theorem wellFormed_termsξ₀ : wellFormed termsξ₀ = true := by decide +kernel

theorem wellFormed_termsNz : wellFormed termsNz = true := by decide +kernel

theorem wellFormed_termsN : wellFormed termsN = true := by decide +kernel

theorem wellFormed_termsN₀ : wellFormed termsN₀ = true := by decide +kernel

theorem wellFormed_termsN₁ : wellFormed termsN₁ = true := by decide +kernel

theorem wellFormed_termsN₂ : wellFormed termsN₂ = true := by decide +kernel

theorem wellFormed_termsN₃ : wellFormed termsN₃ = true := by decide +kernel

/-- The terms with `c = 0`, that is, the terms that stay after the restriction to `y_2 = 0`. -/
def shadowTerms (L : List Term) : List Term :=
  L.filter fun m => m.c == 0

/-- The first half of `wellFormed`: `1 ≤ i ≤ 10` for each term. -/
def iInRange (L : List Term) : Bool :=
  L.all fun m => 1 ≤ m.i && m.i ≤ 10

theorem wellFormed_of_keysDistinct {L : List Term} (h : iInRange L = true)
    (hd : keysDistinct L = true) : wellFormed L = true := by
  rw [show wellFormed L = (iInRange L && keysDistinct L) from rfl, h, hd, Bool.and_self]

theorem keysDistinct_shadowTerms {L : List Term} (hd : keysDistinct L = true) :
    keysDistinct (shadowTerms L) = true := by
  rw [keysDistinct_iff] at hd ⊢
  exact hd.sublist ((List.filter_sublist).map _)

theorem keysDistinct_map_divY₀ {L : List Term} (h : divOK L = true)
    (hd : keysDistinct L = true) : keysDistinct (L.map Term.divY₀) = true := by
  rw [keysDistinct_iff] at hd ⊢
  simp only [divOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : (L.map Term.divY₀).map Term.key =
      (L.map Term.key).map fun k => (k.1, k.2.1 - k.1, k.2.2) := by
    simp only [List.map_map]
    rfl
  rw [he]
  refine hd.map_on fun x hx y hy hxy => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hy
  simp only [Term.key, Prod.mk.injEq] at hxy ⊢
  have := (h m hm).1
  have := (h m' hm').1
  omega

/-- `CheckN₄` with `iInRange` in place of `wellFormed`. The keys of the lists are distinct by
`keysDistinct_normalize`, so the kernel does not compare the keys of the long lists in pairs. -/
abbrev CheckN₄Range (l : ℕ) : Prop :=
  (iInRange (termsN₄z l) = true ∧ phiCheck (termsN₄z l) (1, 1, 1) 2 1 = true ∧
    level (termsN₄z l) 2 1 = [⟨10, 10, 10, 0, 1⟩, ⟨5, 5, 5, 0, (10 - 2 * (l ^ 2 % 5)) % 5⟩]) ∧
  (iInRange (termsN₄ l) = true ∧ divOK (termsN₄ l) = true ∧
    phiCheck (termsN₄ l) (1, 1, 1) 11 5 = true ∧ phiCheck (termsN₄ l) (1, 0, 0) 1 1 = true ∧
    phiCheck (termsN₄ l) (0, 1, 0) 0 1 = true ∧ phiCheck (termsN₄ l) (0, 0, 1) 0 1 = true) ∧
  (iInRange (shadowTerms (termsN₄ l)) = true ∧
    phiCheck (shadowTerms (termsN₄ l)) (1, 1, 1) 11 5 = true) ∧
  (iInRange (termsN₅ l) = true ∧
    phiCheck (termsN₅ l) (1, 1, 1) 6 5 = true ∧ phiCheck (termsN₅ l) (1, 0, 0) 0 1 = true ∧
    phiCheck (termsN₅ l) (0, 1, 0) 0 1 = true ∧ phiCheck (termsN₅ l) (0, 0, 1) 0 1 = true)

/-- The checks on the lists over `N_3` for one value `λ'`, in one statement. The lists at `N_4` are
long (`316` terms before the translation and `631` terms after it), so the kernel computes them once
for each `λ'`. -/
abbrev CheckN₄ (l : ℕ) : Prop :=
  (wellFormed (termsN₄z l) = true ∧ phiCheck (termsN₄z l) (1, 1, 1) 2 1 = true ∧
    level (termsN₄z l) 2 1 = [⟨10, 10, 10, 0, 1⟩, ⟨5, 5, 5, 0, (10 - 2 * (l ^ 2 % 5)) % 5⟩]) ∧
  (wellFormed (termsN₄ l) = true ∧ divOK (termsN₄ l) = true ∧
    phiCheck (termsN₄ l) (1, 1, 1) 11 5 = true ∧ phiCheck (termsN₄ l) (1, 0, 0) 1 1 = true ∧
    phiCheck (termsN₄ l) (0, 1, 0) 0 1 = true ∧ phiCheck (termsN₄ l) (0, 0, 1) 0 1 = true) ∧
  (wellFormed (shadowTerms (termsN₄ l)) = true ∧
    phiCheck (shadowTerms (termsN₄ l)) (1, 1, 1) 11 5 = true) ∧
  (wellFormed (termsN₅ l) = true ∧
    phiCheck (termsN₅ l) (1, 1, 1) 6 5 = true ∧ phiCheck (termsN₅ l) (1, 0, 0) 0 1 = true ∧
    phiCheck (termsN₅ l) (0, 1, 0) 0 1 = true ∧ phiCheck (termsN₅ l) (0, 0, 1) 0 1 = true)

theorem checkN₄_of_range {l : ℕ} (h : CheckN₄Range l) : CheckN₄ l := by
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅, h₆⟩, ⟨h₇, h₈⟩, ⟨h₉, h₁₀⟩⟩ := h
  have hd : keysDistinct (termsN₄ l) = true := keysDistinct_normalize _
  exact ⟨⟨wellFormed_of_keysDistinct h₁ (keysDistinct_normalize _), h₂, h₃⟩,
    ⟨wellFormed_of_keysDistinct h₄ hd, h₅, h₆⟩,
    ⟨wellFormed_of_keysDistinct h₇ (keysDistinct_shadowTerms hd), h₈⟩,
    ⟨wellFormed_of_keysDistinct h₉ (keysDistinct_map_divY₀ h₅ hd), h₁₀⟩⟩

theorem checkN₄_one : CheckN₄ 1 := checkN₄_of_range (by decide +kernel)

theorem checkN₄_two : CheckN₄ 2 := checkN₄_of_range (by decide +kernel)

theorem checkN₄_three : CheckN₄ 3 := checkN₄_of_range (by decide +kernel)

theorem checkN₄_four : CheckN₄ 4 := checkN₄_of_range (by decide +kernel)

theorem checkN₄ {l : ℕ} (hl : l ∈ lams) : CheckN₄ l := by
  rcases mem_lams.mp hl with rfl | rfl | rfl | rfl
  exacts [checkN₄_one, checkN₄_two, checkN₄_three, checkN₄_four]

end Lists

/-! ### The germ and its strict transforms -/

section Germ

variable {R : Type*} [CommRing R]

/-- The polynomial `F = x_0 x_1^5 x_2^4`. -/
def germF (x₀ x₁ x₂ : R) : R :=
  x₀ * x₁ ^ 5 * x₂ ^ 4

/-- The germ `W_5 = (z^5 + F)^2 + x_0 x_1^10 x_2^8 z + x_0^27 x_2^5 z^4 + x_0^3 x_1^11 x_2^7`. -/
def germW₅ (x₀ x₁ x₂ z : R) : R :=
  (z ^ 5 + germF x₀ x₁ x₂) ^ 2 + x₀ * x₁ ^ 10 * x₂ ^ 8 * z + x₀ ^ 27 * x₂ ^ 5 * z ^ 4 +
    x₀ ^ 3 * x₁ ^ 11 * x₂ ^ 7

/-- The strict transform over `ξ_0` in the chart of step (a) at `x_2' = 1`, before the translation.
-/
def germNz (y₀ y₁ y₂ z : R) : R := evalTerms termsNz y₀ y₁ y₂ z

/-- The strict transform at `N`. -/
def germN (y₀ y₁ y₂ Z : R) : R := evalTerms termsN y₀ y₁ y₂ Z

/-- The strict transform at `N_0`. -/
def germN₀ (y₀ y₁ y₂ z : R) : R := evalTerms termsN₀ y₀ y₁ y₂ z

/-- The strict transform at `N_1`. -/
def germN₁ (y₀ y₁ y₂ z : R) : R := evalTerms termsN₁ y₀ y₁ y₂ z

/-- The strict transform at `N_2`. -/
def germN₂ (y₀ y₁ y₂ z : R) : R := evalTerms termsN₂ y₀ y₁ y₂ z

/-- The strict transform at `N_3`. -/
def germN₃ (y₀ y₁ y₂ z : R) : R := evalTerms termsN₃ y₀ y₁ y₂ z

/-- The strict transform over `N_3` in the chart of step (a) at `y_2' = λ'`, before the
translation. -/
def germN₄z (l : ℕ) (y₀ y₁ y₂ z : R) : R := evalTerms (termsN₄z l) y₀ y₁ y₂ z

/-- The strict transform at `N_4` for `λ'`. -/
def germN₄ (l : ℕ) (y₀ y₁ y₂ Z : R) : R := evalTerms (termsN₄ l) y₀ y₁ y₂ Z

/-- The strict transform at `N_5` for `λ'`. -/
def germN₅ (l : ℕ) (y₀ y₁ y₂ z : R) : R := evalTerms (termsN₅ l) y₀ y₁ y₂ z

theorem germW₅_eq_termsξ₀ (x₀ x₁ x₂ z : R) :
    germW₅ x₀ x₁ x₂ z = evalTerms termsξ₀ x₀ x₁ x₂ z := by
  simp only [germW₅, germF, evalTerms, termsξ₀, sumTerms, Term.eval]
  push_cast
  ring

/-- The step (b) from `N` to `N_0`: the strict transform at `N` at `Z = y_0 z` is `y_0^10` times
the strict transform at `N_0`. -/
theorem germN_divisorial (y₀ y₁ y₂ z : R) :
    germN y₀ y₁ y₂ (y₀ * z) = y₀ ^ 10 * germN₀ y₀ y₁ y₂ z :=
  evalTerms_divY₀ (by decide +kernel) y₀ y₁ y₂ z

/-- The step (c) from `N_0` to `N_1`. -/
theorem germN₀_chart (y₀ y₁ y₂ z : R) :
    germN₀ y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) = y₀ ^ 10 * germN₁ y₀ y₁ y₂ z :=
  evalTerms_chartY₀ (by decide +kernel) y₀ y₁ y₂ z

/-- The step (d) from `N_1` to `N_2`. -/
theorem germN₁_chart (y₀ y₁ y₂ z : R) :
    germN₁ (y₂ * y₀) (y₂ * y₁) y₂ (y₂ * z) = y₂ ^ 10 * germN₂ y₀ y₁ y₂ z :=
  evalTerms_chartY₂ (by decide +kernel) y₀ y₁ y₂ z

/-- The step (e) from `N_2` to `N_3`. -/
theorem germN₂_chart (y₀ y₁ y₂ z : R) :
    germN₂ y₀ (y₀ * y₁) (y₀ * y₂) (y₀ * z) = y₀ ^ 10 * germN₃ y₀ y₁ y₂ z :=
  evalTerms_chartY₀ (by decide +kernel) y₀ y₁ y₂ z

/-- The step (b) from `N_4` to `N_5`, for `λ' ∈ {1, 2, 3, 4}`. -/
theorem germN₄_divisorial {l : ℕ} (hl : l ∈ lams) (y₀ y₁ y₂ z : R) :
    germN₄ l y₀ y₁ y₂ (y₀ * z) = y₀ ^ 10 * germN₅ l y₀ y₁ y₂ z :=
  evalTerms_divY₀ (checkN₄ hl).2.1.2.1 y₀ y₁ y₂ z

end Germ

/-! ### The steps (a) in characteristic `5` -/

section CharFive

variable {R : Type*} [CommRing R] [CharP R 5]

/-- The chart of step (a) over `ξ_0` at `x_2' = λ`, before the translation. -/
theorem germW₅_chart_NzAt (lam : ℕ) (y₀ y₁ y₂ z : R) :
    germW₅ y₀ (y₀ * y₁) (y₀ * ((lam : R) + y₂)) (y₀ * z) =
      y₀ ^ 10 * evalTerms (termsNzAt lam) y₀ y₁ y₂ z := by
  rw [germW₅_eq_termsξ₀, evalTerms_expandA (by decide +kernel), termsNzAt, evalTerms_normalize]

/-- The step (a) over `ξ_0` at `x_2' = λ`, with the translation `z' = Z - y_0 y_1`. -/
theorem germW₅_chart_NAt (lam : ℕ) (y₀ y₁ y₂ Z : R) :
    germW₅ y₀ (y₀ * y₁) (y₀ * ((lam : R) + y₂)) (y₀ * (Z - y₀ * y₁)) =
      y₀ ^ 10 * evalTerms (termsNAt lam) y₀ y₁ y₂ Z := by
  have h : Z - y₀ * y₁ = Z + ((4 : ℕ) : R) * y₀ * y₁ := by
    push_cast
    linear_combination (-(y₀ * y₁)) * (five_eq_zero (R := R))
  rw [h, germW₅_chart_NzAt, termsNAt, evalTerms_normalize, evalTerms_translateList]

/-- The chart of step (a) over `ξ_0` at `x_2' = 1`, before the translation. -/
theorem germW₅_chart_Nz (y₀ y₁ y₂ z : R) :
    germW₅ y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * z) = y₀ ^ 10 * germNz y₀ y₁ y₂ z := by
  have h := germW₅_chart_NzAt (R := R) 1 y₀ y₁ y₂ z
  rw [Nat.cast_one, termsNzAt_one] at h
  exact h

/-- The step (a) from `ξ_0` to `N`: the chart of `x_0` at `x_1' = 0`, `x_2' = 1`, and the
translation `z' = Z - y_0 y_1`. -/
theorem germW₅_chart_N (y₀ y₁ y₂ Z : R) :
    germW₅ y₀ (y₀ * y₁) (y₀ * (1 + y₂)) (y₀ * (Z - y₀ * y₁)) = y₀ ^ 10 * germN y₀ y₁ y₂ Z := by
  have h := germW₅_chart_NAt (R := R) 1 y₀ y₁ y₂ Z
  rw [Nat.cast_one, termsNAt_one] at h
  exact h

/-- The chart of step (a) over `N_3` at `y_2' = λ'`, before the translation. -/
theorem germN₃_chart_N₄z (l : ℕ) (y₀ y₁ y₂ z : R) :
    germN₃ y₀ (y₀ * y₁) (y₀ * ((l : R) + y₂)) (y₀ * z) = y₀ ^ 10 * germN₄z l y₀ y₁ y₂ z := by
  rw [germN₃, germN₄z, evalTerms_expandA (by decide +kernel), termsN₄z, evalTerms_normalize]

/-- The step (a) from `N_3` to `N_4`: the chart of `y_0` at `y_1' = 0`, `y_2' = λ'`, and the
translation `z' = Z + λ'^2 y_0 y_1`. -/
theorem germN₃_chart_N₄ (l : ℕ) (y₀ y₁ y₂ Z : R) :
    germN₃ y₀ (y₀ * y₁) (y₀ * ((l : R) + y₂)) (y₀ * (Z + (l : R) ^ 2 * y₀ * y₁)) =
      y₀ ^ 10 * germN₄ l y₀ y₁ y₂ Z := by
  have h : (l : R) ^ 2 = ((l ^ 2 % 5 : ℕ) : R) := by
    rw [natCast_mod_five, Nat.cast_pow]
  rw [h, germN₃_chart_N₄z, germN₄z, germN₄, termsN₄, evalTerms_normalize, evalTerms_translateList]

end CharFive

/-! ### The supports over `ZMod 5` -/

section Support

/-- The polynomials in `y_0, y_1, y_2, z` over `ZMod 5`. The variable `X 3` is `z`. -/
abbrev Poly := MvPolynomial (Fin 4) (ZMod 5)

/-- The polynomial of degree `10` of a list of terms, over `ZMod 5`. -/
noncomputable def toPoly (L : List Term) : Poly :=
  evalTerms L (X 0) (X 1) (X 2) (X 3)

/-- The exponent of the monomial `y_0^a y_1^b y_2^c z^(10 - i)` of a term. -/
noncomputable def Term.exp (m : Term) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 m.a + Finsupp.single 1 m.b + Finsupp.single 2 m.c +
    Finsupp.single 3 (10 - m.i)

/-- The point `(i, (a, b, c))` of a term. -/
noncomputable def Term.pt (m : Term) : Pt (Fin 3) :=
  (m.i, Finsupp.equivFunOnFinite.symm ![m.a, m.b, m.c])

/-- The point `(i, α)` of a monomial `y^α z^(10 - i)`. -/
noncomputable def ptOfExp (β : Fin 4 →₀ ℕ) : Pt (Fin 3) :=
  (10 - β 3, Finsupp.equivFunOnFinite.symm fun l => β l.castSucc)

/-- The support of `f = z^10 + ∑_i a_i z^(10 - i)` in the sense of Section 3.38 of the handbook:
the points `(i, α)` of the monomials `y^α z^(10 - i)` of `f` with `i ≥ 1`. -/
noncomputable def ptsOf (f : Poly) : Finset (Pt (Fin 3)) :=
  (f.support.filter fun β => β 3 < 10).image ptOfExp

/-- The points of the live terms of a list. -/
noncomputable def suppOf (L : List Term) : Finset (Pt (Fin 3)) :=
  ((L.filter Term.live).map Term.pt).toFinset

theorem Term.eval_X (m : Term) :
    m.eval (X 0 : Poly) (X 1) (X 2) (X 3) = monomial m.exp (m.n : ZMod 5) := by
  rw [Term.eval, ← map_natCast (C : ZMod 5 →+* Poly)]
  simp only [X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one, Term.exp]

theorem Term.exp_apply_three (m : Term) : m.exp 3 = 10 - m.i := by
  simp [Term.exp]

theorem Term.key_eq_of_exp_eq {m m' : Term} (hm : m.i ≤ 10) (hm' : m'.i ≤ 10)
    (h : m.exp = m'.exp) : m.key = m'.key := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  have h3 := DFunLike.congr_fun h 3
  simp [Term.exp] at h0 h1 h2 h3
  simp only [Term.key, Prod.mk.injEq]
  omega

theorem support_monomial_add {e : Fin 4 →₀ ℕ} {c : ZMod 5} {p : Poly} (he : e ∉ p.support) :
    (monomial e c + p).support = if c = 0 then p.support else insert e p.support := by
  rw [mem_support_iff, not_not] at he
  ext β
  by_cases hβ : e = β
  · subst hβ
    split_ifs with hc <;> simp [mem_support_iff, coeff_monomial, he, hc]
  · split_ifs <;> simp [mem_support_iff, coeff_monomial, hβ, Ne.symm hβ]

theorem support_sumTerms : ∀ (L : List Term), (∀ m ∈ L, m.i ≤ 10) → keysDistinct L = true →
    (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support =
      ((L.filter Term.live).map Term.exp).toFinset
  | [], _, _ => by simp [sumTerms]
  | m :: L, hi, hd => by
    simp only [keysDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hd
    have ih := support_sumTerms L (fun m' hm' => hi m' (List.mem_cons_of_mem _ hm')) hd.2
    have hm : m.exp ∉ (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support := by
      rw [ih]
      intro h
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
      obtain ⟨m', ⟨hm', -⟩, he⟩ := h
      exact hd.1 m' hm' (Term.key_eq_of_exp_eq (hi m (by simp))
        (hi m' (List.mem_cons_of_mem _ hm')) he.symm)
    rw [sumTerms, Term.eval_X, support_monomial_add hm, ih]
    by_cases hl : m.live = true
    · rw [ite_eq_right ((Term.live_iff m).mp hl), List.filter_cons_of_pos hl, List.map_cons,
        List.toFinset_cons]
    · rw [Term.live_iff, not_not] at hl
      rw [ite_eq_left hl, List.filter_cons_of_neg (by rw [Term.live_iff, not_not]; exact hl)]

/-- The support of the polynomial of a well formed list over `ZMod 5`: the monomial `z^10` and the
monomials of the live terms. -/
theorem support_toPoly {L : List Term} (hL : wellFormed L = true) :
    (toPoly L).support =
      insert (Finsupp.single 3 10) ((L.filter Term.live).map Term.exp).toFinset := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  have hi : ∀ m ∈ L, m.i ≤ 10 := fun m hm => (hL.1 m hm).2
  have hs := support_sumTerms L hi hL.2
  have h10 : Finsupp.single (3 : Fin 4) 10 ∉
      (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support := by
    rw [hs]
    intro h
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
    obtain ⟨m, ⟨hm, -⟩, he⟩ := h
    have := m.exp_apply_three
    rw [he, Finsupp.single_eq_same] at this
    have := (hL.1 m hm).1
    omega
  rw [toPoly, evalTerms, X_pow_eq_monomial, support_monomial_add h10,
    ite_eq_right (by decide : (1 : ZMod 5) ≠ 0), hs]

theorem ptOfExp_exp {m : Term} (hm : m.i ≤ 10) : ptOfExp m.exp = m.pt := by
  refine Prod.ext ?_ ?_
  · simp only [ptOfExp, Term.pt, Term.exp_apply_three]
    omega
  · ext l
    fin_cases l <;> simp [ptOfExp, Term.pt, Term.exp, Finsupp.single_apply]

/-- The support of the polynomial of a well formed list over `ZMod 5` is the set of points of its
live terms. -/
theorem ptsOf_toPoly {L : List Term} (hL : wellFormed L = true) : ptsOf (toPoly L) = suppOf L := by
  rw [ptsOf, support_toPoly hL]
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_insert, List.mem_toFinset,
    List.mem_map, List.mem_filter, suppOf]
  constructor
  · rintro ⟨β, ⟨hβ | ⟨m, hm, rfl⟩, h10⟩, rfl⟩
    · rw [hβ, Finsupp.single_eq_same] at h10
      exact absurd h10 (lt_irrefl 10)
    · exact ⟨m, hm, (ptOfExp_exp (hL.1 m hm.1).2).symm⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m.exp, ⟨Or.inr ⟨m, hm, rfl⟩, ?_⟩, ptOfExp_exp (hL.1 m hm.1).2⟩
    rw [Term.exp_apply_three]
    have := (hL.1 m hm.1).1
    omega

end Support

/-! ### The slopes in a given coordinate -/

section Slopes

theorem slope_pt (w : ℕ × ℕ × ℕ) (m : Term) :
    slope (TwoRises.toW w) m.pt = (m.wdot w : ℝ) / m.i := by
  simp only [slope, wt, Term.pt, Term.wdot]
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_three, TwoRises.toW]

/-- If `phiCheck L w p q` holds, then `φ(w) = p / q` on the support of the live terms of `L`. -/
theorem phi_suppOf {L : List Term} (hL : wellFormed L = true) {w : ℕ × ℕ × ℕ} {p q : ℕ}
    {t : ℝ} (h : phiCheck L w p q = true) (ht : (p : ℝ) / q = t) :
    phi (suppOf L) (TwoRises.toW w) = t := by
  subst ht
  simp only [phiCheck, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨hq, m, hm, hmeq⟩, hall⟩ := h
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  have hpos : ∀ m' ∈ L.filter Term.live, (0 : ℝ) < m'.i := fun m' hm' => by
    have := (hL.1 m' (List.mem_filter.mp hm').1).1
    exact_mod_cast this
  have hmem : m.pt ∈ suppOf L := by
    simp only [suppOf, List.mem_toFinset, List.mem_map]
    exact ⟨m, hm, rfl⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply le_antisymm
  · refine (phi_le hmem _).trans_eq ?_
    rw [slope_pt, div_eq_div_iff (hpos m hm).ne' hqR.ne']
    have : (q : ℝ) * m.wdot w = p * m.i := by exact_mod_cast hmeq
    linarith
  · rw [le_phi_iff ⟨_, hmem⟩]
    intro u hu
    simp only [suppOf, List.mem_toFinset, List.mem_map] at hu
    obtain ⟨m', hm', rfl⟩ := hu
    rw [slope_pt, div_le_div_iff₀ hqR (hpos m' hm')]
    have : (p : ℝ) * m'.i ≤ q * m'.wdot w := by exact_mod_cast hall m' hm'
    linarith

theorem zData_suppOf {L : List Term} (hL : wellFormed L = true) (E : Finset (Fin 3))
    {p q p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {δ μ₀ μ₁ μ₂ : ℝ}
    (h : phiCheck L (1, 1, 1) p q = true) (ht : (p : ℝ) / q = δ)
    (h₀ : phiCheck L (1, 0, 0) p₀ q₀ = true) (ht₀ : (p₀ : ℝ) / q₀ = μ₀)
    (h₁ : phiCheck L (0, 1, 0) p₁ q₁ = true) (ht₁ : (p₁ : ℝ) / q₁ = μ₁)
    (h₂ : phiCheck L (0, 0, 1) p₂ q₂ = true) (ht₂ : (p₂ : ℝ) / q₂ = μ₂) :
    TwoRises.zData (suppOf L) E = ⟨δ, ![μ₀, μ₁, μ₂], E⟩ := by
  simp only [TwoRises.zData, Data.mk.injEq, and_true]
  refine ⟨by rw [← TwoRises.toW_one]; exact phi_suppOf hL h ht, funext fun l => ?_⟩
  fin_cases l
  · exact (congrArg (phi (suppOf L)) TwoRises.toW_e₀).symm.trans (phi_suppOf hL h₀ ht₀)
  · exact (congrArg (phi (suppOf L)) TwoRises.toW_e₁).symm.trans (phi_suppOf hL h₁ ht₁)
  · exact (congrArg (phi (suppOf L)) TwoRises.toW_e₂).symm.trans (phi_suppOf hL h₂ ht₂)

end Slopes

/-! ### Coefficients of the polynomial of a list -/

section Coefficients

theorem coeff_sumTerms : ∀ (L : List Term), (∀ m ∈ L, m.i ≤ 10) → keysDistinct L = true →
    ∀ m ∈ L, (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).coeff m.exp = (m.n : ZMod 5)
  | [], _, _, m, hm => by simp at hm
  | m' :: L, hi, hd, m, hm => by
    simp only [keysDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hd
    have hi' : ∀ m'' ∈ L, m''.i ≤ 10 := fun m'' hm'' => hi m'' (List.mem_cons_of_mem _ hm'')
    rw [sumTerms, Term.eval_X, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
    rcases List.mem_cons.mp hm with he | hmL
    · rw [he]
      have h0 : m'.exp ∉ (sumTerms (X 0 : Poly) (X 1) (X 2) (X 3) L).support := by
        rw [support_sumTerms L hi' hd.2]
        intro h
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at h
        obtain ⟨m'', ⟨hm'', -⟩, he'⟩ := h
        exact hd.1 m'' hm'' (Term.key_eq_of_exp_eq (hi m' (by simp)) (hi' m'' hm'') he'.symm)
      rw [ite_eq_left rfl, notMem_support_iff.mp h0, add_zero]
    · rw [ite_eq_right fun he => hd.1 m hmL
        (Term.key_eq_of_exp_eq (hi m' (by simp)) (hi' m hmL) he), zero_add]
      exact coeff_sumTerms L hi' hd.2 m hmL

/-- The coefficient of the monomial of a term of a well formed list in its polynomial over
`ZMod 5` is the coefficient of the term. -/
theorem coeff_toPoly {L : List Term} (hL : wellFormed L = true) {m : Term} (hm : m ∈ L) :
    (toPoly L).coeff m.exp = (m.n : ZMod 5) := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  rw [toPoly, evalTerms, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, X_pow_eq_monomial,
    coeff_monomial, ite_eq_right, zero_add]
  · exact coeff_sumTerms L (fun m' hm' => (hL.1 m' hm').2) hL.2 m hm
  · intro h
    have h3 := DFunLike.congr_fun h 3
    rw [Finsupp.single_eq_same, Term.exp_apply_three] at h3
    have := (hL.1 m hm).1
    omega

/-- If the key of `m` is not the key of a live term of a well formed list, then the coefficient of
the monomial of `m` in the polynomial of the list over `ZMod 5` is `0`. -/
theorem coeff_toPoly_eq_zero {L : List Term} (hL : wellFormed L = true) {m : Term}
    (hm : 1 ≤ m.i ∧ m.i ≤ 10)
    (h : (L.filter Term.live).all (fun m' => m'.key != m.key) = true) :
    (toPoly L).coeff m.exp = 0 := by
  rw [← notMem_support_iff, support_toPoly hL]
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hL
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
  refine ⟨fun he => ?_, fun m' hm' he => h m' hm' ?_⟩
  · have h3 := DFunLike.congr_fun he 3
    rw [Finsupp.single_eq_same, Term.exp_apply_three] at h3
    omega
  · exact Term.key_eq_of_exp_eq (hL.1 m' (List.mem_filter.mp hm').1).2 hm.2 he

end Coefficients

/-! ### The supports of the strict transforms -/

section Points

/-- The germ `W_5` at `ξ_0` over `ZMod 5`. -/
noncomputable def polyW₅ : Poly := germW₅ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform over `ξ_0` in the chart of step (a), before the translation, over
`ZMod 5`. -/
noncomputable def polyNz : Poly := germNz (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N` over `ZMod 5`. -/
noncomputable def polyN : Poly := germN (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_0` over `ZMod 5`. -/
noncomputable def polyN₀ : Poly := germN₀ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_1` over `ZMod 5`. -/
noncomputable def polyN₁ : Poly := germN₁ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_2` over `ZMod 5`. -/
noncomputable def polyN₂ : Poly := germN₂ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_3` over `ZMod 5`. -/
noncomputable def polyN₃ : Poly := germN₃ (X 0) (X 1) (X 2) (X 3)

/-- The strict transform over `N_3` in the chart of step (a) at `λ'`, before the translation, over
`ZMod 5`. -/
noncomputable def polyN₄z (l : ℕ) : Poly := germN₄z l (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_4` for `λ'` over `ZMod 5`. -/
noncomputable def polyN₄ (l : ℕ) : Poly := germN₄ l (X 0) (X 1) (X 2) (X 3)

/-- The strict transform at `N_5` for `λ'` over `ZMod 5`. -/
noncomputable def polyN₅ (l : ℕ) : Poly := germN₅ l (X 0) (X 1) (X 2) (X 3)

theorem polyW₅_eq : polyW₅ = toPoly termsξ₀ := by
  rw [polyW₅, germW₅_eq_termsξ₀, toPoly]

theorem ptsOf_polyW₅ : ptsOf polyW₅ = suppOf termsξ₀ := by
  rw [polyW₅_eq]
  exact ptsOf_toPoly wellFormed_termsξ₀

theorem ptsOf_polyNz : ptsOf polyNz = suppOf termsNz :=
  ptsOf_toPoly wellFormed_termsNz

theorem ptsOf_polyN : ptsOf polyN = suppOf termsN :=
  ptsOf_toPoly wellFormed_termsN

theorem ptsOf_polyN₀ : ptsOf polyN₀ = suppOf termsN₀ :=
  ptsOf_toPoly wellFormed_termsN₀

theorem ptsOf_polyN₁ : ptsOf polyN₁ = suppOf termsN₁ :=
  ptsOf_toPoly wellFormed_termsN₁

theorem ptsOf_polyN₂ : ptsOf polyN₂ = suppOf termsN₂ :=
  ptsOf_toPoly wellFormed_termsN₂

theorem ptsOf_polyN₃ : ptsOf polyN₃ = suppOf termsN₃ :=
  ptsOf_toPoly wellFormed_termsN₃

theorem ptsOf_polyN₄z {l : ℕ} (hl : l ∈ lams) : ptsOf (polyN₄z l) = suppOf (termsN₄z l) :=
  ptsOf_toPoly (checkN₄ hl).1.1

theorem ptsOf_polyN₄ {l : ℕ} (hl : l ∈ lams) : ptsOf (polyN₄ l) = suppOf (termsN₄ l) :=
  ptsOf_toPoly (checkN₄ hl).2.1.1

theorem ptsOf_polyN₅ {l : ℕ} (hl : l ∈ lams) : ptsOf (polyN₅ l) = suppOf (termsN₅ l) :=
  ptsOf_toPoly (checkN₄ hl).2.2.2.1

end Points

/-! ### The solvable vertices -/

section Vertices

variable {R : Type*} [CommRing R] [CharP R 5]

/-- The slope for `(1, 1, 1)` over `ξ_0` in the chart of step (a), before the translation, is `2`.
-/
theorem phi_Nz : phi (ptsOf polyNz) 1 = 2 := by
  rw [ptsOf_polyNz, ← TwoRises.toW_one]
  exact phi_suppOf wellFormed_termsNz (p := 2) (q := 1) (by decide +kernel) (by norm_num)

/-- The first solvable vertex. The part of level `2` for `(1, 1, 1)` before the translation at `N`
is `z^10 + 2 y_0^5 y_1^5 z^5 + y_0^10 y_1^10 = (z + y_0 y_1)^10` in characteristic `5`. -/
theorem vertex_Nz (y₀ y₁ y₂ z : R) :
    evalTerms (level termsNz 2 1) y₀ y₁ y₂ z = (z + y₀ * y₁) ^ 10 := by
  have := Fact.mk Nat.prime_five
  rw [show level termsNz 2 1 = [⟨10, 10, 10, 0, 1⟩, ⟨5, 5, 5, 0, 2⟩] by decide +kernel,
    show (z + y₀ * y₁) ^ 10 = ((z + y₀ * y₁) ^ 5) ^ 2 by ring, add_pow_char]
  simp only [evalTerms, sumTerms, Term.eval]
  push_cast
  ring

/-- The slope for `(1, 1, 1)` over `N_3` in the chart of step (a), before the translation, is `2`,
for each `λ' ∈ 𝔽_5^*`. -/
theorem phi_N₄z {l : ℕ} (hl : l ∈ lams) : phi (ptsOf (polyN₄z l)) 1 = 2 := by
  rw [ptsOf_polyN₄z hl, ← TwoRises.toW_one]
  exact phi_suppOf (checkN₄ hl).1.1 (p := 2) (q := 1) (checkN₄ hl).1.2.1 (by norm_num)

/-- The second solvable vertex. The part of level `2` for `(1, 1, 1)` before the translation at
`N_4` is `(z - λ'^2 y_0 y_1)^10` in characteristic `5`, for each `λ' ∈ 𝔽_5^*`. -/
theorem vertex_N₄z {l : ℕ} (hl : l ∈ lams) (y₀ y₁ y₂ z : R) :
    evalTerms (level (termsN₄z l) 2 1) y₀ y₁ y₂ z = (z - (l : R) ^ 2 * y₀ * y₁) ^ 10 := by
  have := Fact.mk Nat.prime_five
  rw [(checkN₄ hl).1.2.2, show (z - (l : R) ^ 2 * y₀ * y₁) ^ 10 =
    ((z - (l : R) ^ 2 * y₀ * y₁) ^ 5) ^ 2 by ring, sub_pow_char]
  simp only [evalTerms, sumTerms, Term.eval]
  rcases mem_lams.mp hl with rfl | rfl | rfl | rfl
  · norm_num
    linear_combination (y₀ ^ 5 * y₁ ^ 5 * z ^ 5) * (five_eq_zero (R := R))
  · norm_num
    linear_combination (410 * y₀ ^ 5 * y₁ ^ 5 * z ^ 5 - 209715 * y₀ ^ 10 * y₁ ^ 10) *
      (five_eq_zero (R := R))
  · norm_num
    linear_combination (23620 * y₀ ^ 5 * y₁ ^ 5 * z ^ 5 - 697356880 * y₀ ^ 10 * y₁ ^ 10) *
      (five_eq_zero (R := R))
  · norm_num
    linear_combination (419431 * y₀ ^ 5 * y₁ ^ 5 * z ^ 5 - 219902325555 * y₀ ^ 10 * y₁ ^ 10) *
      (five_eq_zero (R := R))

end Vertices

/-! ### The slope data in the coordinates of the section -/

section Data

open TwoRises (zData)

/-- The slopes at `ξ_0` in the coordinate `z`: `δ = 2` and `μ = (1/9, 0, 7/10)`. -/
theorem zData_ξ₀ : zData (ptsOf polyW₅) {0, 2} = ⟨2, ![1 / 9, 0, 7 / 10], {0, 2}⟩ := by
  rw [ptsOf_polyW₅]
  exact zData_suppOf wellFormed_termsξ₀ _ (p := 2) (q := 1) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 9) (by decide +kernel) (by norm_num)
    (p₁ := 0) (q₁ := 1) (by decide +kernel) (by norm_num)
    (p₂ := 7) (q₂ := 10) (by decide +kernel) (by norm_num)

/-- The slopes at `N` in the coordinate `Z`: `δ = 11/5` and `μ = (1, 0, 0)`. -/
theorem zData_N : zData (ptsOf polyN) {0} = ⟨11 / 5, ![1, 0, 0], {0}⟩ := by
  rw [ptsOf_polyN]
  exact zData_suppOf wellFormed_termsN _ (p := 11) (q := 5) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 0) (q₁ := 1) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_0` in the coordinate `z`: `δ = 6/5` and `μ = 0`. -/
theorem zData_N₀ : zData (ptsOf polyN₀) {0} = ⟨6 / 5, ![0, 0, 0], {0}⟩ := by
  rw [ptsOf_polyN₀]
  exact zData_suppOf wellFormed_termsN₀ _ (p := 6) (q := 5) (by decide +kernel) (by norm_num)
    (p₀ := 0) (q₀ := 1) (by decide +kernel) (by norm_num)
    (p₁ := 0) (q₁ := 1) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_1` in the coordinate `z`: `δ = 4/3` and `μ = (1/5, 0, 0)`. -/
theorem zData_N₁ : zData (ptsOf polyN₁) {0} = ⟨4 / 3, ![1 / 5, 0, 0], {0}⟩ := by
  rw [ptsOf_polyN₁]
  exact zData_suppOf wellFormed_termsN₁ _ (p := 4) (q := 3) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 5) (by decide +kernel) (by norm_num)
    (p₁ := 0) (q₁ := 1) (by decide +kernel) (by norm_num)
    (p₂ := 0) (q₂ := 1) (by decide +kernel) (by norm_num)

/-- The slopes at `N_2` in the coordinate `z`: `δ = 8/5` and `μ = (1/5, 0, 1/3)`. -/
theorem zData_N₂ : zData (ptsOf polyN₂) {0, 2} = ⟨8 / 5, ![1 / 5, 0, 1 / 3], {0, 2}⟩ := by
  rw [ptsOf_polyN₂]
  exact zData_suppOf wellFormed_termsN₂ _ (p := 8) (q := 5) (by decide +kernel) (by norm_num)
    (p₀ := 1) (q₀ := 5) (by decide +kernel) (by norm_num)
    (p₁ := 0) (q₁ := 1) (by decide +kernel) (by norm_num)
    (p₂ := 1) (q₂ := 3) (by decide +kernel) (by norm_num)

/-- The slopes at `N_3` in the coordinate `z`: `δ = 2` and `μ = (3/5, 0, 1/3)`. -/
theorem zData_N₃ : zData (ptsOf polyN₃) {0, 2} = ⟨2, ![3 / 5, 0, 1 / 3], {0, 2}⟩ := by
  rw [ptsOf_polyN₃]
  exact zData_suppOf wellFormed_termsN₃ _ (p := 2) (q := 1) (by decide +kernel) (by norm_num)
    (p₀ := 3) (q₀ := 5) (by decide +kernel) (by norm_num)
    (p₁ := 0) (q₁ := 1) (by decide +kernel) (by norm_num)
    (p₂ := 1) (q₂ := 3) (by decide +kernel) (by norm_num)

/-- The slopes at `N_4` in the coordinate `Z`: `δ = 11/5` and `μ = (1, 0, 0)`, for each
`λ' ∈ 𝔽_5^*`. -/
theorem zData_N₄ {l : ℕ} (hl : l ∈ lams) :
    zData (ptsOf (polyN₄ l)) {0} = ⟨11 / 5, ![1, 0, 0], {0}⟩ := by
  have h := checkN₄ hl
  rw [ptsOf_polyN₄ hl]
  exact zData_suppOf h.2.1.1 _ h.2.1.2.2.1 (by norm_num) h.2.1.2.2.2.1 (by norm_num)
    h.2.1.2.2.2.2.1 (by norm_num) h.2.1.2.2.2.2.2 (by norm_num)

/-- The slopes at `N_5` in the coordinate `z`: `δ = 6/5` and `μ = 0`, for each `λ' ∈ 𝔽_5^*`. -/
theorem zData_N₅ {l : ℕ} (hl : l ∈ lams) :
    zData (ptsOf (polyN₅ l)) {0} = ⟨6 / 5, ![0, 0, 0], {0}⟩ := by
  have h := checkN₄ hl
  rw [ptsOf_polyN₅ hl]
  exact zData_suppOf h.2.2.2.1 _ h.2.2.2.2.1 (by norm_num) h.2.2.2.2.2.1 (by norm_num)
    h.2.2.2.2.2.2.1 (by norm_num) h.2.2.2.2.2.2.2 (by norm_num)

/-- The data at `N_0` are the divisorial step at the index `0` of the data at `N`. -/
theorem zData_N₀_eq_divStep :
    zData (ptsOf polyN₀) {0} = (zData (ptsOf polyN) {0}).divStep 0 := by
  rw [zData_N₀, zData_N]
  simp only [Data.divStep, Data.mk.injEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    and_true]
  refine ⟨by norm_num, funext fun l => ?_⟩
  fin_cases l <;> simp [Function.update]

/-- The data at `N_5` are the divisorial step at the index `0` of the data at `N_4`. -/
theorem zData_N₅_eq_divStep {l : ℕ} (hl : l ∈ lams) :
    zData (ptsOf (polyN₅ l)) {0} = (zData (ptsOf (polyN₄ l)) {0}).divStep 0 := by
  rw [zData_N₅ hl, zData_N₄ hl]
  simp only [Data.divStep, Data.mk.injEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
    and_true]
  refine ⟨by norm_num, funext fun l => ?_⟩
  fin_cases l <;> simp [Function.update]

theorem ω_ξ₀ : (zData (ptsOf polyW₅) {0, 2}).ω = 107 / 90 := by
  rw [zData_ξ₀]
  simp [Data.ω]
  norm_num

theorem ω_N : (zData (ptsOf polyN) {0}).ω = 6 / 5 := by
  rw [zData_N]
  simp [Data.ω]
  norm_num

theorem ω_N₀ : (zData (ptsOf polyN₀) {0}).ω = 6 / 5 := by
  rw [zData_N₀]
  simp [Data.ω]

theorem ω_N₁ : (zData (ptsOf polyN₁) {0}).ω = 17 / 15 := by
  rw [zData_N₁]
  simp [Data.ω]
  norm_num

theorem ω_N₂ : (zData (ptsOf polyN₂) {0, 2}).ω = 16 / 15 := by
  rw [zData_N₂]
  simp [Data.ω]
  norm_num

theorem ω_N₃ : (zData (ptsOf polyN₃) {0, 2}).ω = 16 / 15 := by
  rw [zData_N₃]
  simp [Data.ω]
  norm_num

theorem ω_N₄ {l : ℕ} (hl : l ∈ lams) : (zData (ptsOf (polyN₄ l)) {0}).ω = 6 / 5 := by
  rw [zData_N₄ hl]
  simp [Data.ω]
  norm_num

theorem ω_N₅ {l : ℕ} (hl : l ∈ lams) : (zData (ptsOf (polyN₅ l)) {0}).ω = 6 / 5 := by
  rw [zData_N₅ hl]
  simp [Data.ω]

/-- The slope data of the sequence `ξ_0, N, N_0, N_1, N_2, N_3, N_4, N_5` of Section 3.61 for
`λ'`, each in the coordinate of the section. The value after `N_5` is not used. -/
noncomputable def branchData (l : ℕ) : ℕ → Data (Fin 3)
  | 0 => zData (ptsOf polyW₅) {0, 2}
  | 1 => zData (ptsOf polyN) {0}
  | 2 => zData (ptsOf polyN₀) {0}
  | 3 => zData (ptsOf polyN₁) {0}
  | 4 => zData (ptsOf polyN₂) {0, 2}
  | 5 => zData (ptsOf polyN₃) {0, 2}
  | 6 => zData (ptsOf (polyN₄ l)) {0}
  | _ => zData (ptsOf (polyN₅ l)) {0}

/-- The rise `ω(ξ_0) = 107/90 < 6/5 = ω(N)` in the coordinates of the section. -/
theorem rise_ξ₀_N : (zData (ptsOf polyW₅) {0, 2}).ω < (zData (ptsOf polyN) {0}).ω := by
  rw [ω_ξ₀, ω_N]
  norm_num

/-- The rise `ω(N_3) = 16/15 < 6/5 = ω(N_4)` in the coordinates of the section, for each
`λ' ∈ 𝔽_5^*`. -/
theorem rise_N₃_N₄ {l : ℕ} (hl : l ∈ lams) :
    (zData (ptsOf polyN₃) {0, 2}).ω < (zData (ptsOf (polyN₄ l)) {0}).ω := by
  rw [ω_N₃, ω_N₄ hl]
  norm_num

/-- The values of `ω` on the sequence, in the coordinates of the section:
`107/90, 6/5, 6/5, 17/15, 16/15, 16/15, 6/5, 6/5`. The steps `ξ_0 → N` and `N_3 → N_4` are rises,
and the other five steps are not rises, for each `λ' ∈ 𝔽_5^*`. -/
theorem branchData_two_rises {l : ℕ} (hl : l ∈ lams) :
    IsRise (branchData l) 0 ∧ ¬ IsRise (branchData l) 1 ∧ ¬ IsRise (branchData l) 2 ∧
      ¬ IsRise (branchData l) 3 ∧ ¬ IsRise (branchData l) 4 ∧ IsRise (branchData l) 5 ∧
      ¬ IsRise (branchData l) 6 := by
  simp only [IsRise, branchData, ω_ξ₀, ω_N, ω_N₀, ω_N₁, ω_N₂, ω_N₃, ω_N₄ hl, ω_N₅ hl]
  norm_num

end Data

/-! ### The shadow and the rise -/

section Shadow

open TwoRises (zData)

theorem sumTerms_shadow {R : Type*} [CommRing R] (y₀ y₁ y₂ z : R) :
    ∀ L : List Term, sumTerms y₀ y₁ 0 z L = sumTerms y₀ y₁ y₂ z (shadowTerms L)
  | [] => rfl
  | m :: L => by
    have ih := sumTerms_shadow y₀ y₁ y₂ z L
    unfold shadowTerms at ih ⊢
    by_cases h : m.c = 0
    · rw [List.filter_cons_of_pos (by simp [h])]
      simp only [sumTerms, ih, Term.eval, h, pow_zero, mul_one]
    · rw [List.filter_cons_of_neg (by simp [h])]
      simp only [sumTerms, ih, Term.eval, zero_pow h, mul_zero, zero_mul, zero_add]

/-- The restriction of the polynomial of a list to `y_2 = 0` is the polynomial of its terms with
`c = 0`. -/
theorem evalTerms_shadow {R : Type*} [CommRing R] (L : List Term) (y₀ y₁ y₂ z : R) :
    evalTerms L y₀ y₁ 0 z = evalTerms (shadowTerms L) y₀ y₁ y₂ z := by
  unfold evalTerms
  rw [sumTerms_shadow y₀ y₁ y₂ z]

/-- The shadow of the strict transform at `N`: its restriction to `y_2 = 0`, over `ZMod 5`. -/
noncomputable def shadowN : Poly := germN (X 0) (X 1) 0 (X 3)

/-- The shadow of the strict transform at `N_4`: its restriction to `y_2 = 0`, over `ZMod 5`. -/
noncomputable def shadowN₄ (l : ℕ) : Poly := germN₄ l (X 0) (X 1) 0 (X 3)

theorem shadowN_eq : shadowN = toPoly (shadowTerms termsN) :=
  evalTerms_shadow termsN (X 0) (X 1) (X 2) (X 3)

theorem shadowN₄_eq (l : ℕ) : shadowN₄ l = toPoly (shadowTerms (termsN₄ l)) :=
  evalTerms_shadow (termsN₄ l) (X 0) (X 1) (X 2) (X 3)

theorem wellFormed_shadowN : wellFormed (shadowTerms termsN) = true := by
  decide +kernel

/-- The slope of the shadow at `N` for `(1, 1, 1)` in the coordinate `Z`: `σ_z(N) = 20/9`. -/
theorem sigma_N : phi (ptsOf shadowN) 1 = 20 / 9 := by
  rw [shadowN_eq, ptsOf_toPoly wellFormed_shadowN, ← TwoRises.toW_one]
  exact phi_suppOf wellFormed_shadowN (p := 20) (q := 9) (by decide +kernel) (by norm_num)

/-- The slope of the shadow at `N_4` for `(1, 1, 1)` in the coordinate `Z`: `σ_z(N_4) = 11/5`, for
each `λ' ∈ 𝔽_5^*`. -/
theorem sigma_N₄ {l : ℕ} (hl : l ∈ lams) : phi (ptsOf (shadowN₄ l)) 1 = 11 / 5 := by
  have h := checkN₄ hl
  rw [shadowN₄_eq, ptsOf_toPoly h.2.2.1.1, ← TwoRises.toW_one]
  exact phi_suppOf h.2.2.1.1 h.2.2.1.2 (by norm_num)

/-- The value `τ = 107/90 + 1 = 197/90` of the step `ξ_0 → N`. -/
theorem tau_ξ₀_N :
    GermVRises.tau (zData (ptsOf polyW₅) {0, 2}) (zData (ptsOf polyN) {0}) = 197 / 90 := by
  rw [GermVRises.tau, ω_ξ₀, zData_N]
  norm_num

/-- The value `τ = 6/5 + 1/5 = 7/5` of the step `N_0 → N_1`. -/
theorem tau_N₀_N₁ :
    GermVRises.tau (zData (ptsOf polyN₀) {0}) (zData (ptsOf polyN₁) {0}) = 7 / 5 := by
  rw [GermVRises.tau, ω_N₀, zData_N₁]
  norm_num

/-- The value `τ = 17/15 + 1/5 + 1/3 = 5/3` of the step `N_1 → N_2`. -/
theorem tau_N₁_N₂ :
    GermVRises.tau (zData (ptsOf polyN₁) {0}) (zData (ptsOf polyN₂) {0, 2}) = 5 / 3 := by
  rw [GermVRises.tau, ω_N₁, zData_N₂]
  simp
  norm_num

/-- The value `τ = 16/15 + 3/5 + 1/3 = 2` of the step `N_2 → N_3`. It is equal to `δ(N_3)`, so
the step is not a rise, with the margin `0`. -/
theorem tau_N₂_N₃ :
    GermVRises.tau (zData (ptsOf polyN₂) {0, 2}) (zData (ptsOf polyN₃) {0, 2}) = 2 ∧
      (zData (ptsOf polyN₃) {0, 2}).δ = 2 := by
  rw [GermVRises.tau, ω_N₂, zData_N₃]
  simp
  norm_num

/-- The value `τ = 16/15 + 1 = 31/15` of the step `N_3 → N_4`. -/
theorem tau_N₃_N₄ {l : ℕ} (hl : l ∈ lams) :
    GermVRises.tau (zData (ptsOf polyN₃) {0, 2}) (zData (ptsOf (polyN₄ l)) {0}) = 31 / 15 := by
  rw [GermVRises.tau, ω_N₃, zData_N₄ hl]
  norm_num

/-- The first rise: `δ(N) - τ = 11/5 - 197/90 = 1/90`. -/
theorem rise_ξ₀_N_eq :
    (zData (ptsOf polyN) {0}).δ -
      GermVRises.tau (zData (ptsOf polyW₅) {0, 2}) (zData (ptsOf polyN) {0}) = 1 / 90 := by
  rw [tau_ξ₀_N, zData_N]
  norm_num

/-- The second rise: `δ(N_4) - τ = 11/5 - 31/15 = 2/15`, for each `λ' ∈ 𝔽_5^*`. -/
theorem rise_N₃_N₄_eq {l : ℕ} (hl : l ∈ lams) :
    (zData (ptsOf (polyN₄ l)) {0}).δ -
      GermVRises.tau (zData (ptsOf polyN₃) {0, 2}) (zData (ptsOf (polyN₄ l)) {0}) = 2 / 15 := by
  rw [tau_N₃_N₄ hl, zData_N₄ hl]
  norm_num

end Shadow

/-! ### The breaker -/

section Breaker

/-- The slope at `N_2` for the weight `(0, 1, 1)` in the coordinate `z`: `δ(1_12) = 6/5`. -/
theorem delta₁₂_N₂ : phi (ptsOf polyN₂) (TwoRises.toW (0, 1, 1)) = 6 / 5 := by
  rw [ptsOf_polyN₂]
  exact phi_suppOf wellFormed_termsN₂ (p := 6) (q := 5) (by decide +kernel) (by norm_num)

/-- The slope at `N_3` for the weight `(0, 1, 1)` in the coordinate `z`: `δ(1_12) = 6/5`. -/
theorem delta₁₂_N₃ : phi (ptsOf polyN₃) (TwoRises.toW (0, 1, 1)) = 6 / 5 := by
  rw [ptsOf_polyN₃]
  exact phi_suppOf wellFormed_termsN₃ (p := 6) (q := 5) (by decide +kernel) (by norm_num)

/-- The coefficient of the breaker `y_0^30 y_1^4` in `a_10` at `N` is `1`. -/
theorem coeff_N_breaker : polyN.coeff (⟨10, 30, 4, 0, 1⟩ : Term).exp = 1 := by
  rw [show polyN = toPoly termsN from rfl,
    coeff_toPoly (m := ⟨10, 30, 4, 0, 1⟩) wellFormed_termsN (by decide +kernel)]
  simp

/-- The coefficient of the breaker `y_0^14 y_1^4 y_2^8` in `a_10` at `N_2` is `1`. -/
theorem coeff_N₂_breaker : polyN₂.coeff (⟨10, 14, 4, 8, 1⟩ : Term).exp = 1 := by
  rw [show polyN₂ = toPoly termsN₂ from rfl,
    coeff_toPoly (m := ⟨10, 14, 4, 8, 1⟩) wellFormed_termsN₂ (by decide +kernel)]
  simp

/-- The coefficient of the breaker `y_0^16 y_1^4 y_2^8` in `a_10` at `N_3` is `1`. -/
theorem coeff_N₃_breaker : polyN₃.coeff (⟨10, 16, 4, 8, 1⟩ : Term).exp = 1 := by
  rw [show polyN₃ = toPoly termsN₃ from rfl,
    coeff_toPoly (m := ⟨10, 16, 4, 8, 1⟩) wellFormed_termsN₃ (by decide +kernel)]
  simp

end Breaker

/-! ### The cancellation (Proposition 3.61.4) -/

section Cancellation

/-- The translation `Z ↦ Z + c` of a monic polynomial of degree `10` with `a_1 = ... = a_4 = 0` in
characteristic `5`: `a_5` becomes `a_5 + 2 c^5`, `a_6` does not change, and the formulas for
`a_7, ..., a_10` are the formulas of the Setting of Section 3.61. -/
theorem decic_translate {R : Type*} [CommRing R] [CharP R 5] (a₅ a₆ a₇ a₈ a₉ a₁₀ c Z : R) :
    (Z + c) ^ 10 + a₅ * (Z + c) ^ 5 + a₆ * (Z + c) ^ 4 + a₇ * (Z + c) ^ 3 + a₈ * (Z + c) ^ 2 +
        a₉ * (Z + c) + a₁₀ =
      Z ^ 10 + (a₅ + 2 * c ^ 5) * Z ^ 5 + a₆ * Z ^ 4 + (a₇ + 4 * a₆ * c) * Z ^ 3 +
        (a₈ + 3 * a₇ * c + a₆ * c ^ 2) * Z ^ 2 +
        (a₉ + 2 * a₈ * c + 3 * a₇ * c ^ 2 + 4 * a₆ * c ^ 3) * Z +
        (a₁₀ + a₉ * c + a₈ * c ^ 2 + a₇ * c ^ 3 + a₆ * c ^ 4 + a₅ * c ^ 5 + c ^ 10) := by
  have := Fact.mk Nat.prime_five
  rw [show (Z + c) ^ 10 = ((Z + c) ^ 5) ^ 2 by ring, add_pow_char]
  linear_combination (a₆ * c ^ 2 * Z ^ 2) * (five_eq_zero (R := R))

/-- Proposition 3.61.4 (1), the algebra: in a field of characteristic `5`, with `λ ≠ 0` and
`s^5 = -λ^4`, the coefficient `γ = λ^7 (1 + λ s)` is `0` if and only if `λ^9 = 1`. -/
theorem gamma_eq_zero_iff {K : Type*} [Field K] [CharP K 5] {lam s : K} (hlam : lam ≠ 0)
    (hs : s ^ 5 = -lam ^ 4) : lam ^ 7 * (1 + lam * s) = 0 ↔ lam ^ 9 = 1 := by
  have := Fact.mk Nat.prime_five
  have key : (1 + lam * s) ^ 5 = 1 - lam ^ 9 := by
    rw [add_pow_char, one_pow, mul_pow, hs]
    ring
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 7 hlam), ← pow_eq_zero_iff (n := 5) (by norm_num),
    key, sub_eq_zero, eq_comm]

/-- Proposition 3.61.4 (3): over `𝔽_5`, `λ^9 = 1` only for `λ = 1`. -/
theorem pow_nine_eq_one_iff (lam : ZMod 5) : lam ^ 9 = 1 ↔ lam = 1 := by
  revert lam
  decide

/-- The polynomial at the point `x_1' = 0`, `x_2' = λ` after the translation `z' = Z - y_0 y_1`,
over `ZMod 5`. -/
noncomputable def polyNAt (lam : ℕ) : Poly := toPoly (termsNAt lam)

/-- The coefficient `γ` of `y_0^11 y_1^11` in `a_10` at the point `x_2' = λ`, for the four points
of `𝔽_5^*`: it is `λ^7 (1 + λ s)` with `s = -1`. -/
theorem coeff_NAt_γ {lam : ℕ} (hl : lam ∈ lams) :
    (polyNAt lam).coeff (⟨10, 11, 11, 0, 0⟩ : Term).exp =
      (lam : ZMod 5) ^ 7 * (1 + (lam : ZMod 5) * (-1)) := by
  rcases mem_lams.mp hl with rfl | rfl | rfl | rfl
  · rw [polyNAt, termsNAt_one, coeff_toPoly_eq_zero wellFormed_termsN (by decide)
      (by decide +kernel)]
    decide
  · rw [polyNAt, show (⟨10, 11, 11, 0, 0⟩ : Term).exp = (⟨10, 11, 11, 0, 2⟩ : Term).exp from rfl,
      coeff_toPoly (L := termsNAt 2) (m := ⟨10, 11, 11, 0, 2⟩) (by decide +kernel)
        (by decide +kernel)]
    decide
  · rw [polyNAt, show (⟨10, 11, 11, 0, 0⟩ : Term).exp = (⟨10, 11, 11, 0, 1⟩ : Term).exp from rfl,
      coeff_toPoly (L := termsNAt 3) (m := ⟨10, 11, 11, 0, 1⟩) (by decide +kernel)
        (by decide +kernel)]
    decide
  · rw [polyNAt, show (⟨10, 11, 11, 0, 0⟩ : Term).exp = (⟨10, 11, 11, 0, 3⟩ : Term).exp from rfl,
      coeff_toPoly (L := termsNAt 4) (m := ⟨10, 11, 11, 0, 3⟩) (by decide +kernel)
        (by decide +kernel)]
    decide

/-- Over `𝔽_5`, the coefficient `γ` at the point `x_2' = λ` is `0` only for `λ = 1`. So the
cancellation of `y_0^11 y_1^11` happens only at the point `N`. -/
theorem coeff_NAt_γ_eq_zero_iff {lam : ℕ} (hl : lam ∈ lams) :
    (polyNAt lam).coeff (⟨10, 11, 11, 0, 0⟩ : Term).exp = 0 ↔ lam = 1 := by
  rw [coeff_NAt_γ hl]
  rcases mem_lams.mp hl with rfl | rfl | rfl | rfl <;> decide

end Cancellation

/-! ### The `F`-return (Proposition 3.61.3) -/

section FReturn

/-- Proposition 3.61.3. For a prime `p`, in characteristic `p`, the five steps (a) to (e) with
the translation `s^p = -c λ^(p-1)` map `z^p + c x_0 x_1^p x_2^(p-1)` to `(u_0^8 u_2^4)^p` times
`w^p + c u_1^p ∑_(r=1)^(p-1) binom(p-1, r) λ^(p-1-r) (u_0^3 u_2^2)^r`. The composite of the steps
is `x_0 = u_0^2 u_2`, `x_1 = u_0^6 u_1 u_2^3`, `x_2 = u_0^2 u_2 (λ + u_0^3 u_2^2)` and
`z = u_0^8 u_2^4 (w + s u_1)`. -/
theorem fReturn {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    (c lam s u₀ u₁ u₂ w : R) (hs : s ^ p = -(c * lam ^ (p - 1))) :
    (u₀ ^ 8 * u₂ ^ 4 * (w + s * u₁)) ^ p +
        c * (u₀ ^ 2 * u₂) * (u₀ ^ 6 * u₁ * u₂ ^ 3) ^ p *
          (u₀ ^ 2 * u₂ * (lam + u₀ ^ 3 * u₂ ^ 2)) ^ (p - 1) =
      (u₀ ^ 8 * u₂ ^ 4) ^ p * (w ^ p + c * u₁ ^ p *
        ∑ r ∈ Finset.Ico 1 p, (u₀ ^ 3 * u₂ ^ 2) ^ r * lam ^ (p - 1 - r) * ((p - 1).choose r : R)) := by
  have hsum : (lam + u₀ ^ 3 * u₂ ^ 2) ^ (p - 1) = lam ^ (p - 1) +
      ∑ r ∈ Finset.Ico 1 p, (u₀ ^ 3 * u₂ ^ 2) ^ r * lam ^ (p - 1 - r) * ((p - 1).choose r : R) := by
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
    rw [add_comm lam, add_pow, Finset.range_eq_Ico, hp1,
      Finset.sum_eq_sum_Ico_succ_bot hp.out.pos]
    simp
  rw [mul_pow (u₀ ^ 8 * u₂ ^ 4), add_pow_char, mul_pow s, hs, mul_pow (u₀ ^ 2 * u₂), hsum]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_lt.le).symm⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- The weight of the piece `r` of Proposition 3.61.3 for the weight `(1, 1, 1)` is
`3r + p + 2r`, over `i = p`. It is divisible by `p` for some `1 ≤ r ≤ p - 1` if and only if
`p = 5`. -/
theorem fReturn_slope_int_iff {p : ℕ} (hp : p.Prime) :
    (∃ r, 1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ 3 * r + p + 2 * r) ↔ p = 5 := by
  constructor
  · rintro ⟨r, hr1, hr2, hd⟩
    rw [show 3 * r + p + 2 * r = 5 * r + p by ring, Nat.dvd_add_self_right] at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · rintro rfl
    exact ⟨1, le_refl 1, by norm_num, by norm_num⟩

/-- The terms of `a_5` at `N_3`: `3 F' + 2 (6, 5, 4) + 3 (9, 5, 6) + 2 (12, 5, 8)` with
`F' = y_0^3 y_1^5 y_2^2`. They are the pieces `r = 0, ..., 3` of the `F`-return for `p = 5`. -/
theorem a₅_N₃ :
    termsN₃.filter (fun m => m.i == 5) =
      [⟨5, 3, 5, 2, 3⟩, ⟨5, 6, 5, 4, 2⟩, ⟨5, 9, 5, 6, 3⟩, ⟨5, 12, 5, 8, 2⟩] := by
  decide +kernel

end FReturn

/-! ### The exponent maps (Lemma 3.61.2) -/

section Exponents

/-- Lemma 3.61.2, the composite of the steps (b) to (e) on a term of `b_i` at `N` with the exponent
`f`: the exponent at `N_3` is `(2|f| + 2 f_1 + f_2 - 6i, f_1, |f| + f_1 + f_2 - 3i)`. -/
theorem Term.exp_N₃ (m : Term) (h₀ : m.i ≤ m.a) (h₁ : 2 * m.i ≤ m.a + m.b + m.c)
    (h₂ : 6 * m.i ≤ 2 * (m.a + m.b + m.c) + 2 * m.b + m.c) :
    m.divY₀.chartY₀.chartY₂.chartY₀ =
      ⟨m.i, 2 * (m.a + m.b + m.c) + 2 * m.b + m.c - 6 * m.i, m.b,
        (m.a + m.b + m.c) + m.b + m.c - 3 * m.i, m.n⟩ := by
  obtain ⟨i, a, b, c, n⟩ := m
  simp only [Term.divY₀, Term.chartY₀, Term.chartY₂] at *
  congr 1 <;> omega

/-- For a fixed `i`, the composite of Lemma 3.61.2 is injective on the exponents. -/
theorem Term.exp_N₃_injective {m m' : Term} (hi : m.i = m'.i) (h₀ : m.i ≤ m.a)
    (h₁ : 2 * m.i ≤ m.a + m.b + m.c) (h₂ : 6 * m.i ≤ 2 * (m.a + m.b + m.c) + 2 * m.b + m.c)
    (h₀' : m'.i ≤ m'.a) (h₁' : 2 * m'.i ≤ m'.a + m'.b + m'.c)
    (h₂' : 6 * m'.i ≤ 2 * (m'.a + m'.b + m'.c) + 2 * m'.b + m'.c)
    (h : m.divY₀.chartY₀.chartY₂.chartY₀.key = m'.divY₀.chartY₀.chartY₂.chartY₀.key) :
    m.key = m'.key := by
  rw [Term.exp_N₃ m h₀ h₁ h₂, Term.exp_N₃ m' h₀' h₁' h₂'] at h
  simp only [Term.key, Prod.mk.injEq] at h ⊢
  omega

/-- The sum of the entries of the exponent at `N_3` of Lemma 3.61.2 is `3|f| + 4 f_1 + 2 f_2 - 9i`.
-/
theorem Term.exp_N₃_sum (m : Term) (h₀ : m.i ≤ m.a) (h₁ : 2 * m.i ≤ m.a + m.b + m.c)
    (h₂ : 6 * m.i ≤ 2 * (m.a + m.b + m.c) + 2 * m.b + m.c) :
    (m.divY₀.chartY₀.chartY₂.chartY₀).wdot (1, 1, 1) + 9 * m.i =
      3 * (m.a + m.b + m.c) + 4 * m.b + 2 * m.c := by
  rw [Term.exp_N₃ m h₀ h₁ h₂]
  simp only [Term.wdot]
  omega

end Exponents

/-! ### The link to `δ` under preparedness -/

section Prepared

open TwoRises (zData dataWeights dataOf_eq_zData)

/-- The first rise of Section 3.61, for the slope data `dataOf` of the handbook, under the
hypothesis that the coordinates of the section at `ξ_0` and at `N` are prepared for `(1, 1, 1)` and
the `e_l`. The preparedness is not proved here. -/
theorem rise_ξ₀_of_isPrepared {Γ Γ' : Type*} {supp : Γ → Finset (Pt (Fin 3))}
    {supp' : Γ' → Finset (Pt (Fin 3))} {z : Γ} {z' : Γ'} (h : IsPrepared supp dataWeights z)
    (h' : IsPrepared supp' dataWeights z') (hz : supp z = ptsOf polyW₅)
    (hz' : supp' z' = ptsOf polyN) : (dataOf supp {0, 2}).ω < (dataOf supp' {0}).ω := by
  rw [dataOf_eq_zData h, dataOf_eq_zData h', hz, hz']
  exact rise_ξ₀_N

/-- The second rise of Section 3.61, for the slope data `dataOf` of the handbook, under the
hypothesis that the coordinates of the section at `N_3` and at `N_4` are prepared. The preparedness
is not proved here. -/
theorem rise_N₃_of_isPrepared {l : ℕ} (hl : l ∈ lams) {Γ Γ' : Type*}
    {supp : Γ → Finset (Pt (Fin 3))} {supp' : Γ' → Finset (Pt (Fin 3))} {z : Γ} {z' : Γ'}
    (h : IsPrepared supp dataWeights z) (h' : IsPrepared supp' dataWeights z')
    (hz : supp z = ptsOf polyN₃) (hz' : supp' z' = ptsOf (polyN₄ l)) :
    (dataOf supp {0, 2}).ω < (dataOf supp' {0}).ω := by
  rw [dataOf_eq_zData h, dataOf_eq_zData h', hz, hz']
  exact rise_N₃_N₄ hl

end Prepared

end Singularity.GermW5Rises
