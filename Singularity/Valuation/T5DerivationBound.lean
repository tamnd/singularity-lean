/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerBasis
import Singularity.Valuation.DerivationDistance

/-!
# The derivation test on an Artin-Schreier defect step

This file is a step to Target T5 of the milestone S13 (issue #678), Part T5-R. It proves, in an abstract form, the parts of the derivation test on the gap steps of Part T5-R that are algebra or order arithmetic. These are the results of the handbook, Volume 9, Chapter 9, on the best constant of a derivation along an Artin-Schreier step, on the jump of this constant, on the Frobenius levels of a gap-step base, and on the exact form of the test through Hasse derivatives. The section of the handbook that holds them has no fixed number yet, so this docstring describes the mathematics.

The valuations of the field results are multiplicative, as in the other files of the repository: `v : Valuation K Γ₀`. In additive notation `ν = -log v`, a bound `v (D y) ≤ B * v y` is the bound `ν(D y) ≥ ν(y) - C` with `B = exp C`. The order results are about real numbers in additive notation. They take the field facts as hypotheses.

1. **The constant of `L(θ)` is the larger of two constants.** Let `K/L` have a power basis with the generator `θ`, of dimension `n`, and let each polynomial over `L` of degree less than `n` split over `L`. Let `D` be a derivation of `K`. Then a constant `B` is valid for `D` on all of `K` if and only if it is valid on `L` and on the family `θ - c`, `c ∈ L` (`forall_valuation_derivation_le_iff`). The proof writes `y = λ ∏ (θ - r_i)` and uses the logarithmic derivative of a product (`valuation_derivation_multiset_prod_le`). In additive notation this is `C_D(L(θ)) = max(C_D(L), T)` with `T = sup_c (ν(θ - c) - ν(D(θ - c)))`. Also `D(a - c ^ p + c) = -D(θ - c)` for `θ ^ p - θ = a` (`derivation_sub_pow_add_eq`).
2. **A jump bounds the dependence.** Let `d = dist(θ, L)`, and let `C₀ ≤ C₁` be the best constants on `L` and `L(θ)`. Take the conclusion of the derivation test for dependence as a hypothesis: if `ν(D(θ - c)) < ν(θ - c) - C₀`, then `p d ≤ ν(D(θ - c)) + C₀`. Then `C₁ - C₀ ≤ (p - 1) |d|` (`sub_le_mul_abs`). So a jump `C₀ < C₁` forces `d ≠ 0` (`ne_zero_of_lt`), and an independent step (`d = 0`) has no jump (`le_of_eq_zero`). The proof gives the bound `ν(θ - c) - ν(D(θ - c)) ≤ C₀ + (p - 1)|d|` for each `c`, so no limit is necessary. The multiplicative form on the field is `forall_valuation_derivation_le_of_jump`: with a value `δ` below each `v(θ - c)`, the constant `max(B₀, B₀ δ ^ (p - 1))` is valid on `K`. The sharper form of the referee (the distance over the field `L_X = L(x ^ (1 / p ^ ∞))`) is `sub_le_mul_abs_of_le_of_eq`.
3. **A rise along a chain forces a dependent step.** Along a chain `L_0 ⊂ L_1 ⊂ ... ⊂ L_n` the step bounds add up: `C(L_n) - C(L_0) ≤ (p - 1) Σ |d_i|` (`sub_le_mul_sum_abs`). If `C(L_0) < C(L_n)`, some step has `d_i ≠ 0` (`exists_ne_zero_of_lt`). For a named predicate `IsDependent` of the steps, with the hypothesis that a step that is not dependent does not raise the constant, `exists_isDependent_of_lt` gives a dependent step, and `exists_isDependent_of_rise` adds the monotonicity of the constants: a field `L ⊆ L_n` with `C(L) > C(L_0)` gives a dependent step.
4. **The type of a gap step is a function of its base.** Let `D_l = δ + p ^ (-l) d` for all large `l`. Then `d` is the limit of `p ^ l (D_l - δ)` (`tendsto_pow_mul_sub`, `levelLimit_eq`), so it depends on the sequence `D_l` only (`eq_of_eventually_eq`). If `D_l ≤ D'_l` for each `l`, then `d ≤ d'` (`le_of_forall_le`). With `d' ≤ 0`, `d = 0` forces `d' = 0` and `d' < 0` forces `d < 0` (`eq_zero_and_neg_of_le`).
5. **The last step of the Taylor form of the test.** For finitely many affine functions `γ ↦ a_j + s_j γ` with distinct slopes, there is an index `j₀` that gives the minimum at `μ` and is the only index that gives the minimum for each `γ < μ` near `μ` (`exists_eventually_unique_min`). So the minimum tends to its value at `μ` (`tendsto_inf'`). For the slopes `j ∈ ℕ` this gives `Λ₂ ≤ Λ(N)`, and `Λ₂ < Λ(N)` if and only if some `j ≠ 1` has `q_j + j μ < q_1 + μ` (`le_of_eq_inf'` and `lt_iff_of_eq_inf'`).

## What is not proved

* The derivation test for dependence (the conclusion of Lemma 19.13 of the research notes) is a hypothesis of the order form of item 2. The file does not prove that a given derivation is bounded, and it has no henselization, completion or distance to an algebraic closure.
* The Frobenius level formula `D_l(L) = δ^* + p ^ (-l) d` of a gap step is a hypothesis of item 4.
* The body of the Taylor form of the test (the expansion through Hasse derivatives and the pseudo Cauchy sequence) is not here; item 5 is its last, arithmetic step.
* No box of Target T5 is proved here. Target T5 is not proved.

## References

* The handbook, Volume 9, Chapter 9 (the gap at `U` of Part T5-R and the derivation test), and Lemma 9.4.2 (the Hasse bound).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Polynomial Filter Topology

namespace Singularity

namespace T5DerivationBound

/-! ### The constant of `L(θ)` -/

section Field

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)

/-- **The bound of a product.** If `v (D a) ≤ B * v a` and `v (D b) ≤ B * v b`, then `v (D (a b)) ≤ B * v (a b)`. In additive notation the logarithmic derivative of a product is the sum of the logarithmic derivatives. -/
theorem valuation_derivation_mul_le {B : Γ₀} {a b : K} (ha : v (D a) ≤ B * v a)
    (hb : v (D b) ≤ B * v b) : v (D (a * b)) ≤ B * v (a * b) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_mul]
  refine (Valuation.map_add v _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc v a * v (D b) ≤ v a * (B * v b) := mul_le_mul' le_rfl hb
      _ = B * (v a * v b) := mul_left_comm _ _ _
  · rw [map_mul]
    calc v b * v (D a) ≤ v b * (B * v a) := mul_le_mul' le_rfl ha
      _ = B * (v a * v b) := by rw [mul_left_comm, mul_comm (v b)]

/-- **The bound of a finite product.** If `v (D x) ≤ B * v x` for each `x` in the multiset `m`, then `v (D (∏ m)) ≤ B * v (∏ m)`. -/
theorem valuation_derivation_multiset_prod_le {B : Γ₀} (m : Multiset K)
    (hm : ∀ x ∈ m, v (D x) ≤ B * v x) : v (D m.prod) ≤ B * v m.prod := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Derivation.map_one_eq_zero, map_zero]
    exact zero_le
  | cons a m ih =>
    rw [Multiset.prod_cons]
    exact valuation_derivation_mul_le v D (hm a (Multiset.mem_cons.2 (Or.inl rfl)))
      (ih fun x hx => hm x (Multiset.mem_cons.2 (Or.inr hx)))

variable {L : Type*} [Field L] [Algebra L K]

/-- **The value of a split polynomial at `θ`.** If `g` splits over `L`, then `g(θ)` is the product of the leading coefficient and of the factors `θ - r` over the roots `r` of `g`. -/
theorem aeval_eq_prod_of_splits (θ : K) {g : L[X]} (hg : g.Splits) :
    aeval θ g = (algebraMap L K g.leadingCoeff ::ₘ
      g.roots.map (fun r => θ - algebraMap L K r)).prod := by
  conv_lhs => rw [hg.eq_prod_roots]
  rw [Multiset.prod_cons, map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

/-- **The logarithmic derivative bound at a split polynomial.** Let `B` be valid for `D` on `L` and on the family `θ - c`, `c ∈ L`. Then `v (D (g θ)) ≤ B * v (g θ)` for each polynomial `g` over `L` that splits over `L`. -/
theorem valuation_derivation_aeval_le_of_splits (θ : K) {B : Γ₀}
    (hL : ∀ c : L, v (D (algebraMap L K c)) ≤ B * v (algebraMap L K c))
    (hθ : ∀ c : L, v (D (θ - algebraMap L K c)) ≤ B * v (θ - algebraMap L K c))
    {g : L[X]} (hg : g.Splits) : v (D (aeval θ g)) ≤ B * v (aeval θ g) := by
  rw [aeval_eq_prod_of_splits θ hg]
  refine valuation_derivation_multiset_prod_le v D _ fun x hx => ?_
  rcases Multiset.mem_cons.1 hx with rfl | hx
  · exact hL _
  · obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hθ r

/-- **The constant of `L(θ)`.** Let `pb` be a power basis of `K` over `L` with the generator `θ`, and let each polynomial over `L` of degree less than its dimension split over `L`. Then `B` is valid for `D` on `K` if and only if `B` is valid on `L` and on the family `θ - c`, `c ∈ L`. In additive notation, `C_D(L(θ)) = max(C_D(L), T)`. -/
theorem forall_valuation_derivation_le_iff (pb : PowerBasis L K)
    (hsplit : ∀ g : L[X], g.natDegree < pb.dim → g.Splits) {B : Γ₀} :
    (∀ y : K, v (D y) ≤ B * v y) ↔
      (∀ c : L, v (D (algebraMap L K c)) ≤ B * v (algebraMap L K c)) ∧
      ∀ c : L, v (D (pb.gen - algebraMap L K c)) ≤ B * v (pb.gen - algebraMap L K c) := by
  constructor
  · intro h
    exact ⟨fun c => h _, fun c => h _⟩
  · rintro ⟨hL, hθ⟩ y
    obtain ⟨g, hg, rfl⟩ := pb.exists_eq_aeval y
    exact valuation_derivation_aeval_le_of_splits v D pb.gen hL hθ (hsplit g hg)

/-- **The constant of `L(θ)` is at most the larger constant.** In the setting of `forall_valuation_derivation_le_iff`, a constant `B₀` on `L` and a constant `T` on the family `θ - c` give the constant `max B₀ T` on `K`. -/
theorem valuation_derivation_le_max (pb : PowerBasis L K)
    (hsplit : ∀ g : L[X], g.natDegree < pb.dim → g.Splits) {B₀ T : Γ₀}
    (hL : ∀ c : L, v (D (algebraMap L K c)) ≤ B₀ * v (algebraMap L K c))
    (hθ : ∀ c : L, v (D (pb.gen - algebraMap L K c)) ≤ T * v (pb.gen - algebraMap L K c))
    (y : K) : v (D y) ≤ max B₀ T * v y :=
  (forall_valuation_derivation_le_iff v D pb hsplit).2
    ⟨fun c => (hL c).trans (mul_le_mul' (le_max_left _ _) le_rfl),
      fun c => (hθ c).trans (mul_le_mul' (le_max_right _ _) le_rfl)⟩ y

/-- **The derivative of the Artin-Schreier constant.** Let `K` have characteristic `p` and let `θ ^ p - θ = a`. Then `D (a - c ^ p + c) = -D (θ - c)` for each `c`, because `a - c ^ p + c = (θ - c) ^ p - (θ - c)` and `D` kills the `p`-th powers. -/
theorem derivation_sub_pow_add_eq (p : ℕ) [Fact p.Prime] [CharP K p] {θ a : K}
    (ha : θ ^ p - θ = a) (c : K) : D (a - c ^ p + c) = -D (θ - c) := by
  have h : a - c ^ p + c = (θ - c) ^ p - (θ - c) := by
    rw [sub_pow_char, ← ha]
    ring
  rw [h, map_sub, derivation_apply_pow_char_eq_zero p D, zero_sub]

/-- **A jump bounds the dependence, for one element `θ - c`.** Let `δ ≤ v (θ - c)` for each `c ∈ L`. Let the derivation test for dependence hold in the form: if `B₀ * v (θ - c) < v (D (θ - c))`, then `v (D (θ - c)) ≤ B₀ * δ ^ p`. Then `v (D (θ - c)) ≤ max B₀ (B₀ * δ ^ (p - 1)) * v (θ - c)` for each `c ∈ L`. In additive notation with `δ = exp(-d)`, this is `ν(θ - c) - ν(D(θ - c)) ≤ C₀ + (p - 1)|d|`. -/
theorem valuation_derivation_sub_le_of_jump {p : ℕ} (hp : 1 ≤ p) (θ : K) {B₀ δ : Γ₀}
    (hδ : ∀ c : L, δ ≤ v (θ - algebraMap L K c))
    (hjump : ∀ c : L, B₀ * v (θ - algebraMap L K c) < v (D (θ - algebraMap L K c)) →
      v (D (θ - algebraMap L K c)) ≤ B₀ * δ ^ p)
    (c : L) :
    v (D (θ - algebraMap L K c)) ≤ max B₀ (B₀ * δ ^ (p - 1)) * v (θ - algebraMap L K c) := by
  by_cases h : B₀ * v (θ - algebraMap L K c) < v (D (θ - algebraMap L K c))
  · calc v (D (θ - algebraMap L K c)) ≤ B₀ * δ ^ p := hjump c h
      _ = B₀ * δ ^ (p - 1) * δ := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
      _ ≤ B₀ * δ ^ (p - 1) * v (θ - algebraMap L K c) := mul_le_mul' le_rfl (hδ c)
      _ ≤ max B₀ (B₀ * δ ^ (p - 1)) * v (θ - algebraMap L K c) :=
        mul_le_mul' (le_max_right _ _) le_rfl
  · exact (not_lt.1 h).trans (mul_le_mul' (le_max_left _ _) le_rfl)

/-- **A jump bounds the dependence, on the field.** In the setting of `forall_valuation_derivation_le_iff`, let `B₀` be valid on `L`, let `δ ≤ v (θ - c)` for each `c ∈ L`, and let the derivation test for dependence hold in the form of `valuation_derivation_sub_le_of_jump`. Then `max B₀ (B₀ * δ ^ (p - 1))` is valid on `K`. In additive notation, `C_D(L(θ)) ≤ C_D(L) + (p - 1)|d|`. -/
theorem forall_valuation_derivation_le_of_jump (pb : PowerBasis L K)
    (hsplit : ∀ g : L[X], g.natDegree < pb.dim → g.Splits) {p : ℕ} (hp : 1 ≤ p) {B₀ δ : Γ₀}
    (hL : ∀ c : L, v (D (algebraMap L K c)) ≤ B₀ * v (algebraMap L K c))
    (hδ : ∀ c : L, δ ≤ v (pb.gen - algebraMap L K c))
    (hjump : ∀ c : L, B₀ * v (pb.gen - algebraMap L K c) < v (D (pb.gen - algebraMap L K c)) →
      v (D (pb.gen - algebraMap L K c)) ≤ B₀ * δ ^ p)
    (y : K) : v (D y) ≤ max B₀ (B₀ * δ ^ (p - 1)) * v y :=
  (forall_valuation_derivation_le_iff v D pb hsplit).2
    ⟨fun c => (hL c).trans (mul_le_mul' (le_max_left _ _) le_rfl),
      valuation_derivation_sub_le_of_jump v D hp pb.gen hδ hjump⟩ y

end Field

/-! ### A jump bounds the dependence: the order form -/

section Jump

variable {ι : Type*}

/-- **A jump bounds the dependence.** Let `e c = ν(θ - c)` and `f c = ν(D(θ - c))` for the elements `c` of `L` with `D(θ - c) ≠ 0`, let `d = dist(θ, L)`, so `e c ≤ d`, and let `C₀` and `C₁` be the best constants of `D` on `L` and on `L(θ)`. Let the derivation test for dependence hold: if `f c < e c - C₀`, then `p d ≤ f c + C₀`. Let `C₁` be at most each `B ≥ C₀` with `e c - f c ≤ B` for each `c` (this is `C₁ = max(C₀, T)`, see `forall_valuation_derivation_le_iff`). Then `C₁ - C₀ ≤ (p - 1) |d|`. -/
theorem sub_le_mul_abs {p : ℕ} (hp : 1 ≤ p) {C₀ C₁ d : ℝ} (e f : ι → ℝ)
    (he : ∀ c, e c ≤ d) (htest : ∀ c, f c < e c - C₀ → (p : ℝ) * d ≤ f c + C₀)
    (hC₁ : ∀ B, C₀ ≤ B → (∀ c, e c - f c ≤ B) → C₁ ≤ B) :
    C₁ - C₀ ≤ ((p : ℝ) - 1) * |d| := by
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have habs : ((p : ℝ) - 1) * -d ≤ ((p : ℝ) - 1) * |d| :=
    mul_le_mul_of_nonneg_left (neg_le_abs d) hp1
  have hnn : 0 ≤ ((p : ℝ) - 1) * |d| := mul_nonneg hp1 (abs_nonneg d)
  have key := hC₁ (C₀ + ((p : ℝ) - 1) * |d|) (by linarith) fun c => by
    by_cases h : f c < e c - C₀
    · have h1 := htest c h
      have h2 := he c
      nlinarith
    · linarith
  linarith

/-- **An independent step has no jump.** In the setting of `sub_le_mul_abs`, if `d = 0`, then `C₁ ≤ C₀`. -/
theorem le_of_eq_zero {p : ℕ} (hp : 1 ≤ p) {C₀ C₁ d : ℝ} (e f : ι → ℝ)
    (he : ∀ c, e c ≤ d) (htest : ∀ c, f c < e c - C₀ → (p : ℝ) * d ≤ f c + C₀)
    (hC₁ : ∀ B, C₀ ≤ B → (∀ c, e c - f c ≤ B) → C₁ ≤ B) (hd : d = 0) : C₁ ≤ C₀ := by
  have h := sub_le_mul_abs hp e f he htest hC₁
  rw [hd, abs_zero, mul_zero] at h
  linarith

/-- **A jump forces a dependent step.** In the setting of `sub_le_mul_abs`, if `C₀ < C₁`, then `d ≠ 0`. With `d ≤ 0` (an Artin-Schreier distance is at most `0`), this is `d < 0`: the step is dependent. -/
theorem ne_zero_of_lt {p : ℕ} (hp : 1 ≤ p) {C₀ C₁ d : ℝ} (e f : ι → ℝ)
    (he : ∀ c, e c ≤ d) (htest : ∀ c, f c < e c - C₀ → (p : ℝ) * d ≤ f c + C₀)
    (hC₁ : ∀ B, C₀ ≤ B → (∀ c, e c - f c ≤ B) → C₁ ≤ B) (hlt : C₀ < C₁) : d ≠ 0 :=
  fun hd => absurd (le_of_eq_zero hp e f he htest hC₁ hd) (not_le.2 hlt)

/-- **The sharper form of the jump bound.** Let `L ⊆ L_X` and `L(θ) ⊆ L_X(θ)`, with `C(L_X) = C(L)` and `C(L(θ)) ≤ C(L_X(θ))`, and let the jump bound `C(L_X(θ)) - C(L_X) ≤ (p - 1)|d_X|` hold over `L_X`. Then `C(L(θ)) - C(L) ≤ (p - 1)|d_X|`. With `L_X = L(x ^ (1 / p ^ ∞))` and `d_X = dist(θ, L_X)`, this is the sharper form of the jump bound. -/
theorem sub_le_mul_abs_of_le_of_eq {p : ℝ} {C C' CX CX' dX : ℝ} (hX : CX = C)
    (hmono : C' ≤ CX') (hjump : CX' - CX ≤ (p - 1) * |dX|) : C' - C ≤ (p - 1) * |dX| := by
  linarith

end Jump

/-! ### A rise along a chain -/

section Chain

/-- **The telescoping of the step bounds.** Let `C (i + 1) - C i ≤ a |d i|` for each `i < n`. Then `C n - C 0 ≤ a Σ_{i < n} |d i|`. With `C i = C(L_i)` along a chain, `a = p - 1` and the distances `d i` of the steps, this is `C(L_n) - C(L_0) ≤ (p - 1) Σ |d_i|`. -/
theorem sub_le_mul_sum_abs (C d : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (h : ∀ i < n, C (i + 1) - C i ≤ a * |d i|) :
    C n - C 0 ≤ a * ∑ i ∈ Finset.range n, |d i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h n (Nat.lt_succ_self n)
    linarith

/-- **A rise forces a dependent step, for a named predicate.** Let `IsDependent i` say that the step `i` of a chain is dependent, and let each step that is not dependent not raise the constant: `C (i + 1) ≤ C i`. If `C 0 < C n`, then some step `i < n` is dependent. -/
theorem exists_isDependent_of_lt (IsDependent : ℕ → Prop) (C : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, ¬IsDependent i → C (i + 1) ≤ C i) (hlt : C 0 < C n) :
    ∃ i < n, IsDependent i := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m ≤ n, C m ≤ C 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      exact (h m hmn (hcon m hmn)).trans (ih hmn.le)
  exact absurd (key n le_rfl) (not_le.2 hlt)

/-- **A rise forces a step with a nonzero distance.** Let `C (i + 1) - C i ≤ a |d i|` for each `i < n`. If `C 0 < C n`, then `d i ≠ 0` for some `i < n`. -/
theorem exists_ne_zero_of_lt (C d : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (h : ∀ i < n, C (i + 1) - C i ≤ a * |d i|) (hlt : C 0 < C n) : ∃ i < n, d i ≠ 0 :=
  exists_isDependent_of_lt (fun i => d i ≠ 0) C n
    (fun i hi hd => by
      have h1 := h i hi
      rw [not_not.1 hd, abs_zero, mul_zero] at h1
      linarith) hlt

/-- **A rise forces a dependent step along each chain.** Let `C i = C(L_i)` along a chain `L_0 ⊂ ... ⊂ L_n` with the step bounds `C (i + 1) - C i ≤ a |d i|`, and let each step with `d i ≠ 0` be dependent. Let `L ⊆ L_n`, so `C(L) ≤ C(L_n)` by the monotonicity of the constants, and let `C(L_0) < C(L)`. Then some step `i < n` is dependent. -/
theorem exists_isDependent_of_rise (IsDependent : ℕ → Prop) (C d : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (h : ∀ i < n, C (i + 1) - C i ≤ a * |d i|) (hdep : ∀ i < n, d i ≠ 0 → IsDependent i)
    {CL : ℝ} (hmono : CL ≤ C n) (hrise : C 0 < CL) : ∃ i < n, IsDependent i := by
  obtain ⟨i, hi, hd⟩ := exists_ne_zero_of_lt C d a n h (hrise.trans_le hmono)
  exact ⟨i, hi, hdep i hi hd⟩

end Chain

/-! ### The Frobenius levels of a gap-step base -/

section Levels

/-- The limit of `p ^ l (D_l - δ)` as `l → ∞`, for a sequence `D_l` of distances on the Frobenius levels. For a gap-step base `L` with `D_l = D_l(L)` and `δ = δ^*`, this is the number `ε(L)`. -/
noncomputable def levelLimit (p : ℕ) (Dl : ℕ → ℝ) (δ : ℝ) : ℝ :=
  limUnder atTop fun l => (p : ℝ) ^ l * (Dl l - δ)

/-- **The limit of the Frobenius levels.** If `D_l = δ + d / p ^ l` for each `l ≥ l₀`, then `p ^ l (D_l - δ)` tends to `d`. -/
theorem tendsto_pow_mul_sub {p : ℕ} (hp : 0 < p) {Dl : ℕ → ℝ} {δ d : ℝ}
    (h : ∃ l₀, ∀ l ≥ l₀, Dl l = δ + d / (p : ℝ) ^ l) :
    Tendsto (fun l => (p : ℝ) ^ l * (Dl l - δ)) atTop (𝓝 d) := by
  obtain ⟨l₀, hl₀⟩ := h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop l₀] with l hl
  have hpl : (p : ℝ) ^ l ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [hl₀ l hl, add_sub_cancel_left, mul_div_cancel₀ _ hpl]

/-- **The limit is the number `d`.** If `D_l = δ + d / p ^ l` for each `l ≥ l₀`, then `levelLimit p D δ = d`. So `d` depends on the sequence `D_l` only: not on the jump extension and not on the generator. -/
theorem levelLimit_eq {p : ℕ} (hp : 0 < p) {Dl : ℕ → ℝ} {δ d : ℝ}
    (h : ∃ l₀, ∀ l ≥ l₀, Dl l = δ + d / (p : ℝ) ^ l) : levelLimit p Dl δ = d :=
  (tendsto_pow_mul_sub hp h).limUnder_eq

/-- **The number `d` is unique.** If `D_l = δ + d / p ^ l` and `D_l = δ + d' / p ^ l` for all large `l`, then `d = d'`. -/
theorem eq_of_eventually_eq {p : ℕ} (hp : 0 < p) {Dl : ℕ → ℝ} {δ d d' : ℝ}
    (h : ∃ l₀, ∀ l ≥ l₀, Dl l = δ + d / (p : ℝ) ^ l)
    (h' : ∃ l₀, ∀ l ≥ l₀, Dl l = δ + d' / (p : ℝ) ^ l) : d = d' :=
  tendsto_nhds_unique (tendsto_pow_mul_sub hp h) (tendsto_pow_mul_sub hp h')

/-- **The monotonicity of the limit.** Let `D_l ≤ D'_l` for each `l` (for the bases `L ⊆ L'`, the Frobenius level of `L` lies in that of `L'`). If `D_l = δ + d / p ^ l` and `D'_l = δ + d' / p ^ l` for all large `l`, then `d ≤ d'`. -/
theorem le_of_forall_le {p : ℕ} (hp : 0 < p) {Dl Dl' : ℕ → ℝ} {δ d d' : ℝ}
    (hle : ∀ l, Dl l ≤ Dl' l) (h : ∃ l₀, ∀ l ≥ l₀, Dl l = δ + d / (p : ℝ) ^ l)
    (h' : ∃ l₀, ∀ l ≥ l₀, Dl' l = δ + d' / (p : ℝ) ^ l) : d ≤ d' :=
  le_of_tendsto_of_tendsto' (tendsto_pow_mul_sub hp h) (tendsto_pow_mul_sub hp h') fun l =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hle l) δ) (pow_nonneg (Nat.cast_nonneg p) l)

/-- **The two consequences of the monotonicity.** Let `d ≤ d' ≤ 0`. If `d = 0` (the base `L` is independent), then `d' = 0` (the larger base is independent). If `d' < 0` (the larger base is dependent), then `d < 0` (the smaller base is dependent). -/
theorem eq_zero_and_neg_of_le {d d' : ℝ} (hle : d ≤ d') (hd' : d' ≤ 0) :
    (d = 0 → d' = 0) ∧ (d' < 0 → d < 0) :=
  ⟨fun hd => le_antisymm hd' (hd ▸ hle), fun h => hle.trans_lt h⟩

end Levels

/-! ### The last step of the Taylor form of the test -/

section Affine

variable {ι : Type*}

/-- **The eventual minimizer.** Let `J` be a finite nonempty set of indices, and let the affine functions `γ ↦ a j + s j * γ`, `j ∈ J`, have distinct slopes `s j`. Then for each `μ` there is `j₀ ∈ J` with the least value at `μ`, such that for each `γ < μ` near `μ` the index `j₀` is the only index with the least value at `γ`. -/
theorem exists_eventually_unique_min (J : Finset ι) (hJ : J.Nonempty) (a s : ι → ℝ)
    (hs : Set.InjOn s J) (μ : ℝ) :
    ∃ j₀ ∈ J, (∀ j ∈ J, a j₀ + s j₀ * μ ≤ a j + s j * μ) ∧
      ∀ᶠ γ in 𝓝[<] μ, ∀ j ∈ J, j ≠ j₀ → a j₀ + s j₀ * γ < a j + s j * γ := by
  classical
  obtain ⟨m, hmJ, hm⟩ := J.exists_min_image (fun j => a j + s j * μ) hJ
  set M := J.filter fun j => a j + s j * μ = a m + s m * μ with hMdef
  have hM : M.Nonempty := ⟨m, Finset.mem_filter.2 ⟨hmJ, rfl⟩⟩
  obtain ⟨j₀, hj₀M, hj₀⟩ := M.exists_max_image s hM
  have hj₀J : j₀ ∈ J := (Finset.mem_filter.1 hj₀M).1
  have hj₀v : a j₀ + s j₀ * μ = a m + s m * μ := (Finset.mem_filter.1 hj₀M).2
  refine ⟨j₀, hj₀J, fun j hj => hj₀v ▸ hm j hj, ?_⟩
  rw [Filter.eventually_all_finset]
  intro j hj
  by_cases hjM : j ∈ M
  · have hjv : a j + s j * μ = a m + s m * μ := (Finset.mem_filter.1 hjM).2
    filter_upwards [self_mem_nhdsWithin] with γ hγ hne
    have hlt : s j < s j₀ := lt_of_le_of_ne (hj₀ j hjM) fun h => hne (hs hj hj₀J h)
    have hpos : 0 < (s j₀ - s j) * (μ - γ) := mul_pos (sub_pos.2 hlt) (sub_pos.2 hγ)
    nlinarith
  · have hjv : a j₀ + s j₀ * μ < a j + s j * μ := by
      rw [hj₀v]
      refine lt_of_le_of_ne (hm j hj) fun h => hjM (Finset.mem_filter.2 ⟨hj, h.symm⟩)
    have hc : Continuous fun γ : ℝ => (a j + s j * γ) - (a j₀ + s j₀ * γ) := by fun_prop
    have ht := (hc.tendsto μ).mono_left (nhdsWithin_le_nhds (s := Set.Iio μ))
    filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.2 hjv))] with γ hγ _
    linarith

/-- **The minimum near `μ`.** In the setting of `exists_eventually_unique_min`, there is `j₀ ∈ J` such that the minimum at `μ` is the value of `j₀`, and for each `γ < μ` near `μ` the minimum at `γ` is the value of `j₀` and each other index has a larger value. -/
theorem exists_eventually_inf'_eq (J : Finset ι) (hJ : J.Nonempty) (a s : ι → ℝ)
    (hs : Set.InjOn s J) (μ : ℝ) :
    ∃ j₀ ∈ J, J.inf' hJ (fun j => a j + s j * μ) = a j₀ + s j₀ * μ ∧
      ∀ᶠ γ in 𝓝[<] μ, J.inf' hJ (fun j => a j + s j * γ) = a j₀ + s j₀ * γ ∧
        ∀ j ∈ J, j ≠ j₀ → a j₀ + s j₀ * γ < a j + s j * γ := by
  obtain ⟨j₀, hj₀J, hmin, hev⟩ := exists_eventually_unique_min J hJ a s hs μ
  refine ⟨j₀, hj₀J, le_antisymm (Finset.inf'_le _ hj₀J) (Finset.le_inf' _ _ hmin), ?_⟩
  filter_upwards [hev] with γ hγ
  refine ⟨le_antisymm (Finset.inf'_le _ hj₀J) (Finset.le_inf' _ _ fun j hjJ => ?_), hγ⟩
  by_cases hj : j = j₀
  · rw [hj]
  · exact (hγ j hjJ hj).le

/-- **The limit of the minimum.** In the setting of `exists_eventually_unique_min`, the minimum at `γ` tends to the minimum at `μ` as `γ` increases to `μ`. -/
theorem tendsto_inf' (J : Finset ι) (hJ : J.Nonempty) (a s : ι → ℝ) (hs : Set.InjOn s J)
    (μ : ℝ) :
    Tendsto (fun γ => J.inf' hJ (fun j => a j + s j * γ)) (𝓝[<] μ)
      (𝓝 (J.inf' hJ (fun j => a j + s j * μ))) := by
  obtain ⟨j₀, -, hμ, hev⟩ := exists_eventually_inf'_eq J hJ a s hs μ
  rw [hμ]
  have hc : Continuous fun γ : ℝ => a j₀ + s j₀ * γ := by fun_prop
  refine ((hc.tendsto μ).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with γ hγ
  exact hγ.1.symm

/-- **The eventual minimizer along a sequence.** In the setting of `exists_eventually_unique_min` with the slopes `j ∈ ℕ`, let `γ n < μ` tend to `μ` (the values of a pseudo Cauchy sequence with the limit `V`, and `μ = dist(V, K₀)`). Then there is `j₀ ∈ J` such that for all large `n` the minimum of `q j + j γ n` is the value of `j₀` and of no other index. -/
theorem exists_eventually_unique_min_nat (J : Finset ℕ) (hJ : J.Nonempty) (q : ℕ → ℝ)
    {μ : ℝ} {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 μ)) (hlt : ∀ n, γ n < μ) :
    ∃ j₀ ∈ J, J.inf' hJ (fun j => q j + j * μ) = q j₀ + j₀ * μ ∧
      ∀ᶠ n in atTop, J.inf' hJ (fun j => q j + j * γ n) = q j₀ + j₀ * γ n ∧
        ∀ j ∈ J, j ≠ j₀ → q j₀ + j₀ * γ n < q j + j * γ n := by
  obtain ⟨j₀, hj₀J, hμ, hev⟩ :=
    exists_eventually_inf'_eq J hJ q (fun j => (j : ℝ)) Nat.cast_injective.injOn μ
  have hγ' : Tendsto γ atTop (𝓝[<] μ) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ, Eventually.of_forall hlt⟩
  exact ⟨j₀, hj₀J, hμ, hγ'.eventually hev⟩

/-- **The comparison of the two constants.** Let `1 ∈ J`, and let `Λ(N) = q 1 + μ - 2 η` and `Λ₂ = min_{j ∈ J} (q j + j μ) - 2 η`. Then `Λ₂ ≤ Λ(N)`. -/
theorem le_of_eq_inf' (J : Finset ℕ) (hJ : J.Nonempty) (h1 : 1 ∈ J) (q : ℕ → ℝ)
    {μ η ΛN Λ₂ : ℝ} (hN : ΛN = q 1 + μ - 2 * η) (h₂ : Λ₂ = J.inf' hJ (fun j => q j + j * μ) - 2 * η) :
    Λ₂ ≤ ΛN := by
  have h := Finset.inf'_le (fun j : ℕ => q j + (j : ℝ) * μ) h1
  simp only [Nat.cast_one, one_mul] at h
  linarith

/-- **The jump of the constant in the Taylor form.** Let `Λ(N) = q 1 + μ - 2 η` and `Λ₂ = min_{j ∈ J} (q j + j μ) - 2 η`. Then `Λ₂ < Λ(N)` if and only if some `j ∈ J` with `j ≠ 1` has `q j + j μ < q 1 + μ`. -/
theorem lt_iff_of_eq_inf' (J : Finset ℕ) (hJ : J.Nonempty) (q : ℕ → ℝ)
    {μ η ΛN Λ₂ : ℝ} (hN : ΛN = q 1 + μ - 2 * η)
    (h₂ : Λ₂ = J.inf' hJ (fun j => q j + j * μ) - 2 * η) :
    Λ₂ < ΛN ↔ ∃ j ∈ J, j ≠ 1 ∧ q j + j * μ < q 1 + μ := by
  rw [hN, h₂, sub_lt_sub_iff_right, Finset.inf'_lt_iff]
  constructor
  · rintro ⟨j, hj, hlt⟩
    refine ⟨j, hj, fun hj1 => ?_, hlt⟩
    subst hj1
    simp at hlt
  · rintro ⟨j, hj, -, hlt⟩
    exact ⟨j, hj, hlt⟩

end Affine

end T5DerivationBound

end Singularity
