/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.HahnAlgClosed.Consequences

/-!
# A finite extension of a closed field is closed, and the degrees of `A(U)`, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Section 9.71 of the handbook. It works on the leaves of the proof that the field `F_ex` exists.

It proves the named statement `FiniteOverClosedIsClosed` ((F1) of Section 6.1 of the handbook) with no hypothesis. It reduces the named statement `AlgebraicPartInfiniteSecond` (Theorem 9.71.9, part 3) to the named statement `SecondLevelTowerDegree` (Theorem 9.71.9, part 2, for the elements `rₙ` of Step 8 of the proof of Theorem 9.71.8). It reduces the named statement `SeparablePartDegree` (Theorem 9.16.2, part 3) to the named statements `AlgebraicPartSeparable` (Theorem 9.16.2, part 1) and `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim).

All fields are subfields of the big field `𝕄 = HahnSeries ℝ k`, with the valuation `ν = orderTop`. The closure of a subfield is `Singularity.T5HenselInClosure.closureField`.

## Main definitions

* `SpanClosed L V`: the `L`-subspace `V` of `𝕄` is closed.
* The named statement `SecondLevelTowerDegree` (Theorem 9.71.9, part 2, with Step 8 of the proof of Theorem 9.71.8): for each `n ≥ 2` there is `r ∈ F^h`, algebraic over `U = k(x, t₂)`, with `[N(U)(r) : N(U)] = Qₙ/q₁`.
* The named statement `AlgebraicPartSeparable` (Theorem 9.16.2, part 1): `A(U)` is separable over `N(U)`.
* The named statement `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim): `A(U)` and `L_{t₂}` are linearly disjoint over `N(U)`.

## Main results

* `spanClosed_span_finset`: if `L` is closed in `𝕄`, then each finitely generated `L`-subspace of `𝕄` is closed.
* `finiteOverClosedIsClosed_holds`: the named statement `FiniteOverClosedIsClosed` holds.
* `FexSetting.isAlgebraicPartInfinite_second_of` and `algebraicPartInfiniteSecond_of`: `AlgebraicPartInfiniteSecond` from `SecondLevelTowerDegree`.
* `separablePartDegree_of`: `SeparablePartDegree` from `AlgebraicPartSeparable` and `AlgebraicPartLinearDisjoint`.
* `exchangeFailureFieldExists_of_leaves`: `ExchangeFailureFieldExists p` for a prime `p` from four named statements: `CriterionPartThree` (Theorem 9.11.3, part 3), `AlgebraicPartSeparable` (Theorem 9.16.2, part 1), `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim) and `SecondLevelTowerDegree` (Theorem 9.71.9, part 2). `HahnAlgClosed`, `FiniteOverClosedIsClosed`, `SeparablePartDegree` and `AlgebraicPartInfiniteSecond` are not hypotheses.

## The proof of (F1)

Let `L` be closed, and let `V` be an `L`-subspace of `𝕄` that is closed. Let `b ∉ V`. Since `V` is closed, there is `R₀` with `ν(b - v) ≤ R₀` for each `v ∈ V`. So `ν(a b + v) ≤ ν(a) + R₀` for each `a ∈ L` and `v ∈ V`. Let `z` be a limit of `aₙ b + vₙ`. Then `(aₙ)` is a Cauchy sequence. Its limit `A` lies in `L`, and `z - A b` is a limit of `vₙ`, so it lies in `V`. So `L b + V` is closed. By induction each finitely generated `L`-subspace is closed. The field `L(y)` is spanned by `1, y, …, y^{d-1}`, with `d` the degree of `y` over `L`.

## The proof of part 3 from part 2

Let `a ∈ F^h` be algebraic over `U`. The field `N(U)(a)` is finite over `N(U)`, say of degree `d`, and it is henselian. So it contains `h(U(a))`. Choose `n` with `Qₙ/q₁ > d`, and let `r` be the element of part 2. If `r ∈ h(U(a))`, then `N(U)(r) ⊆ N(U)(a)`, so `Qₙ/q₁ ≤ d`. This is false. So `r ∉ h(U(a))`.

## The proof of Theorem 9.16.2, part 3, from parts 1 and 3

Put `L = L_{t₂}`. If `L · A(U)` is finite over `L`, then each family in `A(U)` that is linearly independent over `N(U)` has at most `[L · A(U) : L]` elements, by linear disjointness. So `A(U)` is finite over `N(U)`. It is separable over `N(U)`, so `A(U) = N(U)(α)` for a primitive element `α`. The field `h(U(α))` contains `N(U)` and `α`, so it contains `A(U)`. This contradicts `IsAlgebraicPartInfinite`.

## The transcendence of `t₁` over `K₀`

`FexSetting` does not ask that `t₁` is transcendental over `K₀ = k(x)`. This is not a gap: `FexSetting.transcendental_t₁` of `Singularity.Valuation.T5FirstLevelDistance` proves it for each setting, from `FexSetting.isFar` (Lemma 9.5.47, part 2, and Lemma 9.6.1, part 1).

## What is not proved

* Target T5 is not proved.
* The named statement `SecondLevelTowerDegree` (Theorem 9.71.9, part 2) is not proved. The handbook proves it with the roots of `Dₙ` (Theorem 9.71.9, part 1), the Krasner lemma for `rₙ ∈ F^h` (Step 8 of the proof of Theorem 9.71.8) and Kaplansky's lemma.
* The named statements `AlgebraicPartSeparable` (Theorem 9.16.2, part 1) and `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim) are not proved. The handbook proves the second from Fact A of Section 9.16 and Lemma 9.16.1, part 2.
* The named statement `CriterionPartThree` (Theorem 9.11.3, part 3) is not proved.

## References

* The handbook, Volume 9, Section 6.1, Theorems 9.11.3, 9.16.2, 9.71.8 and 9.71.9.
* F.-V. Kuhlmann, Valuation Theory, book in preparation [Kuh-book].
* S. Lang, Algebra, revised third edition, Springer, 2002 [Lan02].
* The plan of Target T5 (issue #678).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5CoefficientCriterion T5HenselInClosure T5TestTwoHahn

universe u

/-! ### A finitely generated subspace over a closed field is closed -/

section Span

variable {k : Type*} [Field k] (L : Subfield (HahnSeries ℝ k))

/-- The `L`-subspace `V` of `𝕄` is closed: each limit of elements of `V` lies in `V`. -/
def SpanClosed (V : Submodule L (HahnSeries ℝ k)) : Prop :=
  ∀ z : HahnSeries ℝ k, (∀ R : ℝ, ∃ c ∈ V, (R : WithTop ℝ) < (z - c).orderTop) → z ∈ V

theorem smul_eq_mul_coe (a : L) (y : HahnSeries ℝ k) : a • y = (a : HahnSeries ℝ k) * y := rfl

/-- The zero subspace is closed. -/
theorem spanClosed_bot : SpanClosed L ⊥ := by
  intro z hz
  rw [Submodule.mem_bot]
  by_contra hz0
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hz0)
  obtain ⟨c, hc, hzc⟩ := hz g
  rw [Submodule.mem_bot] at hc
  rw [hc, sub_zero, ← hg] at hzc
  exact lt_irrefl _ hzc

/-- **A step of the induction.** If `L` and the `L`-subspace `span s` are closed, then `span (insert b s)` is closed. -/
theorem spanClosed_insert (hL : ∀ y, IsInClosure L y → y ∈ L) {s : Set (HahnSeries ℝ k)}
    (hs : SpanClosed L (Submodule.span L s)) (b : HahnSeries ℝ k) :
    SpanClosed L (Submodule.span L (insert b s)) := by
  by_cases hb : b ∈ Submodule.span L s
  · rw [Submodule.span_insert_eq_span hb]
    exact hs
  intro z hz
  -- The distance of `b` from `span s` is bounded.
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ v ∈ Submodule.span L s, (b - v).orderTop ≤ R₀ := by
    by_contra h
    push Not at h
    exact hb (hs b h)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ Submodule.zero_mem _)
  obtain ⟨gb, hgb⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hb0)
  -- The key estimate: `ν(a b + v) ≤ ν(a) + R₀`.
  have hkey : ∀ (a : L) (v : HahnSeries ℝ k), v ∈ Submodule.span L s → ∀ m : ℝ,
      (m : WithTop ℝ) ≤ (a • b + v).orderTop →
        ((m - R₀ : ℝ) : WithTop ℝ) ≤ (a : HahnSeries ℝ k).orderTop := by
    intro a v hv m hm
    by_cases ha : (a : HahnSeries ℝ k) = 0
    · rw [ha, orderTop_zero]
      exact le_top
    have ha' : a ≠ 0 := fun h => ha (by rw [h]; rfl)
    have hw : -(a⁻¹ • v) ∈ Submodule.span L s := neg_mem (Submodule.smul_mem _ _ hv)
    have heq : a • b + v = (a : HahnSeries ℝ k) * (b - -(a⁻¹ • v)) := by
      rw [smul_eq_mul_coe, smul_eq_mul_coe, sub_neg_eq_add, mul_add, ← mul_assoc,
        Subfield.coe_inv, mul_inv_cancel₀ ha, one_mul]
    rw [heq, orderTop_mul] at hm
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 ha)
    have h2 := hR₀ _ hw
    rw [← hg] at hm ⊢
    cases hd : (b - -(a⁻¹ • v)).orderTop with
    | top => rw [hd] at h2; exact absurd h2 (by simp)
    | coe e =>
      rw [hd] at h2 hm
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at hm
      rw [WithTop.coe_le_coe] at h2 ⊢
      linarith
  -- The approximations `aₙ b + vₙ` of `z`.
  have happ : ∀ n : ℕ, ∃ a : L, ∃ v ∈ Submodule.span L s,
      ((n : ℝ) : WithTop ℝ) < (z - (a • b + v)).orderTop := by
    intro n
    obtain ⟨c, hc, hzc⟩ := hz n
    obtain ⟨a, v, hv, rfl⟩ := Submodule.mem_span_insert.1 hc
    exact ⟨a, v, hv, hzc⟩
  choose a v hv hzv using happ
  -- `(aₙ)` is a Cauchy sequence.
  have hcau : ∀ m n : ℕ, m ≤ n → (((m : ℝ) - R₀ : ℝ) : WithTop ℝ) ≤
      ((a n : HahnSeries ℝ k) - (a m : HahnSeries ℝ k)).orderTop := by
    intro m n hmn
    have hd : (a n - a m) • b + (v n - v m) =
        (z - (a m • b + v m)) - (z - (a n • b + v n)) := by
      rw [sub_smul]
      abel
    have h1 : ((m : ℝ) : WithTop ℝ) ≤ ((a n - a m) • b + (v n - v m)).orderTop := by
      rw [hd]
      refine (lt_orderTop_sub (hzv m) ?_).le
      refine lt_of_le_of_lt ?_ (hzv n)
      exact_mod_cast hmn
    have h2 := hkey (a n - a m) (v n - v m) (sub_mem (hv n) (hv m)) m h1
    rwa [Subfield.coe_sub] at h2
  have hr : ∀ g : ℝ, ∃ n : ℕ, g < (n : ℝ) - R₀ := by
    intro g
    obtain ⟨n, hn⟩ := exists_nat_gt (g + R₀)
    exact ⟨n, by linarith⟩
  obtain ⟨A, hA⟩ := exists_limit (fun n => (a n : HahnSeries ℝ k)) (fun m => (m : ℝ) - R₀) hr
    hcau
  have hAL : A ∈ L := by
    refine hL A fun R => ?_
    obtain ⟨n, hn⟩ := hr R
    exact ⟨a n, (a n).2, lt_of_lt_of_le (by exact_mod_cast hn) (hA n)⟩
  set A' : L := ⟨A, hAL⟩ with hA'
  -- `z - A b` lies in `span s`.
  have hzA : z - A' • b ∈ Submodule.span L s := by
    refine hs _ fun R => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max R (R + R₀ - gb))
    refine ⟨v n, hv n, ?_⟩
    have heq : z - A' • b - v n = (z - (a n • b + v n)) +
        ((a n : HahnSeries ℝ k) - A) * b := by
      rw [smul_eq_mul_coe, smul_eq_mul_coe, hA']
      ring
    rw [heq]
    refine lt_orderTop_add (lt_trans ?_ (hzv n)) ?_
    · exact_mod_cast (le_max_left _ _).trans_lt hn
    · rw [orderTop_mul, ← hgb]
      have h1 := hA n
      rw [← orderTop_neg, neg_sub] at h1
      cases hd : ((a n : HahnSeries ℝ k) - A).orderTop with
      | top => rw [WithTop.top_add]; exact WithTop.coe_lt_top _
      | coe e =>
        rw [hd, WithTop.coe_le_coe] at h1
        rw [← WithTop.coe_add, WithTop.coe_lt_coe]
        have := (le_max_right R (R + R₀ - gb)).trans_lt hn
        linarith
  exact Submodule.mem_span_insert.2 ⟨A', z - A' • b, hzA, by abel⟩

/-- **A finitely generated subspace over a closed field is closed.** If `L` is closed in `𝕄`, then the `L`-span of each finite subset of `𝕄` is closed. -/
theorem spanClosed_span_finset (hL : ∀ y, IsInClosure L y → y ∈ L)
    (s : Finset (HahnSeries ℝ k)) : SpanClosed L (Submodule.span L (s : Set (HahnSeries ℝ k))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty]
    exact spanClosed_bot L
  | insert b s _ ih =>
    rw [Finset.coe_insert]
    exact spanClosed_insert L hL ih b

end Span

/-- **(F1) of Section 6.1 of the handbook: a finite extension of a closed subfield of `𝕄` is closed.** The named statement `FiniteOverClosedIsClosed` holds. -/
theorem finiteOverClosedIsClosed_holds : FiniteOverClosedIsClosed.{u} := by
  intro k _ L hL y hy z hz
  classical
  have hint : IsIntegral L y := hy.isIntegral
  set m := minpoly L y with hm
  have hmon : m.Monic := minpoly.monic hint
  have hm1 : m ≠ 1 := by
    intro h
    have := minpoly.natDegree_pos hint
    rw [← hm, h, natDegree_one] at this
    exact lt_irrefl _ this
  set s : Finset (HahnSeries ℝ k) := (Finset.range m.natDegree).image (fun i => y ^ i) with hs
  have h1 : ∀ c ∈ adjoin L {y}, c ∈ Submodule.span L (s : Set (HahnSeries ℝ k)) := by
    intro c hc
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨f, rfl⟩ := hc
    change aeval y f ∈ _
    rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval L y),
      aeval_eq_sum_range' (natDegree_modByMonic_lt f hmon hm1)]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)
  have h2 : Submodule.span L (s : Set (HahnSeries ℝ k)) ≤
      (adjoin L {y}).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact pow_mem (mem_adjoin_simple_self L y) i
  exact h2 (spanClosed_span_finset L hL s z fun R => by
    obtain ⟨c, hc, hzc⟩ := hz R
    exact ⟨c, h1 c hc, hzc⟩)

/-! ### The degrees of `A(U)` over `N(U)` -/

/-- **Theorem 9.71.9, part 2, for the Lean form of Setting 9.71.6, with the elements `rₙ` of Step 8 of the proof of Theorem 9.71.8.** Put `U = k(x, t₂)` and `N(U) = h(U)`. For each `n ≥ 2` there is `r ∈ F^h` that is algebraic over `U` with `[N(U)(r) : N(U)] = Qₙ/q₁`. The handbook takes the root `r = rₙ` of `Rₙ(X) - t₂` near `sₙ` of Step 8. Krasner's lemma with the approximation `sₙ ∈ F^h` gives `rₙ ∈ F^h` (Step 8), and Theorem 9.71.9, part 2, gives the degree, by the bound on the roots of `Dₙ` (Theorem 9.71.9, part 1) and Kaplansky's lemma.

This is a definition of a proposition, not an axiom. `secondLevelTowerDegree_holds` in `Singularity.Valuation.T5SecondLevelDegree` proves it. -/
def SecondLevelTowerDegree (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k) (n : ℕ), 2 ≤ n →
      ∃ r ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange,
        IsAlgebraic (baseIn k S.Om S.x S.u₂) r ∧
          Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₂))
            (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) {r}) =
              Qn S.q₁ n / S.q₁

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-- `Qₘ₊₁/q₁ = q₂ ⋯ qₘ₊₁ > m`. -/
theorem lt_Qn_div (m : ℕ) : m < Qn S.q₁ (m + 1) / S.q₁ := by
  have hq : 0 < S.q₁ := lt_of_lt_of_le (by norm_num) S.le_q₁
  have hQ : Qn S.q₁ (m + 1) = (∏ i ∈ Finset.range m, qn S.q₁ (i + 2)) * S.q₁ := by
    rw [Qn, Finset.prod_range_succ']
    simp [qn]
  rw [hQ, Nat.mul_div_cancel _ hq]
  calc m < 2 ^ m := Nat.lt_two_pow_self (n := m)
    _ = ∏ _i ∈ Finset.range m, 2 := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range m, qn S.q₁ (i + 2) :=
      Finset.prod_le_prod fun i _ => S.two_le_qn (i + 2)

/-- **Theorem 9.71.9, part 3, from part 2.** If for each `n ≥ 2` some `r ∈ F^h` algebraic over `U = k(x, t₂)` has `[N(U)(r) : N(U)] = Qₙ/q₁`, then `[A(U) : N(U)] = ∞`, in the form `IsAlgebraicPartInfinite`. -/
theorem isAlgebraicPartInfinite_second_of [IsAlgClosed (HahnSeries ℝ k)]
    (hT : ∀ n, 2 ≤ n →
      ∃ r ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange,
        IsAlgebraic (baseIn k S.Om S.x S.u₂) r ∧
          Module.finrank (henselization S.W.valuation (baseIn k S.Om S.x S.u₂))
            (adjoin (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) {r}) =
              Qn S.q₁ n / S.q₁) :
    IsAlgebraicPartInfinite k S.F S.W (baseIn k S.Om S.x S.u₂) := by
  intro a _ ha
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  set E := baseIn k S.Om S.x S.u₂ with hEdef
  set hE := henselization S.W.valuation E with hhE
  have hEhE : E ≤ hE := (isHenselizationIn_henselization _ _).le
  have hint : IsIntegral hE a := (T1Perturbation.isAlgebraic_of_le hEhE ha).isIntegral
  have : FiniteDimensional hE (adjoin hE {a}) := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic hE (adjoin hE {a}) := Algebra.IsAlgebraic.of_finite _ _
  set d := Module.finrank hE (adjoin hE {a}) with hd
  obtain ⟨r, hrF, hrE, hr⟩ := hT (d + 1 + 1) (by omega)
  refine ⟨r, hrF, hrE, fun hmem => ?_⟩
  have hL : IsHenselianIn S.W.valuation ((adjoin hE {a}).restrictScalars k) :=
    isHenselianIn_restrictScalars_of_isAlgebraic S.W.valuation
      (isHenselizationIn_henselization _ _).isHenselianIn _
  have hle : E ⊔ adjoin k {a} ≤ (adjoin hE {a}).restrictScalars k := by
    refine sup_le (fun c hc => ?_) ?_
    · exact (adjoin hE {a}).algebraMap_mem ⟨c, hEhE hc⟩
    · rw [adjoin_le_iff, Set.singleton_subset_iff]
      exact mem_adjoin_simple_self hE a
  have hmem' : r ∈ adjoin hE {a} :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _ hL hle hmem
  have hsub : adjoin hE {r} ≤ adjoin hE {a} := adjoin_simple_le_iff.2 hmem'
  have h1 := finrank_le_of_le_right hsub
  rw [hr, ← hd] at h1
  have h2 := S.lt_Qn_div (d + 1)
  omega

end FexSetting

/-- **Theorem 9.71.9, part 3: `[A(U) : N(U)] = ∞`.** The named statement `AlgebraicPartInfiniteSecond`, from `SecondLevelTowerDegree` (Theorem 9.71.9, part 2). -/
theorem algebraicPartInfiniteSecond_of {p : ℕ} (hT : SecondLevelTowerDegree.{u} p) :
    AlgebraicPartInfiniteSecond.{u} p := by
  intro k _ _ _ _ S
  exact S.isAlgebraicPartInfinite_second_of (hT k S)

/-! ### The degree of `L · A(U)` over `L` -/

/-- **Theorem 9.16.2, part 1, for the Lean form of Setting 9.71.6: `A(U)` is separable over `N(U)`.** Put `U = k(x, t₂)` and `N(U) = h(U)`. Each `z ∈ F^h` that is algebraic over `U` is separable over `N(U)`.

This is a definition of a proposition, not an axiom. `algebraicPartSeparable_holds` in `Singularity.Valuation.T5AlgebraicPart` proves it. -/
def AlgebraicPartSeparable (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k) (z : S.Om),
      z ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange →
        IsAlgebraic (baseIn k S.Om S.x S.u₂) z →
          IsSeparable (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) z

/-- **Theorem 9.16.2, part 3, first claim, for the Lean form of Setting 9.71.6: `A(U)` and `L` are linearly disjoint over `N(U)`.** Put `U = k(x, t₂)`, `N(U) = h(U)` and `L = L_{t₂}`. A family of elements of `A(U)` that is linearly independent over `N(U)` is linearly independent over `L` in `𝕄`. The handbook proves it from Fact A of Section 9.16 (`N(U)` is separably closed in its completion `L`, by Krasner's lemma) and Lemma 9.16.1, part 2 ([Lan02]).

This is a definition of a proposition, not an axiom. `algebraicPartLinearDisjoint_holds` in `Singularity.Valuation.T5AlgebraicPart` proves it. -/
def AlgebraicPartLinearDisjoint (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]
    (S : FexSetting p k) {ι : Type u} (f : ι → S.Om),
      (∀ i, f i ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange ∧
        IsAlgebraic (baseIn k S.Om S.x S.u₂) (f i)) →
      LinearIndependent (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) f →
        LinearIndependent (Lu S.t₂) fun i => (f i : HahnSeries ℝ k)

/-- **Theorem 9.16.2, part 3: `[L · A(U) : L] = ∞` if `[A(U) : N(U)] = ∞`.** The named statement `SeparablePartDegree`, from `AlgebraicPartSeparable` (Theorem 9.16.2, part 1) and `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim). If `L · A(U)` is finite over `L`, then by linear disjointness `A(U)` is finite over `N(U)`. It is separable, so it is `N(U)(α)` for a primitive element `α`. The field `h(U(α))` contains `N(U)(α) = A(U)`, so it contains each `z ∈ F^h` that is algebraic over `U`. This contradicts `IsAlgebraicPartInfinite`. -/
theorem separablePartDegree_of {p : ℕ} (hS : AlgebraicPartSeparable.{u} p)
    (hD : AlgebraicPartLinearDisjoint.{u} p) : SeparablePartDegree.{u} p := by
  intro k _ _ _ _ S hinf hfin
  classical
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  set U := baseIn k S.Om S.x S.u₂ with hUdef
  set Fh := henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange with hFh
  set hU := henselization S.W.valuation U with hhU
  set L := Lu S.t₂ with hL
  set M := adjoin L S.AU with hM
  have hUF : U ≤ (IsScalarTower.toAlgHom k S.F S.Om).fieldRange := by
    rintro _ hc
    obtain ⟨c, -, rfl⟩ := (mem_map _).1 hc
    exact ⟨c, rfl⟩
  have hUFh : hU ≤ Fh :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselizationIn_henselization _ _).isHenselianIn
      (hUF.trans (isHenselizationIn_henselization _ _).le)
  have hUalg : ∀ z ∈ hU, IsAlgebraic U z := fun z hz =>
    T5ExchangeBase.isAlgebraic_of_mem_henselization S.W hz
  -- The field `A(U)` over `N(U)`.
  set A0 : IntermediateField k S.Om := Fh ⊓ (algebraicClosure U S.Om).restrictScalars k
    with hA0
  have hmemA0 : ∀ z, z ∈ A0 ↔ z ∈ Fh ∧ IsAlgebraic U z := fun z => by
    change z ∈ Fh ∧ z ∈ algebraicClosure U S.Om ↔ _
    rw [mem_algebraicClosure_iff]
  have hUA0 : hU ≤ A0 := fun z hz => (hmemA0 z).2 ⟨hUFh hz, hUalg z hz⟩
  set A : IntermediateField hU S.Om := extendScalars hUA0 with hA
  have hmemA : ∀ z, z ∈ A ↔ z ∈ Fh ∧ IsAlgebraic U z := hmemA0
  -- `A(U)` is finite over `N(U)`, by linear disjointness.
  have : Module.Free hU A := Module.Free.of_divisionRing _ _
  have hfinA : Module.Finite hU A := by
    rw [← Module.rank_lt_aleph0_iff]
    refine lt_of_le_of_lt (rank_le (n := Module.finrank L M) fun s hs => ?_)
      (Cardinal.natCast_lt_aleph0)
    have hli : LinearIndependent hU fun i : s => ((i : A) : S.Om) :=
      hs.map' A.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hmem : ∀ i : s, ((i : A) : S.Om) ∈ Fh ∧ IsAlgebraic U ((i : A) : S.Om) :=
      fun i => (hmemA _).1 (i : A).2
    have hLi := hD k S (fun i : s => ((i : A) : S.Om)) hmem hli
    have hAU : ∀ i : s, (((i : A) : S.Om) : HahnSeries ℝ k) ∈ M := fun i =>
      subset_adjoin L S.AU ⟨_, hmem i, rfl⟩
    have hM' : LinearIndependent L fun i : s => (⟨_, hAU i⟩ : M) :=
      LinearIndependent.of_comp M.val.toLinearMap hLi
    simpa using hM'.fintype_card_le_finrank
  -- `A(U)` is separable over `N(U)`, so it has a primitive element `α`.
  have : Algebra.IsSeparable hU A :=
    ⟨fun a => IsSeparable.of_algHom (f := A.val)
      (h := hS k S _ ((hmemA _).1 a.2).1 ((hmemA _).1 a.2).2)⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element hU A
  have hαm := (hmemA _).1 α.2
  obtain ⟨z, hzF, hzU, hzn⟩ := hinf (α : S.Om) hαm.1 hαm.2
  set H := henselization S.W.valuation (U ⊔ adjoin k {(α : S.Om)}) with hH
  have hUH : hU ≤ H :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselizationIn_henselization _ _).isHenselianIn
      (le_sup_left.trans (isHenselizationIn_henselization _ _).le)
  have hαH : (α : S.Om) ∈ extendScalars hUH :=
    (isHenselizationIn_henselization S.W.valuation (U ⊔ adjoin k {(α : S.Om)})).le
      ((le_sup_right : adjoin k {(α : S.Om)} ≤ U ⊔ adjoin k {(α : S.Om)})
        (mem_adjoin_simple_self k _))
  have hzA : z ∈ A := (hmemA z).2 ⟨hzF, hzU⟩
  have hz1 : z ∈ (adjoin hU {α}).map A.val := by
    rw [hα]
    exact ⟨⟨z, hzA⟩, trivial, rfl⟩
  rw [adjoin_map, Set.image_singleton] at hz1
  exact hzn (adjoin_simple_le_iff.2 hαH hz1)

/-- **The field `F_ex` exists**, from four named statements: `CriterionPartThree` (Theorem 9.11.3, part 3), `AlgebraicPartSeparable` (Theorem 9.16.2, part 1), `AlgebraicPartLinearDisjoint` (Theorem 9.16.2, part 3, first claim) and `SecondLevelTowerDegree` (Theorem 9.71.9, part 2). `HahnAlgClosed`, `FiniteOverClosedIsClosed`, `SeparablePartDegree` and `AlgebraicPartInfiniteSecond` are not hypotheses. -/
theorem exchangeFailureFieldExists_of_leaves {p : ℕ} (hp : p.Prime)
    (h3 : CriterionPartThree.{u} p) (hS : AlgebraicPartSeparable.{u} p)
    (hD : AlgebraicPartLinearDisjoint.{u} p) (hT : SecondLevelTowerDegree.{u} p) :
    ExchangeFailureFieldExists.{u} p :=
  T5HahnAlgClosed.exchangeFailureFieldExists_of_closureParts hp h3 finiteOverClosedIsClosed_holds
    (separablePartDegree_of hS hD) (algebraicPartInfiniteSecond_of hT)

end T5ExchangeFailureHahn

end Singularity
