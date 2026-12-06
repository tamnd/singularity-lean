/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5QFChartSplit
import Singularity.Valuation.T5DenseTower
import Singularity.Valuation.T3RankOneDim
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# The level and the state of `QFChartChoices`, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It is about two of the four choices of `T5QFChartSplit.QFChartChoices`: the Krasner level `T5QFChartSplit.IsQFLevel` (Construction 9.96.9, Steps 2 and 3, and Theorem 9.85.14, Step 2, of the handbook) and the state `T5QFChartSplit.IsQFState` (Lemma 9.100.5, parts 1 and 2, and Construction 9.96.9, Step 6). It does not touch the other two choices, `QFTaylorChoice` and `QFCoeffChoice`.

## The statement is false as stated

The hypotheses of `T5QFChartSplit.qfChartCore_of_ringKrullDim` do not give a level. They allow `k = F`, and then the hypothesis on the residue field holds with `c = x` (`hres_self`). A level needs an element `ω ∈ G` that is transcendental over a subfield `V ⊆ G` that contains `k`, and `G` is finite over `F`. If `F` is algebraic over `k`, then `G` is algebraic over `k`, and no such `ω` exists (`not_transcendental_of_isAlgebraic`). So `QFChartChoices` is false (`not_qfChartChoices_of_isAlgebraic`). The field `ℚ_[2]` with its `2`-adic valuation, its algebraic closure and `k = ℚ_[2]` satisfy all hypotheses of `qfChartCore_of_ringKrullDim` (`exists_counterexample`). So the missing hypotheses are the data of Setting (H) of Section 9.96: a base `B ⊆ F` with `F = B(t₁)` and `t₁` transcendental over `B`, elements of `B` of small value, and the levels of a rational Krasner tower (Definition 9.96.1). This file adds them as hypotheses.

## What this file proves

* The level, from the Krasner tower (`exists_isQFLevel`). This is Step 2 of the proof of Theorem 9.85.14, with Construction 9.96.9, Steps 2 and 3. The polynomial `Φ` is the minimal polynomial of `b` over `F`, which is separable because `b` lies in the henselization. Its roots in `Ω` are distinct, so `Φ` is the product of the factors `X - β`. The element `ω` is `(t₁ - b)/π`. It is transcendental over `V` and it generates `G` over `V`, because `t₁` has these properties.
* The state, from M(`V`) and one named statement on the charts of `V` (`exists_isQFState`). This is Theorem 9.85.14, Step 3, with Construction 9.96.9, Step 12. The property M of `V` gives a state in which `Σ_V` is monomial and totally ordered by divisibility. The named statement `IsQFChartRefinement` gives a later state with a regular system of parameters `(u, w)` and `u ⊆ F`. Monomials and divisibility go to the later state (`isMonomial_of_isLaterState`).
* Both choices together, for each finite set `Σ' ⊆ F^×` (`exists_isQFLevel_isQFState`), and in rank one (`exists_isQFLevel_isQFState_of_ringKrullDim`).

## The named statements

* `IsKrasnerTower`: for each `y ≠ 0` there are a field `G ∈ Ext(F)`, a level `V` of `G` in the sense of `T5DenseTower.IsLevel` (so `B ⊆ V`, `G = V(t₁)`, `t₁` transcendental over `V`, and M(`V`)), and `b ∈ V` with `V ⊆ F(b)` and `v(t₁ - b) < v(y)`. This is Definition 9.96.1, (R0), (R1) and (R4), with Lemma 9.96.3, part 3, and Theorem 4.1.1 for M(`V`). It is `T5DenseTower.IsDenseTower` with `G ∈ Ext(F)` and `V ⊆ F(b)` (`IsKrasnerTower.isDenseTower`).
* `IsQFChartRefinement`: each state of `V` has a later state `(R_V, u)` with a regular system of parameters `(u, w)`, `w ∉ u` and `u ⊆ F`. This is the output of Corollary 3.58.15 that Construction 9.96.9, Step 12, and Proposition 9.96.10, part 1, use: `R_V = R_K[ξ]` with the regular system of parameters `(y₁, …, y_m, ξ)` and `y ⊆ K₀ ⊆ F`. The statement takes a predicate `P` on the later state, so that a proof of the other choices can ask for more of the state.

These are named statements, not axioms.

## What is open

`IsKrasnerTower` and `IsQFChartRefinement` are not proved in Lean. The first one needs a rational Krasner tower of `t₁` (Proposition 9.96.21 at `F_ex`) and Theorem 4.1.1. The second one needs Corollary 3.58.15. Construction 9.96.9, Step 3, also asks for `v(π) ≥ κ`, which `QFCoeffChoice` uses. `IsQFLevel` does not record this bound, and this file does not choose `π` with it.

## Main definitions

* `IsKrasnerTower`, `IsQFChartRefinement`.

## Main results

* `not_transcendental_of_isAlgebraic`, `not_qfChartChoices_of_isAlgebraic`, `hres_self`, `exists_counterexample`: the statement is false without the data of Setting (H).
* `IsKrasnerTower.isDenseTower`: a Krasner tower is a dense tower.
* `exists_isQFLevel`: the level.
* `isMonomial_of_isLaterState`, `exists_isQFState`: the state.
* `exists_isQFLevel_isQFState`, `exists_isQFLevel_isQFState_of_ringKrullDim`: the level and the state together.

## References

* The handbook, Volume 9: Section 9.96 (Setting (H), Definition 9.96.1, Lemma 9.96.3, Construction 9.96.9, Proposition 9.96.10), Section 9.85 (Setting 9.85.11, Lemma 9.85.12, Theorem 9.85.14), Section 9.100 (Lemma 9.100.5), Section 9.87 (the setting of `Ω`), Section 3.58 (Corollary 3.58.15) and Theorem 4.1.1.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5QFLevelState

open T9Rules T5DescentStates T5DenseTower T5ChartSolves T5QFChartSplit T3RankOneDim

/-! ### The statement is false without Setting (H) -/

section Counterexample

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- **No transcendental element over `k` in a finite extension of an algebraic field.** Let `F` be algebraic over `k`, and let `G` be finite over `F`. Then no element `ω ∈ G` is transcendental over a subfield `V ⊆ G` that contains `k`, because `G` is algebraic over `k`. -/
theorem not_transcendental_of_isAlgebraic [Algebra.IsAlgebraic k F] {G : IntermediateField F Ω}
    (hG : FiniteDimensional F G) (V : IntermediateField k G) (ω : G) : ¬ Transcendental V ω := by
  have := hG
  have : Algebra.IsAlgebraic F G := Algebra.IsAlgebraic.of_finite F G
  have : Algebra.IsAlgebraic k G := Algebra.IsAlgebraic.trans k F G
  intro h
  exact h ((Algebra.IsAlgebraic.isAlgebraic (R := k) ω).tower_top V)

/-- **`QFChartChoices` fails if `F` is algebraic over `k`.** A level asks for an element `ω` of a field `G ∈ Ext(F)` that is transcendental over a subfield `V ⊇ k` of `G` (`not_transcendental_of_isAlgebraic`). -/
theorem not_qfChartChoices_of_isAlgebraic [Algebra.IsAlgebraic k F] (W : ValuationSubring Ω) :
    ¬ QFChartChoices k F W := by
  intro h
  obtain ⟨G, hG, V, _Φ, _roots, _b, _t₁, _π, ω, _πV, _num, _den, hlev, _⟩ := h ∅ (by simp)
  exact not_transcendental_of_isAlgebraic hG.1 V ω hlev.2.2.2.2.2.2.1

omit [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] in
/-- **The residue hypothesis for `k = F`.** For `k = F`, the hypothesis `hres` of `T5QFChartSplit.qfChartCore_of_ringKrullDim` holds with `c = x`. -/
theorem hres_self (W : ValuationSubring Ω) :
    ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : F, W.valuation (algebraMap F Ω x - algebraMap F Ω c) < 1 :=
  fun x _ => ⟨x, by rw [sub_self, map_zero]; exact zero_lt_one⟩

end Counterexample

section Padic

open scoped NNReal

/-- The `2`-adic valuation of `ℚ_[2]`, with values in `ℝ≥0`, is not trivial: `v(2) = 1/2`. -/
theorem isNontrivial_valuation_padic_two :
    (NormedField.valuation (K := ℚ_[2])).IsNontrivial := by
  have h : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  refine ⟨⟨2, fun h0 => ?_, fun h1 => ?_⟩⟩
  · have := congrArg NNReal.toReal h0
    rw [NormedField.valuation_apply, coe_nnnorm, h] at this
    norm_num at this
  · have := congrArg NNReal.toReal h1
    rw [NormedField.valuation_apply, coe_nnnorm, h] at this
    norm_num at this

/-- **The hypotheses of `qfChartCore_of_ringKrullDim` do not give `QFChartChoices`.** Take `F = k = ℚ_[2]`, its `2`-adic valuation ring `V`, which has dimension 1, the algebraic closure `Ω` of `ℚ_[2]`, and a valuation subring `W` of `Ω` over `V`. Then `Ω` is algebraically closed and algebraic over `F`, the hypothesis on the residue field holds (`hres_self`), and `QFChartChoices` is false (`not_qfChartChoices_of_isAlgebraic`). -/
theorem exists_counterexample :
    ∃ (W : ValuationSubring (AlgebraicClosure ℚ_[2])) (V : ValuationSubring ℚ_[2]),
      W.comap (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2])) = V ∧ ringKrullDim V = 1 ∧
      (∀ x : ℚ_[2], W.valuation (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) x) = 1 →
        ∃ c : ℚ_[2], W.valuation (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) x -
          algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) c) < 1) ∧
      ¬ QFChartChoices ℚ_[2] ℚ_[2] W := by
  have := isNontrivial_valuation_padic_two
  set V := (NormedField.valuation (K := ℚ_[2])).valuationSubring
  obtain ⟨W, hW⟩ := ValuationSubring.exists_comap_eq (L := AlgebraicClosure ℚ_[2]) V
  exact ⟨W, V, hW, ringKrullDim_valuationSubring_eq_one _, hres_self W,
    not_qfChartChoices_of_isAlgebraic W⟩

end Padic

/-! ### The Krasner tower and the level -/

section Level

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-- **A Krasner tower of `t`** (Volume 9 of the handbook: Definition 9.96.1, (R0), (R1) and (R4), with Lemma 9.96.3, part 3, and Theorem 4.1.1). For each `y ≠ 0` there are a field `G ∈ Ext(F)`, a level `V` of `G` (`T5DenseTower.IsLevel`: `B ⊆ V`, `G = V(t)`, `t` transcendental over `V`, and M(`V`)) and an element `b ∈ V` such that each element of `V` lies in `F(b)` and `v(t - b) < v(y)`. In the handbook `V = V_n = U(b_n)` and `G = V_n(t₁) = F(b_n)`. This is a named statement, not an axiom. -/
def IsKrasnerTower (W : ValuationSubring Ω) (B : IntermediateField k F) (t : F) : Prop :=
  ∀ y : Ω, y ≠ 0 → ∃ G ∈ henselExt F W, ∃ V : IntermediateField k G, IsLevel W B t G V ∧
    ∃ b : V, (∀ z : V, (z : G) ∈ IntermediateField.adjoin F {(b : G)}) ∧
      W.valuation (algebraMap F Ω t - algebraMap G Ω (algebraMap V G b)) < W.valuation y

/-- **A Krasner tower is a dense tower** (Volume 9, Example 9.96.5 and Theorem 9.96.14 of the handbook). Forget `V ⊆ F(b)`. -/
theorem IsKrasnerTower.isDenseTower {B : IntermediateField k F} {t : F}
    (h : IsKrasnerTower W B t) : IsDenseTower W B t (henselExt F W) := by
  intro y hy
  obtain ⟨G, hG, V, hlev, b, -, hb⟩ := h y hy
  exact ⟨G, hG, V, hlev, b, hb⟩

/-- **The minimal polynomial of an element of `F^h`.** Let `G ∈ Ext(F)`, let `Ω` be algebraically closed, and let `b ∈ G`. The minimal polynomial `Φ` of `b` over `F` is monic and irreducible, and in `Ω[X]` it is the product of the factors `X - β` over its roots `β`, which are distinct because `b` is separable over `F` (`Singularity.henselizationOver_le_separableClosure`). The element `b` is one of the roots. -/
theorem exists_minpoly_of_mem_henselExt [IsAlgClosed Ω] {G : IntermediateField F Ω}
    (hG : G ∈ henselExt F W) (b : G) :
    ∃ (Φ : F[X]) (roots : Finset Ω), Φ.Monic ∧ Irreducible Φ ∧
      Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β) ∧ (b : Ω) ∈ roots := by
  classical
  have := hG.1
  have hbi : IsIntegral F (b : Ω) := IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite F b)
  have hsep : IsSeparable F (b : Ω) :=
    mem_separableClosure_iff.1 (henselizationOver_le_separableClosure W (hG.2 b.2))
  set Φ := minpoly F (b : Ω) with hΦ
  have hmon : (Φ.map (algebraMap F Ω)).Monic := (minpoly.monic hbi).map _
  have hnd : (Φ.map (algebraMap F Ω)).roots.Nodup := nodup_roots (Polynomial.Separable.map hsep)
  refine ⟨Φ, (Φ.map (algebraMap F Ω)).roots.toFinset, minpoly.monic hbi, minpoly.irreducible hbi,
    ?_, ?_⟩
  · rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic hmon
  · rw [Multiset.mem_toFinset, mem_roots hmon.ne_zero, IsRoot, eval_map, ← aeval_def,
      minpoly.aeval]

/-- **The level of Construction 9.96.9** (Volume 9 of the handbook: Construction 9.96.9, Steps 2 and 3, with Theorem 9.85.14, Step 2). Let `t ∈ F` be transcendental over `B ⊆ F` with `F = B(t)`, let `B` have elements `π ≠ 0` of arbitrarily small value, let `Ω` be algebraically closed, and let `t` have a Krasner tower (`IsKrasnerTower`). Then for each finite set `S ⊆ F^×` there is a level in the sense of `IsQFLevel`, with `t₁ = t`, on a field `G ∈ Ext(F)` and a level `V` of `G` in the sense of `T5DenseTower.IsLevel`.

The proof is Step 2 of the proof of Theorem 9.85.14, as in `T5DenseTower.hasPropertyMIn_of_isDenseTower`. The elements of `S` are quotients `P_s(t)/Q_s(t)` with polynomials over `B`. A bound `γ₁` makes the values of the Hasse derivatives constant near `t`. Then `π ∈ B` has `v(π) < γ₁`, and the level `b` has `v(t - b) < v(π)`. The polynomial `Φ` comes from `exists_minpoly_of_mem_henselExt`, and `ω = (t - b)/π`. -/
theorem exists_isQFLevel [IsAlgClosed Ω] (B : IntermediateField k F) {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    (htower : IsKrasnerTower W B t) (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevel W S V Φ roots b t π ω πV num den ∧ IsLevel W B t G V := by
  classical
  set ψ : B →+* Ω := (algebraMap F Ω).comp (algebraMap B F) with hψ
  set T := algebraMap F Ω t with hT
  -- Step 1: the elements of `S` as quotients of polynomials over `B`.
  have hrep : ∀ s : F, ∃ r q : B[X], s = aeval t r / aeval t q := by
    intro s
    have hs : s ∈ IntermediateField.adjoin B {t} := by
      rw [hadj]
      exact IntermediateField.mem_top
    rw [IntermediateField.mem_adjoin_simple_iff] at hs
    exact hs
  choose num den hnd using hrep
  have hev0 : ∀ H : B[X], H ≠ 0 → aeval t H ≠ 0 := fun H hH h => htr ⟨H, hH, h⟩
  have hnum0 : ∀ s ∈ S, num s ≠ 0 := by
    intro s hs h
    apply hS s hs
    rw [hnd s, h, map_zero, zero_div]
  have hden0 : ∀ s ∈ S, den s ≠ 0 := by
    intro s hs h
    apply hS s hs
    rw [hnd s, h, map_zero, div_zero]
  set Ps : Finset B[X] := S.image num ∪ S.image den with hPs
  have hPs0 : ∀ Q ∈ Ps, Q ≠ 0 := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
      exact hnum0 s hs
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hQ
      exact hden0 s hs
  -- Step 2: the approximation.
  have hDT : ∀ H : B[X], (H.map ψ).eval T = algebraMap F Ω (aeval t H) := by
    intro H
    rw [eval_map, aeval_def, hom_eval₂]
  have hDT0 : ∀ H : B[X], H ≠ 0 → (H.map ψ).eval T ≠ 0 := by
    intro H hH
    rw [hDT]
    exact (_root_.map_ne_zero _).mpr (hev0 H hH)
  set N := Ps.sup natDegree with hN
  let p : B[X] × ℕ → W.ValueGroup → Prop := fun Qi γ => hasseDeriv Qi.2 Qi.1 ≠ 0 →
    (∀ y : Ω, W.valuation (y - T) < γ → W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval y) =
      W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval T)) ∧
    (1 ≤ Qi.2 → γ * W.valuation (((hasseDeriv Qi.2 Qi.1).map ψ).eval T) ≤
      W.valuation ((Qi.1.map ψ).eval T))
  have hpmono : ∀ Qi γ γ', γ' ≤ γ → p Qi γ → p Qi γ' := by
    intro Qi γ γ' hγ hp hne
    obtain ⟨h1, h2⟩ := hp hne
    exact ⟨fun y hy => h1 y (hy.trans_le hγ),
      fun hi => le_trans (mul_le_mul_of_nonneg_right hγ zero_le) (h2 hi)⟩
  obtain ⟨γ₁, hγ₁0, hγ₁1, hγ₁⟩ := exists_common_bound (Ps ×ˢ Finset.range (N + 1)) p hpmono
    (by
      rintro ⟨Q, i⟩ hQi
      have hQ : Q ∈ Ps := (Finset.mem_product.mp hQi).1
      by_cases hne : hasseDeriv i Q = 0
      · exact ⟨1, one_ne_zero, fun h => absurd hne h⟩
      have hD0 := hDT0 _ hne
      have hQ0 := hDT0 _ (hPs0 Q hQ)
      obtain ⟨γc, hγc0, hγc⟩ := exists_valuation_eval_eq W.valuation _ hD0
      have hv0 : W.valuation (((hasseDeriv i Q).map ψ).eval T) ≠ 0 :=
        (W.valuation.ne_zero_iff).mpr hD0
      have hvQ0 : W.valuation ((Q.map ψ).eval T) ≠ 0 := (W.valuation.ne_zero_iff).mpr hQ0
      refine ⟨min γc (W.valuation ((Q.map ψ).eval T) /
        W.valuation (((hasseDeriv i Q).map ψ).eval T)), ?_, fun _ => ⟨fun y hy => ?_, fun _ => ?_⟩⟩
      · rcases min_choice γc (W.valuation ((Q.map ψ).eval T) /
          W.valuation (((hasseDeriv i Q).map ψ).eval T)) with h | h <;> rw [h]
        · exact hγc0
        · exact div_ne_zero hvQ0 hv0
      · exact hγc y (hy.trans_le (min_le_left _ _))
      · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le) ?_
        exact ((le_div_iff₀ (zero_lt_iff.mpr hv0)).mp le_rfl))
  have hall : ∀ Q ∈ Ps, ∀ i, p (Q, i) γ₁ := by
    intro Q hQ i
    by_cases hi : i ∈ Finset.range (N + 1)
    · exact hγ₁ (Q, i) (Finset.mem_product.mpr ⟨hQ, hi⟩)
    · intro hne
      exfalso
      apply hne
      rw [Finset.mem_range, not_lt] at hi
      have hdeg : Q.natDegree ≤ N := Finset.le_sup (f := natDegree) hQ
      exact hasseDeriv_eq_zero_of_lt_natDegree Q i (by omega)
  obtain ⟨y₁, hy₁⟩ := W.valuation_surjective γ₁
  have hy₁0 : y₁ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy₁
    exact hγ₁0 hy₁.symm
  obtain ⟨π, hπ0, hπv⟩ := hsmall y₁ hy₁0
  rw [hy₁] at hπv
  have hψπ : ψ π ≠ 0 := (_root_.map_ne_zero _).mpr (by exact_mod_cast hπ0)
  have hvπ0 : W.valuation (ψ π) ≠ 0 := (W.valuation.ne_zero_iff).mpr hψπ
  -- The level.
  obtain ⟨G, hG, V, hlev, b, hbF, hb⟩ := htower (ψ π) hψπ
  set φ := levelMap hlev.map_mem with hφ
  set yb := algebraMap G Ω (algebraMap V G b) with hyb
  have hclose : W.valuation (yb - T) < γ₁ := by
    rw [Valuation.map_sub_swap]
    exact hb.trans hπv
  have hval : ∀ Q ∈ Ps, ∀ i, hasseDeriv i Q ≠ 0 →
      W.valuation (((hasseDeriv i Q).map ψ).eval yb) =
        W.valuation (((hasseDeriv i Q).map ψ).eval T) :=
    fun Q hQ i hne => ((hall Q hQ i) hne).1 yb hclose
  have happrox : ∀ Q ∈ Ps, IsApprox (W.comap (algebraMap G Ω)) (Q.map φ) b (φ π) := by
    intro Q hQ
    have hQ0 : hasseDeriv 0 Q ≠ 0 := by rw [hasseDeriv_zero']; exact hPs0 Q hQ
    have hQb := hval Q hQ 0 hQ0
    rw [hasseDeriv_zero'] at hQb
    have hQb0 : W.valuation ((Q.map ψ).eval yb) ≠ 0 := by
      rw [hQb]
      exact (W.valuation.ne_zero_iff).mpr (hDT0 Q (hPs0 Q hQ))
    refine ⟨fun h => hQb0 ?_, fun i hi => ?_⟩
    · rw [← algebraMap_eval_map_levelMap hlev.map_mem, h, map_zero, map_zero, map_zero]
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ← ValuationSubring.valuation_le_one_iff]
    by_cases hne : hasseDeriv i Q = 0
    · rw [approxCoeff, hasseDeriv_map, hne, Polynomial.map_zero, eval_zero, zero_mul, zero_div,
        map_zero, map_zero, map_zero]
      exact zero_le
    have hcoe : algebraMap G Ω (algebraMap V G (approxCoeff (Q.map φ) b (φ π) i)) =
        ((hasseDeriv i Q).map ψ).eval yb * ψ π ^ i / (Q.map ψ).eval yb := by
      rw [approxCoeff, hasseDeriv_map, map_div₀, map_mul, map_pow, map_div₀, map_mul, map_pow,
        algebraMap_eval_map_levelMap hlev.map_mem, algebraMap_eval_map_levelMap hlev.map_mem]
      rfl
    rw [hcoe, map_div₀, map_mul, map_pow, hval Q hQ i hne, hQb,
      div_le_iff₀ (zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr (hDT0 Q (hPs0 Q hQ)))), one_mul]
    have hπ1 : W.valuation (ψ π) ≤ 1 := (hπv.trans_le hγ₁1).le
    calc W.valuation (((hasseDeriv i Q).map ψ).eval T) * W.valuation (ψ π) ^ i
        ≤ W.valuation (((hasseDeriv i Q).map ψ).eval T) * γ₁ :=
          mul_le_mul_of_nonneg_left ((pow_le_of_le_one zero_le hπ1 (by omega)).trans hπv.le)
            zero_le
      _ = γ₁ * W.valuation (((hasseDeriv i Q).map ψ).eval T) := mul_comm _ _
      _ ≤ W.valuation ((Q.map ψ).eval T) := ((hall Q hQ i) hne).2 hi
  have hφπ : φ π ≠ 0 := by
    intro h
    apply hψπ
    have : algebraMap G Ω (algebraMap V G (φ π)) = ψ π := rfl
    rw [← this, h, map_zero, map_zero]
  have hπG : algebraMap V G (φ π) ≠ 0 := (_root_.map_ne_zero _).mpr hφπ
  -- The element `ω = (t - b) / π`.
  set ω : G := (algebraMap F G t - algebraMap V G b) / algebraMap V G (φ π) with hω
  have hlin : aeval ω (C b + C (φ π) * X) = algebraMap F G t := by
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, hω]
    field_simp
    ring
  have hw : (W.comap (algebraMap G Ω)).valuation ω < 1 := by
    rw [valuation_comap_lt_one_iff, hω, map_div₀, map_sub, Valuation.map_div]
    change W.valuation (T - yb) / W.valuation (ψ π) < 1
    rw [div_lt_iff₀ (zero_lt_iff.mpr hvπ0), one_mul]
    exact hb
  have htrω : Transcendental V ω := by
    have h := hlev.transcendental
    rw [← hlin] at h
    exact (transcendental_aeval_iff.1 h).1
  have hgen : ∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q := by
    intro z
    have hz : z ∈ IntermediateField.adjoin V {algebraMap F G t} := by
      rw [hlev.adjoin_eq]
      exact IntermediateField.mem_top
    obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hz
    exact ⟨r.comp (C b + C (φ π) * X), q.comp (C b + C (φ π) * X), by
      rw [aeval_comp, aeval_comp, hlin]⟩
  -- The polynomial in `b`.
  have hbV : ∀ z : V, ∃ H : F[X], (z : G) = aeval (b : G) H := by
    have := hG.1
    have hbi : IsIntegral F (b : G) := IsIntegral.of_finite F _
    intro z
    have hz := hbF z
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hbi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨H, hH⟩ := hz
    exact ⟨H, hH.symm⟩
  -- The polynomial `Φ`.
  obtain ⟨Φ, roots, hmon, hirr, hmap, hroot⟩ := exists_minpoly_of_mem_henselExt hG (b : G)
  have hπF : (π : F) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  refine ⟨G, hG, V, Φ, roots, b, π, ω, φ π, fun s => (num s).map φ, fun s => (den s).map φ,
    ⟨hmon, hirr, hmap, hroot, hπF, ?_, htrω, hgen, hw, hbV, rfl, ?_, ?_, ?_⟩, hlev⟩
  · show algebraMap F G t = algebraMap V G b + algebraMap V G (φ π) * ω
    rw [← hlin, map_add, map_mul, aeval_C, aeval_C, aeval_X]
  · intro s _
    rw [aeval_map_levelMap, aeval_map_levelMap, ← map_div₀, ← hnd s]
  · intro s hs
    exact happrox _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
  · intro s hs
    exact happrox _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))

end Level

/-! ### The state -/

section State

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-- **A monomial goes to a later state** (Volume 9, rule (D) of Definition 3.45.2 of the handbook). Let `(R, u)` be a later state of `(A, D)`. Then each monomial of `(A, D)` is a monomial of `(R, u)`: the elements of `D` are monomials of `(R, u)`, and a unit of `A` is a unit of `R ⊇ A`. -/
theorem isMonomial_of_isLaterState {K : Type*} [Field K] [Algebra k K] {Vv : ValuationSubring K}
    {A R : Subalgebra k K} {D : Finset A} {u : Finset R} (hL : IsLaterState Vv A D R u) {s : K}
    (hs : IsMonomial A D s) : IsMonomial R u s := by
  obtain ⟨hst, hle, hD⟩ := hL
  obtain ⟨c, hc, a, rfl⟩ := hs
  have hu0 : ∀ x ∈ u, (x : K) ≠ 0 := fun x hx => hst.ne_zero hx
  refine IsMonomial.mul hu0 ?_ (IsMonomial.prod_zpow hu0 D (fun x : A => (x : K)) a hD)
  exact isMonomial_of_inv_mem (hle c.2) (hle (inv_mem_of_isUnit hc)) (ne_zero_of_isUnit hc)

/-- **Divisibility goes to a larger ring.** If `s` divides `s'` in `A` and `A ⊆ R`, then `s` divides `s'` in `R`. -/
theorem isTotallyOrderedByDivisibility_mono {K : Type*} [Field K] [Algebra k K]
    {A R : Subalgebra k K} (hle : A ≤ R) {S : Finset K} (h : IsTotallyOrderedByDivisibility A S) :
    IsTotallyOrderedByDivisibility R S := fun s hs s' hs' =>
  (h s hs s' hs').imp (fun h => hle h) (fun h => hle h)

variable (W) in
/-- **The charts of a level** (Volume 9 of the handbook: Corollary 3.58.15, as Construction 9.96.9, Step 12, and Proposition 9.96.10, part 1, use it). Each state `(A, D)` of `V` has a later state `(R_V, u)` with a regular system of parameters `(u, w)`, `w ∉ u`, such that the elements of `u` come from `F` and the predicate `P` holds. In the handbook `R_V = R_K[ξ]_{(𝔪_K, ξ)}` with the regular system of parameters `(y₁, …, y_m, ξ)` and `y ⊆ K₀ ⊆ F`. The predicate `P` lets a proof of the other choices of `QFChartChoices` ask for more of the state; take `P = True` for `IsQFState` alone. This is a named statement, not an axiom. -/
def IsQFChartRefinement {G : IntermediateField F Ω} (V : IntermediateField k G)
    (P : ∀ RV : Subalgebra k V, Finset RV → RV → Prop) : Prop :=
  ∀ (A : Subalgebra k V) (D : Finset A),
    IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) A D →
    ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
      IsLaterState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) A D RV u ∧
      IsRegularSystemOfParameters (insert wV u) ∧ wV ∉ u ∧
      (∀ y ∈ u, ∃ f : F, algebraMap F G f = ((y : V) : G)) ∧ P RV u wV

/-- **The state of Lemma 9.100.5, parts 1 and 2** (Volume 9 of the handbook, with Theorem 9.85.14, Step 3, and Construction 9.96.9, Steps 6 and 12). Let M(`V`) hold, let the charts of `V` refine each state (`IsQFChartRefinement`), and let `Σ_V ⊆ V^×` be finite. Then there is a state `(R_V, u)` with `IsQFState` for `Σ_V` and with `P`. M(`V`) gives a state in which the elements of `Σ_V` are monomials and `Σ_V` is totally ordered by divisibility, and `IsQFChartRefinement` gives a later state of the required form. -/
theorem exists_isQFState {G : IntermediateField F Ω} {V : IntermediateField k G}
    (hM : HasPropertyM k ((W.comap (algebraMap G Ω)).comap (algebraMap V G)))
    {P : ∀ RV : Subalgebra k V, Finset RV → RV → Prop} (hR : IsQFChartRefinement W V P)
    {sigV : Finset V} (hsig : ∀ x ∈ sigV, x ≠ 0) :
    ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
      IsQFState W RV u wV sigV ∧ P RV u wV := by
  obtain ⟨⟨A, D, hA⟩, hstep⟩ := hM
  obtain ⟨A', D', hL, hmono, hord⟩ := hstep A D hA sigV hsig
  obtain ⟨RV, hloc, u, wV, hL', hrsop, hwu, hu, hP⟩ := hR A' D' hL.1
  exact ⟨RV, hloc, u, wV, ⟨hL'.1, hrsop, hwu, hu, fun x hx => isMonomial_of_isLaterState hL'
    (hmono x hx), isTotallyOrderedByDivisibility_mono hL'.2.1 hord⟩, hP⟩

end State

/-! ### The level and the state together -/

section Both

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-- **The level and the state of Construction 9.96.9** (Volume 9 of the handbook: Construction 9.96.9, Steps 2, 3, 6 and 12, Theorem 9.85.14, Steps 2 and 3, and Lemma 9.100.5, parts 1 and 2). Under the hypotheses of `exists_isQFLevel`, let the charts of each level refine each state (`IsQFChartRefinement`, with a predicate `P` that may depend on the level). Then for each finite set `S ⊆ F^×` there are a field `G ∈ Ext(F)` and a level with `IsQFLevel`, and for this level a state with `IsQFState` for `Σ_V` and with `P`. The elements of `Σ_V` are not zero, because the polynomials of the level do not vanish at `b` (`T5ChartSolves.ne_zero_of_mem_sigmaV`). -/
theorem exists_isQFLevel_isQFState [IsAlgClosed Ω] (B : IntermediateField k F) {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    (htower : IsKrasnerTower W B t)
    {P : ∀ (G : IntermediateField F Ω) (V : IntermediateField k G) (RV : Subalgebra k V),
      Finset RV → RV → Prop}
    (hchart : ∀ G ∈ henselExt F W, ∀ V : IntermediateField k G, IsLevel W B t G V →
      IsQFChartRefinement W V (P G V))
    (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevel W S V Φ roots b t π ω πV num den ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ P G V RV u wV := by
  obtain ⟨G, hG, V, Φ, roots, b, π, ω, πV, num, den, hlevel, hlev⟩ :=
    exists_isQFLevel B htr hadj hsmall htower S hS
  have hsig : ∀ x ∈ sigmaV S num den b πV, x ≠ 0 :=
    ne_zero_of_mem_sigmaV (fun s hs => (hlevel.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1)
      (fun s hs => (hlevel.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).1)
  exact ⟨G, hG, V, Φ, roots, b, π, ω, πV, num, den, hlevel,
    exists_isQFState hlev.hasPropertyM (hchart G hG V hlev) hsig⟩

/-- **The level and the state in rank one** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5, parts 1 and 2, in Setting (H)). Let `Ω` be algebraically closed and algebraic over `F`, and let the restriction of `W` to `F` be a valuation ring of dimension 1, as in `T5QFChartSplit.qfChartCore_of_ringKrullDim`. Let `t ∈ F` be transcendental over `B ⊆ F` with `F = B(t)`, and let some `e ∈ B^×` have `v(e) < 1`. Under `IsKrasnerTower` and `IsQFChartRefinement` the conclusion of `exists_isQFLevel_isQFState` holds. The powers of `e` have arbitrarily small value (`T5DenseTower.exists_valuation_lt_of_rankOne`). -/
theorem exists_isQFLevel_isQFState_of_ringKrullDim [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    {Vf : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = Vf) (hV : ringKrullDim Vf = 1)
    (B : IntermediateField k F) {t : F} (htr : Transcendental B t)
    (hadj : IntermediateField.adjoin B {t} = ⊤) {e : B} (he0 : e ≠ 0)
    (he : W.valuation (algebraMap F Ω e) < 1) (htower : IsKrasnerTower W B t)
    {P : ∀ (G : IntermediateField F Ω) (V : IntermediateField k G) (RV : Subalgebra k V),
      Finset RV → RV → Prop}
    (hchart : ∀ G ∈ henselExt F W, ∀ V : IntermediateField k G, IsLevel W B t G V →
      IsQFChartRefinement W V (P G V))
    (S : Finset F) (hS : ∀ s ∈ S, s ≠ 0) :
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevel W S V Φ roots b t π ω πV num den ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ P G V RV u wV :=
  exists_isQFLevel_isQFState B htr hadj
    (exists_valuation_lt_of_rankOne (hW ▸ hV) he0 he) htower hchart S hS

end Both

end T5QFLevelState

end Singularity
