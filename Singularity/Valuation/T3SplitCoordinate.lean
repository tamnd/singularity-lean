/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3MoveCoordinate
import Singularity.Valuation.T3QuotedInputs
import Singularity.Valuation.T1ConjugateSwap
import Singularity.Valuation.TaylorDominantIndex
import Singularity.Valuation.T3SplitCriterion
import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# Split coordinates and their values

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K2. It proves Lemma 7.4.36 (the radius of a coordinate), Lemma 7.4.38, part 2 (split coordinates), and Proposition 7.4.40 (the values at a split coordinate), with its new part 5, the affine approximation, of Volume 9 of the handbook. Theorem 7.4.41 (the tame descent of a topological generator) uses part 5. The quoted input [Tem13, Proposition 3.1.7] (Theorem 7.4.37) and its Corollary 3.1.11 (Lemma 7.4.38, part 1) are proved in `Singularity.Valuation.T3SplitCriterion` (box K3).

## Main definitions

* `Singularity.T3SplitCoordinate.IsSplitAt l W D`: Definition 7.4.35, part 3, in multiplicative notation. The real number `D > 0` is the distance from `W` to `l` and to the algebraic closure of `l`: each `c` algebraic over `l` has `D < v (W - c)`, and for each `ε > D` some `c ∈ l` has `v (W - c) < ε`.
* `Singularity.T3SplitCoordinate.Close W D P`: the property `P` holds for each `c` close to `W`, that is, for each `c` with `D < v (W - c) < g` for some fixed `g > D`.
* `Singularity.T3SplitCoordinate.beta l W f i`: the value `v (f^[i](W))` of the Hasse derivative `f^[i]` at `W`. In the handbook this is `β_i(f)` in additive notation.

## Main results

* `Singularity.T3SplitCoordinate.IsSplitAt.close_stable`: Proposition 7.4.40, part 1 (stable values).
* `Singularity.T3SplitCoordinate.IsSplitAt.taylor` and `Singularity.T3SplitCoordinate.IsSplitAt.mul_pow_eq`: Proposition 7.4.40, part 2 (the Taylor value and the distance of `f(W)`).
* `Singularity.T3SplitCoordinate.IsSplitAt.exists_aeval_lt` and `Singularity.T3SplitCoordinate.IsSplitAt.exists_aeval_lt_of_mem_closure`: Proposition 7.4.40, part 3 (density of the polynomials in `W`).
* `Singularity.T3SplitCoordinate.exists_affine`: Proposition 7.4.40, parts 4 and 5, for two split coordinates at the same distance. The proof shows `J = 1` as in part 4 and then gives `a, b ∈ l` with `v a = 1` and `v (W' - (a W + b)) < D`.
* `Singularity.T3SplitCoordinate.exists_affine_of_mem_closure`: the same, when `W` and `W'` are coordinates of the same closed field.
* `Singularity.T3SplitCoordinate.IsSplitAt.of_close` and `Singularity.T3SplitCoordinate.IsSplitAt.mul_add`: a close element and an affine change `a W + b` of a split coordinate are split coordinates.
* `Singularity.T3SplitCoordinate.IsSplitAt.unique` and `Singularity.T3SplitCoordinate.IsSplitAt.eq_of_forall`: the distance of a split coordinate is unique, and it depends only on the values `v (W - c)` with `c ∈ l`.
* `Singularity.T3SplitCoordinate.gaussNorm_le_absV_eval`: the lemma of Gauss at a point, with the Gauss norm of Mathlib (Step 4 of the proof of Lemma 7.4.36).
* `Singularity.T3SplitCoordinate.valuation_sub_ne_of_isAlgApprox` and `Singularity.T3SplitCoordinate.exists_radius`: Lemma 7.4.36 (the radius of a coordinate of a field of type 4 is positive, and no algebraic element attains it).
* `Singularity.T3SplitCoordinate.exists_isSplitAt` and `Singularity.T3SplitCoordinate.exists_isSplitAt_of_isAlgClosed`: Lemma 7.4.38, part 2 (each coordinate of a split field of type 4 is split). The second form uses part 1, `T3SplitCriterion.isSplitOver_iff`, which rests on [Tem13, Proposition 3.1.7].

## The proof

We use the multiplicative notation of `Valued Ω ℝ≥0`: a small value means a small distance. The handbook writes `ν = -log v`. A split coordinate `W` at the distance `D` has `D < v (W - c)` for each `c` algebraic over `l`, and the values `v (W - c)` with `c ∈ l` come arbitrarily close to `D`.

Part 1. Write `h` as a constant times the product of the `X - r` over its roots `r`. The roots are algebraic over `l`, so `v (W - r) > D`. For `c` with `v (W - c) < v (W - r)` for each root `r`, the estimate `Near` of `T3MoveCoordinate` gives `v (h(c) - h(W)) < v (h(W))`.

Part 2. Let `m` be the largest of the values `β_i D^i` for `1 ≤ i ≤ deg f`, and let `J` be the largest index that attains it. For `γ` a little larger than `D`, the term of index `J` is the only largest term of `β_i γ^i`: for the indices with a smaller value at `D` this is continuity, and for the other indices `i < J` it is the inequality `(γ / D)^i < (γ / D)^J`. With part 1 for the Hasse derivatives, the Taylor formula gives `v (f(W) - f(c)) = β_J v (W - c)^J` for `c` close to `W`. If `f(W)` has the distance `D'` to `l` in the same sense, then `β_J D^J = D'`. Indeed, `β_J D^J < D'` contradicts `f(c) ∈ l`, and `D' < β_J D^J` contradicts part 1 for `f - d`, with `d ∈ l` close to `f(W)`.

Part 3. An element `r(W)/s(W)` of `l(W)` is the limit of `r(W) t⁻¹ Σ_{i < N} e^i`, with `t = s(c)` for `c` close to `W` and `e = 1 - t⁻¹ s(W)`, because `v e < 1` by part 1.

Parts 4 and 5. Take `g` with `v (W - g(W')) < D`, then `ε ≤ D` so small that each term of the Taylor expansion of `g` at `W'` with the step `ε` is less than `D`, then `f` with `v (W' - f(W)) < ε`. For `c ∈ l` close to `W`, with `γ = v (W - c)`, the element `e = f(c) ∈ l` has `v (W' - e) = β_{J_1}(f) γ^{J_1}`, and so `γ = v (W - g(f(c))) = K γ^{J_1 J_2}` for a constant `K`. Two values of `γ` give `J_1 J_2 = 1`. So `J_1 = 1`, `β_1(f) = 1` and `β_i(f) D^i < D` for `i ≥ 2`. Then `a = f^[1](c)` and `b = f(c) - c a` for `c` close enough to `W` give the claim.

## The scope

* Definition 7.4.35, part 3, asks that `W` is a coordinate of a closed field `L` over a closed field `l`. The results of this file need less: `IsSplitAt l W D` for the distances, and the conditions `W' ∈ closure (l(W))` and `W ∈ closure (l(W'))` for parts 4 and 5. The field `l` need not be closed.
* Part 4 is proved in the case `δ = δ'` that part 5 uses. The general case of part 4, with two different distances, is not in this file.
* Lemma 7.4.36 uses the predicate `T3QuotedInputs.IsOneDimTypeFour` of box K1. Its proof uses only two of its conditions: `L` is not in the closure of the algebraic closure of `l`, and each nonzero element of `L` has an algebraic element at a smaller distance than its value (`IsAlgApprox`). The proof that no algebraic element attains the radius uses the Gauss norm of the polynomial `f(X + β) - α` in place of the factorization of Step 4 of the handbook.
* Lemma 7.4.38, part 1, is `T3SplitCriterion.isSplitOver_iff` (box K3). Part 2 is `exists_isSplitAt` in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Definition 7.4.35, Lemmas 7.4.36 and 7.4.38, and Proposition 7.4.40.
* The handbook, Volume 9, Section 4.5: Lemmas 4.5.6, 4.5.7, 4.5.8 and 4.5.11.
* [Tem13] M. Temkin, Inseparable local uniformization, J. Algebra 373 (2013), 65-119, Section 3.1, Proposition 3.1.7 (arXiv:0804.1554, p. 34).
-/

open scoped NNReal Polynomial Topology

open Polynomial IntermediateField Finset Filter

namespace Singularity

namespace T3SplitCoordinate

open T3MoveCoordinate (Near near_self)

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

section Basic

/-- **A split coordinate** (Definition 7.4.35, part 3, of the handbook), in multiplicative notation. The number `D > 0` is the distance from `W` to `l` and to the algebraic closure of `l`: each `c` algebraic over `l` has `D < v (W - c)`, and for each `ε > D` some `c ∈ l` has `v (W - c) < ε`. In additive notation, `δ_W = dist(W, l) = dist(W, l̃)` is a real number, and no `c ∈ l̃` attains it. -/
structure IsSplitAt (l : Subfield Ω) (W : Ω) (D : ℝ≥0) : Prop where
  /-- The distance is a real number: `D > 0`. -/
  pos : 0 < D
  /-- No element algebraic over `l` comes as close to `W` as `D`. -/
  far : ∀ c : Ω, IsAlgebraic l c → D < Valued.v (W - c)
  /-- Elements of `l` come arbitrarily close to `D`. -/
  near : ∀ ε : ℝ≥0, D < ε → ∃ c ∈ l, Valued.v (W - c) < ε

/-- **Close to `W`.** The property `P` holds for each `c` with `D < v (W - c) < g`, for some fixed `g > D`. For `c ∈ l` and a split coordinate `W` the lower bound holds, so this is the phrase "for `c` close to `W`" of the handbook. -/
def Close (W : Ω) (D : ℝ≥0) (P : Ω → Prop) : Prop :=
  ∃ g : ℝ≥0, D < g ∧ ∀ c : Ω, D < Valued.v (W - c) → Valued.v (W - c) < g → P c

variable {W : Ω} {D : ℝ≥0} {P Q : Ω → Prop}

theorem Close.and (hP : Close W D P) (hQ : Close W D Q) : Close W D fun c => P c ∧ Q c := by
  obtain ⟨g₁, h₁, hP⟩ := hP
  obtain ⟨g₂, h₂, hQ⟩ := hQ
  exact ⟨min g₁ g₂, lt_min h₁ h₂, fun c hc hc' =>
    ⟨hP c hc (hc'.trans_le (min_le_left _ _)), hQ c hc (hc'.trans_le (min_le_right _ _))⟩⟩

theorem Close.mono (hP : Close W D P) (h : ∀ c, P c → Q c) : Close W D Q := by
  obtain ⟨g, hg, hP⟩ := hP
  exact ⟨g, hg, fun c hc hc' => h c (hP c hc hc')⟩

theorem close_of_forall (h : ∀ c, P c) : Close W D P :=
  ⟨D + 1, lt_add_one D, fun c _ _ => h c⟩

theorem close_gt : Close W D fun c => D < Valued.v (W - c) :=
  ⟨D + 1, lt_add_one D, fun _ h _ => h⟩

theorem close_finset {ι : Type*} (s : Finset ι) {R : ι → Ω → Prop}
    (h : ∀ i ∈ s, Close W D (R i)) : Close W D fun c => ∀ i ∈ s, R i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact close_of_forall fun c i hi => by simp at hi
  | insert a s _ ih =>
    refine ((h a (mem_insert_self a s)).and (ih fun i hi => h i (mem_insert_of_mem hi))).mono ?_
    intro c hc i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hc.1
    · exact hc.2 i hi

/-- A property of the values `γ` near `D` holds for the `c` close to `W`. -/
theorem close_of_eventually {R : ℝ≥0 → Prop} (h : ∀ᶠ γ in 𝓝 D, R γ) :
    Close W D fun c => R (Valued.v (W - c)) := by
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds h ⟨D + 1, lt_add_one D⟩
  exact ⟨u, hu, fun c h₁ h₂ => hsub ⟨h₁.le, h₂⟩⟩

omit [Valued Ω ℝ≥0] in
/-- An element of `l` is algebraic over `l`. -/
theorem isAlgebraic_of_mem {l : Subfield Ω} {c : Ω} (hc : c ∈ l) : IsAlgebraic l c :=
  isAlgebraic_algebraMap (⟨c, hc⟩ : l)

omit [Valued Ω ℝ≥0] in
/-- The value of a polynomial over `l` at an element of `l` is in `l`. -/
theorem eval_map_mem {l : Subfield Ω} (f : l[X]) {c : Ω} (hc : c ∈ l) :
    (f.map (algebraMap l Ω)).eval c ∈ l := by
  show (f.map (algebraMap l Ω)).eval (algebraMap l Ω ⟨c, hc⟩) ∈ l
  rw [eval_map, eval₂_hom]
  exact (f.eval ⟨c, hc⟩).2

theorem valuation_sub_lt {x y z : Ω} {ε : ℝ≥0} (h₁ : Valued.v (x - y) < ε)
    (h₂ : Valued.v (y - z) < ε) : Valued.v (x - z) < ε := by
  have := Valuation.map_add (Valued.v : Valuation Ω ℝ≥0) (x - y) (y - z)
  rw [sub_add_sub_cancel] at this
  exact this.trans_lt (max_lt h₁ h₂)

theorem valuation_sub_eq_of_lt {x y z : Ω} (h : Valued.v (x - y) < Valued.v (y - z)) :
    Valued.v (x - z) = Valued.v (y - z) :=
  Valuation.map_eq_of_sub_lt _ (by rwa [sub_sub_sub_cancel_right])

variable {l : Subfield Ω}

theorem IsSplitAt.exists_lt (hW : IsSplitAt l W D) {g : ℝ≥0} (hg : D < g) :
    ∃ c ∈ l, D < Valued.v (W - c) ∧ Valued.v (W - c) < g := by
  obtain ⟨c, hc, hcg⟩ := hW.near g hg
  exact ⟨c, hc, hW.far c (isAlgebraic_of_mem hc), hcg⟩

theorem IsSplitAt.close_exists (hW : IsSplitAt l W D) (hP : Close W D P) : ∃ c ∈ l, P c := by
  obtain ⟨g, hg, hP⟩ := hP
  obtain ⟨c, hc, h₁, h₂⟩ := hW.exists_lt hg
  exact ⟨c, hc, hP c h₁ h₂⟩

/-- Two elements of `l` close to `W` with different values `v (W - c)`. -/
theorem IsSplitAt.close_exists_two (hW : IsSplitAt l W D) (hP : Close W D P) :
    ∃ c₁ ∈ l, ∃ c₂ ∈ l, P c₁ ∧ P c₂ ∧ D < Valued.v (W - c₁) ∧ D < Valued.v (W - c₂) ∧
      Valued.v (W - c₁) ≠ Valued.v (W - c₂) := by
  obtain ⟨g, hg, hP⟩ := hP
  obtain ⟨c₁, h₁, a₁, b₁⟩ := hW.exists_lt hg
  obtain ⟨c₂, h₂, a₂, b₂⟩ := hW.exists_lt a₁
  exact ⟨c₁, h₁, c₂, h₂, hP c₁ a₁ b₁, hP c₂ a₂ (b₂.trans b₁), a₁, a₂, b₂.ne'⟩

/-- A split coordinate is transcendental over `l`. -/
theorem IsSplitAt.transcendental (hW : IsSplitAt l W D) : Transcendental l W := fun h => by
  have := hW.far W h
  rw [sub_self, map_zero] at this
  exact absurd this (not_lt.2 zero_le)

/-- **The distance is determined by the values over `l`.** Let `W` be split at the distance `D` and `W'` at the distance `D'`. If each value `v (W' - c)` with `c ∈ l` is a value `v (W - c')` with `c' ∈ l`, and conversely, then `D = D'`. -/
theorem IsSplitAt.eq_of_forall {W' : Ω} {D' : ℝ≥0} (hW : IsSplitAt l W D)
    (hW' : IsSplitAt l W' D')
    (h : ∀ c ∈ l, ∃ c' ∈ l, Valued.v (W' - c) = Valued.v (W - c'))
    (h' : ∀ c ∈ l, ∃ c' ∈ l, Valued.v (W - c) = Valued.v (W' - c')) : D = D' := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · obtain ⟨c, hc, hcD⟩ := hW'.near D hlt
    obtain ⟨c', hc', e⟩ := h c hc
    exact absurd (hW.far c' (isAlgebraic_of_mem hc')) (not_lt.2 (e ▸ hcD).le)
  · obtain ⟨c, hc, hcD⟩ := hW.near D' hlt
    obtain ⟨c', hc', e⟩ := h' c hc
    exact absurd (hW'.far c' (isAlgebraic_of_mem hc')) (not_lt.2 (e ▸ hcD).le)

/-- **The distance of a split coordinate is unique.** -/
theorem IsSplitAt.unique {D' : ℝ≥0} (hW : IsSplitAt l W D) (hW' : IsSplitAt l W D') : D = D' :=
  hW.eq_of_forall hW' (fun c hc => ⟨c, hc, rfl⟩) fun c hc => ⟨c, hc, rfl⟩

end Basic

section Stable

variable [IsAlgClosed Ω] {W : Ω} {D : ℝ≥0} {l : Subfield Ω}

/-- **The estimate at the roots.** Let `g ≤ v (W - r)` for each root `r` of `h`, and let `v (c - W) < g`. Then `v (h(c) - h(W)) * g ≤ v (c - W) * v (h(W))`. -/
theorem near_eval (h : Polynomial Ω) {c : Ω} {g : ℝ≥0}
    (hr : ∀ r ∈ h.roots, g ≤ Valued.v (W - r)) (hc : Valued.v (c - W) < g) :
    Near g (Valued.v (c - W)) (h.eval c) (h.eval W) := by
  by_cases h0 : h = 0
  · simp [h0, near_self]
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := h)
    IsAlgClosed.card_roots_eq_natDegree
  have hev : ∀ z : Ω, h.eval z = h.leadingCoeff * (h.roots.map fun r => z - r).prod := fun z => by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun r _ => by simp
  rw [hev c, hev W]
  refine (near_self _).mul hc (T3MoveCoordinate.Near.multiset_prod hc _ _ _ fun r hr' => ?_)
  unfold Near
  rw [sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (hr r hr') zero_le

/-- **Stable values at the roots.** If `v (W - c) < v (W - r)` for each root `r` of `h` and `h(W) ≠ 0`, then `v (h(c) - h(W)) < v (h(W))`. -/
theorem valuation_eval_sub_lt {h : Polynomial Ω} (h0 : h.eval W ≠ 0) {c : Ω}
    (hr : ∀ r ∈ h.roots, Valued.v (W - c) < Valued.v (W - r)) :
    Valued.v (h.eval c - h.eval W) < Valued.v (h.eval W) := by
  classical
  obtain ⟨g, hg, hgr⟩ : ∃ g : ℝ≥0, Valued.v (c - W) < g ∧
      ∀ r ∈ h.roots, g ≤ Valued.v (W - r) := by
    by_cases he : h.roots.toFinset.Nonempty
    · obtain ⟨r₀, hr₀, hmin⟩ := h.roots.toFinset.exists_min_image (fun r => Valued.v (W - r)) he
      refine ⟨Valued.v (W - r₀), ?_, fun r hr' => hmin r (Multiset.mem_toFinset.2 hr')⟩
      rw [Valuation.map_sub_swap]
      exact hr r₀ (Multiset.mem_toFinset.1 hr₀)
    · exact ⟨Valued.v (c - W) + 1, lt_add_one _, fun r hr' =>
        absurd ⟨r, Multiset.mem_toFinset.2 hr'⟩ he⟩
  exact (near_eval h hgr hg).valuation_lt hg h0

/-- **Stable values** (Proposition 7.4.40, part 1, of the handbook; Lemma 4.5.6 for closures). Let `W` be a split coordinate and `f ≠ 0` a polynomial over `l`. For `c` close to `W`, `v (f(c) - f(W)) < v (f(W))`. In additive notation, `f(W) = f(c)(1 + ε)` with `ν(ε) > 0`. -/
theorem IsSplitAt.close_stable (hW : IsSplitAt l W D) {f : l[X]} (hf : f ≠ 0) :
    Close W D fun c => Valued.v ((f.map (algebraMap l Ω)).eval c -
      (f.map (algebraMap l Ω)).eval W) < Valued.v ((f.map (algebraMap l Ω)).eval W) := by
  classical
  set F := f.map (algebraMap l Ω) with hFdef
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap l Ω).injective).2 hf
  have hFW : F.eval W ≠ 0 := fun h0 =>
    hW.transcendental ⟨f, hf, by rw [aeval_def, eval₂_eq_eval_map]; exact h0⟩
  have hrt : ∀ r ∈ F.roots, D < Valued.v (W - r) := fun r hr =>
    hW.far r ⟨f, hf, by rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hF0).1 hr⟩
  have := close_finset (W := W) (D := D) F.roots.toFinset
    (R := fun r c => Valued.v (W - c) < Valued.v (W - r))
    fun r hr => ⟨_, hrt r (Multiset.mem_toFinset.1 hr), fun c _ h => h⟩
  exact this.mono fun c hc => valuation_eval_sub_lt hFW fun r hr => hc r (Multiset.mem_toFinset.2 hr)

/-- Stable values, in the form `v (f(c)) = v (f(W))`. -/
theorem IsSplitAt.close_valuation_eq (hW : IsSplitAt l W D) (f : l[X]) :
    Close W D fun c => Valued.v ((f.map (algebraMap l Ω)).eval c) =
      Valued.v ((f.map (algebraMap l Ω)).eval W) := by
  by_cases hf : f = 0
  · exact close_of_forall fun c => by simp [hf]
  exact (hW.close_stable hf).mono fun c hc => Valuation.map_eq_of_sub_lt _ hc

end Stable

section Taylor

variable {W : Ω} {D : ℝ≥0} {l : Subfield Ω}

/-- **The value `β_i(f)`** of the handbook, in multiplicative notation: the value of the Hasse derivative `f^[i]` at `W`. -/
noncomputable def beta (l : Subfield Ω) (W : Ω) (f : l[X]) (i : ℕ) : ℝ≥0 :=
  Valued.v ((hasseDeriv i (f.map (algebraMap l Ω))).eval W)

/-- An inequality of values: if `a D^i = b D^J` with `i < J` and `D < γ`, then `a γ^i < b γ^J`. -/
theorem mul_pow_lt_of_eq {a b D γ : ℝ≥0} {i J : ℕ} (hD : 0 < D) (hb : b ≠ 0) (hDγ : D < γ)
    (hiJ : i < J) (heq : a * D ^ i = b * D ^ J) : a * γ ^ i < b * γ ^ J := by
  obtain ⟨k, rfl⟩ : ∃ k, J = i + (k + 1) := ⟨J - i - 1, by omega⟩
  have hDi : 0 < D ^ i := pow_pos hD i
  have hγ : 0 < γ := hD.trans hDγ
  refine lt_of_mul_lt_mul_right ?_ hDi.le
  calc a * γ ^ i * D ^ i = a * D ^ i * γ ^ i := by ring
    _ = b * D ^ (i + (k + 1)) * γ ^ i := by rw [heq]
    _ = b * γ ^ i * D ^ i * D ^ (k + 1) := by ring
    _ < b * γ ^ i * D ^ i * γ ^ (k + 1) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hDγ zero_le (by omega))
          (mul_pos (mul_pos (pos_iff_ne_zero.2 hb) (pow_pos hγ i)) hDi)
    _ = b * γ ^ (i + (k + 1)) * D ^ i := by ring

theorem continuousAt_mul_pow (a : ℝ≥0) (i : ℕ) (x : ℝ≥0) :
    ContinuousAt (fun γ : ℝ≥0 => a * γ ^ i) x :=
  (continuous_const.mul (continuous_pow i)).continuousAt

omit [Valued Ω ℝ≥0] in
/-- The top Hasse derivative of a polynomial is its leading coefficient. -/
theorem eval_hasseDeriv_natDegree (F : Polynomial Ω) (x : Ω) :
    (hasseDeriv F.natDegree F).eval x = F.leadingCoeff := by
  have h : (hasseDeriv F.natDegree F).natDegree ≤ 0 :=
    (natDegree_hasseDeriv_le F F.natDegree).trans (by omega)
  rw [eq_C_of_natDegree_le_zero h, eval_C, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul]
  rfl

variable [IsAlgClosed Ω]

/-- **The Taylor value** (Proposition 7.4.40, part 2, of the handbook; Lemma 4.5.7 for closures). Let `W` be a split coordinate at the distance `D`, and let `f` be a nonconstant polynomial over `l`. Let `J` be the largest index `1 ≤ J ≤ deg f` at which `β_i(f) D^i` is largest. Then `β_J(f) ≠ 0`, and for `c` close to `W` we have `v (f(W) - f(c)) = β_J(f) v (W - c)^J` and `v (f^[i](c)) = β_i(f)` for each `i`. -/
theorem IsSplitAt.taylor (hW : IsSplitAt l W D) (f : l[X]) (hf : 1 ≤ f.natDegree) :
    ∃ J ∈ Icc 1 f.natDegree, beta l W f J ≠ 0 ∧
      (∀ i ∈ Icc 1 f.natDegree, beta l W f i * D ^ i ≤ beta l W f J * D ^ J) ∧
      (∀ i ∈ Icc 1 f.natDegree, J < i → beta l W f i * D ^ i < beta l W f J * D ^ J) ∧
      Close W D fun c =>
        Valued.v ((f.map (algebraMap l Ω)).eval W - (f.map (algebraMap l Ω)).eval c) =
          beta l W f J * Valued.v (W - c) ^ J ∧
        ∀ i ∈ Icc 1 f.natDegree,
          Valued.v ((hasseDeriv i (f.map (algebraMap l Ω))).eval c) = beta l W f i := by
  classical
  set F := f.map (algebraMap l Ω) with hFdef
  set n := f.natDegree with hn
  have hFn : F.natDegree = n := natDegree_map _
  set S := Icc 1 n with hS
  set A : ℕ → ℝ≥0 := beta l W f with hA
  have hSne : S.Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hf⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => A i * D ^ i) hSne
  set m := A i₀ * D ^ i₀ with hm
  set M := S.filter fun i => A i * D ^ i = m with hM
  have hMne : M.Nonempty := ⟨i₀, mem_filter.2 ⟨hi₀, rfl⟩⟩
  set J := M.max' hMne with hJ
  have hJM : J ∈ M := M.max'_mem hMne
  have hJS : J ∈ S := (mem_filter.1 hJM).1
  have hJm : A J * D ^ J = m := (mem_filter.1 hJM).2
  -- `m > 0`, because the top Hasse derivative is the leading coefficient.
  have hAn : A n ≠ 0 := by
    change Valued.v ((hasseDeriv n F).eval W) ≠ 0
    rw [← hFn, eval_hasseDeriv_natDegree, Valuation.ne_zero_iff]
    exact leadingCoeff_ne_zero.2 (fun h0 => by rw [h0, natDegree_zero] at hFn; omega)
  have hm0 : 0 < m :=
    lt_of_lt_of_le (mul_pos (pos_iff_ne_zero.2 hAn) (pow_pos hW.pos n))
      (hmax n (mem_Icc.2 ⟨hf, le_rfl⟩))
  have hAJ : A J ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hJm
    exact hm0.ne' hJm.symm
  refine ⟨J, hJS, hAJ, fun i hi => hJm ▸ hmax i hi, fun i hi hJi => ?_, ?_⟩
  · rw [hJm]
    refine lt_of_le_of_ne (hmax i hi) fun heq => ?_
    have : i ≤ J := M.le_max' i (mem_filter.2 ⟨hi, heq⟩)
    omega
  -- Stable values of the Hasse derivatives.
  have hstab : Close W D fun c => ∀ i ∈ S, Valued.v ((hasseDeriv i F).eval c) = A i := by
    refine close_finset S fun i _ => ?_
    refine (hW.close_valuation_eq (hasseDeriv i f)).mono fun c hc => ?_
    rw [hFdef, hasseDeriv_map, hc, hA, beta, hasseDeriv_map]
  -- The dominance of the index `J` for `γ` a little larger than `D`.
  have hdom : ∀ᶠ γ in 𝓝 D, ∀ i ∈ S.erase J, D < γ → A i * γ ^ i < A J * γ ^ J := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    have hiS := mem_of_mem_erase hi
    have hiJ := ne_of_mem_erase hi
    rcases lt_or_eq_of_le (hmax i hiS) with hlt | heq
    · rw [← hJm] at hlt
      exact ((continuousAt_mul_pow (A i) i D).eventually_lt (continuousAt_mul_pow (A J) J D)
        hlt).mono fun γ hγ _ => hγ
    · have hle : i ≤ J := M.le_max' i (mem_filter.2 ⟨hiS, heq⟩)
      exact Filter.Eventually.of_forall fun γ hγ =>
        mul_pow_lt_of_eq hW.pos hAJ hγ (lt_of_le_of_ne hle hiJ) (heq.trans hJm.symm)
  refine ((hstab.and (close_of_eventually (W := W) hdom)).and close_gt).mono ?_
  intro c ⟨⟨hc, hd⟩, hgt⟩
  refine ⟨?_, hc⟩
  -- The Taylor formula with the dominant index.
  have hJF : J ∈ Icc 1 F.natDegree := by rw [hFn]; exact hJS
  rw [valuation_eval_sub_eval_eq_of_dominant Valued.v F c W hJF fun k hk hkJ => ?_, hc J hJS]
  rw [hFn] at hk
  rw [hc k hk, hc J hJS]
  exact hd k (mem_erase.2 ⟨hkJ, hk⟩) hgt

omit [IsAlgClosed Ω] in
/-- **A close element is split at the same distance.** If `W` is a split coordinate at the distance `D` and `v (W - X) < D`, then `X` is split at the distance `D` as well. -/
theorem IsSplitAt.of_close {W : Ω} {D : ℝ≥0} {l : Subfield Ω} (hW : IsSplitAt l W D) {X : Ω}
    (hX : Valued.v (W - X) < D) : IsSplitAt l X D where
  pos := hW.pos
  far c hc := by
    have h := hW.far c hc
    have e : Valued.v (X - c) = Valued.v (W - c) :=
      valuation_sub_eq_of_lt (by rw [Valuation.map_sub_swap]; exact hX.trans h)
    rw [e]
    exact h
  near ε hε := by
    obtain ⟨c, hc, hcε⟩ := hW.near ε hε
    have h := hW.far c (isAlgebraic_of_mem hc)
    have e : Valued.v (X - c) = Valued.v (W - c) :=
      valuation_sub_eq_of_lt (by rw [Valuation.map_sub_swap]; exact hX.trans h)
    exact ⟨c, hc, e ▸ hcε⟩

omit [IsAlgClosed Ω] in
/-- **An affine change of a split coordinate.** If `W` is a split coordinate at the distance `D` and `a, b ∈ l` with `a ≠ 0`, then `a W + b` is a split coordinate at the distance `v a * D`. -/
theorem IsSplitAt.mul_add {W : Ω} {D : ℝ≥0} {l : Subfield Ω} (hW : IsSplitAt l W D) {a b : Ω}
    (ha : a ∈ l) (ha0 : a ≠ 0) (hb : b ∈ l) : IsSplitAt l (a * W + b) (Valued.v a * D) where
  pos := mul_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0)) hW.pos
  far c hc := by
    have hc' : IsAlgebraic l ((c - b) * a⁻¹) :=
      (hc.sub (isAlgebraic_of_mem hb)).mul (isAlgebraic_of_mem (inv_mem ha))
    have e : a * W + b - c = a * (W - (c - b) * a⁻¹) := by
      rw [mul_sub, mul_comm (c - b), ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]; ring
    rw [e, map_mul]
    exact mul_lt_mul_of_pos_left (hW.far _ hc')
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0))
  near ε hε := by
    have hva : 0 < Valued.v a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0)
    obtain ⟨c, hc, hlt⟩ := hW.near (ε / Valued.v a) (by rwa [lt_div_iff₀ hva, mul_comm])
    refine ⟨a * c + b, add_mem (mul_mem ha hc) hb, ?_⟩
    have e : a * W + b - (a * c + b) = a * (W - c) := by ring
    rw [e, map_mul, mul_comm]
    exact (lt_div_iff₀ hva).1 hlt

/-- **The distance of `f(W)`** (Proposition 7.4.40, part 2, of the handbook; Lemma 4.5.7 for closures). Let `W` be a split coordinate at the distance `D`, and let `v (f(W) - f(c)) = B v (W - c)^J` for `c` close to `W`, with `J ≥ 1`. If `f(W)` is split at the distance `D'`, then `B D^J = D'`. In additive notation, `dist(f(W), l) = β_J(f) + J δ`. -/
theorem IsSplitAt.mul_pow_eq (hW : IsSplitAt l W D) (f : l[X]) {B : ℝ≥0} {J : ℕ} (hJ : 1 ≤ J)
    (hclose : Close W D fun c =>
      Valued.v ((f.map (algebraMap l Ω)).eval W - (f.map (algebraMap l Ω)).eval c) =
        B * Valued.v (W - c) ^ J)
    {D' : ℝ≥0} (hf : IsSplitAt l ((f.map (algebraMap l Ω)).eval W) D') : B * D ^ J = D' := by
  set F := f.map (algebraMap l Ω) with hFdef
  rcases lt_trichotomy (B * D ^ J) D' with hlt | heq | hgt
  · exfalso
    have hev : ∀ᶠ γ in 𝓝 D, B * γ ^ J < D' :=
      (continuousAt_mul_pow B J D).eventually_lt continuousAt_const hlt
    obtain ⟨c, hc, h₁, h₂⟩ := hW.close_exists (hclose.and (close_of_eventually hev))
    have := hf.far (F.eval c) (isAlgebraic_of_mem (eval_map_mem f hc))
    rw [h₁] at this
    exact absurd (this.trans h₂) (lt_irrefl _)
  · exact heq
  · exfalso
    obtain ⟨d, hd, hdε⟩ := hf.near _ hgt
    have hB : B ≠ 0 := by rintro rfl; rw [zero_mul] at hgt; exact absurd hgt (not_lt.2 zero_le)
    set g : l[X] := f - C ⟨d, hd⟩ with hg
    have hG : ∀ x, (g.map (algebraMap l Ω)).eval x = F.eval x - d := fun x => by
      rw [hg, Polynomial.map_sub, map_C, eval_sub, eval_C]
      rfl
    have hg0 : g ≠ 0 := by
      intro h0
      have := hf.far d (isAlgebraic_of_mem hd)
      rw [← hG, h0, Polynomial.map_zero, eval_zero, map_zero] at this
      exact absurd this (not_lt.2 zero_le)
    obtain ⟨c, _, ⟨h₁, h₂⟩, h₃⟩ := hW.close_exists ((hclose.and (hW.close_stable hg0)).and close_gt)
    rw [hG, hG, sub_sub_sub_cancel_right, Valuation.map_sub_swap, h₁] at h₂
    have : B * D ^ J < B * Valued.v (W - c) ^ J :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h₃ zero_le (by omega)) (pos_iff_ne_zero.2 hB)
    exact absurd ((this.trans h₂).trans hdε) (lt_irrefl _)

omit [IsAlgClosed Ω] in
/-- A polynomial whose value at `W` is split has a degree at least `1`. -/
theorem natDegree_pos_of_isSplitAt (f : l[X]) {D' : ℝ≥0}
    (hf : IsSplitAt l ((f.map (algebraMap l Ω)).eval W) D') : 1 ≤ f.natDegree := by
  by_contra h
  rw [not_le, Nat.lt_one_iff] at h
  have hFW : (f.map (algebraMap l Ω)).eval W = (f.map (algebraMap l Ω)).eval 0 := by
    rw [eq_C_of_natDegree_eq_zero h, Polynomial.map_C, eval_C, eval_C]
  have := hf.far _ (isAlgebraic_of_mem (eval_map_mem f (zero_mem l)))
  rw [← hFW, sub_self, map_zero] at this
  exact absurd this (not_lt.2 zero_le)

end Taylor

section Density

variable [IsAlgClosed Ω] {W : Ω} {D : ℝ≥0} {l : Subfield Ω}

/-- **Density** (Proposition 7.4.40, part 3, of the handbook; Lemma 4.5.8 for closures). Let `W` be a split coordinate. Each element `u` of `l(W)` is a limit of polynomials in `W` with coefficients in `l`: for each `ε > 0` there is `f ∈ l[X]` with `v (u - f(W)) < ε`. -/
theorem IsSplitAt.exists_aeval_lt (hW : IsSplitAt l W D) {u : Ω} (hu : u ∈ l⟮W⟯) {ε : ℝ≥0}
    (hε : 0 < ε) : ∃ f : l[X], Valued.v (u - aeval W f) < ε := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff l u).1 hu
  by_cases hs : aeval W s = 0
  · exact ⟨0, by rw [hs, div_zero, map_zero, sub_zero, map_zero]; exact hε⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  have hsW : (s.map (algebraMap l Ω)).eval W = aeval W s := by rw [aeval_def, eval₂_eq_eval_map]
  obtain ⟨c, hc, hstab⟩ := hW.close_exists (hW.close_stable hs0)
  rw [hsW] at hstab
  set t := (s.map (algebraMap l Ω)).eval c with htdef
  have htl : t ∈ l := eval_map_mem s hc
  have hvt : Valued.v t = Valued.v (aeval W s) := Valuation.map_eq_of_sub_lt _ hstab
  have ht0 : t ≠ 0 := by
    rintro h0
    rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvt
    exact hs hvt
  set u := aeval W r / aeval W s with hu
  set e := 1 - t⁻¹ * aeval W s with he
  have hve : Valued.v e < 1 := by
    have : e = t⁻¹ * (t - aeval W s) := by rw [he, mul_sub, inv_mul_cancel₀ ht0]
    rw [this, map_mul, map_inv₀, inv_mul_lt_iff₀ (pos_iff_ne_zero.2
      ((Valuation.ne_zero_iff _).2 ht0)), mul_one, hvt]
    exact hstab
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Valued.v u * Valued.v e ^ N < ε := by
    by_cases hu0 : Valued.v u = 0
    · exact ⟨0, by rw [hu0, zero_mul]; exact hε⟩
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 hu0)) hve
    refine ⟨N, ?_⟩
    rwa [lt_div_iff₀' (pos_iff_ne_zero.2 hu0)] at hN
  set t' : l := ⟨t⁻¹, inv_mem htl⟩ with ht'
  refine ⟨r * C t' * ∑ i ∈ range N, (1 - C t' * s) ^ i, ?_⟩
  have hrs : aeval W r = u * aeval W s := by rw [hu, div_mul_cancel₀ _ hs]
  have hgeom := mul_neg_geom_sum e N
  have hval : aeval W (r * C t' * ∑ i ∈ range N, (1 - C t' * s) ^ i) =
      aeval W r * t⁻¹ * ∑ i ∈ range N, e ^ i := by
    simp only [map_mul, map_sum, map_pow, map_sub, map_one, aeval_C]
    rfl
  rw [hval, show u - aeval W r * t⁻¹ * ∑ i ∈ range N, e ^ i = u * e ^ N by
    rw [he] at hgeom ⊢
    linear_combination (-(t⁻¹ * ∑ i ∈ range N, (1 - t⁻¹ * aeval W s) ^ i)) * hrs - u * hgeom,
    map_mul, map_pow]
  exact hN

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Density in the closure** (Proposition 7.4.40, part 3, of the handbook). Let `W` be a split coordinate. Each element of the closure of `l(W)` is a limit of polynomials in `W` with coefficients in `l`. -/
theorem IsSplitAt.exists_aeval_lt_of_mem_closure (hW : IsSplitAt l W D) {u : Ω}
    (hu : u ∈ closure (l⟮W⟯ : Set Ω)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ f : l[X], Valued.v (u - aeval W f) < ε := by
  obtain ⟨y, hy, hyu⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.1 hu ε hε
  obtain ⟨f, hf⟩ := hW.exists_aeval_lt hy hε
  exact ⟨f, valuation_sub_lt hyu hf⟩

end Density

section Affine

variable [IsAlgClosed Ω] {W W' : Ω} {D : ℝ≥0} {l : Subfield Ω}

/-- For `ε` small, the terms `B_i ε^i` with `i ≥ 1` are all less than `D`. -/
theorem exists_mul_pow_lt (S : Finset ℕ) (hS : ∀ i ∈ S, 1 ≤ i) (B : ℕ → ℝ≥0) {D : ℝ≥0}
    (hD : 0 < D) : ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ D ∧ ∀ i ∈ S, B i * ε ^ i < D := by
  have hev : ∀ᶠ γ in 𝓝 (0 : ℝ≥0), ∀ i ∈ S, B i * γ ^ i < D := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    refine (continuousAt_mul_pow (B i) i 0).eventually_lt continuousAt_const ?_
    rw [zero_pow (by have := hS i hi; omega), mul_zero]
    exact hD
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨1, one_pos⟩
  refine ⟨min (u / 2) D, lt_min (half_pos hu) hD, min_le_right _ _, hsub ⟨zero_le, ?_⟩⟩
  exact (min_le_left _ _).trans_lt (half_lt_self hu)

/-- **The affine approximation** (Proposition 7.4.40, parts 4 and 5, of the handbook; Lemma 4.5.11 for closures). Let `W` and `W'` be split coordinates at the same distance `D`. Assume that `W'` is a limit of polynomials in `W`, and that some polynomial `g` over `l` has `v (W - g(W')) < D`. Then there are `a, b ∈ l` with `v a = 1` and `v (W' - (a W + b)) < D`. In additive notation, `ν(a) = 0` and `ν(W' - (a W + b)) > δ`.

The proof shows that `J = 1` for a polynomial `f` with `f(W)` close to `W'`, as in part 4, and then takes the first two terms of the Taylor expansion of `f` at an element `c ∈ l` close to `W`. -/
theorem exists_affine (hW : IsSplitAt l W D) (hW' : IsSplitAt l W' D)
    (hf : ∀ ε : ℝ≥0, 0 < ε → ∃ f : l[X], Valued.v (W' - aeval W f) < ε)
    (hg : ∃ g : l[X], Valued.v (W - aeval W' g) < D) :
    ∃ a ∈ l, ∃ b ∈ l, Valued.v a = 1 ∧ Valued.v (W' - (a * W + b)) < D := by
  classical
  have hev : ∀ (f : l[X]) (x : Ω), aeval x f = (f.map (algebraMap l Ω)).eval x := fun f x => by
    rw [aeval_def, eval₂_eq_eval_map]
  have hD0 : D ≠ 0 := hW.pos.ne'
  -- The polynomial `g` and its Taylor value at `W'`.
  obtain ⟨g, hgW⟩ := hg
  set G := g.map (algebraMap l Ω) with hGdef
  rw [hev] at hgW
  have hGs : IsSplitAt l (G.eval W') D := hW.of_close hgW
  have hg1 : 1 ≤ g.natDegree := natDegree_pos_of_isSplitAt g hGs
  obtain ⟨J₂, hJ₂, hB0, hBmax, -, hBclose⟩ := hW'.taylor g hg1
  set B := beta l W' g with hBdef
  have hBD : B J₂ * D ^ J₂ = D :=
    hW'.mul_pow_eq g (mem_Icc.1 hJ₂).1 (hBclose.mono fun c hc => hc.1) hGs
  -- The step `ε`.
  obtain ⟨ε, hε0, hεD, hεB⟩ := exists_mul_pow_lt (Icc 1 g.natDegree)
    (fun i hi => (mem_Icc.1 hi).1) B hW.pos
  -- The polynomial `f` and its Taylor value at `W`.
  obtain ⟨f, hfW⟩ := hf ε hε0
  set F := f.map (algebraMap l Ω) with hFdef
  rw [hev] at hfW
  have hFs : IsSplitAt l (F.eval W) D := hW'.of_close (hfW.trans_le hεD)
  have hf1 : 1 ≤ f.natDegree := natDegree_pos_of_isSplitAt f hFs
  obtain ⟨J₁, hJ₁, hA0, -, hAlt, hAclose⟩ := hW.taylor f hf1
  set A := beta l W f with hAdef
  have hAD : A J₁ * D ^ J₁ = D :=
    hW.mul_pow_eq f (mem_Icc.1 hJ₁).1 (hAclose.mono fun c hc => hc.1) hFs
  -- The composite `Q = g ∘ f` is close to the identity at `W`.
  have hGF : Valued.v (G.eval (F.eval W) - G.eval W') < D := by
    rw [eval_sub_eval_eq_sum_hasseDeriv G (natDegree_map_le) W' (F.eval W)]
    refine Valuation.map_sum_lt _ hD0 fun i hi => ?_
    have hi' : i ∈ Icc 1 g.natDegree := hi
    rw [map_mul, map_pow]
    calc Valued.v ((hasseDeriv i G).eval W') * Valued.v (F.eval W - W') ^ i
        ≤ B i * ε ^ i := by
          refine mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ i)
          rw [Valuation.map_sub_swap]; exact hfW.le
      _ < D := hεB i hi'
  have hQW : Valued.v (((g.comp f - X).map (algebraMap l Ω)).eval W) < D := by
    rw [Polynomial.map_sub, Polynomial.map_comp, map_X, eval_sub, eval_comp, eval_X,
      Valuation.map_sub_swap]
    exact valuation_sub_lt hgW (by rw [Valuation.map_sub_swap]; exact hGF)
  have hQc : Close W D fun c => Valued.v (W - G.eval (F.eval c)) = Valued.v (W - c) :=
    ((hW.close_valuation_eq (g.comp f - X)).and close_gt).mono fun c ⟨hc, hc'⟩ => by
      have h1 := hc.trans_lt hQW
      rw [Polynomial.map_sub, Polynomial.map_comp, map_X, eval_sub, eval_comp, eval_X] at h1
      rw [Valuation.map_sub_swap, Valuation.map_sub_swap _ W c]
      exact valuation_sub_eq_of_lt (h1.trans (by rw [Valuation.map_sub_swap]; exact hc'))
  -- The relation `γ = K γ ^ (J₁ J₂)` for `c` close to `W`.
  obtain ⟨g₂, hg₂, hBc⟩ := hBclose
  have hcont : ∀ᶠ γ in 𝓝 D, A J₁ * γ ^ J₁ < g₂ :=
    (continuousAt_mul_pow (A J₁) J₁ D).eventually_lt continuousAt_const (hAD.symm ▸ hg₂)
  have hA1 : 0 < A J₁ := pos_iff_ne_zero.2 hA0
  have hB1 : 0 < B J₂ := pos_iff_ne_zero.2 hB0
  have hrel : Close W D fun c => Valued.v (W - c) =
      (B J₂ * A J₁ ^ J₂) * Valued.v (W - c) ^ (J₁ * J₂) := by
    refine (((hAclose.and (close_of_eventually hcont)).and hQc).and close_gt).mono ?_
    rintro c ⟨⟨⟨⟨hAc, -⟩, hcg⟩, hQ⟩, hDc⟩
    set γ := Valued.v (W - c)
    have hlam : D < A J₁ * γ ^ J₁ := by
      calc D = A J₁ * D ^ J₁ := hAD.symm
        _ < A J₁ * γ ^ J₁ := mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hDc zero_le (by have := (mem_Icc.1 hJ₁).1; omega)) hA1
    have hW'e : Valued.v (W' - F.eval c) = A J₁ * γ ^ J₁ := by
      rw [← hAc]
      exact valuation_sub_eq_of_lt (by rw [hAc]; exact (hfW.trans_le hεD).trans hlam)
    have hBe := (hBc (F.eval c) (hW'e ▸ hlam) (hW'e ▸ hcg)).1
    rw [hW'e] at hBe
    have hmu : D < B J₂ * (A J₁ * γ ^ J₁) ^ J₂ := by
      calc D = B J₂ * D ^ J₂ := hBD.symm
        _ < B J₂ * (A J₁ * γ ^ J₁) ^ J₂ := mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ hlam zero_le (by have := (mem_Icc.1 hJ₂).1; omega)) hB1
    have hWe : Valued.v (W - G.eval (F.eval c)) = B J₂ * (A J₁ * γ ^ J₁) ^ J₂ := by
      rw [← hBe]
      exact valuation_sub_eq_of_lt (by rw [hBe]; exact hgW.trans hmu)
    calc γ = Valued.v (W - G.eval (F.eval c)) := hQ.symm
      _ = B J₂ * (A J₁ * γ ^ J₁) ^ J₂ := hWe
      _ = (B J₂ * A J₁ ^ J₂) * γ ^ (J₁ * J₂) := by ring
  obtain ⟨c₁, -, c₂, -, h₁, h₂, hD₁, hD₂, hne⟩ := hW.close_exists_two hrel
  have hJ : J₁ * J₂ = 1 := T1ConjugateSwap.eq_one_of_eq_mul_pow
    (pos_iff_ne_zero.1 (hW.pos.trans hD₁)) (pos_iff_ne_zero.1 (hW.pos.trans hD₂)) hne h₁ h₂
  have hJ1 : J₁ = 1 := Nat.eq_one_of_mul_eq_one_right hJ
  subst hJ1
  -- `β_1(f) = 1`, and the other terms are small at `D`.
  have hA1' : A 1 = 1 := by
    rw [pow_one] at hAD
    exact (mul_eq_right₀ hD0).1 hAD
  have hsmall : ∀ᶠ γ in 𝓝 D, ∀ i ∈ (Icc 1 f.natDegree).erase 1, A i * γ ^ i < D := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    refine (continuousAt_mul_pow (A i) i D).eventually_lt continuousAt_const ?_
    have hi1 := ne_of_mem_erase hi
    have hiS := mem_of_mem_erase hi
    have := hAlt i hiS (by have := (mem_Icc.1 hiS).1; omega)
    rwa [hA1', pow_one, one_mul] at this
  obtain ⟨c, hc, ⟨⟨-, hAc⟩, hcs⟩, -⟩ := hW.close_exists ((hAclose.and
    (close_of_eventually hsmall)).and close_gt)
  set a := (hasseDeriv 1 F).eval c with hadef
  have hal : a ∈ l := by
    rw [hadef, hFdef, hasseDeriv_map]
    exact eval_map_mem _ hc
  have hva : Valued.v a = 1 := by
    rw [hadef, hAc 1 (mem_Icc.2 ⟨le_rfl, hf1⟩), hA1']
  refine ⟨a, hal, F.eval c - c * a, sub_mem (eval_map_mem f hc) (mul_mem hc hal), hva, ?_⟩
  have hexp := eval_sub_eval_eq_sum_hasseDeriv F (natDegree_map_le) c W
  rw [← add_sum_erase _ _ (mem_Icc.2 ⟨le_rfl, hf1⟩), pow_one] at hexp
  have hrest : Valued.v (∑ k ∈ (Icc 1 f.natDegree).erase 1,
      (hasseDeriv k F).eval c * (W - c) ^ k) < D := by
    refine Valuation.map_sum_lt _ hD0 fun k hk => ?_
    rw [map_mul, map_pow, hAc k (mem_of_mem_erase hk)]
    exact hcs k hk
  have : W' - (a * W + (F.eval c - c * a)) = (W' - F.eval W) +
      ∑ k ∈ (Icc 1 f.natDegree).erase 1, (hasseDeriv k F).eval c * (W - c) ^ k := by
    rw [← hadef] at hexp
    linear_combination hexp
  rw [this]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt (hfW.trans_le hεD) hrest)

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The affine approximation for two coordinates of the same closed field** (Proposition 7.4.40, part 5, of the handbook). Let `W` and `W'` be split coordinates at the same distance `D`, with `W'` in the closure of `l(W)` and `W` in the closure of `l(W')`. Then there are `a, b ∈ l` with `v a = 1` and `v (W' - (a W + b)) < D`. -/
theorem exists_affine_of_mem_closure (hW : IsSplitAt l W D) (hW' : IsSplitAt l W' D)
    (h₁ : W' ∈ closure (l⟮W⟯ : Set Ω)) (h₂ : W ∈ closure (l⟮W'⟯ : Set Ω)) :
    ∃ a ∈ l, ∃ b ∈ l, Valued.v a = 1 ∧ Valued.v (W' - (a * W + b)) < D :=
  exists_affine hW hW' (fun _ hε => hW.exists_aeval_lt_of_mem_closure h₁ hε)
    (hW'.exists_aeval_lt_of_mem_closure h₂ hW.pos)

end Affine

section Gauss

/-- **The valuation as a real absolute value.** The Gauss norm of Mathlib is stated for absolute values with real values. -/
noncomputable def absV : AbsoluteValue Ω ℝ where
  toFun x := ((Valued.v x : ℝ≥0) : ℝ)
  map_mul' x y := by simp only [map_mul, NNReal.coe_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero, Valuation.zero_iff]
  add_le' x y := by
    calc ((Valued.v (x + y) : ℝ≥0) : ℝ) ≤ ((max (Valued.v x) (Valued.v y) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.2 (Valuation.map_add _ x y)
      _ ≤ ((Valued.v x : ℝ≥0) : ℝ) + ((Valued.v y : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_max]
          exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

theorem absV_apply (x : Ω) : absV x = ((Valued.v x : ℝ≥0) : ℝ) := rfl

theorem isNonarchimedean_absV : IsNonarchimedean (absV : AbsoluteValue Ω ℝ) := fun x y => by
  rw [absV_apply, absV_apply, absV_apply, ← NNReal.coe_max]
  exact NNReal.coe_le_coe.2 (Valuation.map_add _ x y)

/-- The value of `P(z)` is at most the Gauss norm of `P` at the radius `v z`. -/
theorem absV_eval_le_gaussNorm (P : Polynomial Ω) (z : Ω) :
    absV (P.eval z) ≤ P.gaussNorm absV (absV z) := by
  have hg : 0 ≤ P.gaussNorm absV (absV z) := P.gaussNorm_nonneg absV (absV.nonneg z)
  set g : ℝ≥0 := ⟨_, hg⟩
  have h : Valued.v (P.eval z) ≤ g := by
    rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [← NNReal.coe_le_coe, map_mul, map_pow, NNReal.coe_mul, NNReal.coe_pow]
    exact P.le_gaussNorm absV (absV.nonneg z) i
  exact NNReal.coe_le_coe.2 h

/-- The Gauss norm of `X - r` at the radius `c` is at most `max c (v r)`. -/
theorem gaussNorm_X_sub_C_le {c : ℝ} (hc : 0 ≤ c) (r : Ω) :
    (X - C r).gaussNorm absV c ≤ max c (absV r) := by
  have h := isNonarchimedean_gaussNorm absV isNonarchimedean_absV hc X (-C r)
  rw [← sub_eq_add_neg] at h
  refine h.trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
  · rw [← monomial_one_one_eq_X, gaussNorm_monomial, absV.map_one, one_mul, pow_one]
  · rw [← C_neg, gaussNorm_C, absV.map_neg]

/-- The Gauss norm of a product of linear factors is at most the value of the product at `Z`, when `max D (v r) ≤ v (Z - r)` for each factor. -/
theorem gaussNorm_prod_le {D : ℝ} (hD : 0 < D) {Z : Ω} (s : Multiset Ω)
    (hs : ∀ r ∈ s, max D (absV r) ≤ absV (Z - r)) :
    (s.map fun r => X - C r).prod.gaussNorm absV D ≤ absV ((s.map fun r => Z - r).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1,
      gaussNorm_C]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      gaussNorm_mul isNonarchimedean_absV hD, absV.map_mul]
    exact mul_le_mul ((gaussNorm_X_sub_C_le hD.le a).trans (hs a (Multiset.mem_cons_self a s)))
      (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (gaussNorm_nonneg absV _ hD.le)
      (absV.nonneg _)

/-- **The lemma of Gauss at `Z`** (Lemma 7.4.36, Step 4, of the handbook). Let `max D (v r) ≤ v (Z - r)` for each root `r` of `P`. Then the Gauss norm of `P` at the radius `D` is at most `v (P(Z))`. -/
theorem gaussNorm_le_absV_eval [IsAlgClosed Ω] {D : ℝ} (hD : 0 < D) {Z : Ω} (P : Polynomial Ω)
    (hP : ∀ r ∈ P.roots, max D (absV r) ≤ absV (Z - r)) :
    P.gaussNorm absV D ≤ absV (P.eval Z) := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree
  have hev : (P.roots.map fun r => X - C r).prod.eval Z = (P.roots.map fun r => Z - r).prod := by
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  rw [← hfac, gaussNorm_mul isNonarchimedean_absV hD, gaussNorm_C, eval_mul, eval_C, hev,
    absV.map_mul]
  exact mul_le_mul_of_nonneg_left (gaussNorm_prod_le hD P.roots hP) (absV.nonneg _)

end Gauss

section Radius

open T3QuotedInputs

variable [IsAlgClosed Ω] {l L : Subfield Ω} {W : Ω}

/-- **No algebraic element attains the radius** (Lemma 7.4.36, Steps 2 to 4, of the handbook). Let `L` contain `l` and be algebraically approximated over `l` (`T3QuotedInputs.IsAlgApprox`, the condition `E = F = 0` of a field of type 4). Let `W ∈ L` with `D ≤ v (W - c)` for each `c` algebraic over `l`, and `D > 0`. Then no `β` algebraic over `l` has `v (W - β) = D`.

Let `f` be the minimal polynomial of `β`, and put `Z = W - β`. If `v Z = D`, then `max D (v r) ≤ v (Z - r)` for each algebraic `r`, and the lemma of Gauss gives `v (f(W) - α) ≥ v (f(W))` for each algebraic `α`, because `f(W) - α` is a polynomial in `Z` with the constant term `-α` and the other terms of `f(W)`. This contradicts the approximation of `f(W)`. -/
theorem valuation_sub_ne_of_isAlgApprox
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L) (hlL : l ≤ L)
    (hW : W ∈ L) {D : ℝ≥0} (hD : 0 < D)
    (hle : ∀ c : Ω, IsAlgebraic l c → D ≤ Valued.v (W - c)) {β : Ω} (hβ : IsAlgebraic l β) :
    Valued.v (W - β) ≠ D := by
  classical
  intro hWβ
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  have hβi : IsIntegral l β := hβ.isIntegral
  set f := minpoly l β with hf
  have hfm : f.Monic := minpoly.monic hβi
  have hf0 : f ≠ 0 := minpoly.ne_zero hβi
  have hfd : f.natDegree ≠ 0 := (minpoly.natDegree_pos hβi).ne'
  -- The element `f(W)` of `L` is not `0`.
  have hxL : aeval W f ∈ L := by
    rw [aeval_def, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hlL (f.coeff i).2) (pow_mem hW i)
  have hx0 : aeval W f ≠ 0 := fun h0 => by
    have := hle W ⟨f, hf0, h0⟩
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.2 hD)
  obtain ⟨α, hα, hxα⟩ := happrox _ hxL hx0
  have hxα' : Valued.v (aeval W f - α) < Valued.v (aeval W f) := he.lt_iff_lt.2 hxα
  -- The polynomials `H₀ = f(X + β)` and `H = H₀ - α`.
  set Z := W - β with hZ
  set H₀ : Polynomial Ω := (f.map (algebraMap l Ω)).comp (X + C β) with hH₀
  set H : Polynomial Ω := H₀ - C α with hH
  have hevH₀ : ∀ y : Ω, H₀.eval y = aeval (y + β) f := fun y => by
    rw [hH₀, eval_comp, eval_add, eval_X, eval_C, eval_map, aeval_def]
  have hH₀Z : H₀.eval Z = aeval W f := by rw [hevH₀, hZ, sub_add_cancel]
  have hHZ : H.eval Z = aeval W f - α := by rw [hH, eval_sub, hH₀Z, eval_C]
  have hH₀0 : H₀.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, hevH₀, zero_add, hf, minpoly.aeval]
  have hHi : ∀ i, i ≠ 0 → H.coeff i = H₀.coeff i := fun i hi => by
    rw [hH, coeff_sub, coeff_C_of_ne_zero hi, sub_zero]
  -- The roots of `H` are at the distance `max D (v r)` from `Z` or farther.
  have hroot : ∀ r ∈ H.roots, IsAlgebraic l (r + β) := fun r hr => by
    have h1 : H.eval r = 0 := (mem_roots'.1 hr).2
    rw [hH, eval_sub, eval_C, sub_eq_zero, hevH₀] at h1
    refine IsAlgebraic.of_aeval f hfd ?_ (h1 ▸ hα)
    rw [hfm.leadingCoeff]
    exact one_mem _
  have hcond : ∀ r ∈ H.roots, max (D : ℝ) (absV r) ≤ absV (Z - r) := fun r hr => by
    have h1 : D ≤ Valued.v (Z - r) := by
      have := hle _ (hroot r hr)
      rwa [show W - (r + β) = Z - r by rw [hZ]; ring] at this
    have h2 : Valued.v r ≤ Valued.v (Z - r) := by
      have := Valuation.map_sub (Valued.v : Valuation Ω ℝ≥0) Z (Z - r)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le (by rw [hWβ]; exact h1) le_rfl)
    rw [absV_apply, absV_apply, ← NNReal.coe_max]
    exact NNReal.coe_le_coe.2 (max_le h1 h2)
  have hDr : (0 : ℝ) < D := NNReal.coe_pos.2 hD
  have hgH : H.gaussNorm absV D ≤ absV (aeval W f - α) := by
    rw [← hHZ]
    exact gaussNorm_le_absV_eval hDr H hcond
  have hxle : absV (aeval W f) ≤ H₀.gaussNorm absV D := by
    have := absV_eval_le_gaussNorm H₀ Z
    rwa [hH₀Z, absV_apply Z, hWβ] at this
  have hH₀H : H₀.gaussNorm absV D ≤ H.gaussNorm absV D := by
    obtain ⟨i, hi⟩ := H₀.exists_eq_gaussNorm absV (D : ℝ)
    rw [hi]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hH₀0, absV.map_zero, zero_mul]
      exact H.gaussNorm_nonneg absV hDr.le
    · rw [← hHi i hi0]
      exact H.le_gaussNorm absV hDr.le i
  have hfin := hxle.trans (hH₀H.trans hgH)
  rw [absV_apply, absV_apply] at hfin
  exact absurd (NNReal.coe_le_coe.1 hfin) (not_le.2 hxα')

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The radius of a coordinate** (Lemma 7.4.36 of the handbook). Let `L` be one-dimensional of type 4 over `l` (`T3QuotedInputs.IsOneDimTypeFour`), and let `W ∈ L` be a coordinate: `L` lies in the closure of `l(W)`. Then the distance `D` from `W` to the algebraic closure of `l` is positive, and no algebraic element attains it: `D < v (W - c)` for each `c` algebraic over `l`, and for each `ε > D` some algebraic `c` has `v (W - c) < ε`. In additive notation, `ρ = dist(W, l̃)` is a real number and `ν(W - c) < ρ` for each `c ∈ l̃`. -/
theorem exists_radius (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L)
    (hW : W ∈ L) (hcoord : (L : Set Ω) ⊆ closure (l⟮W⟯ : Set Ω)) :
    ∃ D : ℝ≥0, 0 < D ∧ (∀ c : Ω, IsAlgebraic l c → D < Valued.v (W - c)) ∧
      ∀ ε : ℝ≥0, D < ε → ∃ c : Ω, IsAlgebraic l c ∧ Valued.v (W - c) < ε := by
  have : Nonempty {c : Ω // IsAlgebraic l c} := ⟨⟨0, isAlgebraic_zero⟩⟩
  set D := ⨅ c : {c : Ω // IsAlgebraic l c}, Valued.v (W - c) with hDdef
  have hle : ∀ c : Ω, IsAlgebraic l c → D ≤ Valued.v (W - c) := fun c hc =>
    ciInf_le (OrderBot.bddBelow _) (⟨c, hc⟩ : {c : Ω // IsAlgebraic l c})
  have hnear : ∀ ε : ℝ≥0, D < ε → ∃ c : Ω, IsAlgebraic l c ∧ Valued.v (W - c) < ε :=
    fun ε hε => by
      obtain ⟨⟨c, hc⟩, h⟩ := exists_lt_of_ciInf_lt hε
      exact ⟨c, hc, h⟩
  -- Step 1: `D > 0`, because `L` does not lie in the closure of the algebraic closure of `l`.
  have hD : 0 < D := by
    refine pos_iff_ne_zero.2 fun hD0 => ?_
    obtain ⟨z, hzL, hz, -⟩ := hT.coord
    apply hz
    rw [T3BaseChangeHR.isLimit_iff_mem_closure]
    set A : Subfield Ω := (algebraicClosure l Ω).toSubfield with hA
    set C : Subfield Ω := A.topologicalClosure with hC
    have hWC : W ∈ C := by
      change W ∈ closure (A : Set Ω)
      rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
      intro ε hε
      obtain ⟨c, hc, hcε⟩ := hnear ε (by rw [hD0]; exact hε)
      exact ⟨c, mem_algebraicClosure_iff.2 hc, hcε⟩
    have hlC : ∀ x : l, algebraMap l Ω x ∈ C := fun x =>
      Subfield.le_topologicalClosure _ ((algebraicClosure l Ω).algebraMap_mem x)
    have hWC' : l⟮W⟯ ≤ C.toIntermediateField hlC := adjoin_simple_le_iff.2 hWC
    have hsub : closure (l⟮W⟯ : Set Ω) ⊆ closure (A : Set Ω) :=
      closure_minimal (fun x hx => hWC' hx) isClosed_closure
    exact closure_mono (fun x hx => mem_algebraicClosure_iff.1 hx) (hsub (hcoord hzL))
  -- Steps 2 to 4: no algebraic element attains `D`.
  exact ⟨D, hD, fun c hc => lt_of_le_of_ne (hle c hc)
    (valuation_sub_ne_of_isAlgApprox hT.approx hT.le hW hD hle hc).symm, hnear⟩

/-- **Each coordinate of a split field of type 4 is split** (Lemma 7.4.38, part 2, of the handbook). Let `L` be one-dimensional of type 4 over `l` and split over `l` (`T3QuotedInputs.IsSplitOver`), and let `W ∈ L` be a coordinate. Then `W` is a split coordinate at the radius of Lemma 7.4.36. -/
theorem exists_isSplitAt (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L) (hW : W ∈ L)
    (hcoord : (L : Set Ω) ⊆ closure (l⟮W⟯ : Set Ω)) : ∃ D : ℝ≥0, IsSplitAt l W D := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  obtain ⟨D, hD, hfar, hnear⟩ := exists_radius hT hW hcoord
  refine ⟨D, hD, hfar, fun ε hε => ?_⟩
  obtain ⟨α₁, hα₁, h₁⟩ := hnear ε hε
  obtain ⟨α₂, hα₂, h₂⟩ := hnear _ (hfar α₁ hα₁)
  obtain ⟨c, hc, hc'⟩ := hs W hW α₂ hα₂ (W - α₁) (he.lt_iff_lt.1 h₂)
  exact ⟨c, hc, (he.lt_iff_lt.2 hc').trans h₁⟩

/-- **Each coordinate is split** (Lemma 7.4.38 of the handbook). Let `l ≤ L` be closed subfields of `Ω`, with `l` perfect, a valuation that is not trivial on `l`, and `l` algebraically closed in `L`. If `L` is one-dimensional of type 4 over `l`, then each coordinate `W` of `L` over `l` is split. Part 1 of the lemma is `T3SplitCriterion.isSplitOver_iff`, which rests on [Tem13, Proposition 3.1.7] (`T3SplitCriterion.exists_isConjRoot_dist_eq`). -/
theorem exists_isSplitAt_of_isAlgClosed [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    [PerfectField l]
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring l L)
    (hl : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring l)
    (hL : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring L)
    (hlv : ∃ x ∈ l, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) (hcl : ∀ x ∈ L, IsAlgebraic l x → x ∈ l)
    (hW : W ∈ L) (hcoord : (L : Set Ω) ⊆ closure (l⟮W⟯ : Set Ω)) :
    ∃ D : ℝ≥0, IsSplitAt l W D :=
  exists_isSplitAt hT ((T3SplitCriterion.isSplitOver_iff p hT.le hl hL hlv).2 hcl) hW hcoord

end Radius

end T3SplitCoordinate

end Singularity
