/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalExchange

/-!
# The good elements near an element outside `K^p`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B7 of the proof tree, on the step by a `p`-th root. It proves Proposition 7.4.28, parts 2 and 6, of Volume 9 of the handbook (Proposition 6.11.11, parts 2 and 6), and Lemma 7.4.29, part 1 (Lemma 6.11.12, part 1), with the constant `C_s` of part 6.

Let `K` be a complete valued field of rank one and characteristic `p`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a finite `p`-basis of `K`. For example, `ζ` is a rational coordinate system of `K` and `K` is in the analytic regime (Lemma 7.4.10, part 1). Let `s ∈ K` not be a `p`-th power. In additive notation, the handbook gives a constant `C_s` (Lemma 7.4.10, part 3). In the multiplicative notation of the repository, this file gives a radius `ε > 0`.

## Main results

* `Singularity.T3GoodElementBall.exists_ball_algEquiv`: Proposition 7.4.28, parts 2 and 6, the first claims, with one radius. There is `ε > 0` with `ε ≤ v (s - b ^ p)` for each `b`, such that each `s'` with `v (s' - s) < ε` is `φ s` for an automorphism `φ` of the valued field `K` over `k`.
* `Singularity.T3GoodElementBall.exists_ball_isGoodElement_iff`: Proposition 7.4.28, parts 2 and 6. With the same radius, each `s'` with `v (s' - s) < ε` is not a `p`-th power, it is good if and only if `s` is good, and `v (s' - b ^ p) = v (s - b ^ p)` for each `b`.
* `Singularity.T3GoodElementBall.isOpen_algEquiv_orbit`: Proposition 7.4.28, part 2. The orbits of the automorphisms of the valued field `K` over `k` in `K \ K^p` are open.
* `Singularity.T3GoodElementBall.isOpen_setOf_isGoodElement` and `Singularity.T3GoodElementBall.isOpen_setOf_not_isGoodElement`: Proposition 7.4.28, part 2. The set `S` of the good elements is open in `K`, and so is `(K \ K^p) \ S`.
* `Singularity.T3GoodElementBall.isClopen_setOf_isGoodElement`: Proposition 7.4.28, part 2, the last claim. The set `S` is open and closed in `K \ K^p`.
* The versions `..._of_coordinate` of these results take a rational coordinate system of `K` and the analytic regime in place of the `p`-basis.

The set `K^p` is closed in `K` by `T3CompletionDegree.isClosed_pthPowers` (Lemma 7.2.2, part 1). This is the first claim of part 2.

## The proof

By Lemma 7.4.10, part 2, there is `j` with `s ∉ K^p(ζ_i : i ≠ j)` (`IsPBasisFamily.exists_not_mem_adjoin`). By Lemma 7.4.10, part 3 (`exists_algEquiv_apply_eq`), there is a constant `Kc ≥ 1` such that each `s'` with `v (s' - s) ≤ η v s` is `φ s` for an automorphism `φ` of the valued field `K` over `k`, for each `η` with `Kc ^ 2 (Kc η) ^ (p - 1) < 1`. Take `η = v y` for such a `y ≠ 0` (`exists_rate_lt_one`), and put `ε = v y * v s`.

If `v (s - b ^ p) < ε`, then `b ^ p = φ s` for an automorphism `φ`, so `s = (φ⁻¹ b) ^ p` is a `p`-th power, which is false. This gives `ε ≤ v (s - b ^ p)`. If `v (s' - s) < ε`, then `s' = φ s`, so `s'` is good if and only if `s` is good (`T3StepCriterion.isGoodElement_algEquiv_iff`, part 1). The last claim of part 6 is the strong triangle inequality (`T3CompletionDegree.valuation_sub_pow_eq_of_lt`).

So for each element `s` of `K \ K^p` the ball of radius `ε` about `s` lies in the orbit of `s`. Each element of the orbit is outside `K^p`, so the orbit is open. The set `S` and the set `(K \ K^p) \ S` are unions of orbits, so they are open. In the subspace `K \ K^p`, the complement of `S` is the trace of the second set, so `S` is closed there.

## The scope

* Part 5 of Proposition 7.4.28 (Proposition 6.11.11, part 5) is in `T3GoodElementRamified`, with the hypothesis `Singularity.T3Assembly.RationalM`.
* Parts 1, 3 and 4 are in `T3StepCriterion`. Lemma 7.4.29, parts 2 to 4, are in `T3StepCriterion` too, without the claim `s ∈ S` of part 2, which needs part 5.
* The set `S` of the handbook uses the field `K(s^{1/p})`. The repository uses `K^p(s)` (`IsGoodElement`). The two forms agree by `T3StepCriterion.isGoodElement_iff`.
* Theorem 7.4.27, part 3 (Theorem 6.11.10, part 3), is in `T3GoodElementRamified`. This file does not prove the other parts of Theorem 7.4.27.
* This file does not prove (UP), Problem 6.11.13. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each `m` (#1035).

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.10, Proposition 7.4.28 and Lemma 7.4.29.
* The handbook, Volume 9, Section 6.11: Lemma 6.11.9, Proposition 6.11.11 and Lemma 6.11.12.
-/

open scoped NNReal

namespace Singularity

namespace T3GoodElementBall

open T3RationalComplete T3CompletionDegree

section Ball

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [Valued K ℝ≥0]
  [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]

/-- **A set that contains a ball about each of its points is open.** Let `U` be a set of `K` such that for each `s ∈ U` there is `ε > 0` with `s' ∈ U` for each `s'` with `v (s' - s) < ε`. Then `U` is open. -/
theorem isOpen_of_forall_exists_ball {U : Set K}
    (h : ∀ s ∈ U, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s' : K, Valued.v (s' - s) < ε → s' ∈ U) : IsOpen U := by
  let _ := rankOne (Valued.v : Valuation K ℝ≥0)
  let _ : NormedField K := Valued.toNormedField K ℝ≥0
  refine Metric.isOpen_iff.mpr fun s hs => ?_
  obtain ⟨ε, hε, hU⟩ := h s hs
  refine ⟨ε, hε, fun s' hs' => hU s' ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_eq] at hs'
  exact_mod_cast hs'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The ball about an element outside `K^p`.** Volume 9, Proposition 7.4.28, parts 2 and 6, the first claims, of the handbook (Proposition 6.11.11, parts 2 and 6), and Lemma 7.4.29, part 1 (Lemma 6.11.12, part 1), with one radius. Let `K` be a complete valued field of rank one and characteristic `p`, let `k` be a perfect field with an algebra map into `K`, let `ζ` be a finite `p`-basis of `K`, and let `s ∉ K^p`. Then there is `ε > 0` with `ε ≤ v (s - b ^ p)` for each `b ∈ K`, such that each `s'` with `v (s' - s) < ε` is `φ s` for an automorphism `φ` of `K` over `k` that keeps the values. Each such `s'` is not a `p`-th power. In additive notation, `ε` is the constant `C_s`. -/
theorem exists_ball_algEquiv (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K} (hζ : IsPBasisFamily p ζ) {s : K} (hs : s ∉ pthPowers K p) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (∀ b : K, ε ≤ Valued.v (s - b ^ p)) ∧
      ∀ s' : K, Valued.v (s' - s) < ε → s' ∉ pthPowers K p ∧
        ∃ φ : K ≃ₐ[k] K, φ s = s' ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧ Continuous φ ∧
          Continuous φ.symm := by
  obtain ⟨j, hj⟩ := hζ.exists_not_mem_adjoin hs
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv_apply_eq k hζ hj
  obtain ⟨y, hy0, hy⟩ := exists_rate_lt_one (K := K) (p := p) h1
  have hs0 : s ≠ 0 := fun h => hs (by rw [h]; exact zero_mem _)
  have hpos : 0 < Valued.v y * Valued.v s :=
    mul_pos ((Valuation.pos_iff _).mpr hy0) ((Valuation.pos_iff _).mpr hs0)
  have key : ∀ s' : K, Valued.v (s' - s) < Valued.v y * Valued.v s → s' ∉ pthPowers K p ∧
      ∃ φ : K ≃ₐ[k] K, φ s = s' ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧ Continuous φ ∧
        Continuous φ.symm := fun s' h => by
    obtain ⟨φ, hφ, hv, -, hc, hc', hp'⟩ := hKc _ hy s' h.le
    exact ⟨hp', φ, hφ, hv, hc, hc'⟩
  refine ⟨_, hpos, fun b => not_lt.mp fun h => ?_, key⟩
  have h' : Valued.v (b ^ p - s) < Valued.v y * Valued.v s := by
    rwa [Valuation.map_sub_swap]
  exact (key _ h').1 (pow_mem_pthPowers p b)

/-- **The good elements near an element outside `K^p`.** Volume 9, Proposition 7.4.28, parts 2 and 6, of the handbook (Proposition 6.11.11, parts 2 and 6). Let `K`, `k`, `ζ` and `s` be as in `exists_ball_algEquiv`. Then there is `ε > 0` with `ε ≤ v (s - b ^ p)` for each `b ∈ K`, such that each `s'` with `v (s' - s) < ε` is not a `p`-th power, is good if and only if `s` is good, and has `v (s' - b ^ p) = v (s - b ^ p)` for each `b ∈ K`. -/
theorem exists_ball_isGoodElement_iff (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K} (hζ : IsPBasisFamily p ζ) {s : K} (hs : s ∉ pthPowers K p)
    (m : ℕ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (∀ b : K, ε ≤ Valued.v (s - b ^ p)) ∧
      ∀ s' : K, Valued.v (s' - s) < ε → s' ∉ pthPowers K p ∧
        (IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m s' ↔
          IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m s) ∧
        ∀ b : K, Valued.v (s' - b ^ p) = Valued.v (s - b ^ p) := by
  obtain ⟨ε, hε, hb, hball⟩ := exists_ball_algEquiv k hζ hs
  refine ⟨ε, hε, hb, fun s' hs' => ?_⟩
  obtain ⟨hp', φ, hφ, hv, -, -⟩ := hball s' hs'
  refine ⟨hp', ?_, valuation_sub_pow_eq_of_lt hb hs'⟩
  rw [← hφ]
  exact T3StepCriterion.isGoodElement_algEquiv_iff φ hv s

/-- **An automorphism keeps `K^p`.** If `φ` is an automorphism of `K` and `s ∉ K^p`, then `φ s ∉ K^p`. -/
theorem algEquiv_apply_not_mem_pthPowers {k : Type*} [Field k] [Algebra k K] (φ : K ≃ₐ[k] K)
    {s : K} (hs : s ∉ pthPowers K p) : φ s ∉ pthPowers K p := by
  intro h
  obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers h
  apply hs
  have e : s = φ.symm b ^ p := by rw [← map_pow, hb, AlgEquiv.symm_apply_apply]
  rw [e]
  exact pow_mem_pthPowers p _

/-- **The orbits are open.** Volume 9, Proposition 7.4.28, part 2, of the handbook (Proposition 6.11.11, part 2). Let `K`, `k` and `ζ` be as in `exists_ball_algEquiv`, and let `s ∉ K^p`. Then the orbit of `s` under the automorphisms of `K` over `k` that keep the values is open in `K`. -/
theorem isOpen_algEquiv_orbit (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K} (hζ : IsPBasisFamily p ζ) {s : K} (hs : s ∉ pthPowers K p) :
    IsOpen {s' : K | ∃ φ : K ≃ₐ[k] K, (∀ x, Valued.v (φ x) = Valued.v x) ∧ φ s = s'} := by
  refine isOpen_of_forall_exists_ball fun s₁ hs₁ => ?_
  obtain ⟨φ₁, hv₁, rfl⟩ := hs₁
  obtain ⟨ε, hε, -, hball⟩ := exists_ball_algEquiv k hζ (algEquiv_apply_not_mem_pthPowers φ₁ hs)
  refine ⟨ε, hε, fun s' hs' => ?_⟩
  obtain ⟨-, φ, hφ, hv, -, -⟩ := hball s' hs'
  exact ⟨φ₁.trans φ, fun x => by rw [AlgEquiv.trans_apply, hv, hv₁], hφ⟩

/-- **The set `S` is open.** Volume 9, Proposition 7.4.28, part 2, of the handbook (Proposition 6.11.11, part 2). Let `K`, `k` and `ζ` be as in `exists_ball_algEquiv`. Then the set of the good elements of `K` is open in `K`. -/
theorem isOpen_setOf_isGoodElement (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K} (hζ : IsPBasisFamily p ζ) (m : ℕ) :
    IsOpen {s : K | IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m s} := by
  refine isOpen_of_forall_exists_ball fun s hs => ?_
  have hs' : s ∉ pthPowers K p := fun h => by
    obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers h
    exact hs.1 b hb
  obtain ⟨ε, hε, -, hball⟩ := exists_ball_isGoodElement_iff k hζ hs' m
  exact ⟨ε, hε, fun s' h => ((hball s' h).2.1).mpr hs⟩

/-- **The complement of `S` in `K \ K^p` is open.** Volume 9, Proposition 7.4.28, part 2, of the handbook (Proposition 6.11.11, part 2). Let `K`, `k` and `ζ` be as in `exists_ball_algEquiv`. Then the set of the elements of `K` that are not `p`-th powers and are not good is open in `K`. -/
theorem isOpen_setOf_not_isGoodElement (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K} (hζ : IsPBasisFamily p ζ) (m : ℕ) :
    IsOpen {s : K | s ∉ pthPowers K p ∧ ¬IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m s} := by
  refine isOpen_of_forall_exists_ball fun s hs => ?_
  obtain ⟨ε, hε, -, hball⟩ := exists_ball_isGoodElement_iff k hζ hs.1 m
  exact ⟨ε, hε, fun s' h => ⟨(hball s' h).1, fun h' => hs.2 (((hball s' h).2.1).mp h')⟩⟩

/-- **The set `S` is open and closed in `K \ K^p`.** Volume 9, Proposition 7.4.28, part 2, of the handbook (Proposition 6.11.11, part 2), the last claim. Let `K`, `k` and `ζ` be as in `exists_ball_algEquiv`. In the subspace `K \ K^p` of `K`, the set of the good elements is open and closed. -/
theorem isClopen_setOf_isGoodElement (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K} (hζ : IsPBasisFamily p ζ) (m : ℕ) :
    IsClopen {s : ((pthPowers K p : Set K)ᶜ : Set K) |
      IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m (s : K)} := by
  refine ⟨?_, (isOpen_setOf_isGoodElement k hζ m).preimage continuous_subtype_val⟩
  have ho := (isOpen_setOf_not_isGoodElement k hζ m).preimage
    (continuous_subtype_val (p := fun x : K => x ∈ (pthPowers K p : Set K)ᶜ))
  rw [← isOpen_compl_iff]
  convert ho using 1
  ext s
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage]
  exact ⟨fun h => ⟨s.2, h⟩, fun h => h.2⟩

end Ball

section Coordinate

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [Valued K ℝ≥0]
  [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]
  (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p] [Algebra k K] {m : ℕ}
  {ζ : Fin (m + 1) → K}

/-- **The good elements near an element outside `K^p`, for a rational coordinate system.** Volume 9, Proposition 7.4.28, parts 2 and 6, of the handbook (Proposition 6.11.11, parts 2 and 6), in the setting of the handbook. Let `K` be a complete valued field of rank one and characteristic `p` in the analytic regime, `[K : K^p] = p ^ (m + 1)`, with a rational coordinate system `ζ` over a perfect field `k`, and let `s ∉ K^p`. Then there is `ε > 0` as in `exists_ball_isGoodElement_iff`. -/
theorem exists_ball_isGoodElement_iff_of_coordinate
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) {s : K} (hs : s ∉ pthPowers K p) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (∀ b : K, ε ≤ Valued.v (s - b ^ p)) ∧
      ∀ s' : K, Valued.v (s' - s) < ε → s' ∉ pthPowers K p ∧
        (IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m s' ↔
          IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m s) ∧
        ∀ b : K, Valued.v (s' - b ^ p) = Valued.v (s - b ^ p) :=
  exists_ball_isGoodElement_iff k (hζ.isPBasisFamily k hdeg) hs m

/-- **The ball about an element outside `K^p`, for a rational coordinate system.** Volume 9, Proposition 7.4.28, part 2, of the handbook (Proposition 6.11.11, part 2), in the setting of the handbook. With `K`, `k`, `ζ` and `s` as in `exists_ball_isGoodElement_iff_of_coordinate`, there is `ε > 0` as in `exists_ball_algEquiv`. -/
theorem exists_ball_algEquiv_of_coordinate
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) {s : K} (hs : s ∉ pthPowers K p) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (∀ b : K, ε ≤ Valued.v (s - b ^ p)) ∧
      ∀ s' : K, Valued.v (s' - s) < ε → s' ∉ pthPowers K p ∧
        ∃ φ : K ≃ₐ[k] K, φ s = s' ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧ Continuous φ ∧
          Continuous φ.symm :=
  exists_ball_algEquiv k (hζ.isPBasisFamily k hdeg) hs

/-- **The set `S` is open and closed in `K \ K^p`, for a rational coordinate system.** Volume 9, Proposition 7.4.28, part 2, of the handbook (Proposition 6.11.11, part 2), the last claim, in the setting of the handbook. With `K`, `k` and `ζ` as in `exists_ball_isGoodElement_iff_of_coordinate`, the set of the good elements is open and closed in the subspace `K \ K^p`. -/
theorem isClopen_setOf_isGoodElement_of_coordinate
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) :
    IsClopen {s : ((pthPowers K p : Set K)ᶜ : Set K) |
      IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m (s : K)} :=
  isClopen_setOf_isGoodElement k (hζ.isPBasisFamily k hdeg) m

end Coordinate

end T3GoodElementBall

end Singularity
