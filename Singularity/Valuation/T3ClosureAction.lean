/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Topology.Compactness.Compact
import Singularity.Valuation.StepByPthRoot
import Singularity.Valuation.T3ActionClosure

/-!
# The compact group acts on the closure

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves Lemma 7.3.3 of Volume 9 of the handbook (Lemma 6.6.2), parts 2 and 3, for the group of the automorphisms of `K̃` over `K` that keep the valuation. It also proves that this group is compact. So the stabilizer lemma (Lemma 7.3.1, which is Lemma 6.6.1) applies to the action of this group on the closure `C` of `K̃`.

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/T3PrimitiveElement.lean`. The field `Ω` is sequentially complete. The closure of a set `D` in `Ω` is the set of the elements that `D` approximates (`Singularity.T3ActionClosure.IsApprox`).

## Main definitions

* `Singularity.T3ClosureAction.approxClosure v A`: the closure of a subfield `A` of `Ω`. It is a subfield.
* `Singularity.T3ClosureAction.fieldClosure v A`: the closure of the image of a field `A` with an algebra map to `Ω`.
* `Singularity.T3ClosureAction.IsExtValue v f y z`: the element `z` is the value at `y` of the continuous extension of the map `f` of `A`.
* `Singularity.T3ClosureAction.IsIsometricAction v G A`: the elements of the group `G` keep the valuation on `A`.
* `Singularity.T3ClosureAction.isometryGroup v K`: the group `G` of the automorphisms of `K̃` over `K` that keep the valuation, with the topology of pointwise convergence.

## Main results

* `Singularity.T3ClosureAction.isSequentiallyComplete_approxClosure`: the closure of a subfield is complete.
* `Singularity.T3ClosureAction.instMulSemiringActionFieldClosure`: Lemma 7.3.3, part 2. A group that acts on `A` by automorphisms that keep the valuation acts on the closure of `A`, by the continuous extensions.
* `Singularity.T3ClosureAction.valuation_smul`: the extensions keep the valuation.
* `Singularity.T3ClosureAction.orbitContinuous_fieldClosure`: Lemma 7.3.3, part 3. If the stabilizers of the points of `A` are open, then the orbit maps on the closure are continuous.
* `Singularity.T3ClosureAction.instCompactSpaceIsometryGroup`: the group `G` is compact.
* `Singularity.T3ClosureAction.finite_stabilizer_ne_closure`: Lemma 7.3.1 for the action of `G` on `C`. This is Step 0 of the proof of Theorem 7.3.4 (Theorem 6.6.3).

## The proof

For `σ ∈ G` and `y ∈ C` choose `y_n ∈ A` with `v (y - y_n) → 0`. The sequence `σ y_n` is a Cauchy sequence, because `σ` keeps the distances. Its limit `σ̂ y` does not depend on the choice. The relation `IsExtValue` says that `z` is such a limit. It is unique, and it is compatible with sums, products and compositions, so the maps `σ̂` give an action by field automorphisms.

The group `G` is compact. Give `K̃` the discrete topology and `K̃ → K̃` the product topology. The map `σ ↦ (y ↦ σ y)` identifies `G` with the set of the maps `g` that are ring homomorphisms over `K`, keep the valuation, and send each `y` to a root of the minimal polynomial of `y`. This set is closed, and it lies in the product of the finite sets of roots, which is compact by Tychonoff's theorem. Each such `g` is bijective, since `K̃` is algebraic over `K`.

## The scope

* In the handbook `G = Aut(K̃|K^h)` with the Krull topology. By Lemma 7.3.3, part 1, this is the group of the automorphisms of `K̃` over `K` that keep the valuation. This file takes `G` as this group. Part 1 is `Singularity.T3IsometryGroup.mem_isometryGroup_iff`. The topology of pointwise convergence that this file uses is the Krull topology, but the file does not need this fact.
* Part 4 of Lemma 7.3.3 is `Singularity.T3ActionClosure.smul_eq_of_isApprox`. Here it is used only for `K`, which each `σ̂` fixes.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3: Lemma 7.3.3 (Lemma 6.6.2), parts 2 and 3, the compactness of `G` in the notation of Section 7.3, and Step 0 of the proof of Theorem 7.3.4 (Theorem 6.6.3).
* The handbook, Volume 9, Section 6.6: Lemma 6.6.2 and Theorem 6.6.3.
-/

open scoped NNReal Topology Polynomial

open Filter Polynomial

namespace Singularity

namespace T3ClosureAction

open T3ActionClosure T3PrimitiveElement

/-! ### Bounds for products and inverses -/

section Bounds

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

/-- **Products are continuous.** For `y, y'` and `γ > 0` there is `δ > 0` such that `v (y y' - y₀ y₁) < γ` whenever `v (y - y₀) < δ` and `v (y' - y₁) < δ`. -/
theorem exists_mul_lt (y y' : Ω) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ y₀ y₁ : Ω, v (y - y₀) < δ → v (y' - y₁) < δ →
      v (y * y' - y₀ * y₁) < γ := by
  set M : ℝ≥0 := max (v y) (max (v y') 1) with hMdef
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨min 1 (γ / M), lt_min one_pos (div_pos hγ hM), fun y₀ y₁ h₀ h₁ => ?_⟩
  have hδM : M * min 1 (γ / M) ≤ γ :=
    calc M * min 1 (γ / M) ≤ M * (γ / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le
      _ = γ := mul_div_cancel₀ γ hM.ne'
  have hy₁ : v y₁ ≤ M := by
    have h := v.map_sub y' (y' - y₁)
    rw [sub_sub_cancel] at h
    refine h.trans (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) ?_)
    exact (h₁.le.trans (min_le_left _ _)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have e : y * y' - y₀ * y₁ = y * (y' - y₁) + y₁ * (y - y₀) := by ring
  rw [e]
  refine v.map_add_lt ?_ ?_
  · rw [map_mul]
    calc v y * v (y' - y₁) ≤ M * v (y' - y₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
      _ < M * min 1 (γ / M) := mul_lt_mul_of_pos_left h₁ hM
      _ ≤ γ := hδM
  · rw [map_mul]
    calc v y₁ * v (y - y₀) ≤ M * v (y - y₀) := mul_le_mul_of_nonneg_right hy₁ zero_le
      _ < M * min 1 (γ / M) := mul_lt_mul_of_pos_left h₀ hM
      _ ≤ γ := hδM

/-- **Inverses are continuous.** For `y ≠ 0` and `γ > 0` there is `δ > 0` such that `v (y⁻¹ - y₀⁻¹) < γ` whenever `v (y - y₀) < δ`. -/
theorem exists_inv_lt {y : Ω} (hy : y ≠ 0) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ y₀ : Ω, v (y - y₀) < δ → v (y⁻¹ - y₀⁻¹) < γ := by
  have hv : 0 < v y := v.pos_iff.mpr hy
  refine ⟨min (v y) (γ * (v y * v y)), lt_min hv (mul_pos hγ (mul_pos hv hv)), fun y₀ h => ?_⟩
  have h1 : v (y₀ - y) < v y := by
    rw [v.map_sub_swap]
    exact h.trans_le (min_le_left _ _)
  have hy₀v : v y₀ = v y := v.map_eq_of_sub_lt h1
  have hy₀ : y₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hy₀v
    exact hv.ne hy₀v
  rw [inv_sub_inv hy hy₀, map_div₀, map_mul, hy₀v, v.map_sub_swap, div_lt_iff₀ (mul_pos hv hv)]
  exact h.trans_le (min_le_right _ _)

/-- A real `a` with `a ≤ max γ b` for each `γ > 0` has `a ≤ b`. -/
theorem le_of_forall_le_max {a b : ℝ≥0} (h : ∀ γ : ℝ≥0, 0 < γ → a ≤ max γ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  have h' := h c (lt_of_le_of_lt zero_le hbc)
  rw [max_eq_left hbc.le] at h'
  exact absurd hca (not_lt.mpr h')

end Bounds

/-! ### The closure of a subfield -/

section Closure

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

/-- Each point of `D` is approximated by `D`. -/
theorem isApprox_of_mem {D : Set Ω} {y : Ω} (hy : y ∈ D) : IsApprox v D y :=
  fun _ hγ => ⟨y, hy, by rwa [sub_self, map_zero]⟩

/-- **The closure is closed.** If each point of `D'` is approximated by `D`, then each point that `D'` approximates is approximated by `D`. -/
theorem IsApprox.trans {D D' : Set Ω} (hD : ∀ z ∈ D', IsApprox v D z) {y : Ω}
    (hy : IsApprox v D' y) : IsApprox v D y := by
  intro γ hγ
  obtain ⟨z, hz, h1⟩ := hy γ hγ
  obtain ⟨y₀, hy₀, h2⟩ := hD z hz γ hγ
  refine ⟨y₀, hy₀, ?_⟩
  have e : y - y₀ = (y - z) + (z - y₀) := by ring
  rw [e]
  exact v.map_add_lt h1 h2

/-- **The closure of a subfield.** The set of the elements of `Ω` that the subfield `A` approximates is a subfield of `Ω`. -/
def approxClosure (A : Subfield Ω) : Subfield Ω where
  carrier := {y | IsApprox v (A : Set Ω) y}
  zero_mem' := isApprox_of_mem v A.zero_mem
  one_mem' := isApprox_of_mem v A.one_mem
  add_mem' := by
    intro y y' hy hy' γ hγ
    obtain ⟨y₀, h₀, l₀⟩ := hy γ hγ
    obtain ⟨y₁, h₁, l₁⟩ := hy' γ hγ
    refine ⟨y₀ + y₁, A.add_mem h₀ h₁, ?_⟩
    have e : y + y' - (y₀ + y₁) = (y - y₀) + (y' - y₁) := by ring
    rw [e]
    exact v.map_add_lt l₀ l₁
  neg_mem' := by
    intro y hy γ hγ
    obtain ⟨y₀, h₀, l₀⟩ := hy γ hγ
    refine ⟨-y₀, A.neg_mem h₀, ?_⟩
    rw [show -y - -y₀ = -(y - y₀) by ring, Valuation.map_neg]
    exact l₀
  mul_mem' := by
    intro y y' hy hy' γ hγ
    obtain ⟨δ, hδ, hmul⟩ := exists_mul_lt v y y' hγ
    obtain ⟨y₀, h₀, l₀⟩ := hy δ hδ
    obtain ⟨y₁, h₁, l₁⟩ := hy' δ hδ
    exact ⟨y₀ * y₁, A.mul_mem h₀ h₁, hmul y₀ y₁ l₀ l₁⟩
  inv_mem' := by
    intro y hy γ hγ
    by_cases h0 : y = 0
    · rw [h0, inv_zero]
      exact isApprox_of_mem v A.zero_mem γ hγ
    obtain ⟨δ, hδ, hinv⟩ := exists_inv_lt v h0 hγ
    obtain ⟨y₀, h₀, l₀⟩ := hy δ hδ
    exact ⟨y₀⁻¹, A.inv_mem h₀, hinv y₀ l₀⟩

theorem mem_approxClosure {A : Subfield Ω} {y : Ω} :
    y ∈ approxClosure v A ↔ IsApprox v (A : Set Ω) y :=
  Iff.rfl

theorem le_approxClosure (A : Subfield Ω) : A ≤ approxClosure v A :=
  fun _ hy => isApprox_of_mem v hy

theorem approxClosure_mono {A B : Subfield Ω} (h : A ≤ B) :
    approxClosure v A ≤ approxClosure v B := by
  intro y hy γ hγ
  obtain ⟨y₀, h₀, l⟩ := hy γ hγ
  exact ⟨y₀, h h₀, l⟩

/-- **The closure is closed.** An element that the closure of `A` approximates lies in the closure of `A`. -/
theorem mem_approxClosure_of_isApprox {A : Subfield Ω} {y : Ω}
    (hy : IsApprox v (approxClosure v A : Set Ω) y) : y ∈ approxClosure v A :=
  IsApprox.trans v (fun _ hz => hz) hy

/-- **The closure is complete.** If `Ω` is sequentially complete, then so is the closure of a subfield, with the restriction of the valuation. -/
theorem isSequentiallyComplete_approxClosure (hv : IsSequentiallyComplete v) (A : Subfield Ω) :
    IsSequentiallyComplete (v.comap (approxClosure v A).subtype) := by
  intro a ha
  obtain ⟨x, hx⟩ := hv (fun n => (a n : Ω)) fun ε hε => by
    obtain ⟨N, hN⟩ := ha ε hε
    exact ⟨N, fun i j hi hj => by simpa using hN i j hi hj⟩
  have hxC : x ∈ approxClosure v A := by
    refine mem_approxClosure_of_isApprox v fun γ hγ => ?_
    obtain ⟨N, hN⟩ := hx γ hγ
    exact ⟨a N, (a N).2, by rw [v.map_sub_swap]; exact hN N le_rfl⟩
  refine ⟨⟨x, hxC⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun i hi => by simpa using hN i hi⟩

end Closure

/-! ### The continuous extension of an isometry -/

section Extension

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

variable (A : Type*) [Field A] [Algebra A Ω]

/-- **The closure of a field.** The closure in `Ω` of the image of `A`. In the handbook, `A = K̃` and this is the field `C_x`. -/
abbrev fieldClosure : Subfield Ω :=
  approxClosure v (algebraMap A Ω).fieldRange

variable {A}

theorem exists_valuation_sub_lt {y : Ω} (hy : y ∈ fieldClosure v A) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ a : A, v (y - algebraMap A Ω a) < γ := by
  obtain ⟨y₀, hy₀, h⟩ := hy γ hγ
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hy₀
  exact ⟨a, h⟩

theorem algebraMap_mem_fieldClosure (a : A) : algebraMap A Ω a ∈ fieldClosure v A :=
  le_approxClosure v _ (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩)

/-- **The value of the extension.** The element `z` is the value at `y` of the continuous extension of the map `f : A → A`: for each `γ > 0` some `a ∈ A` has `v (y - a) < γ` and `v (z - f a) < γ`. -/
def IsExtValue (f : A → A) (y z : Ω) : Prop :=
  ∀ γ : ℝ≥0, 0 < γ → ∃ a : A, v (y - algebraMap A Ω a) < γ ∧ v (z - algebraMap A Ω (f a)) < γ

/-- **The extension is unique** (Volume 9, Lemma 7.3.3, part 2, of the handbook, which is Lemma 6.6.2). -/
theorem IsExtValue.unique {f : A → A}
    (hf : ∀ a b : A, v (algebraMap A Ω (f a) - algebraMap A Ω (f b)) =
      v (algebraMap A Ω a - algebraMap A Ω b)) {y z z' : Ω}
    (hz : IsExtValue v f y z) (hz' : IsExtValue v f y z') : z = z' := by
  by_contra hne
  have hpos : 0 < v (z - z') := v.pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨a, h₀, l₀⟩ := hz _ hpos
  obtain ⟨b, h₁, l₁⟩ := hz' _ hpos
  have h01 : v (algebraMap A Ω (f a) - algebraMap A Ω (f b)) < v (z - z') := by
    rw [hf a b]
    have e : algebraMap A Ω a - algebraMap A Ω b =
        -(y - algebraMap A Ω a) + (y - algebraMap A Ω b) := by ring
    rw [e]
    exact v.map_add_lt (by rwa [Valuation.map_neg]) h₁
  have e : z - z' = ((z - algebraMap A Ω (f a)) + (algebraMap A Ω (f a) - algebraMap A Ω (f b))) -
      (z' - algebraMap A Ω (f b)) := by ring
  have h := v.map_sub_lt (v.map_add_lt l₀ h01) l₁
  rw [← e] at h
  exact lt_irrefl _ h

/-- **The extension exists** (Volume 9, Lemma 7.3.3, part 2, of the handbook, which is Lemma 6.6.2). If `Ω` is sequentially complete and `f` keeps the distances, then each point of the closure of `A` has a value of the extension of `f`. -/
theorem exists_isExtValue (hv : IsSequentiallyComplete v) {f : A → A}
    (hf : ∀ a b : A, v (algebraMap A Ω (f a) - algebraMap A Ω (f b)) =
      v (algebraMap A Ω a - algebraMap A Ω b)) {y : Ω} (hy : y ∈ fieldClosure v A) :
    ∃ z, IsExtValue v f y z := by
  have hn : ∀ n : ℕ, (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := fun n => by positivity
  choose s hs using fun n : ℕ => exists_valuation_sub_lt v hy (hn n)
  have hmono : ∀ {N i : ℕ}, N ≤ i → (1 : ℝ≥0) / ((i : ℝ≥0) + 1) ≤ 1 / ((N : ℝ≥0) + 1) :=
    fun h => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have hss : ∀ {N i j : ℕ}, N ≤ i → N ≤ j →
      v (algebraMap A Ω (s i) - algebraMap A Ω (s j)) < 1 / ((N : ℝ≥0) + 1) := by
    intro N i j hi hj
    have e : algebraMap A Ω (s i) - algebraMap A Ω (s j) =
        -(y - algebraMap A Ω (s i)) + (y - algebraMap A Ω (s j)) := by ring
    rw [e]
    exact v.map_add_lt (by rw [Valuation.map_neg]; exact (hs i).trans_le (hmono hi))
      ((hs j).trans_le (hmono hj))
  obtain ⟨z, hz⟩ := hv (fun n => algebraMap A Ω (f (s n))) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun i j hi hj => by rw [hf]; exact (hss hi hj).trans hN⟩
  refine ⟨z, fun γ hγ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hγ
  obtain ⟨N₂, hN₂⟩ := hz γ hγ
  refine ⟨s (max N₁ N₂), ((hs _).trans_le (hmono (le_max_left _ _))).trans hN₁, ?_⟩
  rw [v.map_sub_swap]
  exact hN₂ _ (le_max_right _ _)

/-- The extension agrees with `f` on `A`. -/
theorem isExtValue_algebraMap (f : A → A) (a : A) :
    IsExtValue v f (algebraMap A Ω a) (algebraMap A Ω (f a)) :=
  fun _ hγ => ⟨a, by rwa [sub_self, map_zero], by rwa [sub_self, map_zero]⟩

/-- The values of the extension lie in the closure of `A`. -/
theorem IsExtValue.mem_fieldClosure {f : A → A} {y z : Ω} (hz : IsExtValue v f y z) :
    z ∈ fieldClosure v A := by
  refine (mem_approxClosure v).mpr fun γ hγ => ?_
  obtain ⟨a, -, h⟩ := hz γ hγ
  exact ⟨algebraMap A Ω (f a), RingHom.mem_fieldRange.mpr ⟨f a, rfl⟩, h⟩

/-- **The extension is additive.** -/
theorem IsExtValue.add {f : A → A} (hadd : ∀ a b, f (a + b) = f a + f b) {y y' z z' : Ω}
    (hz : IsExtValue v f y z) (hz' : IsExtValue v f y' z') :
    IsExtValue v f (y + y') (z + z') := by
  intro γ hγ
  obtain ⟨a, h1, h2⟩ := hz γ hγ
  obtain ⟨b, h3, h4⟩ := hz' γ hγ
  refine ⟨a + b, ?_, ?_⟩
  · rw [map_add, show y + y' - (algebraMap A Ω a + algebraMap A Ω b) =
      (y - algebraMap A Ω a) + (y' - algebraMap A Ω b) by ring]
    exact v.map_add_lt h1 h3
  · rw [hadd, map_add, show z + z' - (algebraMap A Ω (f a) + algebraMap A Ω (f b)) =
      (z - algebraMap A Ω (f a)) + (z' - algebraMap A Ω (f b)) by ring]
    exact v.map_add_lt h2 h4

/-- **The extension is multiplicative.** -/
theorem IsExtValue.mul {f : A → A} (hmul : ∀ a b, f (a * b) = f a * f b) {y y' z z' : Ω}
    (hz : IsExtValue v f y z) (hz' : IsExtValue v f y' z') :
    IsExtValue v f (y * y') (z * z') := by
  intro γ hγ
  obtain ⟨δ₁, hδ₁, hm₁⟩ := exists_mul_lt v y y' hγ
  obtain ⟨δ₂, hδ₂, hm₂⟩ := exists_mul_lt v z z' hγ
  obtain ⟨a, h1, h2⟩ := hz _ (lt_min hδ₁ hδ₂)
  obtain ⟨b, h3, h4⟩ := hz' _ (lt_min hδ₁ hδ₂)
  refine ⟨a * b, ?_, ?_⟩
  · rw [map_mul]
    exact hm₁ _ _ (h1.trans_le (min_le_left _ _)) (h3.trans_le (min_le_left _ _))
  · rw [hmul, map_mul]
    exact hm₂ _ _ (h2.trans_le (min_le_right _ _)) (h4.trans_le (min_le_right _ _))

/-- **The extension keeps the valuation.** -/
theorem IsExtValue.valuation_eq {f : A → A}
    (hf0 : ∀ a, v (algebraMap A Ω (f a)) = v (algebraMap A Ω a)) {y z : Ω}
    (hz : IsExtValue v f y z) : v z = v y := by
  refine le_antisymm (le_of_forall_le_max fun γ hγ => ?_) (le_of_forall_le_max fun γ hγ => ?_)
  · obtain ⟨a, h1, h2⟩ := hz γ hγ
    have hz1 := v.map_add (z - algebraMap A Ω (f a)) (algebraMap A Ω (f a))
    rw [sub_add_cancel, hf0 a] at hz1
    have hy1 := v.map_add (algebraMap A Ω a - y) y
    rw [sub_add_cancel, v.map_sub_swap] at hy1
    exact hz1.trans (max_le (h2.le.trans (le_max_left _ _))
      (hy1.trans (max_le (h1.le.trans (le_max_left _ _)) (le_max_right _ _))))
  · obtain ⟨a, h1, h2⟩ := hz γ hγ
    have hy1 := v.map_add (y - algebraMap A Ω a) (algebraMap A Ω a)
    rw [sub_add_cancel, ← hf0 a] at hy1
    have hz1 := v.map_add (algebraMap A Ω (f a) - z) z
    rw [sub_add_cancel, v.map_sub_swap] at hz1
    exact hy1.trans (max_le (h1.le.trans (le_max_left _ _))
      (hz1.trans (max_le (h2.le.trans (le_max_left _ _)) (le_max_right _ _))))

/-- **The extension of a composition** (Volume 9, Lemma 7.3.3, part 2, of the handbook, which is Lemma 6.6.2). If `z` is the value of the extension of `f` at `y`, and `w` is the value of the extension of `g` at `z`, then `w` is the value of the extension of `g ∘ f` at `y`. Here `f` keeps the distances and is onto. -/
theorem IsExtValue.comp {f g : A → A}
    (hf : ∀ a b : A, v (algebraMap A Ω (f a) - algebraMap A Ω (f b)) =
      v (algebraMap A Ω a - algebraMap A Ω b)) (hfs : Function.Surjective f) {y z w : Ω}
    (hz : IsExtValue v f y z) (hw : IsExtValue v g z w) : IsExtValue v (g ∘ f) y w := by
  intro γ hγ
  obtain ⟨b, h1, h2⟩ := hw γ hγ
  obtain ⟨a, rfl⟩ := hfs b
  obtain ⟨c, h3, h4⟩ := hz γ hγ
  refine ⟨a, ?_, h2⟩
  have hac : v (algebraMap A Ω a - algebraMap A Ω c) < γ := by
    rw [← hf a c]
    have e : algebraMap A Ω (f a) - algebraMap A Ω (f c) =
        -(z - algebraMap A Ω (f a)) + (z - algebraMap A Ω (f c)) := by ring
    rw [e]
    exact v.map_add_lt (by rwa [Valuation.map_neg]) h4
  have e : y - algebraMap A Ω a = (y - algebraMap A Ω c) - (algebraMap A Ω a - algebraMap A Ω c) := by
    ring
  rw [e]
  exact v.map_sub_lt h3 hac

end Extension

/-! ### The action on the closure -/

section Action

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)
variable (G A : Type*) [Group G] [Field A] [Algebra A Ω] [MulSemiringAction G A]

/-- **An action that keeps the valuation.** Each element of `G` keeps the valuation on `A`. -/
def IsIsometricAction : Prop :=
  ∀ (σ : G) (a : A), v (algebraMap A Ω (σ • a)) = v (algebraMap A Ω a)

variable {G A}

theorem valuation_smul_sub_smul (hiso : IsIsometricAction v G A) (σ : G) (a b : A) :
    v (algebraMap A Ω (σ • a) - algebraMap A Ω (σ • b)) =
      v (algebraMap A Ω a - algebraMap A Ω b) := by
  rw [← map_sub, ← smul_sub, hiso, map_sub]

variable [hv : Fact (IsSequentiallyComplete v)] [hiso : Fact (IsIsometricAction v G A)]

/-- **The continuous extension `σ̂` of `σ`** (Volume 9, Lemma 7.3.3, part 2, of the handbook, which is Lemma 6.6.2). -/
noncomputable def extSMul (σ : G) (y : fieldClosure v A) : fieldClosure v A :=
  ⟨Classical.choose (exists_isExtValue v hv.out (f := (fun a : A => σ • a))
      (valuation_smul_sub_smul v hiso.out σ) y.2),
    (Classical.choose_spec (exists_isExtValue v hv.out (f := (fun a : A => σ • a))
      (valuation_smul_sub_smul v hiso.out σ) y.2)).mem_fieldClosure v⟩

theorem isExtValue_extSMul (σ : G) (y : fieldClosure v A) :
    IsExtValue v (fun a : A => σ • a) (y : Ω) (extSMul v σ y) :=
  Classical.choose_spec (exists_isExtValue v hv.out (f := (fun a : A => σ • a))
    (valuation_smul_sub_smul v hiso.out σ) y.2)

theorem extSMul_eq {σ : G} {y z : fieldClosure v A} (h : IsExtValue v (fun a : A => σ • a) (y : Ω) z) :
    extSMul v σ y = z :=
  Subtype.ext ((isExtValue_extSMul v σ y).unique v (valuation_smul_sub_smul v hiso.out σ) h)

theorem extSMul_algebraMap (σ : G) (a : A) :
    extSMul v σ ⟨algebraMap A Ω a, algebraMap_mem_fieldClosure v a⟩ =
      ⟨algebraMap A Ω (σ • a), algebraMap_mem_fieldClosure v (σ • a)⟩ :=
  extSMul_eq v (isExtValue_algebraMap v (fun a : A => σ • a) a)

theorem extSMul_one (y : fieldClosure v A) : extSMul v (1 : G) y = y := by
  refine extSMul_eq v fun γ hγ => ?_
  obtain ⟨a, h⟩ := exists_valuation_sub_lt v y.2 hγ
  exact ⟨a, h, by simpa only [one_smul] using h⟩

theorem extSMul_mul (σ τ : G) (y : fieldClosure v A) :
    extSMul v (σ * τ) y = extSMul v σ (extSMul v τ y) := by
  have h := (isExtValue_extSMul v τ y).comp v (valuation_smul_sub_smul v hiso.out τ)
    (MulAction.surjective τ) (isExtValue_extSMul v σ (extSMul v τ y))
  have e : ((fun a : A => σ • a) ∘ (fun a : A => τ • a) : A → A) = (fun a : A => (σ * τ) • a) :=
    funext fun a => (mul_smul σ τ a).symm
  rw [e] at h
  exact extSMul_eq v h

theorem extSMul_zero (σ : G) : extSMul v σ (0 : fieldClosure v A) = 0 := by
  have h := isExtValue_algebraMap v (fun a : A => σ • a) (0 : A)
  simp only [smul_zero, map_zero] at h
  exact extSMul_eq v h

theorem extSMul_one' (σ : G) : extSMul v σ (1 : fieldClosure v A) = 1 := by
  have h := isExtValue_algebraMap v (fun a : A => σ • a) (1 : A)
  simp only [smul_one, map_one] at h
  exact extSMul_eq v h

theorem extSMul_add (σ : G) (y y' : fieldClosure v A) :
    extSMul v σ (y + y') = extSMul v σ y + extSMul v σ y' :=
  extSMul_eq v ((isExtValue_extSMul v σ y).add v (fun a b => smul_add σ a b)
    (isExtValue_extSMul v σ y'))

theorem extSMul_mul' (σ : G) (y y' : fieldClosure v A) :
    extSMul v σ (y * y') = extSMul v σ y * extSMul v σ y' :=
  extSMul_eq v ((isExtValue_extSMul v σ y).mul v (fun a b => smul_mul' σ a b)
    (isExtValue_extSMul v σ y'))

/-- **The group acts on the closure** (Volume 9, Lemma 7.3.3, part 2, of the handbook, which is Lemma 6.6.2). A group that acts on `A` by automorphisms that keep the valuation acts on the closure of `A` in the complete field `Ω` by the continuous extensions `σ̂`. -/
noncomputable instance instMulSemiringActionFieldClosure :
    MulSemiringAction G (fieldClosure v A) where
  smul := extSMul v
  one_smul := extSMul_one v
  mul_smul := extSMul_mul v
  smul_zero := extSMul_zero v
  smul_add := extSMul_add v
  smul_one := extSMul_one' v
  smul_mul := extSMul_mul' v

theorem smul_def (σ : G) (y : fieldClosure v A) : σ • y = extSMul v σ y :=
  rfl

/-- `σ̂` extends `σ`. -/
theorem smul_algebraMap (σ : G) (a : A) :
    σ • (⟨algebraMap A Ω a, algebraMap_mem_fieldClosure v a⟩ : fieldClosure v A) =
      ⟨algebraMap A Ω (σ • a), algebraMap_mem_fieldClosure v (σ • a)⟩ :=
  extSMul_algebraMap v σ a

/-- **`σ̂` keeps the valuation** (Volume 9, Lemma 7.3.3, part 2, of the handbook, which is Lemma 6.6.2). -/
theorem valuation_smul (σ : G) (y : fieldClosure v A) : v ((σ • y : fieldClosure v A) : Ω) = v y :=
  (isExtValue_extSMul v σ y).valuation_eq v (hiso.out σ)

/-- **The action on the closure is continuous** (Volume 9, Lemma 7.3.3, part 3, of the handbook, which is Lemma 6.6.2). If the set of the `σ` with `σ a = σ₀ a` is a neighbourhood of `σ₀` for each `a ∈ A`, then the orbit map of each point of the closure is continuous. -/
theorem orbitContinuous_fieldClosure [TopologicalSpace G]
    (hopen : ∀ (a : A) (σ₀ : G), {σ : G | σ • a = σ₀ • a} ∈ 𝓝 σ₀) (y : fieldClosure v A) :
    OrbitContinuous (v.comap (fieldClosure v A).subtype) G y := by
  intro σ₀ γ hγ
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt v y.2 hγ
  set ya : fieldClosure v A := ⟨algebraMap A Ω a, algebraMap_mem_fieldClosure v a⟩
  filter_upwards [hopen a σ₀] with σ hσ
  have hσ' : σ • ya = σ₀ • ya := by
    rw [smul_algebraMap, smul_algebraMap]
    exact Subtype.ext (congrArg (algebraMap A Ω) hσ)
  have e : σ • y - σ₀ • y = σ • (y - ya) - σ₀ • (y - ya) := by
    rw [smul_sub, smul_sub, hσ']
    ring
  have hya : v ((y - ya : fieldClosure v A) : Ω) < γ := ha
  rw [Valuation.comap_apply, e, Subfield.coe_subtype, Subfield.coe_sub]
  exact v.map_sub_lt ((valuation_smul v σ _).trans_lt hya) ((valuation_smul v σ₀ _).trans_lt hya)

end Action

/-! ### The compact group -/

section Galois

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0) (K : Type*) [Field K] [Algebra K Ω]

/-- **The group `G`.** The group of the automorphisms of the algebraic closure `K̃` of `K` in `Ω` over `K` that keep the valuation. By Volume 9, Lemma 7.3.3, part 1, of the handbook (Lemma 6.6.2), this is the group `Aut(K̃|K^h)`. -/
def isometryGroup : Subgroup (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) where
  carrier := {σ | ∀ y, v (algebraMap (algebraicClosure K Ω) Ω (σ y)) =
    v (algebraMap (algebraicClosure K Ω) Ω y)}
  one_mem' := fun _ => rfl
  mul_mem' := fun {σ τ} hσ hτ y => (hσ (τ y)).trans (hτ y)
  inv_mem' := fun {σ} hσ y => by
    have h := hσ (σ⁻¹ y)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
    exact h.symm

theorem isIsometricAction_isometryGroup :
    IsIsometricAction v (isometryGroup v K) (algebraicClosure K Ω) :=
  fun σ a => σ.2 a

instance : Fact (IsIsometricAction v (isometryGroup v K) (algebraicClosure K Ω)) :=
  ⟨isIsometricAction_isometryGroup v K⟩

/-- The map that sends `σ ∈ G` to the map `y ↦ σ y` of `K̃` to itself. -/
def toFun (σ : isometryGroup v K) : algebraicClosure K Ω → algebraicClosure K Ω :=
  fun y => (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) y

/-- The discrete topology on `K̃`. -/
abbrev discreteTop : TopologicalSpace (algebraicClosure K Ω) := ⊥

attribute [local instance] discreteTop

theorem discreteTopology_discreteTop : DiscreteTopology (algebraicClosure K Ω) :=
  ⟨rfl⟩

attribute [local instance] discreteTopology_discreteTop

/-- **The topology of `G`.** The topology of pointwise convergence on `K̃` with the discrete topology. It is the Krull topology. -/
instance : TopologicalSpace (isometryGroup v K) :=
  TopologicalSpace.induced (toFun v K) inferInstance

theorem isInducing_toFun : Topology.IsInducing (toFun v K) :=
  ⟨rfl⟩

/-- A condition on finitely many coordinates gives a closed set of maps. -/
theorem isClosed_setOf_coords {ι L : Type*} [TopologicalSpace L] [DiscreteTopology L] {n : ℕ}
    (c : Fin n → ι) (P : (Fin n → L) → Prop) :
    IsClosed {g : ι → L | P fun i => g (c i)} :=
  (isClosed_discrete {x | P x}).preimage (continuous_pi fun i => continuous_apply (c i))

/-- **The stabilizers are open.** For `y ∈ K̃` and `σ₀ ∈ G`, the set of the `σ ∈ G` with `σ y = σ₀ y` is a neighbourhood of `σ₀`. -/
theorem setOf_smul_eq_mem_nhds (y : algebraicClosure K Ω) (σ₀ : isometryGroup v K) :
    {σ : isometryGroup v K | σ • y = σ₀ • y} ∈ 𝓝 σ₀ := by
  have hcont : Continuous fun σ : isometryGroup v K => σ • y :=
    (continuous_apply y).comp (isInducing_toFun v K).continuous
  exact ((isOpen_discrete {σ₀ • y}).preimage hcont).mem_nhds rfl

/-- **`G` is compact** (Volume 9, Section 7.3 of the handbook, the notation). -/
instance instCompactSpaceIsometryGroup : CompactSpace (isometryGroup v K) := by
  set L := algebraicClosure K Ω
  let F : isometryGroup v K → (L → L) := toFun v K
  have hF : Topology.IsInducing F := isInducing_toFun v K
  let Z : Set (L → L) := {g | (∀ a b, g (a + b) = g a + g b) ∧ (∀ a b, g (a * b) = g a * g b) ∧
    (∀ c : K, g (algebraMap K L c) = algebraMap K L c) ∧
    (∀ y, v (algebraMap L Ω (g y)) = v (algebraMap L Ω y)) ∧
    ∀ y, g y ∈ (minpoly K y).rootSet L}
  have hZ : Set.range F = Z := by
    ext g
    constructor
    · rintro ⟨σ, rfl⟩
      refine ⟨fun a b => map_add _ a b, fun a b => map_mul _ a b, fun c => AlgEquiv.commutes _ c,
        σ.2, fun y => ?_⟩
      rw [mem_rootSet]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), ?_⟩
      have h := Polynomial.aeval_algHom_apply ((σ : L ≃ₐ[K] L) : L →ₐ[K] L) y (minpoly K y)
      rw [minpoly.aeval, map_zero] at h
      exact h
    · rintro ⟨hadd, hmul, hc, hval, -⟩
      let φ : L →ₐ[K] L :=
        { toFun := g
          map_one' := by simpa using hc 1
          map_mul' := hmul
          map_zero' := by simpa using hc 0
          map_add' := hadd
          commutes' := hc }
      let σ : L ≃ₐ[K] L := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
      exact ⟨⟨σ, hval⟩, rfl⟩
  have hZc : IsCompact Z := by
    have hpi : IsCompact (Set.pi Set.univ fun y : L => (minpoly K y).rootSet L) :=
      isCompact_univ_pi fun y => (rootSet_finite _ _).isCompact
    refine hpi.of_isClosed_subset ?_ fun g hg y _ => hg.2.2.2.2 y
    simp only [Z, Set.ofPred_and, Set.ofPred_forall]
    refine ((isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_setOf_coords ![a + b, a, b] fun x => x 0 = x 1 + x 2).inter
      ((isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_setOf_coords ![a * b, a, b] fun x => x 0 = x 1 * x 2).inter
      ((isClosed_iInter fun c =>
        isClosed_setOf_coords ![algebraMap K L c] fun x => x 0 = algebraMap K L c).inter
      ((isClosed_iInter fun y =>
        isClosed_setOf_coords ![y] fun x => v (algebraMap L Ω (x 0)) = v (algebraMap L Ω y)).inter
      (isClosed_iInter fun y =>
        isClosed_setOf_coords ![y] fun x => x 0 ∈ (minpoly K y).rootSet L)))))
  refine ⟨?_⟩
  rw [hF.isCompact_iff, Set.image_univ, hZ]
  exact hZc

/-- **`σ̂` fixes `K`.** Each `σ̂` fixes each point of `C` that lies in the image of `K`. -/
theorem smul_eq_self_of_mem_range [Fact (IsSequentiallyComplete v)] (σ : isometryGroup v K)
    (c : fieldClosure v (algebraicClosure K Ω)) (hc : (c : Ω) ∈ Set.range (algebraMap K Ω)) :
    σ • c = c := by
  obtain ⟨c', hc'⟩ := hc
  have h := smul_algebraMap v σ (algebraMap K (algebraicClosure K Ω) c')
  have hfix : σ • algebraMap K (algebraicClosure K Ω) c' = algebraMap K (algebraicClosure K Ω) c' :=
    AlgEquiv.commutes (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) c'
  rw [hfix] at h
  have e : c = ⟨algebraMap (algebraicClosure K Ω) Ω (algebraMap K (algebraicClosure K Ω) c'),
      algebraMap_mem_fieldClosure v _⟩ :=
    Subtype.ext (by
      rw [← hc']
      exact IsScalarTower.algebraMap_apply K (algebraicClosure K Ω) Ω c')
  rw [e]
  exact h

/-- **The stabilizer lemma for the action on `C`** (Volume 9, Theorem 7.3.4, Step 0 of the proof, which is Theorem 6.6.3, with Lemma 7.3.1, which is Lemma 6.6.1, and Lemma 7.3.3, which is Lemma 6.6.2, of the handbook). Let `Ω` be sequentially complete, let `C` be the closure of `K̃`, let `G` be the group of the automorphisms of `K̃` over `K` that keep the valuation, and let `G` act on `C` by the extensions `σ̂`. Let `K₀` be a subfield of `C` that each `σ̂` fixes, and let `k ⊆ K₀` be a subfield on which `v` is trivial. Let `t, a ∈ C`, and let `f ∈ K₀[T, Y]` have `f(t, a) = 0` and `∂f/∂Y (t, a) ≠ 0`. Then only finitely many `λ ∈ k` have `Stab(a + λ t) ≠ Stab(t) ∩ Stab(a)`. -/
theorem finite_stabilizer_ne_closure [Fact (IsSequentiallyComplete v)]
    (K₀ k : Subfield (fieldClosure v (algebraicClosure K Ω))) (hkK₀ : k ≤ K₀)
    (hK₀ : ∀ σ : isometryGroup v K, ∀ c ∈ K₀, σ • c = c)
    (hk : ∀ c ∈ k, c ≠ 0 → v (c : Ω) = 1) (t a : fieldClosure v (algebraicClosure K Ω))
    (f : (fieldClosure v (algebraicClosure K Ω))[X][X]) (hf : ∀ i j, (f.coeff i).coeff j ∈ K₀)
    (hf0 : f.evalEval t a = 0) (hf1 : (derivative f).evalEval t a ≠ 0) :
    {l | l ∈ k ∧ MulAction.stabilizer (isometryGroup v K) (a + l * t) ≠
      MulAction.stabilizer (isometryGroup v K) t ⊓ MulAction.stabilizer (isometryGroup v K) a}.Finite :=
  finite_stabilizer_ne (v.comap (fieldClosure v (algebraicClosure K Ω)).subtype) K₀ k hkK₀ hK₀ hk t a
    (orbitContinuous_fieldClosure v (setOf_smul_eq_mem_nhds v K) t)
    (orbitContinuous_fieldClosure v (setOf_smul_eq_mem_nhds v K) a) f hf hf0 hf1

end Galois

end T3ClosureAction

end Singularity
