/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PrimitiveElement

/-!
# The group action on the closure

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves the parts of Lemma 7.3.3 of Volume 9 of the handbook (Lemma 6.6.2) that the proof of Theorem 7.3.4 (Theorem 6.6.3) uses: the continuity of the action and the fact that an isometry is fixed by its values on a dense set.

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/T3PrimitiveElement.lean`. An element `y` is approximated by a set `D` if each real `γ > 0` has some `y₀ ∈ D` with `v (y - y₀) < γ`. In the handbook this is `dist(y, D) = ∞`.

## Main definitions

* `Singularity.T3ActionClosure.IsApprox v D y`: the element `y` is approximated by the set `D`.

## Main results

* `Singularity.T3ActionClosure.eq_of_isApprox`: two isometries that agree on `D` agree at each point that `D` approximates. This is the uniqueness in Lemma 7.3.3, part 2, and Step E of the proof of Theorem 7.3.4, part 2.
* `Singularity.T3ActionClosure.smul_eq_of_isApprox`: Lemma 7.3.3, part 4. An element of `G` that keeps the valuation and fixes `D` fixes each point that `D` approximates.
* `Singularity.T3ActionClosure.orbitContinuous_of_isApprox`: Lemma 7.3.3, part 3. If `G` keeps the valuation and the stabilizer of each point of `D` is open, then the orbit map of each point that `D` approximates is continuous.
* `Singularity.T3ActionClosure.finite_stabilizer_ne_of_isApprox`: Step 0 of the proof of Theorem 7.3.4. The stabilizer lemma (Lemma 7.3.1) applies to such an action.

## The proof

For part 3 let `σ₀ ∈ G`, `γ > 0`, and choose `y₀ ∈ D` with `v (y - y₀) < γ`. Each `σ` in the open set `σ₀ Stab(y₀)` has `σ y₀ = σ₀ y₀`. So `σ y - σ₀ y = σ (y - y₀) - σ₀ (y - y₀)`, and both terms have the value `v (y - y₀) < γ`. For the uniqueness, if `f y ≠ g y`, choose `y₀ ∈ D` with `v (y - y₀) < v (f y - g y)`. Then `f y - g y = (f y - f y₀) - (g y - g y₀)` has a smaller value than itself.

## The scope

* In the handbook `L` is the field `C_x`, `D` is the field `K̃`, and `G` is the group of automorphisms of `K̃` over `K^h` with the Krull topology. The stabilizer of a point of `K̃` is open in the Krull topology. This file takes `G` as a group that acts on `L`, and it takes the open stabilizers as a hypothesis on this action. It does not construct the extension `σ̂` of `σ` to `C_x` (the existence in Lemma 7.3.3, part 2), and it does not prove part 1.
* Parts 2 and 3 of Theorem 7.3.4 are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3: Lemma 7.3.3 (Lemma 6.6.2), parts 2, 3 and 4, and Theorem 7.3.4 (Theorem 6.6.3), Step 0 and Step E of the proof.
* The handbook, Volume 9, Section 6.6: Lemma 6.6.2 and Theorem 6.6.3.
-/

open scoped NNReal Topology Polynomial

open Filter Polynomial

namespace Singularity

namespace T3ActionClosure

open T3PrimitiveElement

section Approx

variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)

/-- **Approximation by a set.** The element `y` is approximated by the set `D` if each real `γ > 0` has some `y₀ ∈ D` with `v (y - y₀) < γ`. In the handbook this is `dist(y, D) = ∞`, so `y` lies in the closure of `D`. -/
def IsApprox (D : Set L) (y : L) : Prop :=
  ∀ γ : ℝ≥0, 0 < γ → ∃ y₀ ∈ D, v (y - y₀) < γ

/-- **Two isometries that agree on a dense set** (Volume 9, Lemma 7.3.3, part 2, the uniqueness, and Step E of the proof of Theorem 7.3.4, part 2, of the handbook, which are Lemma 6.6.2 and Theorem 6.6.3). Let `f` and `g` keep the distances, and let them agree on `D`. Then they agree at each point that `D` approximates. -/
theorem eq_of_isApprox {f g : L → L} (hf : ∀ z z', v (f z - f z') = v (z - z'))
    (hg : ∀ z z', v (g z - g z') = v (z - z')) {D : Set L} (hfg : ∀ z ∈ D, f z = g z) {y : L}
    (hy : IsApprox v D y) : f y = g y := by
  by_contra hne
  have hpos : 0 < v (f y - g y) := v.pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨y₀, hy₀, hlt⟩ := hy _ hpos
  have e : f y - g y = (f y - f y₀) - (g y - g y₀) := by
    rw [hfg y₀ hy₀]
    ring
  have h : v ((f y - f y₀) - (g y - g y₀)) < v (f y - g y) :=
    v.map_sub_lt ((hf y y₀).trans_lt hlt) ((hg y y₀).trans_lt hlt)
  rw [← e] at h
  exact lt_irrefl _ h

end Approx

section Action

variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable {G : Type*} [Group G] [MulSemiringAction G L]

/-- An element of `G` that keeps the valuation keeps the distances. -/
theorem valuation_smul_sub (hiso : ∀ (σ : G) (z : L), v (σ • z) = v z) (σ : G) (z z' : L) :
    v (σ • z - σ • z') = v (z - z') := by
  rw [← smul_sub, hiso]

/-- **The closure is fixed** (Volume 9, Lemma 7.3.3, part 4, of the handbook, which is Lemma 6.6.2). Let the elements of `G` keep the valuation, and let `σ` fix each point of `D`. Then `σ` fixes each point that `D` approximates. In the handbook, `D = K^h`. -/
theorem smul_eq_of_isApprox (hiso : ∀ (σ : G) (z : L), v (σ • z) = v z) {D : Set L} (σ : G)
    (hσ : ∀ z ∈ D, σ • z = z) {y : L} (hy : IsApprox v D y) : σ • y = y :=
  eq_of_isApprox v (f := fun z => σ • z) (g := id) (valuation_smul_sub v hiso σ)
    (fun _ _ => rfl) hσ hy

/-- **The action is continuous** (Volume 9, Lemma 7.3.3, part 3, of the handbook, which is Lemma 6.6.2). Let the elements of `G` keep the valuation, and let the stabilizer of each point of `D` be a neighbourhood of `1`. Then the orbit map of each point that `D` approximates is continuous. In the handbook, `D = K̃` and `G` has the Krull topology. -/
theorem orbitContinuous_of_isApprox [TopologicalSpace G] [ContinuousMul G]
    (hiso : ∀ (σ : G) (z : L), v (σ • z) = v z) {D : Set L}
    (hD : ∀ y₀ ∈ D, (MulAction.stabilizer G y₀ : Set G) ∈ 𝓝 (1 : G)) {y : L}
    (hy : IsApprox v D y) : OrbitContinuous v G y := by
  intro σ₀ γ hγ
  obtain ⟨y₀, hy₀, hlt⟩ := hy γ hγ
  have hcont : Tendsto (fun σ : G => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
    have h : Tendsto (fun σ : G => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 (σ₀⁻¹ * σ₀)) :=
      (continuous_const.mul continuous_id).tendsto σ₀
    rwa [inv_mul_cancel] at h
  filter_upwards [tendsto_def.mp hcont _ (hD y₀ hy₀)] with σ hσ
  have hσ' : σ • y₀ = σ₀ • y₀ := by
    have h : (σ₀⁻¹ * σ) • y₀ = y₀ := MulAction.mem_stabilizer_iff.mp hσ
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h
  have e : σ • y - σ₀ • y = (σ • y - σ • y₀) - (σ₀ • y - σ₀ • y₀) := by
    rw [hσ']
    ring
  rw [e]
  exact v.map_sub_lt ((valuation_smul_sub v hiso σ y y₀).trans_lt hlt)
    ((valuation_smul_sub v hiso σ₀ y y₀).trans_lt hlt)

/-- **The stabilizer lemma applies** (Volume 9, Theorem 7.3.4, Step 0 of the proof, which is Theorem 6.6.3, with Lemma 7.3.1, which is Lemma 6.6.1, of the handbook). Let `G` be a compact group whose elements keep the valuation and fix `K₀`, and let the stabilizer of each point of `D` be a neighbourhood of `1`. Let `t` and `a` be approximated by `D`, let `k ⊆ K₀` be a subfield on which `v` is trivial, and let `f ∈ K₀[T, Y]` have `f(t, a) = 0` and `∂f/∂Y (t, a) ≠ 0`. Then only finitely many `λ ∈ k` have `Stab(a + λ t) ≠ Stab(t) ∩ Stab(a)`. -/
theorem finite_stabilizer_ne_of_isApprox [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    (hiso : ∀ (σ : G) (z : L), v (σ • z) = v z) {D : Set L}
    (hD : ∀ y₀ ∈ D, (MulAction.stabilizer G y₀ : Set G) ∈ 𝓝 (1 : G)) (K₀ k : Subfield L)
    (hkK₀ : k ≤ K₀) (hK₀ : ∀ σ : G, ∀ c ∈ K₀, σ • c = c) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1)
    (t a : L) (ht : IsApprox v D t) (ha : IsApprox v D a) (f : L[X][X])
    (hf : ∀ i j, (f.coeff i).coeff j ∈ K₀) (hf0 : f.evalEval t a = 0)
    (hf1 : (derivative f).evalEval t a ≠ 0) :
    {l : L | l ∈ k ∧ MulAction.stabilizer G (a + l * t) ≠
      MulAction.stabilizer G t ⊓ MulAction.stabilizer G a}.Finite :=
  finite_stabilizer_ne v K₀ k hkK₀ hK₀ hk t a (orbitContinuous_of_isApprox v hiso hD ht)
    (orbitContinuous_of_isApprox v hiso hD ha) f hf hf0 hf1

end Action

end T3ActionClosure

end Singularity
