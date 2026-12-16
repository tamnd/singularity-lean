/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Evaluation

/-!
# Valued fields over `P` in big extensions of `P`

Part of item F41 of the plan for Statement F (issue #1434, Handbook Section 19.3). Several
statements of the leaf route, among them the `factor` clause of a leaf disc
(`Singularity.Model.IsLeafDisc`), quantify over every valued field `(Q, w')` with an isometric
embedding `i : P → Q`, not only over big extensions of `P`. Their proofs work in a large valued
field. This file closes that gap: every such `Q` embeds isometrically over `P` into a big isometric
extension of `(P, w)`, and integral coefficients can be checked after the embedding.

## Main results

* `Singularity.Hull.BigIsometricExtension.exists_ringHom_of_isometric`: given a big extension
  `E₁` of `(P, w)`, there is a big extension `E` containing `E₁` over `P` and an isometric
  embedding `Q → E` over `P`.
* `Singularity.Hull.exists_bigIsometricExtension_ringHom`: the same for a large valued field `P`,
  with `E₁ = P`.
* `Singularity.Polydisc.hasIntegralCoeffs_map_iff_of_isometry`: an isometric embedding keeps and
  reflects integral coefficients.

## The proof

Take `E` with a residue field of more than `#Q` elements
(`Singularity.Hull.BigIsometricExtension.exists_lt_cardinalMk_residueField`). Make `Q` an algebra
over `P` through `i`, and over `k` through `P`. Then the isometric `k`-embedding of `P` into `E`
extends to `Q`, since `Q` has fewer elements than the residue field of `E`
(`Singularity.LargeField.exists_algHom_extends_of_lt`). The valuation of `Q` is trivial on `k`
because `i` is isometric and `P` is large over `k`, so no hypothesis on `Q` is needed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity

namespace Polydisc

variable {P Q σ : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}

/-- An isometric embedding keeps and reflects integral coefficients. -/
theorem hasIntegralCoeffs_map_iff_of_isometry (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)
    (f : MvPowerSeries σ P) :
    HasIntegralCoeffs w' (MvPowerSeries.map φ f) ↔ HasIntegralCoeffs w f := by
  refine ⟨fun h u => ?_, HasIntegralCoeffs.map_of_isometry φ hφ⟩
  have := h u
  rwa [MvPowerSeries.coeff_map, hφ] at this

end Polydisc

namespace Hull

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- **Valued fields over `P` in big extensions.** Let `k` have characteristic `p`, let `E₁` be a
big isometric extension of `(P, w)` and let `i : P → Q` be an isometric embedding into a valued
field `(Q, w')` in the universe of `P`. Then there are a big isometric extension `E` of `(P, w)`,
an isometric `k`-embedding `e : E₁ → E` over `P` and an isometric embedding `σ : Q → E` over `P`.

Not vacuous: for `Q = P` and `i` the identity, `σ` is the embedding of `P` into `E`. -/
theorem BigIsometricExtension.exists_ringHom_of_isometric (p : ℕ) [Fact p.Prime] [CharP k p]
    (E₁ : BigIsometricExtension k w) {Q : Type u} [Field Q] (w' : Valuation Q ℝ≥0)
    (i : P →+* Q) (hi : ∀ x, w' (i x) = w x) :
    ∃ (E : BigIsometricExtension k w) (e : E₁.Q →ₐ[k] E.Q) (σ : Q →+* E.Q),
      (∀ x, E.val (e x) = E₁.val x) ∧ (∀ x, e (E₁.i x) = E.i x) ∧
      (∀ x, E.val (σ x) = w' x) ∧ ∀ x, σ (i x) = E.i x := by
  let _ : Algebra P Q := i.toAlgebra
  let _ : Algebra k Q := ((algebraMap P Q).comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P Q := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨E, e, he, hei, hlt⟩ := BigIsometricExtension.exists_lt_cardinalMk_residueField p E₁ #Q
  obtain ⟨σ, hσ, hσi⟩ := LargeField.exists_algHom_extends_of_lt E.isLarge p w' E.i
    (fun x => (E.val_i x).trans (hi x).symm) hlt
  exact ⟨E, e, σ.toRingHom, he, hei, hσ, hσi⟩

/-- **Valued fields over a large `P` in big extensions.** Let `k` have characteristic `p`, let
`(P, w)` be large valued over `k` and let `i : P → Q` be an isometric embedding into a valued field
`(Q, w')` in the universe of `P`. Then `Q` embeds isometrically over `P` into a big isometric
extension of `(P, w)`.

Not vacuous: for `Q = P` and `i` the identity, `σ` is the embedding of `P` into `E`. -/
theorem exists_bigIsometricExtension_ringHom (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : IsLargeValuedField k w) {Q : Type u} [Field Q] (w' : Valuation Q ℝ≥0) (i : P →+* Q)
    (hi : ∀ x, w' (i x) = w x) :
    ∃ (E : BigIsometricExtension k w) (σ : Q →+* E.Q),
      (∀ x, E.val (σ x) = w' x) ∧ ∀ x, σ (i x) = E.i x := by
  obtain ⟨E, -, σ, -, -, hσ, hσi⟩ :=
    (BigIsometricExtension.self h).exists_ringHom_of_isometric p w' i hi
  exact ⟨E, σ, hσ, hσi⟩

end Hull

end Singularity
