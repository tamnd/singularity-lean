/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange

/-!
# The deck transformations form a group

This file is cut c2 of the input F31 (`Singularity.Model.FlowOfInfiniteDecks`) of the plan for
Statement F (issue #1434). Over a spherically complete field, the deck transformations of a model
with the deck properties form a group (`Singularity.Model.PowerSeriesModel.DeckProperties.group`),
with the product `δ * δ'` given by the composition `δ ∘ δ'`, so that `(δ * δ')(a) = δ(δ'(a))`,
the identity family `X` as unit, and inverses given by the left inverses of the deck properties.
In particular every deck transformation has a two-sided inverse
(`Singularity.Model.PowerSeriesModel.DeckProperties.compFamily_inv_right`).

## Main results

* `Singularity.Polydisc.comp_X_right`: composing the variable `X_m` with a family `δ` gives `δ_m`.
* `Singularity.Polydisc.compFamily_X_right` and `Singularity.Polydisc.compFamily_X_left`:
  `X ∘ δ = δ` and `δ ∘ X = δ`.
* `Singularity.Model.PowerSeriesModel.IsDeckTransformation.compFamily_assoc`: composition of deck
  transformations is associative.
* `Singularity.Model.PowerSeriesModel.DeckProperties.group`: the group of deck transformations.
* `Singularity.Model.PowerSeriesModel.DeckProperties.compFamily_inv_right`: inverses are two-sided.

## Proof

The coefficient of `X_m` at the exponent `v` is `1` for `v = e_m` and `0` otherwise, so the sum
defining `X_m ∘ δ` has the single term `δ_m`. Associativity is the associativity of composition
(`Singularity.Polydisc.comp_compFamily`): deck transformations have integral coefficients and
constant terms in the open unit disc, and integral series are bounded. Closure under composition
is a field of the deck properties, and every deck transformation `δ` has a deck transformation `ε`
with `ε ∘ δ = X` (`Singularity.Model.PowerSeriesModel.DeckProperties.exists_comp_eq_X`), which
gives the left inverse axiom. Neither the prime `p`, the level `j` nor the residue field plays a
role; at `j = 0` the group is trivial.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- Composing the variable `X_m` with the family `δ` gives the series `δ_m`. -/
theorem comp_X_right (δ : Fin j → MvPowerSeries (Fin j) P) (m : Fin j) : comp w δ (X m) = δ m := by
  classical
  ext u
  change valuedSum w _ = _
  refine HasValuedSum.valuedSum_eq ?_
  convert hasValuedSum_of_support_subset (w := w) {Finsupp.single m 1}
    (g := fun v => coeff v (X m : MvPowerSeries (Fin j) P) * coeff u (v.prod fun i e => δ i ^ e))
    (fun v hv => by
      rw [coeff_X, ite_eq_right fun h => hv (Finset.mem_singleton.2 h), zero_mul])
    using 1
  rw [Finset.sum_singleton, coeff_X, ite_eq_left rfl, one_mul,
    Finsupp.prod_single_index (by rw [pow_zero]), pow_one]

/-- Composing the identity family `X` with the family `δ` gives `δ`. -/
theorem compFamily_X_right (δ : Fin j → MvPowerSeries (Fin j) P) :
    compFamily w δ (fun m => X m) = δ :=
  funext fun m => comp_X_right δ m

/-- Composing the family `δ` with the identity family `X` gives `δ`. -/
theorem compFamily_X_left (δ : Fin j → MvPowerSeries (Fin j) P) :
    compFamily w (fun m => X m) δ = δ :=
  funext fun m => comp_X (δ m)

end Polydisc

namespace Model

open Polydisc

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- The deck transformations of the model `S` at level `j`. -/
abbrev DeckTransformations (S : PowerSeriesModel p w η t j) (hj : j ≤ n) : Type u :=
  {δ : Fin j → MvPowerSeries (Fin j) P // S.IsDeckTransformation hj δ}

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- **Associativity.** Over a spherically complete field, composition of deck transformations is
associative: `δ₁ ∘ (δ₂ ∘ δ₃) = (δ₁ ∘ δ₂) ∘ δ₃`. -/
theorem IsDeckTransformation.compFamily_assoc (hsc : IsSphericallyComplete w)
    {δ₁ δ₂ δ₃ : Fin j → MvPowerSeries (Fin j) P} (h₁ : S.IsDeckTransformation hj δ₁)
    (h₂ : S.IsDeckTransformation hj δ₂) (h₃ : S.IsDeckTransformation hj δ₃) :
    Polydisc.compFamily w δ₁ (Polydisc.compFamily w δ₂ δ₃) =
      Polydisc.compFamily w (Polydisc.compFamily w δ₁ δ₂) δ₃ :=
  funext fun m => (comp_compFamily hsc (fun i => h₁.1.1 i) h₁.1.2.1 (fun i => h₂.1.1 i) h₂.1.2.1
    (HasIntegralCoeffs.isUnitBounded fun u => h₃.1.1 m u)).symm

/-- **The deck group.** Over a spherically complete field, the deck transformations of a model with
the deck properties form a group, with `δ * δ' = δ ∘ δ'` and unit the identity family `X`. -/
abbrev DeckProperties.group (hD : S.DeckProperties hj) (hsc : IsSphericallyComplete w) :
    Group (S.DeckTransformations hj) :=
  letI : Mul (S.DeckTransformations hj) :=
    ⟨fun a b => ⟨Polydisc.compFamily w b.1 a.1, hD.compFamily _ _ b.2 a.2⟩⟩
  letI : One (S.DeckTransformations hj) := ⟨⟨fun m => X m, S.isDeckTransformation_X hj⟩⟩
  letI : Inv (S.DeckTransformations hj) :=
    ⟨fun a => ⟨(hD.exists_comp_eq_X hsc a.2).choose, (hD.exists_comp_eq_X hsc a.2).choose_spec.1⟩⟩
  Group.ofLeftAxioms (fun a b c => Subtype.ext (c.2.compFamily_assoc hsc b.2 a.2))
    (fun a => Subtype.ext (compFamily_X_right a.1))
    (fun a => Subtype.ext (hD.exists_comp_eq_X hsc a.2).choose_spec.2)

variable (hD : S.DeckProperties hj) (hsc : IsSphericallyComplete w)

/-- The product of two deck transformations is their composition. -/
theorem DeckProperties.group_mul_val (a b : S.DeckTransformations hj) :
    letI := hD.group hsc
    (a * b).1 = Polydisc.compFamily w b.1 a.1 :=
  rfl

/-- The unit of the deck group is the identity family `X`. -/
theorem DeckProperties.group_one_val :
    letI := hD.group hsc
    (1 : S.DeckTransformations hj).1 = fun m => X m :=
  rfl

/-- The inverse `δ⁻¹` of a deck transformation satisfies `δ⁻¹ ∘ δ = X`. -/
theorem DeckProperties.compFamily_inv_left (a : S.DeckTransformations hj) :
    letI := hD.group hsc
    Polydisc.compFamily w a.1 a⁻¹.1 = fun m => X m :=
  (hD.exists_comp_eq_X hsc a.2).choose_spec.2

/-- **Two-sided inverses.** The inverse `δ⁻¹` of a deck transformation also satisfies
`δ ∘ δ⁻¹ = X`. -/
theorem DeckProperties.compFamily_inv_right (a : S.DeckTransformations hj) :
    letI := hD.group hsc
    Polydisc.compFamily w a⁻¹.1 a.1 = fun m => X m :=
  letI := hD.group hsc
  congrArg Subtype.val (mul_inv_cancel a)

end PowerSeriesModel

end Model

end Singularity
