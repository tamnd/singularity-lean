/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Fibre

/-!
# The steps of the existence of restricted series lifts

Item F37L of the plan for Statement F (issue #1434) proves
`Singularity.Arc.ExistsRestrictedSeriesLift p` of `Proof/Action/Fibre.lean`. This file states the
four steps of the proof as propositions, so that they can be proved separately.

1. `Singularity.Arc.ExistsPBasisLocalizationOfGaAction p` (pure algebra). A finitely generated
   domain `R` over a field `κ` with a finite `p`-basis, with an action `γ : R → R[X]` of the
   additive group, has an invariant `f ≠ 0` and a family `z` of `R`, `p`-independent over `R^p`,
   such that `R` lies in `R^p[z]` after multiplying by a power of `f`.
2. `Singularity.Arc.ExistsOrthonormalPBasisOfLocalization p`. A ring `A` with an affinoid
   presentation over `K'` and a lift `D` of an action has an element `f` with `|f| = 1`, invariant
   modulo the open unit ball, such that the closure `B` of `A[1/f]` has an orthonormal `p`-basis
   in `A` (`Singularity.Arc.IsOrthonormalPBasisOf`). It is the valued form of step 1 for the
   reduction of `A`.
3. `Singularity.Arc.ExistsApproximateHomLift`. Such an `A` has a map `φ₁ : P → P[[X]]` whose
   coefficients lift the `D_m` on the unit ball, which is additive and multiplicative up to series
   bounded by a fixed `ε < 1`, and close to the constants on `K'`.
4. `Singularity.Arc.ExistsTeichmullerLift p`. On a subring `B` with an orthonormal `p`-basis `z`,
   a map `φ₁` that is a ring map up to `ε < 1` and close to the constants on a perfect field onto
   all values is within `ε` of a ring map `φ : B → P[[X]]` with restricted images of Gauss norm
   `|y|`.

The assembly (step 5) extends `φ₁` of step 3 to the closure of `A[1/f]` of step 2, using that
`φ₁(f)` is a unit of the restricted series of Gauss norm `1`, applies step 4 there and restricts
the ring map to `A`.

## Main definitions

* `Singularity.Arc.IsOrthonormalPBasisOf`: an orthonormal `p`-basis of a subring of `P`.
* `Singularity.Arc.ExistsPBasisLocalizationOfGaAction p`,
  `Singularity.Arc.ExistsOrthonormalPBasisOfLocalization p`,
  `Singularity.Arc.ExistsApproximateHomLift` and `Singularity.Arc.ExistsTeichmullerLift p`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc

section Defs

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The family `z` is an orthonormal `p`-basis of the subring `B` of `P`: its members lie in `B`
and have absolute value at most `1`, every element of `B` is `∑_I z^I c_I^p` with `c_I ∈ B`,
`I ∈ {0, ..., p - 1}^s`, and `|c_J|^p ≤ |∑_I z^I c_I^p|` for all such `c` and every `J`. -/
def IsOrthonormalPBasisOf (p : ℕ) (B : Subring P) {s : ℕ} (z : Fin s → P) : Prop :=
  (∀ i, z i ∈ B ∧ w (z i) ≤ 1) ∧
    (∀ y ∈ B, ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B) ∧
      y = ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p) ∧
    ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B) → ∀ J,
      w (c J) ^ p ≤ w (∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p)

end Defs

section Props

variable (p : ℕ) [Fact p.Prime]

/-- **Step 1: a `p`-basis of an invariant localization.** Let `κ` be a field of characteristic
`p` with a finite `p`-basis `u` (every element is `∑_I u^I c_I^p`), `R` a finitely generated
domain over `κ`, and `γ : R → R[X]` an action of the additive group: a `κ`-algebra map with
`γ(g)(0) = g` and the iteration rule `γ_l(γ_m g) = binom(l + m, l) γ_{l+m} g`. Then there are an
invariant `f ≠ 0` (`γ f = f`) and a family `z` of `R`, independent over `R^p` (a combination
`∑_I z^I c_I^p` with `c_I ∈ R` vanishes only if every `c_I` does), such that for every `y ∈ R`
some `f^e y` is a combination `∑_I z^I c_I^p` with `c_I ∈ R`. -/
def ExistsPBasisLocalizationOfGaAction : Prop :=
  ∀ (κ R : Type u) [Field κ] [CharP κ p] [CommRing R] [IsDomain R] [Algebra κ R]
    [Algebra.FiniteType κ R] (j : ℕ) (u : Fin j → κ),
    (∀ x : κ, ∃ c : (Fin j → Fin p) → κ, x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * c I ^ p) →
    ∀ γ : R →ₐ[κ] Polynomial R, (∀ g, (γ g).coeff 0 = g) →
      (∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m)) →
      ∃ (f : R) (s : ℕ) (z : Fin s → R), f ≠ 0 ∧ γ f = Polynomial.C f ∧
        (∀ c : (Fin s → Fin p) → R, ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p = 0 → c = 0) ∧
        ∀ y : R, ∃ (e : ℕ) (c : (Fin s → Fin p) → R), f ^ e * y = ∑ I, (∏ i, z i ^ (I i : ℕ)) * c I ^ p

/-- **Step 2: an orthonormal `p`-basis of a localization.** In the setting of
`Singularity.Arc.ExistsRestrictedSeriesLift` (without `N`), there are `f ∈ A` with `|f| = 1` and
`|D_m f| < 1` for `m > 0`, and a family `z` of `A` that is an orthonormal `p`-basis of the
closure `B` of `{x / f^e | x ∈ A}`. -/
def ExistsOrthonormalPBasisOfLocalization : Prop :=
  ∀ (P : Type u) [Field P] [CharP P p] (w : Valuation P ℝ≥0), IsSphericallyComplete w →
    ∀ (P₀ K' : Subfield P) (A : Subring P) (r : ℕ) (a : Fin r → P) (j : ℕ) (u : Fin j → K')
      (D : ℕ → A → A), IsPerfectFullValueGroup w p P₀ → P₀ ≤ K' →
      IsValuedClosed w (K' : Set P) → IsOrthonormalPBasis p (w.comap K'.subtype) u →
      IsAffinoidPresentation w K' A a → IsLiftOfGaAction w K' A D →
      ∃ (f : A) (B : Subring P) (s : ℕ) (z : Fin s → P), w f = 1 ∧
        (∀ m, 0 < m → w (D m f) < 1) ∧
        (B : Set P) = valuedClosure w {y | ∃ (x : A) (e : ℕ), y = x / (f : P) ^ e} ∧
        (∀ i, z i ∈ A) ∧ IsOrthonormalPBasisOf w p B z

/-- **Step 3: an approximate homomorphism lift.** Let `(P, w)` be spherically complete, `K'` and
`N` closed subfields, `K'` onto all values, `A ⊆ N` a subring with an affinoid presentation over
`K'` and `D` a lift of an action on its reduction. Then there are `ε < 1` and a map
`φ₁ : P → P[[X]]` such that on the unit ball of `A` the series `φ₁(y)` is restricted with
coefficients in `N` of absolute value at most `1`, has constant term `y` and coefficients
congruent to the `D_m y`, and `φ₁` is additive and multiplicative up to restricted series with
coefficients in `N` bounded by `ε`, and within `ε` of the constants on the unit ball of `K'`. -/
def ExistsApproximateHomLift : Prop :=
  ∀ (P : Type u) [Field P] (w : Valuation P ℝ≥0), IsSphericallyComplete w →
    ∀ (K' N : Subfield P) (A : Subring P) (r : ℕ) (a : Fin r → P) (D : ℕ → A → A),
      IsValuedClosed w (K' : Set P) → IsValuedClosed w (N : Set P) →
      (∀ ρ : ℝ≥0, ∃ x ∈ K', w x = ρ) → A ≤ N.toSubring → IsAffinoidPresentation w K' A a →
      IsLiftOfGaAction w K' A D →
      ∃ (φ₁ : P → PowerSeries P) (ε : ℝ≥0), ε < 1 ∧
        (∀ y : A, w y ≤ 1 → IsRestrictedSeriesLE w N 1 (φ₁ y) ∧ coeff 0 (φ₁ y) = y ∧
          ∀ m, w (coeff m (φ₁ y) - D m y) < 1) ∧
        (∀ y ∈ A, ∀ y' ∈ A, w y ≤ 1 → w y' ≤ 1 →
          IsRestrictedSeriesLE w N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧
            IsRestrictedSeriesLE w N ε (φ₁ (y * y') - φ₁ y * φ₁ y')) ∧
        ∀ c ∈ K', w c ≤ 1 → IsRestrictedSeriesLE w N ε (φ₁ c - C c)

/-- **Step 4: the Teichmüller lift.** Let `(P, w)` be spherically complete of characteristic
`p`, `P₀` a perfect subfield onto all values, `N` a closed subfield, and `P₀ ⊆ B ⊆ N` a subring
with an orthonormal `p`-basis `z`. Let `ε < 1` and `φ₁ : P → P[[X]]` be a map that on the unit
ball of `B` has restricted images with coefficients in `N` of absolute value at most `1` and
constant term within `ε` of the identity, is additive and multiplicative up to restricted series
bounded by `ε`, is within `ε` of the constants on the unit ball of `P₀`, and is within `ε` of
given series `zs i` with constant terms `z i` at the `z i`. Then there is a ring map
`φ : B → P[[X]]` with restricted images `φ(y)` of constant term `y`, coefficients in `N` bounded
by `|y|`, and within `ε` of `φ₁` on the unit ball. -/
def ExistsTeichmullerLift : Prop :=
  ∀ (P : Type u) [Field P] [CharP P p] (w : Valuation P ℝ≥0), IsSphericallyComplete w →
    ∀ (P₀ N : Subfield P) (B : Subring P) (s : ℕ) (z : Fin s → P) (zs : Fin s → PowerSeries P)
      (φ₁ : P → PowerSeries P) (ε : ℝ≥0), IsPerfectFullValueGroup w p P₀ →
      P₀.toSubring ≤ B → B ≤ N.toSubring → IsValuedClosed w (N : Set P) →
      IsOrthonormalPBasisOf w p B z → ε < 1 →
      (∀ y ∈ B, w y ≤ 1 → IsRestrictedSeriesLE w N 1 (φ₁ y) ∧ w (coeff 0 (φ₁ y) - y) ≤ ε) →
      (∀ y ∈ B, ∀ y' ∈ B, w y ≤ 1 → w y' ≤ 1 →
        IsRestrictedSeriesLE w N ε (φ₁ (y + y') - φ₁ y - φ₁ y') ∧
          IsRestrictedSeriesLE w N ε (φ₁ (y * y') - φ₁ y * φ₁ y')) →
      (∀ c ∈ P₀, w c ≤ 1 → IsRestrictedSeriesLE w N ε (φ₁ c - C c)) →
      (∀ i, IsRestrictedSeriesLE w N 1 (zs i) ∧ coeff 0 (zs i) = z i ∧
        IsRestrictedSeriesLE w N ε (φ₁ (z i) - zs i)) →
      ∃ φ : B →+* PowerSeries P,
        (∀ y : B, IsRestrictedSeriesLE w N (w y) (φ y) ∧ coeff 0 (φ y) = y) ∧
          ∀ y : B, w y ≤ 1 → IsRestrictedSeriesLE w N ε (φ y - φ₁ y)

end Props

end Arc

end Singularity
