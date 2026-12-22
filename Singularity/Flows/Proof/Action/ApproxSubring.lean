/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.FrameSetting
import Singularity.Flows.Proof.Frame.Wound

/-!
# Approximating subrings of a frame setting

This file is the second part of the frame setting adapter of item F31 of the plan for Statement F
(issue #1434). The flows of item F31 and the curve of item CoI do not work on the ring `A` of a
frame setting (`Singularity.Arc.FrameSetting`) itself, but on a closed subring `C ⊆ A` containing
`η(K)` together with a ring map `ι : K' → C` close to the inclusion. The constants of the curve are
then `ι(K')`, and the residues that `C` reaches form a subalgebra `Cb` of the polynomials over the
residue field of `K'`.

* Weights. For a bound `N`, the weight of an exponent `α` in `M` variables is
  `∑_l α_l (N + 1)^l`. A weight echelon basis of `Cb` modulo an ideal `I` is a finite family of
  members of `Cb` with strictly increasing leading weights, minimal modulo `I`, that spans and
  generates `Cb` modulo `I`, with relations of bounded degree.
* Null arcs. A ring `C` has null arcs of constant residue over `Kb` when every restricted series
  lift of `C` that is uniformly small on `Kb` and on `η(K)` has all its higher coefficients of
  absolute value less than `1` on the unit ball of `C`.
* Approximating subrings, with a curve. An approximating subring with a curve has null arcs of
  constant residue over `ι(K')`, no weight echelon basis of large bound whose bounded relations
  are wound (`Singularity.Wound.IsWound`), and an action of the isometries fixing `η(K)` that
  maps its unit ball into the bounded span of its Taylor series.

## Main definitions

* `Singularity.Arc.echelonWeight`, `Singularity.Arc.EchelonWeightLt`: weights of exponents and
  polynomials of bounded weight.
* `Singularity.Arc.WeightEchelonBasis`: a weight echelon basis of a subalgebra modulo an ideal.
* `Singularity.Arc.NullArcsHaveConstantResidue`: null arcs of constant residue.
* `Singularity.Arc.FrameSetting.ApproxSubring`: an approximating subring of a frame setting.
* `Singularity.Arc.FrameSetting.ApproxSubringWithCurve`: an approximating subring with a curve.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Arc

open Polydisc Hull Model

section Echelon

variable {M : ℕ}

/-- The weight `∑_l α_l (N + 1)^l` of an exponent `α` for the bound `N`. -/
def echelonWeight (N : ℕ) (α : Fin M →₀ ℕ) : ℕ :=
  α.sum fun l e => e * (N + 1) ^ (l : ℕ)

/-- The polynomial `G` has total degree at most `N` and every monomial of `G` has weight less
than `a`. -/
def EchelonWeightLt {R : Type*} [CommRing R] (N a : ℕ) (G : MvPolynomial (Fin M) R) : Prop :=
  G.totalDegree ≤ N ∧ ∀ α ∈ G.support, echelonWeight N α < a

variable {κ : Type u} [Field κ]

/-- A weight echelon basis of the subalgebra `Cb` modulo the ideal `I` for the bound `N`: members
`y_i` of `Cb` with leading exponents `α_i` of degree at most `N` and strictly increasing weight,
where no `X^(α_i) - G` with `G` of smaller weight lies in `I`; every member of `Cb` of weight less
than `a` is, modulo `I`, a combination of the `y_i` of weight less than `a`; every member of `Cb`
is, modulo `I`, a polynomial in the `y_i`; and the relations of the `y_i` modulo `I` are generated
by those of total degree at most `N₂`. -/
structure WeightEchelonBasis (I : Ideal (MvPolynomial (Fin M) κ))
    (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) where
  /-- The bound. -/
  N : ℕ
  /-- The number of members. -/
  m : ℕ
  /-- The leading exponents. -/
  α : Fin m → (Fin M →₀ ℕ)
  /-- The members. -/
  y : Fin m → MvPolynomial (Fin M) κ
  degree_le : ∀ i, (α i).degree ≤ N
  strictMono : StrictMono fun i => echelonWeight N (α i)
  mem : ∀ i, y i ∈ Cb
  lead : ∀ i, EchelonWeightLt N (echelonWeight N (α i)) (y i - MvPolynomial.monomial (α i) 1)
  min : ∀ i G, EchelonWeightLt N (echelonWeight N (α i)) G →
    MvPolynomial.monomial (α i) 1 - G ∉ I
  span : ∀ G ∈ Cb, ∀ a, EchelonWeightLt N a G → ∃ c : Fin m → κ,
    (∀ i, a ≤ echelonWeight N (α i) → c i = 0) ∧ G - ∑ i, MvPolynomial.C (c i) * y i ∈ I
  gen : ∀ G ∈ Cb, ∃ Q : MvPolynomial (Fin m) κ, G - MvPolynomial.aeval y Q ∈ I
  /-- The degree bound of the relations. -/
  N₂ : ℕ
  rel : ∀ Q : MvPolynomial (Fin m) κ, MvPolynomial.aeval y Q ∈ I →
    Q ∈ Ideal.span {Q' | Q'.totalDegree ≤ N₂ ∧ MvPolynomial.aeval y Q' ∈ I}

namespace WeightEchelonBasis

variable {I : Ideal (MvPolynomial (Fin M) κ)} {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)}

/-- The relations of total degree at most `N₂` of the members of a weight echelon basis. -/
def boundedRelations (F : WeightEchelonBasis I Cb) : Set (MvPolynomial (Fin F.m) κ) :=
  {Q | Q.totalDegree ≤ F.N₂ ∧ MvPolynomial.aeval F.y Q ∈ I}

end WeightEchelonBasis

end Echelon

section NullArcs

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]

/-- The ring `C` has null arcs of constant residue over `Kb`: every ring map `φ : C → P[[t]]`
whose series are restricted of norm at most `|y|` with constant term `y`, and which is uniformly
small on `Kb` and on `η(K)`, has all higher coefficients of absolute value less than `1` on the
unit ball of `C`. -/
def NullArcsHaveConstantResidue (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (Kb : Set P)
    (C : Subring P) : Prop :=
  ∀ φ : C →+* PowerSeries P,
    (∀ y : C, IsRestrictedSeriesLE w ⊤ (w y) (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) →
    (∃ c : ℝ≥0, c < 1 ∧ ∀ y : C, (y : P) ∈ Kb → ∀ m, 0 < m →
      w (PowerSeries.coeff m (φ y)) ≤ c * w y) →
    (∃ c : ℝ≥0, c < 1 ∧ ∀ y : C, (y : P) ∈ Set.range η → ∀ m, 0 < m →
      w (PowerSeries.coeff m (φ y)) ≤ c * w y) →
    ∀ y : C, w y ≤ 1 → ∀ m, 0 < m → w (PowerSeries.coeff m (φ y)) < 1

end NullArcs

namespace FrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (U : FrameSetting k p v)

/-- An approximating subring of a frame setting: a closed subring `C ⊆ A` containing `η(K)`, a
ring map `ι : K' → C` with `|ι(g) - g| ≤ c |g|` for some `c < 1`, monic integral equations over
`C` for the flag vectors, and the subalgebra `Cb` of the reductions of the integral polynomials
`G` over `K'` whose value at the flag vectors is within less than `1` of `C`. -/
structure ApproxSubring where
  /-- The subring. -/
  subring : Subring U.P
  le : subring ≤ U.A
  isValuedClosed : IsValuedClosed U.w (subring : Set U.P)
  mem_η : ∀ g, U.η g ∈ subring
  /-- The approximate copy of `K'`. -/
  ι : U.K' →+* U.P
  ι_mem : ∀ g, ι g ∈ subring
  ι_near : ∃ c : ℝ≥0, c < 1 ∧ ∀ g : U.K', U.w (ι g - g) ≤ c * U.w g
  integral : ∀ a, ∃ f : Polynomial U.P, f.Monic ∧
    (∀ i, f.coeff i ∈ subring ∧ U.w (f.coeff i) ≤ 1) ∧ f.eval (flagVec U.L U.η U.h a) = 0
  /-- The residues reached by the subring. -/
  Cb : Subalgebra (LargeField.ResidueField (U.w.comap U.K'.subtype))
    (MvPolynomial (Fin U.M) (LargeField.ResidueField (U.w.comap U.K'.subtype)))
  mem_Cb : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin U.M) (U.w.comap U.K'.subtype).valuationSubring,
    MvPolynomial.map (IsLocalRing.residue _) G = Gb ∧ ∃ y ∈ subring, U.w (U.evalVec G - y) < 1

/-- An approximating subring with a curve: null arcs of constant residue over `ι(K')`, no weight
echelon basis of large bound with wound bounded relations, and every isometry fixing `η(K)` acts
through an induced pair mapping the unit ball of the subring into the bounded span of its Taylor
series. -/
structure ApproxSubringWithCurve extends U.ApproxSubring where
  nullArcs : NullArcsHaveConstantResidue U.w U.η (ι.fieldRange : Set U.P) subring
  curve : ∃ N₀, ∀ F : WeightEchelonBasis U.I Cb, N₀ ≤ F.N → ¬ Wound.IsWound F.boundedRelations
  act : U.ActsSatisfying fun g τ _ => U.MapsUnitBallIntoBoundedSpan subring g τ

end FrameSetting

end Arc

end Singularity
