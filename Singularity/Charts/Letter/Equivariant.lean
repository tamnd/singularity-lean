/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.Assembly
import Singularity.Charts.Letter.Equivariant.Basic
import Singularity.Charts.Letter.Equivariant.CharacterSystem
import Singularity.Charts.Letter.Equivariant.Compose
import Singularity.Charts.Letter.Equivariant.Constants
import Singularity.Charts.Letter.Equivariant.Family
import Singularity.Charts.Letter.Equivariant.FlowClauses
import Singularity.Charts.Letter.Equivariant.IntegralLift
import Singularity.Charts.Letter.Equivariant.NearLipschitz
import Singularity.Charts.Letter.Equivariant.Points
import Singularity.Charts.Letter.Equivariant.Realise
import Singularity.Charts.Letter.Equivariant.SimpleRoot
import Singularity.Charts.Letter.Equivariant.SimpleUnitRoot

/-!
# The equivariant flow letter

Block B3.5b of round R1 of Statement C (issue #1435): an equivariant flow letter from isometric
families over a subfield of `Ω` finitely generated over `k`.

* `Singularity.Charts.Letter.Equivariant.Assembly`: the equivariant flow letter from the
  specialization of a shape word at a semi-invariant and the Henselian generation of Gauss families.
* `Singularity.Charts.Letter.Equivariant.Basic`: a small element of a function field in `Ω`, the
  transcendence degree of the henselization of `K(a)`, the algebraic matroid of `κ` over `k`, and
  Gauss tuples of radius `1` as Gauss points.
* `Singularity.Charts.Letter.Equivariant.CharacterSystem`: a system of characters from block B3.4a
  rewritten with a common top degree and the identity as its right top matrix.
* `Singularity.Charts.Letter.Equivariant.Compose`: the moves of an isometric family with a group law
  compose in an attached move system.
* `Singularity.Charts.Letter.Equivariant.Constants`: the rational functions over `k` as integer
  constants of an attached move system, from an element of `K` whose non-zero polynomial values
  over `k` are units.
* `Singularity.Charts.Letter.Equivariant.Family`: the Gauss family of an isometric family, whose
  transformed embeddings are the moves of the family.
* `Singularity.Charts.Letter.Equivariant.FlowClauses`: a point action whose classes move by a
  flow of value words satisfies the pushed-action clauses on points.
* `Singularity.Charts.Letter.Equivariant.IntegralLift`: the residues of a Gauss tuple are legal at
  the class of the inclusion, and a normalized character system lifts to a bounded coefficient
  family over `K(a)`.
* `Singularity.Charts.Letter.Equivariant.NearLipschitz`: every Henselian point action is
  near-Lipschitz.
* `Singularity.Charts.Letter.Equivariant.Points`: the attached move system at points: graded data,
  index-preserving moves, and the inputs of `NonemptyRhoOfAdditive` from additive action data.
* `Singularity.Charts.Letter.Equivariant.Realise`: an element multiplied by a parameter by every
  isometric family is semi-invariant for their Gauss families, and additive action data realise the
  moves of the Gauss family.
* `Singularity.Charts.Letter.Equivariant.SimpleRoot`: an element of `F(Z)` in the closed unit ball,
  for a simple root `Z` of a unit-ball polynomial, as a quotient of two unit-ball polynomials in `Z`.
* `Singularity.Charts.Letter.Equivariant.SimpleUnitRoot`: a simple unit root `Z` with `|Z + 1| < 1`
  generating a given Hensel root, whose minimal polynomial is a unit-ball polynomial with `|M'(Z)| = 1`.
-/
