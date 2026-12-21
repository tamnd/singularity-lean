/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.ActionData
import Singularity.Charts.Letter.Additive
import Singularity.Charts.Letter.AlgebraicSpecialization
import Singularity.Charts.Letter.ChartShift
import Singularity.Charts.Letter.CommMoves
import Singularity.Charts.Letter.Defs
import Singularity.Charts.Letter.GaussFamily
import Singularity.Charts.Letter.GaussFiber
import Singularity.Charts.Letter.GeneratorAction
import Singularity.Charts.Letter.GoodRadius
import Singularity.Charts.Letter.HenselRoot
import Singularity.Charts.Letter.IntegerLetter
import Singularity.Charts.Letter.LetterAtIntegerConstants
import Singularity.Charts.Letter.Lipschitz
import Singularity.Charts.Letter.NearFold
import Singularity.Charts.Letter.PointAction
import Singularity.Charts.Letter.PushClauses
import Singularity.Charts.Letter.Rescale
import Singularity.Charts.Letter.Spec
import Singularity.Charts.Letter.StartLetter
import Singularity.Charts.Letter.StartLetterData
import Singularity.Charts.Letter.StartLetterHensel
import Singularity.Charts.Letter.TwistQuotient
import Singularity.Charts.Letter.TwistMonic
import Singularity.Charts.Letter.TwistWordHensel
import Singularity.Charts.Letter.System
import Singularity.Charts.Letter.Equivariant
import Singularity.Charts.Letter.Flow
import Singularity.Charts.Letter.FlowLetter
import Singularity.Charts.Letter.TwistFiber
import Singularity.Charts.Letter.Words
import Singularity.Charts.Letter.WordNear

/-!
# The letter layer

Block B3 of round R1 of Statement C (issue #1435): the letters of the charts and the algebra behind them.

* `Singularity.Charts.Letter.Additive`: additive covers of the values of a word family, block B3.3.
* `Singularity.Charts.Letter.AlgebraicSpecialization`: moving a specialization over a subfield by an
  automorphism of `κ` so that it stays a specialization over a larger subfield, block B3.4b.
* `Singularity.Charts.Letter.ChartShift`: the chart shift that fixes an adjoined tuple, item B3.1c.
* `Singularity.Charts.Letter.CommMoves`: the moves of an isometric family by every tuple commute
  with a Henselian point action up to nearness.
* `Singularity.Charts.Letter.Defs`: points of a subfield over `k`, their classes and graded
  classes, and the `k`-automorphisms of `Ω` that keep the absolute value, acting on them,
  block B3.0.
* `Singularity.Charts.Letter.GaussFamily`: Gauss families, transformed embeddings, attached
  move systems and equivariant extensions of shapes, block B3.0.
* `Singularity.Charts.Letter.GaussFiber`: Gauss tuples over embeddings with the same leading
  terms and over move targets, and twist zeros in the closed unit polydisc.
* `Singularity.Charts.Letter.GoodRadius`: the good radius of a coordinate and the strict move on
  its closed disc, item B3.1b.
* `Singularity.Charts.Letter.PointAction`: Henselian point actions and their clause predicates,
  block B3.0.
* `Singularity.Charts.Letter.ActionData`: letters and additive action data of isometric
  families, block B3.0.
* `Singularity.Charts.Letter.GeneratorAction`: Henselian point actions from Henselian functions
  on generators, item C-SF-letter.
* `Singularity.Charts.Letter.StartLetter`: the start letter of a coordinate translation on a Gauss
  extension and uniqueness of translates, item C-SF-letter.
* `Singularity.Charts.Letter.HenselRoot`: Henselian residues of a point action, their subalgebra,
  local rings and simple roots, item C-SF-letter.
* `Singularity.Charts.Letter.StartLetterHensel`: the start letter is a Henselian point action with
  one parameter, item C-SF-letter.
* `Singularity.Charts.Letter.StartLetterData`: additive action data for the start family of a
  coordinate translation, item C-SF-letter.
* `Singularity.Charts.Letter.IntegerLetter`: the substitution at integer constants and the
  transport on the algebra of the generators as a Henselian function, block B3.4b.
* `Singularity.Charts.Letter.LetterAtIntegerConstants`: the letter of a transport base at integer
  constants, the interface statement `ExistsLetterOfBaseAtIntegerConstants`, block B3.4b.
* `Singularity.Charts.Letter.Lipschitz`: Hensel solutions, Henselian functions and Henselian point
  actions are Lipschitz in the point, and the actions are equivariant, block B3.5.
* `Singularity.Charts.Letter.NearFold`: classes of the same grade give the same value of an
  equivariant extension, and a fold of one-step actions along value words is the flow.
* `Singularity.Charts.Letter.PushClauses`: the pushed-action clauses and the twist polynomials
  of a coefficient family, block B3.0.
* `Singularity.Charts.Letter.Rescale`: rescaling a top-normalized coefficient family by an
  element of `K(a)` in the closed unit ball, block B4.5b.
* `Singularity.Charts.Letter.TwistQuotient`: the twist quotient (Statement C, R1 row 4 series). The
  twist system homogenized by a scale `ν` in pivoted variables over `R[X]`, its values along a ring
  hom, and for `1 < p` with the top `inr` block the identity, the basis of standard monomials of the
  quotient over `R[X]`, which is free and finite.
* `Singularity.Charts.Letter.TwistMonic`: word functions read on the twist quotient, and the
  bound of a word function at a zero of the twist system by its monic relation (Statement C, R1
  row 4).
* `Singularity.Charts.Letter.TwistWordHensel`: twist words are Henselian (Statement C, B4.5c).
* `Singularity.Charts.Letter.System`: the move system on the points over a field, block B3.2b.
* `Singularity.Charts.Letter.Words`: the two statements of block B3.2a on words of moves, good
  shapes and additive families, with their proofs.
* `Singularity.Charts.Letter.Equivariant`: the equivariant flow letter, block B3.5b.
* `Singularity.Charts.Letter.Flow`: one parameter flows of words, the vocabulary and the
  statement of block B3.4a.
* `Singularity.Charts.Letter.FlowLetter`: the statement of the equivariant flow letter, the
  export of block B3.5b.
* `Singularity.Charts.Letter.WordNear`: the commutator word at the Gauss point is near the
  inclusion, item (O-c) of block B4.5.
* `Singularity.Charts.Letter.TwistFiber`: the zero set of a top-normalized twist system over a
  fixed first block is finite, block B4.5c.
-/
