/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.System.Bound
import Singularity.Charts.Letter.System.ClassOver
import Singularity.Charts.Letter.System.ConnectedNilpotent
import Singularity.Charts.Letter.System.Families
import Singularity.Charts.Letter.System.FixingPair
import Singularity.Charts.Letter.System.FlatFact
import Singularity.Charts.Letter.System.Grade
import Singularity.Charts.Letter.System.GradedOver
import Singularity.Charts.Letter.System.Moves
import Singularity.Charts.Letter.System.Nilpotent
import Singularity.Charts.Letter.System.Transformed
import Singularity.Charts.Letter.System.Transitive
import Singularity.Charts.Letter.System.Transport

/-!
# The move system

Block B3.2b of round R1 of Statement C (issue #1435): the move system on the points over a field.

* `Singularity.Charts.Letter.System.Bound`: item 2b-6, the axiom `bound` for the classes over
  `k`, from the lift at the compositum of two points and Gauss tuples over the first.
* `Singularity.Charts.Letter.System.ClassOver`: item 2b-1, part 2, the classes over `k` as classes
  residually over `k`, and the residue field of a point over `k`.
* `Singularity.Charts.Letter.System.ConnectedNilpotent`: item T-4, the connected subgroups of the
  equivariant permutations for the coefficient action are nilpotent.
* `Singularity.Charts.Letter.System.Families`: item 2b-8, the statement
  `ExistsSystemOfFamilies` and its proof, the move system of the classes over `k` attached to
  Gauss families.
* `Singularity.Charts.Letter.System.FixingPair`: item T-3, part b, the pairs of an equivariant
  permutation and an automorphism fixing the base point and a set of values, the power and
  commutator step, and the step that adds one value to the fixed set.
* `Singularity.Charts.Letter.System.FlatFact`: Fact 3 of the move system, graded-trivial moves that
  fix the series with coefficients in a flat.
* `Singularity.Charts.Letter.System.Grade`: item 2b-2, the grade, the defining field and the
  graded-trivial subgroup over `k`.
* `Singularity.Charts.Letter.System.GradedOver`: item T-3, part a, the graded classes over `k` of a
  point, the fibre of the grade map through its class, and the permutations of them commuting
  with the graded-trivial subgroup, with the conjugation and coefficient actions.
* `Singularity.Charts.Letter.System.Moves`: item 2b-5, the moves of the classes over `k` by
  transformed embeddings, and the axioms `mv_smul`, `legal_mv`, `defField_mv` and `mv_inv`.
* `Singularity.Charts.Letter.System.Nilpotent`: item 2b-7, a good base point up to `Gp`, the
  conjugated coefficient action, and the finite-rank-support group of a move system as a group of
  equivariant permutations.
* `Singularity.Charts.Letter.System.Transport`: item 2b-1, part 1, the isometric
  `k`-automorphisms as isometries over `k`, and their residue maps.
* `Singularity.Charts.Letter.System.Transformed`: item 2b-4, Gauss tuples of radius `1` from
  residues algebraically independent over the residue field image of a point, and the residues
  of the tuple and of the transformed point of a transformed embedding (T4), and the nearness
  of transformed embeddings of near points (T3), and their existence over a large model (T2).
* `Singularity.Charts.Letter.System.Transitive`: item 2b-3, the axioms `trans`, over a large model,
  and `lift` for the classes over `k`.
-/
