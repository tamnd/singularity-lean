/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.AdmissibleHensel
import Singularity.Charts.Letter.Spec.AdmissibleValue
import Singularity.Charts.Letter.Spec.AdmissibleValueInv
import Singularity.Charts.Letter.Spec.AwayEval
import Singularity.Charts.Letter.Spec.ClassAdditive
import Singularity.Charts.Letter.Spec.ClassMap
import Singularity.Charts.Letter.Spec.ClassPerm
import Singularity.Charts.Letter.Spec.ClassZero
import Singularity.Charts.Letter.Spec.Closure
import Singularity.Charts.Letter.Spec.CoeffSeries
import Singularity.Charts.Letter.Spec.CoefficientMapWords
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Letter.Spec.EndPoint
import Singularity.Charts.Letter.Spec.GenericClassMap
import Singularity.Charts.Letter.Spec.GradedMatch
import Singularity.Charts.Letter.Spec.HenselClosure
import Singularity.Charts.Letter.Spec.HenselTransport
import Singularity.Charts.Letter.Spec.HenselValue
import Singularity.Charts.Letter.Spec.HenselValueInv
import Singularity.Charts.Letter.Spec.Interface
import Singularity.Charts.Letter.Spec.MoveChain
import Singularity.Charts.Letter.Spec.ResidueSubring
import Singularity.Charts.Letter.Spec.SetupPieces
import Singularity.Charts.Letter.Spec.SmallInvIdeal
import Singularity.Charts.Letter.Spec.Specialization
import Singularity.Charts.Letter.Spec.Transport
import Singularity.Charts.Letter.Spec.TransportCoeffs
import Singularity.Charts.Letter.Spec.TransportFacts
import Singularity.Charts.Letter.Spec.UnitBallGen
import Singularity.Charts.Letter.Spec.WordOnClasses
import Singularity.Charts.Letter.Spec.WordSpecialization
import Singularity.Charts.Letter.Spec.WordWeight

/-!
# The Henselian specialization of a letter

This file imports the files in `Singularity/Charts/Letter/Spec`, block B3.4b.

* `Singularity.Charts.Letter.Spec.AdmissibleHensel`: Hensel's lemma in the admissible subring, for
  systems and for one polynomial.
* `Singularity.Charts.Letter.Spec.AdmissibleValue`: the subring of admissible values at a point,
  common denominators, and the values of the point and the parameters.
* `Singularity.Charts.Letter.Spec.AdmissibleValueInv`: inverses with a residue guard and the
  values of Henselian functions among the admissible values.
* `Singularity.Charts.Letter.Spec.AwayEval`: estimates for evaluations on `K[X][1/U]` at admissible
  points.
* `Singularity.Charts.Letter.Spec.ClassAdditive`: additivity of the class map at constants where
  the reduced denominator does not vanish, for a good shape.
* `Singularity.Charts.Letter.Spec.ClassMap`: the reduced denominator of a word transport base at a
  class, admissibility at constant parameters, and the class map.
* `Singularity.Charts.Letter.Spec.ClassPerm`: the class map in the finite-rank-support group, its
  powers, and the letters of a value word.
* `Singularity.Charts.Letter.Spec.ClassZero`: the class map at zero, its inverse, the class map at
  independent block constants, and the class map as a permutation of a fibre of `grade`.
* `Singularity.Charts.Letter.Spec.Closure`: extension by continuity of a ratio of evaluations.
* `Singularity.Charts.Letter.Spec.CoeffSeries`: the series with coefficients in a subalgebra and
  the coefficientwise action of an algebra map on them.
* `Singularity.Charts.Letter.Spec.CoefficientMapWords`: the coefficient map on points, and words
  at points under it.
* `Singularity.Charts.Letter.Spec.Defs`: realised moves, semi-invariants, admissible points,
  transport bases and Hensel values.
* `Singularity.Charts.Letter.Spec.EndPoint`: the end point of a transport through the extension by
  continuity, and two transports with the same Gauss pair are inverse to each other.
* `Singularity.Charts.Letter.Spec.GenericClassMap`: the class map at the initial constants is the
  shape word there, and for a good shape at every tuple generic over the defining field.
* `Singularity.Charts.Letter.Spec.GradedMatch`: graded-trivial automorphisms carrying a point to a
  same-graded point and fixing a Gauss point over it.
* `Singularity.Charts.Letter.Spec.HenselClosure`: Hensel values lie in the closure of the
  evaluation of `K[X][1/U]`.
* `Singularity.Charts.Letter.Spec.HenselTransport`: transports carry Hensel values to Hensel
  values.
* `Singularity.Charts.Letter.Spec.HenselValue`: the admissible subring of Hensel values, its
  generators, and its bound at an admissible point.
* `Singularity.Charts.Letter.Spec.HenselValueInv`: inverses in the admissible subring at an
  admissible Gauss point.
* `Singularity.Charts.Letter.Spec.Interface`: pointwise words at adjoined constants, word transport
  bases and the two interface statements of the specialization.
* `Singularity.Charts.Letter.Spec.MoveChain`: move chains of points along a shape, and the move
  chain that runs a legal shape.
* `Singularity.Charts.Letter.Spec.ResidueSubring`: the residues of the admissible subring, units
  modulo its small elements, and integral denominators admissible at generic constants.
* `Singularity.Charts.Letter.Spec.SetupPieces`: constant parameters, fractions with values in the
  closure, generic constants for a good shape, and the match at the end of a move chain.
* `Singularity.Charts.Letter.Spec.SmallInvIdeal`: a polynomial with a small value at an admissible
  Gauss point lies in `smallInvIdeal U`.
* `Singularity.Charts.Letter.Spec.Specialization`: the statement of the specialization at a
  semi-invariant.
* `Singularity.Charts.Letter.Spec.Transport`: existence and uniqueness of the transport of a
  transport base to an admissible point.
* `Singularity.Charts.Letter.Spec.TransportCoeffs`: the transport at a point with coefficients in a
  subalgebra keeps them there and commutes with a coefficient map.
* `Singularity.Charts.Letter.Spec.TransportFacts`: the transport is an admissible point, has the
  same leading terms as the base point, commutes with isometric automorphisms and is near.
* `Singularity.Charts.Letter.Spec.UnitBallGen`: finite unit-ball generators of a subfield of
  essentially finite type, and residues kept by graded-trivial automorphisms.
* `Singularity.Charts.Letter.Spec.WordOnClasses`: the class map and the group, and words of class
  maps on classes and at points.
* `Singularity.Charts.Letter.Spec.WordSpecialization`: equalities of words of class maps pass to
  specializations of the tuple, away from the zero set of the reduced denominator.
* `Singularity.Charts.Letter.Spec.WordWeight`: weights of a shape, and a move chain along a
  balanced shape fixes a semi-invariant.
-/
