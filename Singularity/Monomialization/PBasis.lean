/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Basic
import Singularity.Monomialization.PBasis.CoefficientField
import Singularity.Monomialization.PBasis.MacLane
import Singularity.Monomialization.PBasis.MacLaneInfinite
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Monomialization.PBasis.Infinite
import Singularity.Monomialization.PBasis.FrobeniusPower
import Singularity.Monomialization.PBasis.DegreeCountInfinite
import Singularity.Monomialization.PBasis.LocalDegree
import Singularity.Monomialization.PBasis.RelativeFrobenius
import Singularity.Monomialization.PBasis.Taylor
import Singularity.Monomialization.PBasis.Jacobian
import Singularity.Monomialization.PBasis.JacobianBaseChange
import Singularity.Monomialization.PBasis.FittingIdeal
import Singularity.Monomialization.PBasis.JacobianFitting
import Singularity.Monomialization.PBasis.Kunz
import Singularity.Monomialization.PBasis.JacobianRank
import Singularity.Monomialization.PBasis.JacobianIdeal
import Singularity.Monomialization.PBasis.JacobianSingularBaseChange
import Singularity.Monomialization.PBasis.JacobianSeparableBaseChange
import Singularity.Monomialization.PBasis.Differentials
import Singularity.Monomialization.PBasis.DifferentialsSeparable
import Singularity.Monomialization.PBasis.DifferentialsInfinite
import Singularity.Monomialization.PBasis.Perfect

/-!
# `p`-bases

Chapter 3 of Volume 10 of the handbook: the Frobenius, absolute `p`-bases, the `p`-degree, the bases of `p^e`-monomials over `K^{p^e}`, absolute derivations, F-finite rings, Mac Lane's separability criterion and the `p`-degree under algebraic extensions, the count of the `p`-degree for a `p`-basis of any cardinality, `p`-bases over a perfect ground field, lifting along thickenings, the absolute Taylor map, the basis of the absolute differentials given by a `p`-basis of any cardinality and their base change along a separable extension, the relative Frobenius of a `p`-basis of any cardinality with Theorem 18.2.4 for such a basis, the absolute Jacobian matrix, the rank of the absolute Jacobian matrix with the absolute Jacobian criterion for regularity, the Jacobian ideal of minors, whose zero locus is the singular locus, the Fitting ideals of a finite module, and the Jacobian ideal as the Fitting ideal of the absolute differentials.
-/
