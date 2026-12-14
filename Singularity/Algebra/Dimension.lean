/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicDisjoint
import Singularity.Algebra.Dimension.AlgebraicHomogeneous
import Singularity.Algebra.Dimension.AlgebraicMatroid
import Singularity.Algebra.Dimension.CommutatorConnected
import Singularity.Algebra.Dimension.Connected
import Singularity.Algebra.Dimension.ConnectedSup
import Singularity.Algebra.Dimension.Generic
import Singularity.Algebra.Dimension.IndepOver
import Singularity.Algebra.Dimension.LeastSupport
import Singularity.Algebra.Dimension.LinIndepCoeffs
import Singularity.Algebra.Dimension.NilpotentExponent
import Singularity.Algebra.Dimension.RelRank
import Singularity.Algebra.Dimension.SetRelRank
import Singularity.Algebra.Dimension.Specialization

/-!
# Dimension theory of connected subgroups

The abstract dimension theory of connected subgroups for a group acting on a matroid, used in the proof of Statement C (issue #1435): independence over a base, flats of finite rank and the axioms on the action (`Dimension/IndepOver.lean`); the algebraic matroid of a field under algebra maps, the closure field of a set, rank over the closure field and the extension of embeddings to automorphisms (`Dimension/AlgebraicMatroid.lean`); algebraic disjointness over an algebraically closed field, as injectivity of the product map and as linear disjointness (`Dimension/AlgebraicDisjoint.lean`); linear relations with coefficients in a set, the linear algebra behind the canonicity axiom (`Dimension/LinIndepCoeffs.lean`); the homogeneous action of the automorphisms of an algebraically closed field on its algebraic matroid (`Dimension/AlgebraicHomogeneous.lean`); least supports (`Dimension/LeastSupport.lean`); relative rank and type orbits (`Dimension/RelRank.lean`); the rank of a set over another set, and rank over an intermediate field (`Dimension/SetRelRank.lean`); orbit subgroups, their dimension and generic elements (`Dimension/Generic.lean`); connected subgroups, generic elements over larger flats, and the monotone dimension (`Dimension/Connected.lean`); joins of connected subgroups, which are connected and are joins of finite subfamilies (`Dimension/ConnectedSup.lean`); commutator subgroups and powers modulo commutators of connected subgroups, which are connected (`Dimension/CommutatorConnected.lean`); connected solvable subgroups of prime power exponent, which are nilpotent (`Dimension/NilpotentExponent.lean`); specializations of tuples over a subfield, moved to larger subfields and extended to algebra maps on subalgebras (`Dimension/Specialization.lean`).
-/
