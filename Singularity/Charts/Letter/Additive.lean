/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Defs
import Singularity.Charts.Letter.Additive.PiAction
import Singularity.Charts.Letter.Additive.IdentityComponent
import Singularity.Charts.Letter.Additive.VectorConnected
import Singularity.Charts.Letter.Additive.AutClosure
import Singularity.Charts.Letter.Additive.PolyEval
import Singularity.Charts.Letter.Additive.Invariant
import Singularity.Charts.Letter.Additive.Composition
import Singularity.Charts.Letter.Additive.Character
import Singularity.Charts.Letter.Additive.Translate
import Singularity.Charts.Letter.Additive.CharacterRelations
import Singularity.Charts.Letter.Additive.Elementary
import Singularity.Charts.Letter.Additive.VectorZeroLocus
import Singularity.Charts.Letter.Additive.Twisted
import Singularity.Charts.Letter.Additive.ClosureMembership
import Singularity.Charts.Letter.Additive.LeadingDet
import Singularity.Charts.Letter.Additive.GenericFamily
import Singularity.Charts.Letter.Additive.CoverGraphChars
import Singularity.Charts.Letter.Additive.CoverGraph
import Singularity.Charts.Letter.Additive.Ore
import Singularity.Charts.Letter.Additive.KPoints
import Singularity.Charts.Letter.Additive.KPointSpecialize
import Singularity.Charts.Letter.Additive.VectorParam
import Singularity.Charts.Letter.Additive.CoverParam
import Singularity.Charts.Letter.Additive.ValueRange
import Singularity.Charts.Letter.Additive.GenericRange
import Singularity.Charts.Letter.Additive.CoverValueWord
import Singularity.Charts.Letter.Additive.ParamCompare
import Singularity.Charts.Letter.Additive.GenericParam
import Singularity.Charts.Letter.Additive.TopRow
import Singularity.Charts.Letter.Additive.SpecializeParam
import Singularity.Charts.Letter.Additive.DegreeCondition
import Singularity.Charts.Letter.Additive.KPointParam
import Singularity.Charts.Letter.Additive.AdditiveCover

/-!
# Additive covers

Block B3.3 of round R1 of Statement C (issue #1435): additive covers of the values of a word family over an algebraically closed field, and the identity component of the graph of two of them.

* `Singularity.Charts.Letter.Additive.Defs`: p-polynomials and characters, the identity component of a subgroup, the coordinatewise action of automorphisms on vectors, additive covers, value words, word families, and the two statements `ExistsAdditiveCover` and `ComponentOfCoverGraphZeroLocus`.
* `Singularity.Charts.Letter.Additive.PiAction`: the coordinatewise action on vectors, its supports of bounded rank, and the least support of a vector inside the closure of its coordinates.
* `Singularity.Charts.Letter.Additive.IdentityComponent`: the identity component of a subgroup is the largest connected subgroup inside it; its stability, the finite coset cover lemma, and images of connected subgroups with their dimension.
* `Singularity.Charts.Letter.Additive.VectorConnected`: over an algebraically closed field of infinite rank, the whole vector group is connected, and so is the range of an equivariant homomorphism out of it.
* `Singularity.Charts.Letter.Additive.AutClosure`: the flats of the algebraic matroid are the fixed sets of their fixing subgroups, and over a field of infinite rank the least support of a vector is the closure of its coordinates, which gives its relative rank and the dimension of the vector group.
* `Singularity.Charts.Letter.Additive.PolyEval`: the value of a p-polynomial, linear in the coefficient list and additive in the point in characteristic `p`; the polynomial of a coefficient list and the bridge to `Singularity.IsPPolynomial`; finite fibres and surjectivity.
* `Singularity.Charts.Letter.Additive.Invariant`: a submodule of vectors of polynomials that a group of automorphisms maps into itself is spanned by its members with fixed coefficients; for the automorphisms fixing a flat, by members with coefficients in the flat.
* `Singularity.Charts.Letter.Additive.Composition`: the coefficient list of the composite of two p-polynomials, its value, degree and leading coefficient, and the algebra of a character: linear in the character, additive in the point, and compatible with composition on the left.
* `Singularity.Charts.Letter.Additive.Character`: characters with coefficients in a set commute with the automorphisms fixing it; the characters vanishing on a set, the homomorphism of a matrix of p-polynomials and its connected range, and additive polynomials as p-polynomials and characters.
* `Singularity.Charts.Letter.Additive.Translate`: translating the variables of a multivariable polynomial, as an algebra automorphism that lowers the degree of the difference, and the descent from a polynomial relation that holds generically and is stable under translation to a nonzero character vanishing everywhere.
* `Singularity.Charts.Letter.Additive.CharacterRelations`: the filter of generic elements of a connected subgroup, proper and stable under translation, and the nonzero character, vanishing on the subgroup, that a polynomial relation among coordinates of a generic vector gives.
* `Singularity.Charts.Letter.Additive.Elementary`: division of p-polynomials on the left, the elementary maps of vector groups and their action on characters, raising a character to a power of `p`, connected images under matrices of p-polynomials, characters with finitely many values on a connected subgroup, and shifting algebraically independent tuples by constants.
* `Singularity.Charts.Letter.Additive.VectorZeroLocus`: over an algebraically closed field of characteristic `p` and infinite rank, a connected subgroup of vectors is the common zero locus of the characters vanishing on it.
* `Singularity.Charts.Letter.Additive.Twisted`: twisted combinations of characters on pairs of vectors, leading systems of the least total degree, the invertibility of their right top coefficients and the zero locus they cut out.
* `Singularity.Charts.Letter.Additive.ClosureMembership`: membership in the closure of a flat through roots of p-polynomials and automorphisms, characters vanishing on images of small dimension, and the relation that a nonconstant cover value satisfies over the closure of a flat.
* `Singularity.Charts.Letter.Additive.LeadingDet`: on the identity component of the graph of two additive covers, the left and right blocks of a vanishing character have the same degree, and generators of the characters with invertible left and right top matrices.
* `Singularity.Charts.Letter.Additive.GenericFamily`: polynomial relations and relations between value words at a generic family pass to every family where the polynomial of a word family does not vanish; there `h` is additive with commuting values, and products of values are additive.
* `Singularity.Charts.Letter.Additive.CoverGraphChars`: the automorphisms keep the identity component of the graph of two additive covers, its dimension is at most the number of coordinates of a block, and for every left index some character vanishing on it has that index as its only nonzero left coordinate.
* `Singularity.Charts.Letter.Additive.CoverGraph`: the proof of `ComponentOfCoverGraphZeroLocus`, the identity component of the graph of two additive covers as the common zero locus of characters over `L` with invertible top matrices, also with one degree for all rows.
* `Singularity.Charts.Letter.Additive.Ore`: coefficient lists over a subfield with all `p`-th roots, division on the left over it, and the Ore condition for one pair and for a finite family of pairs.
* `Singularity.Charts.Letter.Additive.KPoints`: over an infinite field `k`, finitely many nonzero polynomials over a domain over `k` are all nonzero at some point with coordinates in `k`.
* `Singularity.Charts.Letter.Additive.KPointSpecialize`: algebraically independent elements of a perfect field of characteristic `p` specialize to a point over an infinite field `k`, by a ring homomorphism defined on a subring containing given elements with a `p`-power in the field they generate.
* `Singularity.Charts.Letter.Additive.VectorParam`: a connected vector subgroup of dimension at most one with a coordinate onto `κ`, kept by the automorphisms fixing a set of finite rank, is the image of one vector of p-polynomials over the fixed field.
* `Singularity.Charts.Letter.Additive.CoverParam`: an additive map with values in the range of an equivariant additive map `Θ` with kernel in the closure of `S` is parametrized as `f ∘ P = Θ ∘ Q` by p-polynomials over the field fixed by the automorphisms fixing `S`.
* `Singularity.Charts.Letter.Additive.ValueRange`: the value words at a family where `u` does not vanish generate a connected subgroup, which is their range, and the frame length `e`, the dimension of these subgroups at generic families of length `e`.
* `Singularity.Charts.Letter.Additive.GenericRange`: at a generic family of the frame length the value words have the generic values subgroup as their range, and a word equal to `1` has its values in the closure of the family when the family is long enough for the dimension.
* `Singularity.Charts.Letter.Additive.CoverValueWord`: the range of the value word at a family with entries in `L` is the generic values subgroup when it parametrizes `h` at a generic family, and its kernel is algebraic over `L` when the range has full dimension.
* `Singularity.Charts.Letter.Additive.ParamCompare`: two parametrizations of one map by an additive map `Θ` with no polynomial line in its kernel agree after composing on the right, and parametrizations in both directions between two additive maps with the degree bound give an invertible top matrix.
* `Singularity.Charts.Letter.Additive.GenericParam`: at a generic family of twice the frame length, each value of `h` at a tuple of the first half is parametrized by the value word at the second half, with coefficients in the fixed field of the entries, every coordinate of degree at most that of the parametrizing polynomial, and an invertible top matrix.
* `Singularity.Charts.Letter.Additive.TopRow`: for two parametrizations of one map by an additive map with no polynomial line in its kernel, each with the degree bound, a combination of `p`-power twists of the top row vanishes for one exactly when it does for the other, and the determinant of a `p`-power twisted matrix is the twisted determinant.
* `Singularity.Charts.Letter.Additive.SpecializeParam`: a parametrization by a value word with tuples and coefficients from a ring, holding at a parameter that is a root of no nonzero polynomial over the ring, moves along any other map of the ring over `L` and then holds at every parameter.
* `Singularity.Charts.Letter.Additive.DegreeCondition`: an additive map with algebraic kernel that parametrizes the values of `h` along a generic family, with the degree bound and an invertible top matrix, satisfies the degree condition.
* `Singularity.Charts.Letter.Additive.KPointParam`: for a frame length `e` and an infinite field `k` under `L`, a family of `e` tuples generic over `L` has parametrizations by the value word at a point over `k`, with coefficients in the closure of its entries, the degree bound and an invertible top matrix.
* `Singularity.Charts.Letter.Additive.AdditiveCover`: the value word at a family of frame length with entries in `L` that parametrizes `h` at a generic family is an additive cover, and the statement `ExistsAdditiveCover`.
-/
