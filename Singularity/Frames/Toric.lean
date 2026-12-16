/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ConeComplex
import Singularity.Frames.Toric.ConeComplexExponents
import Singularity.Frames.Toric.ConeComplexPrincipal
import Singularity.Frames.Toric.ConeComplexRegular
import Singularity.Frames.Toric.ConeComplexStar
import Singularity.Frames.Toric.ConeComplexSupport
import Singularity.Frames.Toric.Multiplicity
import Singularity.Frames.Toric.PerronZariski
import Singularity.Frames.Toric.Projective
import Singularity.Frames.Toric.ProjectiveFan
import Singularity.Frames.Toric.ProjectiveTrans
import Singularity.Frames.Toric.RegularFan
import Singularity.Frames.Toric.RegularSubdivision
import Singularity.Frames.Toric.StarCones
import Singularity.Frames.Toric.StarFacets
import Singularity.Frames.Toric.StarFan
import Singularity.Frames.Toric.StarSequence
import Singularity.Frames.Toric.StarSequenceFan
import Singularity.Frames.Toric.StarSubdivision
import Singularity.Frames.Toric.SupportingFace
import Singularity.Frames.Toric.Termination

/-!
# Toric resolution

This folder proves the combinatorial theorems of toric resolution, Sections 6.4 and 6.5 of Volume 10, stated in `Singularity.Statements.Toric`.

## Main results

* `perronZariskiBases`: Theorem 6.5.5, Perron-Zariski bases.
* `StarSubdivisionIsFan.simplicial`: Theorem 6.4.5(1) for fans of simplicial cones.
* `Toric.setOf_starSubdivision_le_of_mem`, `Toric.exists_starHeight_eq_dotProduct`: the second claim of Theorem 6.4.5(1), the cones of `F^*(v)` inside a cone of `F` and the support function on them.
* `Toric.setOf_starSubdivision_le_of_mem_eq_facets`, `Toric.starHeight_eq_div_of_isFace`: the same claim in the facet form of the book, through `Toric.exists_isFacet_of_isFace` (a face that misses a point lies in a facet that misses it).
* `StarSubdivisionProjective.simplicial`: Theorem 6.5.3(1) for fans of simplicial cones.
* `projectiveOverTrans`: Theorem 6.5.3(2).
* `IsStarSequence.simplicial`: part of Theorem 6.5.3(3) for fans of simplicial cones.
* `Toric.isRegular_cone_iff`: a simplicial cone is regular exactly when its parallelepiped has no lattice point but 0.
* `IsStarSequence.exists_isRegularFan`: the existence part of Theorem 6.5.3(3) for fans of simplicial cones.
* `RegularSubdivisionExists.simplicial`: Theorem 6.5.3(3) for fans of simplicial cones.
* `polyhedralSupportingFace`: rational supporting faces of rational polyhedral cones.
* `starSubdivisionIsFan`: Theorem 6.4.5(1).
* `starSubdivisionProjective`: Theorem 6.5.3(1).
* `IsStarSequence.fan`: the second half of Theorem 6.5.3(3).
* `regularSubdivisionExists`: Theorem 6.5.3(3).
* `ConeComplex`, `ConeComplex.HasRegularExponents`: finite complexes of toric monoids, the combinatorial input of the toric step of Theorem 12.1.3, and the regular exponents sought on them.
* `ConeComplex.HasRegularSupport.hasRegularExponents`: a regular integral support function on a
  complex gives compatible exponents with regular normal fans.
* `ConeComplex.Subdivision`, `ConeComplex.Subdivision.exists_starFan`: projective subdivisions of a complex, and one star subdivision of them.
* `ConeComplex.Subdivision.hasRegularSupport`: a regular projective subdivision of a complex
  gives a regular integral support function.
* `ConeComplex.exists_regular_subdivision`, `ConeComplex.hasRegularExponents`: a complex of toric monoids has a projective subdivision by regular fans, hence compatible exponents with regular normal fans.
* `ConeComplex.exists_regularExponents_principal`, `Toric.isRegular_monoidDual_of_addEquiv`: the exponents can be taken principal on the cells all of whose faces have regular cones, and a toric monoid isomorphic to `ℕ^m` has a regular dual cone.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
