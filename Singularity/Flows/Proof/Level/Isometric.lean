/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision
import Singularity.Flows.Proof.Level.Isometric.Automorphism
import Singularity.Flows.Proof.Level.Isometric.AutomorphismBase
import Singularity.Flows.Proof.Level.Isometric.AutomorphismIntegral
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Isometric.CoordinateChange
import Singularity.Flows.Proof.Level.Isometric.CountableCover
import Singularity.Flows.Proof.Level.Isometric.BaseConjugate
import Singularity.Flows.Proof.Level.Isometric.BaseDescent
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel
import Singularity.Flows.Proof.Level.Isometric.BaseOnly
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Level.Isometric.CloseCover
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Isometric.Finite
import Singularity.Flows.Proof.Level.Isometric.FullHullChart
import Singularity.Flows.Proof.Level.Isometric.FullHullEquiv
import Singularity.Flows.Proof.Level.Isometric.FullHullJacobian
import Singularity.Flows.Proof.Level.Isometric.FullHullOfLift
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor
import Singularity.Flows.Proof.Level.Isometric.GenericTranslate
import Singularity.Flows.Proof.Level.Isometric.Hensel
import Singularity.Flows.Proof.Level.Isometric.Immediate
import Singularity.Flows.Proof.Level.Isometric.ImmediateCard
import Singularity.Flows.Proof.Level.Isometric.Independent
import Singularity.Flows.Proof.Level.Isometric.LargeMinor
import Singularity.Flows.Proof.Level.Isometric.LevelSteps
import Singularity.Flows.Proof.Level.Isometric.MaxModulus
import Singularity.Flows.Proof.Level.Isometric.ModelHull
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Level.Isometric.OrderCongruence
import Singularity.Flows.Proof.Level.Isometric.OrthonormalConst
import Singularity.Flows.Proof.Level.Isometric.OrthonormalKj
import Singularity.Flows.Proof.Level.Isometric.OrthonormalSubfield
import Singularity.Flows.Proof.Level.Isometric.OrthonormalPoly
import Singularity.Flows.Proof.Level.Isometric.OrthonormalReduce
import Singularity.Flows.Proof.Level.Isometric.OrthonormalStar
import Singularity.Flows.Proof.Level.Isometric.RegularKj
import Singularity.Flows.Proof.Level.Isometric.PerfectCore
import Singularity.Flows.Proof.Level.Isometric.Projection
import Singularity.Flows.Proof.Level.Isometric.RelativeEmbed
import Singularity.Flows.Proof.Level.Isometric.Residue
import Singularity.Flows.Proof.Level.Isometric.SimpleRoot
import Singularity.Flows.Proof.Level.Isometric.SmallBaseChange
import Singularity.Flows.Proof.Level.Isometric.SupField
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Flows.Proof.Level.Isometric.TaylorBox
import Singularity.Flows.Proof.Level.Isometric.TaylorDisplace
import Singularity.Flows.Proof.Level.Isometric.TaylorHasse
import Singularity.Flows.Proof.Level.Isometric.TaylorIterate
import Singularity.Flows.Proof.Level.Isometric.TaylorMap
import Singularity.Flows.Proof.Level.Isometric.TaylorModel
import Singularity.Flows.Proof.Level.Isometric.TaylorPointConjugate
import Singularity.Flows.Proof.Level.Isometric.TaylorSum
import Singularity.Flows.Proof.Level.Isometric.TaylorVirtual
import Singularity.Flows.Proof.Level.Isometric.Tower
import Singularity.Flows.Proof.Level.Isometric.TowerBase
import Singularity.Flows.Proof.Level.Isometric.TowerDivision
import Singularity.Flows.Proof.Level.Isometric.TowerFibre
import Singularity.Flows.Proof.Level.Isometric.TowerOfLevel
import Singularity.Flows.Proof.Level.Isometric.TowerOfLevelFrame
import Singularity.Flows.Proof.Level.Isometric.TowerMap
import Singularity.Flows.Proof.Level.Isometric.TowerTranslate
import Singularity.Flows.Proof.Level.Isometric.TowerTop
import Singularity.Flows.Proof.Level.Isometric.Transcendence
import Singularity.Flows.Proof.Level.Isometric.VirtualValue

/-!
# Isometric level data

The proofs of the steps of isometric level data stated in `Level/IsometricDefs.lean`: Taylor maps of subfields with values in power series over a big extension, their uniqueness, their coordinate changes and their coefficient bounds (`Isometric/TaylorMap.lean`), the Taylor formula `tayj(ξ(f)) = ∑_I ξ(D^(I) f) X^I` at the generic point of a level tower (`Isometric/GenericTaylor.lean`), the translates `f(x + X) - f(x)` at a contractive point, their chain rule and their linear part along an Artin-Schreier tower (`Isometric/GenericTranslate.lean`), families mapping the open unit polydisc onto itself, which keep sup norms, among them the translates of an Artin-Schreier tower at a contractive point (`Isometric/OpenSurjective.lean`), the base series of Taylor data, which keep sup norms and map the open unit polydisc onto itself over every big extension when the first `j` components of the coordinate change `c` do (`Isometric/Projection.lean`), the orthonormal `p`-basis with `n` members of the closed field `KK` of a level tower and its Taylor map, from the invariance of the `p`-degree and of the residue `p`-degree under `KK^(p^a) ⊆ KKj` (`Isometric/TaylorBasis.lean`), the expansion `Φ` of the generic embedding by this Taylor map and its comparisons with the Taylor maps of the field of the level and of the field of the base (`Isometric/TaylorVirtual.lean`), maximal immediate subfields of a spherically complete algebraically closed field, which are spherically complete and keep orthonormal `p`-bases (`Isometric/Immediate.lean`), the bound `#L ≤ (#F ⊔ ℵ₀) ^ ℵ₀` on a subfield `L` immediate over a subfield `F ≤ L`, by transfinite approximation without spherical completeness (`Isometric/ImmediateCard.lean`), embeddings of small valued fields into big extensions with a large residue field (`Isometric/Embed.lean`), isometric embeddings of every valued field over `P` into a big extension of `P` over `P` (`Isometric/RelativeEmbed.lean`), sup norms of bounded series, which quotient coordinates keep, and orthonormal `p`-bases of the field of fractions of the bounded series and of its closures (`Isometric/SupField.lean`), the transcendence facts of the base field `k(t_0, ..., t_{j-1})` of a level (`Isometric/Transcendence.lean`), the approximation of the elements of `K` by sums `∑ b_s a_s^(p^N)` with `b_s` in the base field (`Isometric/Hensel.lean`), a maximum modulus point for quotients of truncated series, which turns a bound on sup norms into a value of a polynomial close to `0` (`Isometric/MaxModulus.lean`), the residues of a subfield and the residues of simple roots, which are separable over them (`Isometric/Residue.lean`), the residues of the simple roots of integral polynomials over `K'` at a level, which have a power among the residues of `K'`, so that such a root is within `1` of `K'` (`Isometric/SimpleRoot.lean`), the input `ExistsIsometricLevel` of the descent from the steps still open, with the proved Hensel approximation (`Isometric/LevelSteps.lean`), fibre and quotient coordinates of base changes of a model to a big extension (`Isometric/BaseChange.lean`), the deck transformations of such base changes, with sums and compositions along an isometric embedding (`Isometric/DeckBaseChange.lean`), a base change of a model at a level to a big extension in which the image of `K` is a small set (`Isometric/SmallBaseChange.lean`), the field of the base variables over the field of the quotient coordinates: a finite orthonormal basis, spherical completeness and the orthonormal `p`-basis of the base variables (`Isometric/Finite.lean`), and the residue perfect core of a level tower, from slices of bounded series over `Kj` (`Isometric/PerfectCore.lean`), the virtual coordinates of the Taylor model over the generic embedding, with every bound above `1` (`Isometric/TaylorSum.lean`), and the model `S'` over the generic embedding, expanding the same subfield `M` by the Taylor map of the field of the level, with its quotient coordinates `W'` and the factorisation `β'` of its base map, which give the Taylor data of a level tower (`Isometric/TaylorModel.lean`), congruences of ring maps into power series modulo order ideals, which encode derivations (`Isometric/OrderCongruence.lean`), and the invertibility of the linear part of the Taylor series of the state frame, with the lift undoing an automorphism fixing `η'(K)` on the Taylor series of `η'(K)` (`Isometric/Automorphism.lean`), and the integrality of this lift, a unit polydisc automorphism (`Isometric/AutomorphismIntegral.lean`), and the action of this lift on the base series, a unit polydisc automorphism of the base once the automorphisms of the model `S'` descend through its quotient coordinates (`Isometric/AutomorphismBase.lean`), and the invertibility of the linear part of the chart map of the full hull, whose rows are the base series and the Taylor series of the remaining members of the state frame, so that the base rows have rank `j` (`Isometric/FullHullJacobian.lean`), and the chart of the full hull, restricted series without constant terms in `n - j` new variables solving the equations of the quotient coordinates, from the formal inverse function theorem (`Isometric/FullHullChart.lean`), the hull series `taylor(η'(h))(lift)` of a chart, their coefficient bounds, their values on the base field, their span of the hull variables and the sup norms an isometry fixing `η'(K)` keeps (`Isometric/FullHullOfLift.lean`), and the full hull of a chart, from the homogeneity of the hull series, which is not contracted (`Isometric/FullHullEquiv.lean`), and the countable covering of the full hull of a chart: an embedding close to `η'` and equal to `η'` on the base field is the value of the hull series at a point of the open unit polydisc, by the primitive element of `K` over `k(t)` and the Krasner bound (`Isometric/CountableCover.lean`), and the injectivity of substitution into a family with invertible linear part, so that a family whose substitution involves only the base variables involves only the base variables itself (`Isometric/BaseOnly.lean`), and the box lemma, which bounds the components `z_(b,e)^(p^N)` of a combination along the orthonormal `p`-basis of `KK` by the coefficients of its Taylor series (`Isometric/TaylorBox.lean`), and the independent coordinates of a full hull that is not contracted, from the reductions of the combinations that generate the hull variables (`Isometric/Independent.lean`), and the division of a bounded series by an Artin-Schreier substitution, `G = ∑_(r < p) X_a^r H_r(AS)` with `H_r` of sup norm at most that of `G`, and the series invariant under the translations `x ↦ x + π c e_a`, which are series in `AS`, and the series constant on the fibres of an Artin-Schreier tower `W`, which are series in `W` (`Isometric/ArtinSchreierDivision.lean`), and a large minor of a family of functions that is isometric up to a constant `κ`, a determinant of absolute value at least `κ^m` (`Isometric/LargeMinor.lean`), and the Taylor maps at a displacement, so that a ring map close to `f` on all of `K` is the value of the Taylor map followed by `f` at `f'(x) - f(x)` (`Isometric/TaylorDisplace.lean`), and the Hasse coefficients of a Taylor map, which lie in the base field with `T(coeff_I(T(y)))` having coefficients `C(I+J, I) coeff_(I+J)(T(y))` (`Isometric/TaylorHasse.lean`), and Lemma H, deleting the exponents outside a set of indices does not decrease the absolute value of a coefficient of a Taylor map for an orthonormal `p`-basis (`Isometric/TaylorIterate.lean`), and the orthonormality of the images of the Taylor series over a big extension for constant coefficients, `|l_s| ≤ ‖∑_b l_b T(y_b)‖` when the `y_b` are orthonormal over `K'` with `|y_b| ≤ 1` (`Isometric/OrthonormalConst.lean`), and the same orthonormality over a subfield `K₀` of `E` near which every `g` with small coefficients of `T(g) - g` lies, the box lemma for the Taylor map `tay'` of `K'`, and the fact that the fields `K'^(p^N)` are such subfields (`Isometric/OrthonormalSubfield.lean`), and the same orthonormality for polynomial coefficients with exponents below `p^N`, for at most one member and for `j = 0` (`Isometric/OrthonormalPoly.lean`), and the same orthonormality over the field `Kj` of the level for bounded series, given the residue core of the level in sum form (`Isometric/RegularKj.lean`), and the same orthonormality over `K'^(p^a)` for bounded series in the base series, which gives the step `TaylorDataOrthonormalPreserved` (`Isometric/OrthonormalStar.lean`), and level towers carried along an isometric embedding of big extensions, with the images of closed and of small sets (`Isometric/TowerMap.lean`), and the base components of a substitution relating two images of the expansion of the model over the generic embedding, which involve only the base variables and descend the base map (`Isometric/BaseDescentFibre.lean`), and the base parts of such a substitution, which map points related by one image of the model to points related by the other, so that they respect the quotient coordinates (`Isometric/BaseDescentRel.lean`), and the descent of the automorphisms of the model `S'` through its quotient coordinates `W'`, which gives the automorphism lifts of Taylor data (`Isometric/BaseDescent.lean`), and Taylor data carried along an isometric embedding of big extensions, which give the step `ExistsSmoothModelHull` with the hulls of a base change of the model (`Isometric/ModelHull.lean`), and the coordinate change `c` of Taylor data, which maps the open unit polydisc onto itself over every big extension, so that the base series always do (`Isometric/CoordinateChange.lean`), and the points of the tangent polydisc for a ring map of `K` given by virtual coordinates over the generic embedding, at which it is the value of the Taylor series of `η'(K)` and of the expansion `Φ` (`Isometric/VirtualValue.lean`), and the base of a level tower: a spherically complete field `K'` immediate over the field of the bounded series in the quotient coordinates, with the orthonormal `p`-basis given by the quotient coordinates (`Isometric/TowerBase.lean`), and the second stage of a level tower, the evaluation of the bounded series over the field of the level in the fibre variables, with the closed field `KKj` and its orthonormal `p`-basis (`Isometric/TowerFibre.lean`), and the close covering of a full hull, where countably many maps of `K` serve every map close to `η'` that agrees with it on the base field, each through an automorphism trivial on the graded ring and a point of the open unit polydisc of the hull, given virtual coordinates, countably many base points and the overlay of the expansion `Φ` with the hull series (`Isometric/CloseCover.lean`). It also has the generic embedding `η'` of a level tower, the `p^a`-th root of `ξ ∘ Φ` composed with the Frobenius map, the closedness of the field generated by a closed field and finitely many elements with a `p^a`-th power in it, and the bound `#S ^ ℵ₀` on the size of a closure (`Isometric/TowerTop.lean`), and the level towers over every big extension, assembled from the base, the second stage and the generic embedding, which give the step `ExistsLevelTower` (`Isometric/Tower.lean`), and the level tower and Taylor data rebuilt from level data, whose tangent setting is the hull setting of the level data (`Isometric/TowerOfLevel.lean`), with the preservation of orthonormality, the orthonormal flag frames and their windings carried between the two tangent settings (`Isometric/TowerOfLevelFrame.lean`), and the isometric `k`-automorphism of a big extension moving the embedding of the model onto the generic embedding of a level tower (`Isometric/TaylorPointConjugate.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
