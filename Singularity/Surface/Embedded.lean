/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.CurveOnSurface
import Singularity.Surface.Embedded.Length
import Singularity.Surface.Embedded.Delta
import Singularity.Surface.Embedded.ChartLength
import Singularity.Surface.Embedded.Multiplicity
import Singularity.Surface.Embedded.ContactChart
import Singularity.Surface.Embedded.OtherPairs
import Singularity.Surface.Embedded.SncCount
import Singularity.Surface.Embedded.ContactDrop
import Singularity.Surface.Embedded.SNCInduction
import Singularity.Surface.Embedded.StalkSNC
import Singularity.Surface.Embedded.BranchDeltaChart
import Singularity.Surface.Embedded.GermMeasure
import Singularity.Surface.Embedded.BranchDeltas
import Singularity.Surface.Embedded.ResolutionStep
import Singularity.Surface.Embedded.Resolution

/-!
# The embedded resolution of a curve on a regular surface

This module collects the files on the embedded resolution of curves on regular surfaces, Volume 4, Chapter 3 of the handbook. They prove the algebra of the blowup of a point of a curve (Lemma 3.1.7), the decrease of the delta invariant (Theorem 3.1.8, part 1, and Corollary 3.1.14), and the steps that give normal crossings (Theorem 3.1.8, part 2).

## Files

* `Singularity.Surface.Embedded.CurveOnSurface`: a regular curve on a regular surface is given by one equation, and the blowup of a regular local ring along a regular subvariety of codimension 1 is the identity.
* `Singularity.Surface.Embedded.Length`: the lengths `ℓ(O'/uO') = m` and `ℓ(O'/O) = m(m-1)/2` in the blowup of a point of a curve (Lemma 3.1.7, part 3).
* `Singularity.Surface.Embedded.ChartLength`: the chart facts of Lemma 3.1.7, parts 2, 3 and 5 on the chart `R[𝔪/x]/(f')` of the blowup: `O'` is generated over `R` by `1, t, ..., t^(m-1)`, `ℓ(O'/xO') = m`, `R/(f) → O'` is injective and `ℓ(O'/O) = m(m-1)/2`, with no named hypothesis.
* `Singularity.Surface.Embedded.Delta`: the delta invariant under the blowup of a point of a curve (Lemma 3.1.7, part 5), and the counts of Theorem 3.1.8, part 1 and Corollary 3.1.14.
* `Singularity.Surface.Embedded.Multiplicity`: the multiplicity of the strict transform of a curve (Lemma 3.1.7, part 4), and the contacts of the components in the algebra of Theorem 3.1.8, part 2.
* `Singularity.Surface.Embedded.ContactChart`: the contact of two components in the chart of a blowup (Theorem 3.1.8, part 2, Step 3).
* `Singularity.Surface.Embedded.OtherPairs`: the other pairs of components in the chart of a blowup (Theorem 3.1.8, part 2, Steps 3 and 4).
* `Singularity.Surface.Embedded.SncCount`: the count of the blowups that give normal crossings (Theorem 3.1.8, part 2, Steps 3 and 4).
* `Singularity.Surface.Embedded.ContactDrop`: the order of the strict transform (Lemma 3.1.7, part 4) and the drop of the contact (Theorem 3.1.8, part 2, Step 3) on the local rings of the chart `R[𝔪/x]` of the blowup of a regular local ring of dimension 2.
* `Singularity.Surface.Embedded.SNCInduction`: the induction of Theorem 3.1.8, part 2, Steps 3 and 4 on local rings: the invariant of a curve germ goes down strictly under the blowup of a closed point, and after finitely many blowups the total transform has simple normal crossings.
* `Singularity.Surface.Embedded.StalkSNC`: the local rings of B5.2b are the stalks of the blowup scheme at the closed points of the exceptional curve, and along a chain of such blowups the reduced curve reaches the condition of node SG0000000V (Theorem 3.1.8, part 2, and Definition 3.1.2).
* `Singularity.Surface.Embedded.BranchDeltaChart`: the branches of a curve germ under the blowup of a closed point (Theorem 3.1.8, part 1, Steps 1 and 2): a branch through the exceptional curve is regular, and the delta invariant of each other branch is at most that of the branch below it, strictly when the branch below is singular.
* `Singularity.Surface.Embedded.GermMeasure`: the invariant `μ` of a curve germ on a regular local ring of dimension 2, the least `μ` of a germ of the curve (Theorem 3.1.8, part 2, Steps 3 and 4): it goes down at each point of the exceptional curve of the blowup of a point where the curve is not snc, and a curve germ with regular branches has one.
* `Singularity.Surface.Embedded.BranchDeltas`: the multiset of the delta invariants of the singular branches of a curve germ (Theorem 3.1.8, part 1, Steps 1 and 2): each element at a point of the exceptional curve is less than some element below, and on a surface over a field the delta invariants are finite, since a domain essentially of finite type over a field has a finite normalization.
* `Singularity.Surface.Embedded.ResolutionStep`: one step of the embedded resolution of curves on a regular surface. The measure of a curve, the multiset of the pairs of invariants (the multiset of the delta invariants of the singular branches, and the invariant mu) at the points where the curve is not snc, goes down in a well-founded order under the blowup of such a point.
* `Singularity.Surface.Embedded.Resolution`: embedded resolution of curves on regular surfaces over a field (`embeddedResolutionOfCurves`, [CJS20, Theorem 0.3], Appendix A.7.2(a) of Volume 10), by induction on the measure: blow up a bad point until there is none.
-/
