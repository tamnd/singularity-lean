/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.Closure
import Singularity.Flows.Proof.Hensel.CompleteExtension
import Singularity.Flows.Proof.Hensel.Completion
import Singularity.Flows.Proof.Hensel.ConjIsometric
import Singularity.Flows.Proof.Hensel.PowerApprox
import Singularity.Flows.Proof.Hensel.Rank
import Singularity.Flows.Proof.Hensel.Separating

/-!
# Henselizations inside an algebraically closed valued field

Limits of elements of a subfield, the separable limits, which form the henselization inside an algebraically closed field, and the distance to a subfield (`Proof/Hensel/Closure.lean`). Conjugate isometric subfields, which are the henselian ones (`Proof/Hensel/ConjIsometric.lean`). The restriction to a subfield as an absolute value of Section 8.3, with its rational rank and residue transcendence degree, and terminal presentations (`Proof/Hensel/Rank.lean`). The completion of a valued field as a normed field, and an algebraically closed extension of a valued field (`Proof/Hensel/Completion.lean`). A sequentially complete algebraically closed extension of a valued field, for every valuation, trivial ones included (`Proof/Hensel/CompleteExtension.lean`). The approximation of a power of an element by the subfield when its conjugates are close to it, in characteristic `p` (`Proof/Hensel/PowerApprox.lean`). A polynomial over a subfield that is small at a chosen separable point of a finite family, and as small at another point of the family only if that point gives each polynomial over the subfield the same value (`Proof/Hensel/Separating.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
