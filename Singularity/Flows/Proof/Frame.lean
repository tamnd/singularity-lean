/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Assembly
import Singularity.Flows.Proof.Frame.CanonicalCurve
import Singularity.Flows.Proof.Frame.CoeffField
import Singularity.Flows.Proof.Frame.CoeffFieldAbstract
import Singularity.Flows.Proof.Frame.CoeffKernel
import Singularity.Flows.Proof.Frame.Flag
import Singularity.Flows.Proof.Frame.FlagExclusion
import Singularity.Flows.Proof.Frame.FrameExtending
import Singularity.Flows.Proof.Frame.FrameInputAtLevels
import Singularity.Flows.Proof.Frame.LeadingTerm
import Singularity.Flows.Proof.Frame.Reduced
import Singularity.Flows.Proof.Frame.RelationDegree
import Singularity.Flows.Proof.Frame.SeparableResidue
import Singularity.Flows.Proof.Frame.Triangular
import Singularity.Flows.Proof.Frame.Wound

/-!
# Frames

The frames of the proof of Statement F: wound spaces of polynomials, whose stabilizing unitriangular polynomial curves are constant (`Frame/Wound.lean`), the triangular frames and their initial reductions (`Frame/Triangular.lean`), the reduced relations of an orthonormal flag frame, whose woundness the descent uses (`Frame/Reduced.lean`), kernels of coefficient matrices, which extend by scalars (`Frame/CoeffKernel.lean`), a finite separable coefficient field inside `K'`, over which linear independence of elements of `K'` survives adjoining algebraically independent and separable elements (`Frame/CoeffFieldAbstract.lean`), the coefficient field of every orthonormal flag frame of level data, inside a simple extension of any subfield of `P` containing `η(B₀)` (`Frame/CoeffField.lean`), and the Gram-Schmidt flags of a tangent setting, which give the orthonormal part of a flag frame (`Frame/Flag.lean`). The flag `(1, u + c u^p, u^2)` of case (I-b) of the descent on levels does not occur (`Frame/FlagExclusion.lean`). A frame that is not wound has a canonical curve over the residue field of `K'`, with a pivot and the pivot ratio of its triangular matrix as canonical scale (`Frame/CanonicalCurve.lean`). An element of `F[x^(p^N)]` for every `N` is separable over `F`, which gives the residues of the leading terms over `K'` (`Frame/SeparableResidue.lean`). A tangent setting with an orthonormal flag frame gives every `η(h)` with `h ≠ 0` a leading term in `K'`, and a flag that spans the images of generators of `K` has the multipliers of a frame (`Frame/LeadingTerm.lean`). If the relations of a flag lift every small integral polynomial modulo the maximal ideal, then relations of one bounded total degree suffice, by the Hilbert basis theorem (`Frame/RelationDegree.lean`). The Gram-Schmidt flag of generators of `K` is an orthonormal flag frame under the residue input of the flag, an open hard problem (`Frame/Assembly.lean`).

Input F28 of the descent from the open residue input of flags, hypothesis hR, at every level, is in `Frame/FrameInputAtLevels.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
