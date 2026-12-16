/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.NormField.AlgClosedClosure
import Singularity.Flows.Proof.NormField.IsometricClosure
import Singularity.Flows.Proof.NormField.Residue
import Singularity.Flows.Proof.NormField.Retraction

/-!
# Ultrametric normed fields in the proof of Statement F

A spherically complete subfield `K'` of an ultrametric field `E` is the image of a `K'`-linear
retraction of norm at most `1` (`NormField/Retraction.lean`).
The integers and residues of an ultrametric normed field, and points where a polynomial with
integral coefficients has a value of norm `1` when the residue field is infinite, are in
`NormField/Residue.lean`.
In an algebraically closed normed field, the closure of an algebraically closed subfield is
algebraically closed (`NormField/AlgClosedClosure.lean`).
Every ultrametric normed field embeds isometrically into a complete algebraically closed
ultrametric normed field in the same universe (`NormField/IsometricClosure.lean`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
