/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Alteration.Moduli.StableCurves

/-!
# The moduli of stable curves

This module collects the files on the moduli of stable curves of Volume 8, Section 2.2 of the handbook. The proof of the theorem of de Jong uses the moduli only through a named hypothesis, because Mathlib has no algebraic stacks and no curves with ordinary double points.

## Files

* `Singularity.Alteration.Moduli.StableCurves`: Volume 8, Section 2.2, Hypothesis 2.2.11 and Corollary 2.2.13. The structure `Singularity.StableCurveModuli` is the named hypothesis for the moduli of stable pointed curves (open question Q-08), with its first consequences. Its field `extension` is a weaker form of Hypothesis 2.2.5.
-/
