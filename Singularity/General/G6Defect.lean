/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G6Defect.Statements
import Singularity.General.G6Defect.Basic
import Singularity.General.G6Defect.PrimeToP
import Singularity.General.G6Defect.NormalizedTrace
import Singularity.General.G6Defect.TaylorIsometry
import Singularity.General.G6Defect.BaseChange
import Singularity.General.G6Defect.BaseChangeExcluded

/-!
# Target G6 (defect)

This is the root file of the folder `Singularity/General/G6Defect`, the Lean work on target G6 of the target tree: local uniformization across the immediate steps of degree `p` with defect, in the cells with `s ≥ 2`.

* `Singularity.General.G6Defect.Statements`: the data of a degree `p` step (distance, pseudo Cauchy sequences, degree, the dependent and independent kinds, the perfection tower) and the open statements G6.1 to G6.4, `PerfectionTowerTerminates` (Gap 1) and `StepRootAscent` (Gap 2), with Lemma 3.1 and Theorem A of note 33.
* `Singularity.General.G6Defect.Basic`: the core of G6.1(a) and the monotonicity of the level cuts.
* `Singularity.General.G6Defect.PrimeToP`: Lemma 3.2 and Theorem A(2) of note 33 from a valuation retraction, and from Lemma 3.1 as a hypothesis.
* `Singularity.General.G6Defect.NormalizedTrace`: Lemma 3.1 of note 33 for a prime `p`, from the equal values of conjugates over a henselian field, and Theorem A of note 33 except the bound that each witness over `K'` has degree at least `p`.
* `Singularity.General.G6Defect.TaylorIsometry`: the Taylor isometry, Lemma 2.2 of note 44, over an algebraically closed field.
* `Singularity.General.G6Defect.BaseChange`: Theorem 3.1, Corollary 3.2, Proposition 4.1 and Theorem 4.2 of note 44, and the forms (A), (B) and (0) of G6.1(c''), as statements, with fact (F5) of note 44.
* `Singularity.General.G6Defect.BaseChangeExcluded`: Theorem 4.1 and Corollary 5.1 of note 50 (the base `k(u, v, t)` for all admissible data, with the excluded case `(p + 1) g_1 = p g_2`) as statements, which give Theorem 3.1 and Corollary 3.2 of note 44 for `J = 1`; the arithmetic of note 50 (the first block `J`, `a_J`, `V_J`, `N_J`, Proposition 5.3 for `g`); and the helpers of note 50, Section 7.3, for the forms of G6.1(c'').

* Target: G6.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 6 (Defect).
* Status: statements. G6.2, G6.3, G6.4 and Gap 2 are open. G6.1(c) and Gap 1 are false in general (note 38, Theorems 2.1 and 3.4); they are recorded, not targets. The forms (A), (B) and (0) of G6.1(c'') are open for a prime `p` and hold vacuously for a non-prime `p`. The Taylor isometry of note 44 is proved.
* Source: the target tree, Section 7 (G6); note 33; note 44; note 50; tracking issue #1237.
-/
