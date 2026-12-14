/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G2Reductions.Arrows
import Singularity.General.G2Reductions.FrobeniusSandwich
import Singularity.General.G2Reductions.QuasiOrdinary

/-!
# G2. Reductions

This module collects the Lean files of target G2 of the target tree, the reductions of resolution in every dimension. The text is in the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 2 (Reductions).

## Files

* `Singularity.General.G2Reductions.Arrows`: the proof `Singularity.General.G2_holds` of the statement `Singularity.General.G2`, the conjunction of the arrows of G2 that have a Lean form.
* `Singularity.General.G2Reductions.FrobeniusSandwich`: the Frobenius sandwich (G2.3, note 08, Proposition 4.2.1 and Corollary 4.2.2). The cell data do not change under a finite extension, local uniformization moves along the Frobenius map, and with the theorem of Temkin local uniformization on a cell is equivalent to the ascent along one `p`-th root on the cell in the form with a regular center. The form of the ascent with local uniformization is not shown to be enough.
* `Singularity.General.G2Reductions.QuasiOrdinary`: the discriminant of the Artin-Schreier core and the corollary that the core with monomial branch data is quasi-ordinary (G2.6, note 08, Proposition 2.4.1 and Corollary 2.4.2).

* Target: G2.
* Status: G2.6 is proved. G2.3 is proved in the form with a regular center, with the theorem of Temkin as a hypothesis. The assembly G2.1 is in `Singularity.T0OpenInDim`. The other arrows are not in this folder. `Singularity.General.G2_holds` collects G2.1, G2.2, G2.3 and G2.6.
-/
