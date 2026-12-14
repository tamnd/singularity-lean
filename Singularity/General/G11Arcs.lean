/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G11Arcs.PthPower

/-!
# Target G11: arcs

This is the root file of the folder `Singularity/General/G11Arcs`, the Lean work on target G11 (arcs) of the target tree. It imports each module of the folder.

* `Singularity.General.G11Arcs.PthPower`: the arcs of `z ^ p = f` over a perfect field of characteristic `p` (G11.3(a)), and the statement `Singularity.General.G11`.

* Target: G11.
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 11 (Arcs).
* Status: G11.3(a) for `z ^ p = f` is proved in Lean. The other sub-targets are open.
* Source: note 11 and note 20, Section 12; tracking issue #1242.
-/
