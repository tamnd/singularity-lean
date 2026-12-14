/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G10Invariants.LogJac.Chart

/-!
# The log-Jacobian ideal under blowups (G10.3)

This is the root file of the folder `Singularity/General/G10Invariants/LogJac`, the Lean work on the log-Jacobian ideal of note 39 in the namespace `Singularity.General.LogJac`.

* `Singularity.General.G10Invariants.LogJac.Chart`: Theorem A of note 39 on one chart of the blowup of a coordinate center (`theta_chart_eq`), the two bounds (`theta_chart_ge`, the chart form of G10.3, and `theta_chart_le`), combinatorial centers (`theta_chart_combinatorial`) and the `p`-th power factor (`thetaE_monomial_pow_mul`, `thetaE_add_pow`, `theta_chart_weak_transform`).

* Target: G10.3 (chart form).
* Handbook: Volume 7, Section 3.4; the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 10 (Invariants).
* Status: proved on the charts of `k[x_1, ..., x_n]`. The form on the scheme `Bl_C Y` is not stated.
* Source: note 39, Sections 2 and 6.6; referee report 39a; issue #1317; tracking issue #1241.
-/
