/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Threefold.Polyhedron.Basic
import Singularity.Threefold.Polyhedron.ProjPolyhedronWeight
import Singularity.Threefold.Polyhedron.Clean
import Singularity.Threefold.Polyhedron.Invariants
import Singularity.Threefold.Polyhedron.VertexWeight
import Singularity.Threefold.Polyhedron.Examples
import Singularity.Threefold.Polyhedron.CossartPiltantOmega
import Singularity.Threefold.Polyhedron.CossartPiltantOmegaBounds

/-!
# The characteristic polyhedron and the invariants of Cossart and Piltant

This module collects the files on the characteristic polyhedron of Hironaka and on the invariant `ω` of Cossart and Piltant. They prove results of Volume 6 of the handbook, Sections 3.1 and 3.2, and of Volume 7, Section 1.2, for a polynomial `f` in `z` over `k[[x]]` and for the purely inseparable equation `z^p + g`.

## Files

* `Singularity.Threefold.Polyhedron.Basic`: the projected polyhedron `Δ(f; x; z)`, the characteristic polyhedron `Δ(f; x)`, the translation formula and one direction of the vertex criterion of Hironaka, Volume 6, Definition 3.1.1 and Lemma 3.1.4, and Volume 7, Proposition 1.2.6.
* `Singularity.Threefold.Polyhedron.ProjPolyhedronWeight`: the vertices of `Δ(f; x; z)` and the infimum of a weight on it, Lemma 3.1.2 (1) to (3).
* `Singularity.Threefold.Polyhedron.Clean`: the characteristic polyhedron of `z^q + F` for a clean `F` in exponential characteristic `p`, Volume 7, Proposition 1.2.7, and Volume 6, Lemma 3.1.10 (1) and (3).
* `Singularity.Threefold.Polyhedron.Invariants`: the initial forms at a vertex and the invariants `δ` and `ε` in minimal coordinates, Definitions 3.1.3, 3.2.1 and 3.2.3 and Proposition 3.2.2.
* `Singularity.Threefold.Polyhedron.VertexWeight`: the choice of a weight that selects a vertex of `Δ(f; x; z)`, Definition 3.1.3.
* `Singularity.Threefold.Polyhedron.Examples`: the translation of Tschirnhausen and the examples of Section 3.1, Corollary 3.1.6, Lemma 3.1.10 (2) and Examples 3.1.7, 3.1.8, 3.1.9 and 3.1.11.
* `Singularity.Threefold.Polyhedron.CossartPiltantOmega`: the invariant `ω` of Definition 3.2.5, and `ω = ρ` for a clean equation (Volume 7, Section 3.6).
* `Singularity.Threefold.Polyhedron.CossartPiltantOmegaBounds`: the bounds `ε - 1 ≤ ω ≤ ε` and the cases of `ω = 0`, Lemma 3.2.14.
-/
