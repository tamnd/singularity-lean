/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7AbhyankarSubfield.Rank
import Singularity.Valuation.T7AbhyankarSubfield.Leading
import Singularity.Valuation.T7AbhyankarSubfield.Steps

/-!
# Abhyankar subfields and the tie line for Target T7

This is the root file of the folder `Singularity/Valuation/T7AbhyankarSubfield`. It is part of the Lean work on Target T7, box B7 of issue #685. It imports the files of the folder. They formalize the algebraic and arithmetic core of Section 11.54 of Volume 9 of the handbook, "Abhyankar subfields and the tie line".

* `Singularity.Valuation.T7AbhyankarSubfield.Rank`: the value group step of Lemma 11.54.1, Theorem 11.54.2, parts 1 and 2 (the rank argument), and Exercise 3.
* `Singularity.Valuation.T7AbhyankarSubfield.Leading`: the toric bookkeeping and the linear algebra of Theorem 11.54.3 (the kernel `ℤ r₀` of the weight, the least value by the lemma of Dickson, the residue of the bracket, the formula `Λ_K(f) = P(c) c* + c P'(c) r₀` and its cases), Corollary 11.54.4, and Exercise 4.
* `Singularity.Valuation.T7AbhyankarSubfield.Steps`: the lattice and toric parts of Theorem 11.54.2, part 3, Corollary 11.54.5, Proposition 11.54.6, the identities of Example 11.54.7, the algebraic steps of Proposition 11.54.8, and Exercises 1, 2 and 5.

* Target: T7, Level 7, box B7.
* Handbook: Volume 9, Section 11.54.
* Status: the algebraic, lattice, valuation and arithmetic parts are proved. The regular local rings of Lemma 11.54.1 ([KK05]), the Abhyankar inequality, the expansion in `k[[Y]]`, Lemma 11.49.1, Theorem 11.35.3, faithful flatness, the existence of derivations with given values, the transcendence facts, and the genus of a plane cubic are not in Lean and enter as explicit hypotheses or are not used. We found no flaw in the handbook argument.
-/
