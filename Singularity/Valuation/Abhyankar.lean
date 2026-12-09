/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Abhyankar.Basic
import Singularity.Valuation.Abhyankar.Corank
import Singularity.Valuation.Abhyankar.Equality
import Singularity.Valuation.Abhyankar.Residue
import Singularity.Valuation.Abhyankar.ValueGroupSum
import Singularity.Valuation.Abhyankar.FiniteGeneration
import Singularity.Valuation.Abhyankar.RationalRank
import Singularity.Valuation.Abhyankar.ValueGroup
import Singularity.Valuation.Abhyankar.ResidueField
import Singularity.Valuation.Abhyankar.RankOne
import Singularity.Valuation.Abhyankar.ResidueSeparable
import Singularity.Valuation.Abhyankar.Inequality
import Singularity.Valuation.Abhyankar.LocalEquality

/-!
# The inequality of Abhyankar and its case of equality

This module collects the files on the inequality of Abhyankar and on its case of equality. They prove the results of Volume 3, Chapter 2 of the handbook (node SG0000000Y), and a step of the proof of the theorem of Knaf-Kuhlmann in Volume 5, Chapter 2 of the handbook.

The files `Singularity/Valuation/AbhyankarSubfield.lean` and `Singularity/Valuation/AbhyankarSubfieldBasis.lean` on the choice of the monomial subfield of an Abhyankar valuation stay in `Singularity/Valuation` for now, because files of the track T1 import them.

## Files

* `Singularity.Valuation.Abhyankar.Basic`: the inequality of Abhyankar (Theorem 2.1.5) and its relative form for an extension of valued fields (Theorem 2.1.4).
* `Singularity.Valuation.Abhyankar.Equality`: the value group of the subfield `K(x, y)` is in the value group of `K` plus the integer span of the values of `x` (Lemma 2.2.1, the inclusion of value groups).
* `Singularity.Valuation.Abhyankar.Residue`: the residue field of `K(x, y)` is `Kv(ȳ_1, ..., ȳ_s)` (Lemma 2.2.1, the residue field part).
* `Singularity.Valuation.Abhyankar.ValueGroupSum`: the value group of `K(x, y)` is the direct sum of the value group of `K` and the span of the values of `x` (Lemma 2.2.1, the value group part).
* `Singularity.Valuation.Abhyankar.FiniteGeneration`: the case of equality with given elements `x` and `y` (Theorem 2.2.2).
* `Singularity.Valuation.Abhyankar.RationalRank`: the case of equality in the form with the rational rank (Theorem 2.2.2).
* `Singularity.Valuation.Abhyankar.ValueGroup`: the value group of an Abhyankar valuation is free of finite rank (Corollary 2.2.4).
* `Singularity.Valuation.Abhyankar.ResidueField`: the residue field of an Abhyankar valuation is finitely generated (Corollary 2.2.4, the part on the residue field).
* `Singularity.Valuation.Abhyankar.RankOne`: an Abhyankar valuation of rational rank one has the value group `ℤ` (Corollary 2.2.4, the last claim).
* `Singularity.Valuation.Abhyankar.ResidueSeparable`: the residue field of an Abhyankar valuation is separable over the residue field of the monomial subfield (Volume 5, a step of the proof of Theorem 2.2.1).
* `Singularity.Valuation.Abhyankar.Corank`: the case of equality of Abhyankar's inequality for function fields in the language of Volume 10 (Theorem 4.3.2 there), from Corollary 2.2.4.
* `Singularity.Valuation.Abhyankar.Inequality`: Theorem 4.3.2 of Volume 10 in the form of the book, the local form with its case of equality, and the form for function fields with its case of equality.
* `Singularity.Valuation.Abhyankar.LocalEquality`: Theorem 4.3.2 of Volume 10, the case of equality of the local form: the value group and the residue field are finitely generated, which proves the named input `AbhyankarLocalEquality`.
-/
