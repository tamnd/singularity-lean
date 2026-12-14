/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Valuation.ValuationSubring
import Singularity.Valuation.ConvexSubgroup
import Singularity.Valuation.ZariskiRiemann

/-!
# Valuation rings, rank, rational rank and corank

Sections 4.1 to 4.3 of Volume 10 of the handbook, as definitions. A valuation of a field `K` is given by its valuation ring, a `ValuationSubring K` of Mathlib (Definition 4.1.1, two valuations are equivalent if they have the same ring). Mathlib writes valuations multiplicatively: `V.valuation : Valuation K V.ValueGroup` takes values in a linearly ordered group with zero, and the value group `Γ_v = K^× / O_v^×` of the book is the group of units `V.ValueGroupˣ`, with the opposite order of the additive notation.

The centre of a valuation on an affine model, Definition 4.2.1, is `Singularity.valuationCenter` of `Singularity/Statements/FunctionField.lean`. The Zariski-Riemann space of Definition 4.2.2 is `Singularity.ZariskiRiemann` of `Singularity/Valuation/ZariskiRiemann.lean`, with its topology and the theorem of Zariski that it is quasi-compact. For a field `K` over `k`, the points of `ZR(K/k)` are the valuation rings of `K` that contain `k`, the valuations of `K` trivial on `k` of Definition 4.1.1, and this file uses them for the residue transcendence degree and the corank.

## Main definitions

* `valuationRank V`: Definition 4.1.2, the number of convex subgroups `Δ ≠ Γ_v` of the value group, in `ℕ∞`. The convex subgroups are `Singularity.IsConvexSubgroup` of `Singularity/Valuation/ConvexSubgroup.lean`.
* `valuationRationalRank V`: Definition 4.1.2, `rr(v) = dim_ℚ (Γ_v ⊗_ℤ ℚ)`.
* `valuationResidueTrdeg V`: Definition 4.1.3, `s(v) = trdeg_k κ_v` for a valuation trivial on `k`. The residue field `κ_v` is `IsLocalRing.ResidueField V` of Mathlib.
* `valuationCorank V` and `IsAbhyankarValuation V`: Definition 4.3.1, `cork(v) = trdeg_k K - rr(v) - s(v)`, and `v` is an Abhyankar valuation if `cork(v) = 0`.

## Choices

The corank is a natural number. The book takes `K / k` finitely generated, and then `rr(v) + s(v) ≤ trdeg_k K` by Abhyankar's inequality, Theorem 4.3.2, so the difference is a natural number. The definition reads the three cardinals as natural numbers and subtracts with truncation, so it agrees with the book under these hypotheses. Abhyankar's inequality and this agreement are `Singularity.Monomialization.valuationRationalRank_add_valuationResidueTrdeg_le` and `Singularity.Monomialization.valuationRationalRank_add_valuationResidueTrdeg_add_valuationCorank` of `Singularity/Monomialization/Valuation/Abhyankar.lean`.

The rank counts the convex subgroups in `ℕ∞`. A set of infinite cardinality counts as `⊤`, the value "infinite" of the book.

## What is not proved

This file makes definitions only. Proposition 4.1.4 is proved in `Singularity/Monomialization/Valuation/Structure.lean`, Theorem 4.1.5 in `Singularity/Monomialization/Valuation/Chevalley.lean`, and Abhyankar's inequality, Theorem 4.3.2, in `Singularity/Monomialization/Valuation/Abhyankar.lean`.
-/

open IsLocalRing TensorProduct

universe u v

namespace Singularity.Monomialization

section ValueGroup

variable {K : Type u} [Field K]

/-- Definition 4.1.2, the rank `rk v` of a valuation: the number of convex subgroups `Δ ≠ Γ_v` of its value group `Γ_v`, possibly infinite. The value group is `V.ValueGroupˣ`, written multiplicatively, and the convex subgroups are `Singularity.IsConvexSubgroup`. -/
noncomputable def valuationRank (V : ValuationSubring K) : ℕ∞ :=
  {H : Subgroup V.ValueGroupˣ | IsConvexSubgroup H ∧ H ≠ ⊤}.encard

/-- Definition 4.1.2, the rational rank `rr(v) = dim_ℚ (Γ_v ⊗_ℤ ℚ)` of a valuation. The value group `V.ValueGroupˣ` is written multiplicatively, so the tensor product is taken with `Additive V.ValueGroupˣ`. -/
noncomputable def valuationRationalRank (V : ValuationSubring K) : Cardinal :=
  Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)

end ValueGroup

section TrivialOn

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- Definition 4.1.3, the residue transcendence degree `s(v) = trdeg_k κ_v` of a valuation `V` of `K` trivial on `k`, a point of the Zariski-Riemann space `ZR(K/k)`. Since `k ⊆ O_v`, the field `k` maps to the residue field `κ_v = O_v / m_v`. -/
noncomputable def valuationResidueTrdeg (V : ZariskiRiemann k K) : Cardinal :=
  letI : Algebra k (ResidueField V.toValuationSubring) :=
    ((residue V.toValuationSubring).comp
      ((algebraMap k K).codRestrict V.toValuationSubring V.algebraMap_mem)).toAlgebra
  Algebra.trdeg k (ResidueField V.toValuationSubring)

/-- Definition 4.3.1, the corank `cork(v) = trdeg_k K - rr(v) - s(v)` of a valuation `V` of `K` trivial on `k`. The book takes `K / k` finitely generated; then the three numbers are finite and the difference is a natural number by Abhyankar's inequality, Theorem 4.3.2. The definition subtracts natural numbers with truncation. -/
noncomputable def valuationCorank (V : ZariskiRiemann k K) : ℕ :=
  (Algebra.trdeg k K).toNat - (valuationRationalRank V.toValuationSubring).toNat -
    (valuationResidueTrdeg V).toNat

/-- Definition 4.3.1, an Abhyankar valuation: a valuation of `K` trivial on `k` with `cork(v) = 0`, that is, `rr(v) + s(v) = trdeg_k K`, for `K / k` finitely generated. -/
def IsAbhyankarValuation (V : ZariskiRiemann k K) : Prop :=
  valuationCorank V = 0

end TrivialOn

end Singularity.Monomialization
