/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.Targets
import Singularity.Valuation.OpenCaseDimFour
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The statements of target G7 (ground field)

This file states the ground field step `GF_m(p)` and its forms in every transcendence degree `m`. Each statement is a definition of a proposition, not an axiom. This file proves none of them. The proofs of the easy relations between them are in `Singularity.General.G7GroundField.Implications`.

* Target: G7, G7.2 (statements only).
* Handbook: Volume 9, Definition 14.5.1, Definition 14.5.2 and Definition 14.10.2; Volume 10, Chapter 7.
* Status: `GF_m(p)` is known for `m ≤ 3` from the cited theorems in transcendence degree 2 and 3. It is open for each `m ≥ 4`. The two descents are open for each `m ≥ 4`.
* Source: the target tree, Section 8 (G7); tracking issue #1238; issue #1258.

## Main definitions

* `LocalUniformizationAtFieldInDim k m`: local uniformization in transcendence degree `m` over the one field `k`.
* `GroundFieldInDim p m`: the global form of `GF_m(p)`. Local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p` implies it over each field of characteristic `p`. This is handbook Definition 14.5.2, and it is the type of the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim` at `m`.
* `GroundFieldAtField k m`: the step at one field `k`. Local uniformization in transcendence degree `m` over the algebraic closure of `k` implies it over `k`.
* `GroundFieldPointwiseInDim p m`: the pointwise form of `GF_m(p)`, `GroundFieldAtField k m` for each field `k` of characteristic `p`.
* `GroundFieldAcPerfInDim p m`: the first layer, from the algebraically closed fields to the perfect fields.
* `GroundFieldPerfAllInDim p m`: the second layer, from the perfect fields to all fields.
* `DescentInsInDim p m`: the inseparable half `D^ins_m(p)` (G7.2.2), descent of a uniformizing model along one `p`-th root of a constant.
* `DescentGalInDim p m`: the Galois half `D^Gal_m(p)` (G7.2.1), descent of a uniformizing model along a finite Galois extension of a perfect field of constants.

The statement `Singularity.General.G7` is in `Singularity/General/Targets.lean`. It is `∀ p m, p.Prime → GroundFieldInDim p m` by definition (`Singularity.General.G7GroundField.g7_iff`).

## The choices

The global form is an implication between two statements that each quantify over all fields. The pointwise form fixes the field `k` first. The pointwise form implies the global form (`Singularity.General.G7GroundField.groundFieldInDim_of_pointwise`). A proof of `GF_m(p)` will likely be pointwise (note 10, Section 2.3).

In the two descents, the field `F[k']` of the handbook is the composite of `F` and `k'` inside an algebraic closure of `F`. Here it is a field `K'` with maps `K → K'` and `k' → K'` that agree on `k`, such that `K'` is generated over `K` by the image of `k'`. Each such field is the image of `K ⊗[k] k'` under a map to a field. For `k' = k(α)` with `α ^ p = a ∈ k`, `a ∉ k ^ p`, the ring `K ⊗[k] k'` has exactly one prime ideal, so `K'` is the field `F[k']` of the handbook. For a finite Galois extension `k₂` of `k`, each such `K'` embeds over `K` into an algebraic closure of `K`, and the image of `k₂` is a finite Galois extension of `k` inside the algebraic closure. So the statement over all such `K'` is the statement of the handbook. The extension of the valuation `ν` to `K'` is a valuation subring `W` of `K'` with `W ∩ K = V`. A uniformizing model over `k'` for `Z` is `Singularity.HasRegularCenter k' W Z`.

The handbook proves that, given `LU^ac(p, m)`, the two descents together are equivalent to `GF_m(p)` (Theorem 14.10.3; arrow G2.7 of the target tree). That proof needs Lemma 14.10.1 and is not in Lean. This file does not claim it.

## What is not stated here

The descent along a finite extension of the constants `D^c_m(p)` (G7.1, handbook Definition 14.5.13) and the resolution forms of G7.3 are not stated here.

## References

* Volume 9, Section 14.5 and Section 14.10 of the handbook.
-/

universe u

namespace Singularity.General.G7GroundField

/-- **Local uniformization over one field.** Let `k` be a field and `m` a natural number. For each function field `K` over `k` with `trdeg_k K = m` and each valuation `V` of `K/k`, `V` has local uniformization over `k`. `Singularity.LocalUniformizationInDim p m` is this statement for each field `k` of characteristic `p`. -/
def LocalUniformizationAtFieldInDim (k : Type u) [Field k] (m : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = m →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], HasLocalUniformization k V

/-- **The ground field step `GF_m(p)`, global form** (Volume 9, Definition 14.5.2 of the handbook). Local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p` implies local uniformization in transcendence degree `m` over each field of characteristic `p`. This is the type of the field `ground` of `Singularity.T0OpenInDim.T0OpenKernelsInDim` at `m`. It is known for `m ≤ 3` and open for each `m ≥ 4`. -/
def GroundFieldInDim (p m : ℕ) : Prop :=
  LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m

/-- **The ground field step at one field.** Local uniformization in transcendence degree `m` over the algebraic closure of `k` implies local uniformization in transcendence degree `m` over `k`. -/
def GroundFieldAtField (k : Type u) [Field k] (m : ℕ) : Prop :=
  LocalUniformizationAtFieldInDim (AlgebraicClosure k) m → LocalUniformizationAtFieldInDim k m

/-- **The ground field step `GF_m(p)`, pointwise form** (note 10, Section 2.3). For each field `k` of characteristic `p`, local uniformization in transcendence degree `m` over the algebraic closure of `k` implies it over `k`. It implies the global form `GroundFieldInDim p m`. -/
def GroundFieldPointwiseInDim (p m : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], GroundFieldAtField k m

/-- **The first layer of `GF_m(p)`: from the algebraically closed fields to the perfect fields** (Volume 9, Section 14.5 of the handbook, `G^{ac → perf}_m(p)`). Local uniformization in transcendence degree `m` over the algebraically closed fields of characteristic `p` implies it over the perfect fields of characteristic `p`. -/
def GroundFieldAcPerfInDim (p m : ℕ) : Prop :=
  LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationPerfectInDim.{u} p m

/-- **The second layer of `GF_m(p)`: from the perfect fields to all fields** (Volume 9, Section 14.5 of the handbook, `G^{perf → all}_m(p)`). Local uniformization in transcendence degree `m` over the perfect fields of characteristic `p` implies it over each field of characteristic `p`. For `m = 4` and each prime `p` this is `Singularity.LocalUniformizationOfPerfectFour`. -/
def GroundFieldPerfAllInDim (p m : ℕ) : Prop :=
  LocalUniformizationPerfectInDim.{u} p m → LocalUniformizationInDim.{u} p m

/-- **The inseparable half `D^ins_m(p)`** (G7.2.2; Volume 9, Definition 14.10.2, part 1 of the handbook). Let `k` be a field of characteristic `p`, let `a ∈ k` with `a ∉ k ^ p`, and let `k' = k(α)` with `α ^ p = a`. Let `K` be a function field over `k` with `trdeg_k K = m`, let `K' = K[k']` be the composite of `K` and `k'`, let `V` be a valuation of `K/k`, let `W` be its extension to `K'`, and let `s ⊆ V` be finite. If `W` has a regular center on an affine model of `K'/k'` that contains `s`, then `V` has a regular center on an affine model of `K/k` that contains `s`. This is open for each `m ≥ 4`. -/
def DescentInsInDim (p m : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = m → ∀ a : k, (∀ c : k, c ^ p ≠ a) →
      ∀ (k' : Type u) [Field k'] [Algebra k k'] (α : k'), α ^ p = algebraMap k k' a →
        IntermediateField.adjoin k {α} = ⊤ →
        ∀ (K' : Type u) [Field K'] [Algebra K K'] [Algebra k' K'] [Algebra k K']
          [IsScalarTower k K K'] [IsScalarTower k k' K'],
          IntermediateField.adjoin K (Set.range (algebraMap k' K')) = ⊤ →
          ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring K'),
            W.comap (algebraMap K K') = V → ∀ s : Finset K, (∀ x ∈ s, x ∈ V) →
              HasRegularCenter k' W (algebraMap K K' '' s) → HasRegularCenter k V s

/-- **The Galois half `D^Gal_m(p)`** (G7.2.1; Volume 9, Definition 14.10.2, part 2 of the handbook). Let `k` be a perfect field of characteristic `p` and let `k₂` be a finite Galois extension of `k`. Let `K` be a function field over `k` with `trdeg_k K = m`, let `K₂ = K[k₂]` be the composite of `K` and `k₂`, let `V` be a valuation of `K/k`, let `W` be an extension of `V` to `K₂`, and let `s ⊆ V` be finite. If `W` has a regular center on an affine model of `K₂/k₂` that contains `s`, then `V` has a regular center on an affine model of `K/k` that contains `s`. This is open for each `m ≥ 4`. -/
def DescentGalInDim (p m : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [PerfectField k] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = m →
      ∀ (k₂ : Type u) [Field k₂] [Algebra k k₂] [FiniteDimensional k k₂] [IsGalois k k₂]
        (K₂ : Type u) [Field K₂] [Algebra K K₂] [Algebra k₂ K₂] [Algebra k K₂]
        [IsScalarTower k K K₂] [IsScalarTower k k₂ K₂],
        IntermediateField.adjoin K (Set.range (algebraMap k₂ K₂)) = ⊤ →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring K₂),
          W.comap (algebraMap K K₂) = V → ∀ s : Finset K, (∀ x ∈ s, x ∈ V) →
            HasRegularCenter k₂ W (algebraMap K K₂ '' s) → HasRegularCenter k V s

end Singularity.General.G7GroundField
