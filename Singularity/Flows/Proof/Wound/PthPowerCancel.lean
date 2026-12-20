/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Singularity.Monomialization.PBasis.MacLane

/-!
# Dividing a relation between `p`-th powers by `p`

Let `L / B` be an extension of fields of characteristic `p` that keeps linear independence over
the `p`-th powers: a finite subset of `B` that is linearly independent over `B^p` stays linearly
independent over `L^p` (`Singularity.Algebra.MacLaneCriterion.PreservesPIndep`). Then a relation
`∑ bᵢ xᵢ ^ p = 0` with `bᵢ ∈ B` and `xᵢ ∈ L` can be divided by `p`: for an additive map `μ` of
`B` with `μ (β ^ p * b) = β * μ b`, also `∑ μ(bᵢ) xᵢ = 0`. Such a map with `μ 1 = 1` exists, so
an element `z` with `z ^ p = ∑ bᵢ xᵢ ^ p` lies in every intermediate field that contains `B` and
the `xᵢ`. These facts serve the transport of fibre systems in Statement F (issue #1434).

## Main results

* `Singularity.Wound.exists_pthRoot_addMonoidHom`: in characteristic `p`, some additive map `μ`
  of a field `B` has `μ 1 = 1` and `μ (β ^ p * b) = β * μ b`.
* `Singularity.Wound.sum_mul_eq_zero_of_sum_mul_pow_eq_zero`: if `L / B` keeps independence
  over the `p`-th powers and `∑ bᵢ xᵢ ^ p = 0`, then `∑ μ(bᵢ) xᵢ = 0`.
* `Singularity.Wound.mem_of_pow_eq_sum_mul_pow`: let `y` be algebraically independent over an
  intermediate field `B` of `L / k`, with `L` separable over `B(y)`, and let `S ⊇ B`. If
  `z ^ p = ∑ bᵢ xᵢ ^ p` with `bᵢ ∈ B` and `xᵢ ∈ S`, then `z ∈ S`.

## Proof

The `p`-th powers form a subfield `B^p`, and Frobenius is an isomorphism of `B` onto it. A
linear form on `B` over `B^p` with value `1` at `1`, followed by the inverse of Frobenius, is
the map `μ`. For the cancellation, choose a basis `e` of the span of the `xᵢ` over `B` and write
`xᵢ = ∑ⱼ aᵢⱼ eⱼ`. Then `∑ᵢ bᵢ xᵢ ^ p = ∑ⱼ (∑ᵢ aᵢⱼ ^ p bᵢ) eⱼ ^ p`, and the `eⱼ ^ p` are
linearly independent over `B` by
`Singularity.Algebra.MacLaneCriterion.linearIndependent_pow_of_preservesPIndep`. So each sum
`∑ᵢ aᵢⱼ ^ p bᵢ` is zero, applying `μ` gives `∑ᵢ aᵢⱼ μ(bᵢ) = 0`, and `∑ᵢ μ(bᵢ) xᵢ = 0`. A
separably generated extension keeps independence over the `p`-th powers
(`Singularity.preservesPIndep_of_algebraicIndependent`); the membership is the cancellation
applied to the relation `1 · z ^ p - ∑ bᵢ xᵢ ^ p = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Module Singularity.Algebra.MacLaneCriterion

namespace Singularity

namespace Wound

variable (p : ℕ) [hp : Fact p.Prime]

/-- In characteristic `p` a field `B` has an additive map `μ` with `μ 1 = 1` and
`μ (β ^ p * b) = β * μ b`: the inverse of Frobenius after a linear form over the `p`-th powers
that sends `1` to `1`. -/
theorem exists_pthRoot_addMonoidHom (B : Type*) [Field B] [CharP B p] :
    ∃ μ : B →+ B, μ 1 = 1 ∧ ∀ β b : B, μ (β ^ p * b) = β * μ b := by
  let B₀ : Subfield B := (frobenius B p).fieldRange
  let e : B ≃+* B₀ := (frobenius B p).rangeRestrictFieldEquiv
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual B₀ B, φ 1 ≠ 0 :=
    not_forall.1 (mt (forall_dual_apply_eq_zero_iff B₀ (1 : B)).1 one_ne_zero)
  let ψ : Dual B₀ B := (φ 1)⁻¹ • φ
  have hψ : ψ 1 = 1 := by simp [ψ, hφ]
  refine ⟨e.symm.toAddMonoidHom.comp ψ.toAddMonoidHom, ?_, fun β b => ?_⟩
  · change e.symm (ψ 1) = 1
    rw [hψ, map_one]
  · change e.symm (ψ (β ^ p * b)) = β * e.symm (ψ b)
    have hβ : β ^ p * b = e β • b := by
      rw [Subfield.smul_def, smul_eq_mul, RingHom.rangeRestrictFieldEquiv_apply_coe,
        frobenius_def]
    rw [hβ, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]

/-- Let `L / B` keep linear independence over the `p`-th powers, and let `μ` be additive with
`μ (β ^ p * b) = β * μ b`. A relation `∑ bᵢ xᵢ ^ p = 0` with `bᵢ ∈ B` and `xᵢ ∈ L` gives
`∑ μ(bᵢ) xᵢ = 0`. -/
theorem sum_mul_eq_zero_of_sum_mul_pow_eq_zero {B L : Type*} [Field B] [Field L] [Algebra B L]
    [CharP B p] (hD : PreservesPIndep p B L) {μ : B →+ B}
    (hμ : ∀ β b : B, μ (β ^ p * b) = β * μ b) {ι : Type*} [Fintype ι] (b : ι → B) (x : ι → L)
    (h : ∑ i, algebraMap B L (b i) * x i ^ p = 0) :
    ∑ i, algebraMap B L (μ (b i)) * x i = 0 := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap B L).injective p
  obtain ⟨c, -, hspan, hc⟩ := exists_finset_linearIndependent B (Finset.univ.image x)
  have hx : ∀ i, x i ∈ Submodule.span B (c : Set L) := fun i =>
    hspan ▸ Submodule.subset_span (by simp)
  choose a _ ha using fun i => Submodule.mem_span_finset.1 (hx i)
  have hsum : ∑ t : c, (∑ i, a i t ^ p * b i) • ((t : L) ^ p) = 0 := by
    rw [← h, Finset.sum_coe_sort c fun t => (∑ i, a i t ^ p * b i) • t ^ p]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ha i, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_pow, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
    ring
  have hcoef : ∀ t ∈ c, ∑ i, a i t ^ p * b i = 0 := fun t ht =>
    Fintype.linearIndependent_iff.1 (linearIndependent_pow_of_preservesPIndep hD hc) _ hsum
      ⟨t, ht⟩
  have hμsum : ∀ t, μ (∑ i, a i t ^ p * b i) = ∑ i, a i t * μ (b i) := fun t => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hμ _ _
  calc ∑ i, algebraMap B L (μ (b i)) * x i
      = ∑ t ∈ c, μ (∑ i, a i t ^ p * b i) • t := by
        simp_rw [hμsum, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ha i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        ring
    _ = 0 := Finset.sum_eq_zero fun t ht => by rw [hcoef t ht, map_zero, zero_smul]

/-- Let `y` be algebraically independent over an intermediate field `B` of `L / k`, with `L`
separable over `B(y)`, and let `S` be an intermediate field containing `B`. If
`z ^ p = ∑ bᵢ xᵢ ^ p` with `bᵢ ∈ B` and `xᵢ ∈ S`, then `z ∈ S`. -/
theorem mem_of_pow_eq_sum_mul_pow {k L : Type*} [Field k] [Field L] [Algebra k L] [CharP L p]
    {B : IntermediateField k L} {σ : Type*} {y : σ → L} (hy : AlgebraicIndependent B y)
    [Algebra.IsSeparable (IntermediateField.adjoin B (Set.range y)) L]
    {S : IntermediateField k L} (hBS : B ≤ S) {ι : Type*} [Fintype ι] (b : ι → B) {x : ι → L}
    (hx : ∀ i, x i ∈ S) {z : L} (hz : z ^ p = ∑ i, (b i : L) * x i ^ p) : z ∈ S := by
  have : CharP B p := (algebraMap B L).charP (algebraMap B L).injective p
  obtain ⟨μ, hμ1, hμ⟩ := exists_pthRoot_addMonoidHom p B
  have hD : PreservesPIndep p B L :=
    preservesPIndep_of_algebraicIndependent (X := Set.range y) hy.to_subtype_range
  let b' : Option ι → B := fun o => o.elim 1 fun i => -b i
  let x' : Option ι → L := fun o => o.elim z x
  have h0 := sum_mul_eq_zero_of_sum_mul_pow_eq_zero p hD hμ b' x' (by
    simp [b', x', Fintype.sum_option, hz])
  simp only [b', x', Fintype.sum_option, Option.elim_none, Option.elim_some, hμ1, map_neg,
    IntermediateField.algebraMap_apply] at h0
  push_cast at h0
  simp only [one_mul, neg_mul, Finset.sum_neg_distrib] at h0
  have hz' : z = ∑ i, (μ (b i) : L) * x i := by linear_combination h0
  rw [hz']
  exact S.sum_mem fun i _ => S.mul_mem (hBS (μ (b i)).2) (hx i)

end Wound

end Singularity
