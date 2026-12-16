/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GradedPair

/-!
# The semi-invariants of a torus coaction

This file proves part 1 of Lemma 11.1.2 of Volume 10, and the directness of the sum of part 2, from a torus coaction. Let `K` be a field over `k`, `Γ` a lattice, and `K[Γ] = K ⊗_k k[Γ]` the group algebra, with the monomial `χ^ℓ` of weight `ℓ`. Let `α^* : K → L` be a map of `k`-algebras into a ring `L` that contains `K[Γ]` through an injective map `ι` of `k`-algebras. In Definition 11.1.1, `L = Frac(K[Γ])` and `α^*` is the comorphism of the action of the torus `T = Spec k[Γ]` on `X`. An element `f ∈ K` is semi-invariant of weight `ℓ` if `α^*(f) = χ^ℓ f`. The set `K_ℓ` of these is an additive subgroup of `K` (`semiInvariant`).

Part 1 holds because `α^*` is a ring map that fixes `k`: `K_ℓ K_m ⊆ K_{ℓ+m}` (`mul_mem_semiInvariant`), `f⁻¹ ∈ K_{-ℓ}` for `f ∈ K_ℓ` (`inv_mem_semiInvariant`), and `K^T = K_0` is a subfield of `K` containing `k` (`semiInvariantField`). The sum of the `K_ℓ` is direct (`iSupIndep_semiInvariant`): if `Σ_ℓ f_ℓ = 0` with `f_ℓ ∈ K_ℓ`, then `Σ_ℓ χ^ℓ f_ℓ = α^*(Σ_ℓ f_ℓ) = 0` in `K[Γ]`, and the monomials `χ^ℓ` are linearly independent over `K`.

## Main definitions

* `semiInvariant ι α ℓ`: the subgroup `K_ℓ` of the elements of `K` that are semi-invariant of weight `ℓ`.
* `semiInvariantField ι α`: the invariant field `K^T = K_0`.

## Main results

* `mul_mem_semiInvariant`, `inv_mem_semiInvariant`, `one_mem_semiInvariant` and `algebraMap_mem_semiInvariant`: Lemma 11.1.2(1).
* `iSupIndep_semiInvariant`: the sum of the `K_ℓ` is direct (Lemma 11.1.2(2)).
* `isWeightFamily_semiInvariant`: for `Γ = ℤ^r` the `K_ℓ` form a weight family, so the other parts of Lemma 11.1.2 in `Singularity.Frames.GradedPair` apply to them.

## Choices

A link frame records the subgroups `K_ℓ` and not the action, and part 1 and the directness of the sum are fields of the structure (`Singularity.Statements.Frame`). This file proves that these fields hold for the semi-invariants of a coaction. The ring `L` may be any commutative ring with an injective map from `K[Γ]`, not only `Frac(K[Γ])`: the proofs use only that `ι` is injective.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AddMonoidAlgebra

namespace Singularity

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] {Γ : Type*} [AddCommGroup Γ]
  {L : Type*} [CommRing L] [Algebra k L]

section SemiInvariant

variable (ι : AddMonoidAlgebra K Γ →ₐ[k] L) (α : K →ₐ[k] L)

/-- The elements of `K` that are semi-invariant of weight `ℓ` for the coaction `α^*`: the `f` with `α^*(f) = χ^ℓ f`, where `ι` embeds `K[Γ]` into `L` (Definition 11.1.1). -/
def semiInvariant (ℓ : Γ) : AddSubgroup K where
  carrier := {f | α f = ι (single ℓ f)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, AddMonoidAlgebra.single_add, map_add]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [map_zero, AddMonoidAlgebra.single_zero, map_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_neg, ha, AddMonoidAlgebra.single_neg, map_neg]

variable {ι α}

theorem mem_semiInvariant {ℓ : Γ} {f : K} :
    f ∈ semiInvariant ι α ℓ ↔ α f = ι (single ℓ f) :=
  Iff.rfl

/-- **Lemma 11.1.2(1) of Volume 10**: `K_ℓ K_m ⊆ K_{ℓ+m}`, since `α^*` is multiplicative and `χ^ℓ χ^m = χ^{ℓ+m}`. -/
theorem mul_mem_semiInvariant {ℓ m : Γ} {f g : K} (hf : f ∈ semiInvariant ι α ℓ)
    (hg : g ∈ semiInvariant ι α m) : f * g ∈ semiInvariant ι α (ℓ + m) := by
  rw [mem_semiInvariant] at hf hg ⊢
  rw [map_mul, hf, hg, ← map_mul, AddMonoidAlgebra.single_mul_single]

/-- `1 ∈ K_0`. -/
theorem one_mem_semiInvariant : (1 : K) ∈ semiInvariant ι α 0 := by
  rw [mem_semiInvariant, map_one, ← AddMonoidAlgebra.one_def, map_one]

/-- **Lemma 11.1.2(1) of Volume 10**: `k ⊆ K^T`, since `α^*` is a map of `k`-algebras. -/
theorem algebraMap_mem_semiInvariant (c : k) : algebraMap k K c ∈ semiInvariant ι α 0 := by
  rw [mem_semiInvariant, AlgHom.commutes, ← ι.commutes]
  rfl

/-- **Lemma 11.1.2(1) of Volume 10**: `f⁻¹ ∈ K_{-ℓ}` for `f ∈ K_ℓ`. For `f ≠ 0`, both `α^*(f⁻¹)` and `χ^{-ℓ} f⁻¹` are inverses of `α^*(f) = χ^ℓ f`. -/
theorem inv_mem_semiInvariant {ℓ : Γ} {f : K} (hf : f ∈ semiInvariant ι α ℓ) :
    f⁻¹ ∈ semiInvariant ι α (-ℓ) := by
  rcases eq_or_ne f 0 with rfl | h0
  · rw [inv_zero]
    exact zero_mem _
  rw [mem_semiInvariant] at hf ⊢
  refine left_inv_eq_right_inv (a := α f) ?_ ?_
  · rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  · rw [hf, ← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ h0,
      ← AddMonoidAlgebra.one_def, map_one]

variable (ι α) in
/-- **Lemma 11.1.2(1) of Volume 10**: the invariant field `K^T = K_0`, a subfield of `K` containing `k`. -/
def semiInvariantField : IntermediateField k K where
  carrier := semiInvariant ι α 0
  mul_mem' {a b} ha hb := by
    simpa only [add_zero, SetLike.mem_coe] using mul_mem_semiInvariant (ℓ := 0) (m := 0) ha hb
  one_mem' := one_mem_semiInvariant
  add_mem' := add_mem
  zero_mem' := zero_mem _
  algebraMap_mem' := algebraMap_mem_semiInvariant
  inv_mem' a ha := by
    simpa only [neg_zero, SetLike.mem_coe] using inv_mem_semiInvariant (ℓ := 0) ha

theorem mem_semiInvariantField {f : K} :
    f ∈ semiInvariantField ι α ↔ f ∈ semiInvariant ι α 0 :=
  Iff.rfl

/-- **Lemma 11.1.2(2) of Volume 10**: the sum of the `K_ℓ` is direct. If `Σ_ℓ f_ℓ = 0` with `f_ℓ ∈ K_ℓ`, then `Σ_ℓ χ^ℓ f_ℓ = α^*(Σ_ℓ f_ℓ) = 0`, and comparing the coefficients of `χ^ℓ` gives `f_ℓ = 0`. -/
theorem iSupIndep_semiInvariant (hι : Function.Injective ι) :
    iSupIndep (semiInvariant ι α) := by
  classical
  rw [← iSupIndep_map_orderIso_iff (AddSubgroup.toIntSubmodule : AddSubgroup K ≃o _),
    iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  have hα : ∑ ℓ ∈ s, α (v ℓ) = 0 := by
    rw [← map_sum, hsum, map_zero]
  have h : ∑ ℓ ∈ s, single ℓ (v ℓ) = 0 := by
    refine hι ?_
    rw [map_sum, map_zero, ← hα]
    exact Finset.sum_congr rfl fun ℓ hℓ => (mem_semiInvariant.1 (hv ℓ hℓ)).symm
  intro ℓ hℓ
  have h' := congrArg (fun x : AddMonoidAlgebra K Γ => x.coeff ℓ) h
  simpa [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hℓ]
    using h'

end SemiInvariant

/-- For the torus `T = Spec k[ℤ^r]`, the semi-invariants of a coaction form a weight family (Lemma 11.1.2(1)), so parts 2 to 4 of Lemma 11.1.2 in `Singularity.Frames.GradedPair` apply to them. -/
theorem isWeightFamily_semiInvariant {r : ℕ} {ι : AddMonoidAlgebra K (Fin r → ℤ) →ₐ[k] L}
    {α : K →ₐ[k] L} : IsWeightFamily (semiInvariant ι α) where
  mul_mem := mul_mem_semiInvariant
  inv_mem := inv_mem_semiInvariant
  one_mem := one_mem_semiInvariant

end Singularity
