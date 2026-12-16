/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.IdentityComponent
import Singularity.Charts.Letter.Additive.PiAction

/-!
# The vector group is connected

Statement C, issue #1435 (R1 block B3.3). Let `κ` be algebraically closed of infinite rank over
`L`. The whole vector group `Multiplicative (ι → κ)`, for a finite index type `ι`, is a connected
subgroup for the action of the automorphisms of `κ` over `L`.

The proof shows that every vector with one nonzero coordinate `c` lies in the identity component
of the whole group. Pick `t` outside the closure of `c`; an automorphism `τ` that fixes this
closure and sends `t` to `t + c` moves the vector with coordinate `t` by the vector with coordinate
`c`, so the latter is `τ • g * g⁻¹` for a vector `g`. Every vector is a product of such vectors.

* `exists_algEquiv_apply_eq_add`: the automorphism `τ` above, over the closure of any set.
* `ofAdd_single_mem_identityComponent_top` and `identityComponent_top_pi`: the identity component
  of the whole vector group is everything.
* `isConnectedSubgroup_top_pi`: the vector group is connected.
* `isConnectedSubgroup_range_pi`: the range of a homomorphism out of the vector group that commutes
  with the automorphisms fixing a set of finite rank is connected.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Matroid Dimension

universe u v w w'

section

variable {L : Type u} {κ : Type v} [Field κ] [Field L] [Algebra L κ]

/-- For `c` in the closure of `B` and `t` outside it, some automorphism fixing the closure of `B`
sends `t` to `t + c`. -/
theorem exists_algEquiv_apply_eq_add [IsAlgClosed κ] {B : Set κ} {c t : κ}
    (hc : c ∈ (AlgebraicIndependent.matroid L κ).closure B)
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure B) :
    ∃ τ : κ ≃ₐ[L] κ, τ ∈ fixingSubgroup (κ ≃ₐ[L] κ)
      ((AlgebraicIndependent.matroid L κ).closure B) ∧ τ t = t + c := by
  have mem : ∀ x : κ, x ∈ (AlgebraicIndependent.matroid L κ).closure B ↔
      x ∈ closureField L B := fun x => by
    rw [← coe_closureField, SetLike.mem_coe]
  have htc : t + c ∉ (AlgebraicIndependent.matroid L κ).closure B := fun h =>
    ht ((mem t).2 (by simpa using sub_mem ((mem _).1 h) ((mem c).1 hc)))
  have gen : ∀ x : κ, x ∉ (AlgebraicIndependent.matroid L κ).closure B →
      Words.IsGenericTupleOver L B (fun _ : Unit => x) := fun x hx =>
    Words.isGenericTupleOver_iff.2 ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => by simpa using hx⟩
  obtain ⟨τ, hτ, e⟩ := (gen t ht).exists_algEquiv_map_eq (gen _ htc)
  exact ⟨τ, (mem_fixingSubgroup_iff _).2 hτ, e ()⟩

variable {ι : Type w} [DecidableEq ι]

/-- A vector with a single nonzero coordinate lies in the identity component of the whole vector
group. -/
theorem ofAdd_single_mem_identityComponent_top [IsAlgClosed κ]
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (i : ι) (c : κ) :
    Multiplicative.ofAdd (Pi.single i c : ι → κ) ∈
      identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
        (⊤ : Subgroup (Multiplicative (ι → κ))) := by
  have hfin : (AlgebraicIndependent.matroid L κ).IsRkFinite {c} :=
    (AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_singleton c)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ (AlgebraicIndependent.matroid L κ).closure {c} := by
    by_contra h
    exact hinf (hfin.closure.subset fun x _ => not_not.1 fun hx => h ⟨x, hx⟩)
  have hc : c ∈ (AlgebraicIndependent.matroid L κ).closure {c} :=
    (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _) rfl
  obtain ⟨τ, hτ, e⟩ := exists_algEquiv_apply_eq_add hc ht
  have key := smul_mul_inv_mem_identityComponent (isFinFlat_closure hfin)
    (K := (⊤ : Subgroup (Multiplicative (ι → κ)))) (fun _ _ _ _ => Subgroup.mem_top _)
    (Subgroup.mem_top (Multiplicative.ofAdd (Pi.single i t : ι → κ))) hτ
  convert key using 1
  refine multiplicativePi_ext fun j => ?_
  obtain rfl | hj := eq_or_ne j i
  · simp [e]
  · simp [hj]

variable [Fintype ι] [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
include hinf

/-- The identity component of the whole vector group is the whole group. -/
theorem identityComponent_top_pi :
    identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (⊤ : Subgroup (Multiplicative (ι → κ))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hz : Multiplicative.ofAdd (∑ i, Pi.single i (Multiplicative.toAdd z i)) = z := by
    rw [Finset.univ_sum_single]
    rfl
  rw [← hz, ofAdd_sum]
  exact prod_mem fun i _ => ofAdd_single_mem_identityComponent_top hinf i _

/-- The vector group is connected. -/
theorem isConnectedSubgroup_top_pi : IsConnectedSubgroup (κ ≃ₐ[L] κ)
    (AlgebraicIndependent.matroid L κ) (⊤ : Subgroup (Multiplicative (ι → κ))) := by
  have h := isConnectedSubgroup_identityComponent (isHomogeneousAction_algebraicMatroid hinf)
    hasBoundedSupport_pi (⊤ : Subgroup (Multiplicative (ι → κ)))
  rwa [identityComponent_top_pi hinf] at h

/-- The range of a homomorphism out of the vector group that commutes with the automorphisms fixing
a set `S` of finite rank is connected. -/
theorem isConnectedSubgroup_range_pi {S : Set κ}
    (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S) {G : Type w'} [Group G]
    [MulDistribMulAction (κ ≃ₐ[L] κ) G] (f : Multiplicative (ι → κ) →* G)
    (hf : ∀ σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) S, ∀ x, f (σ • x) = σ • f x) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) f.range := by
  rw [f.range_eq_map]
  exact isConnectedSubgroup_map (isHomogeneousAction_algebraicMatroid hinf) hasBoundedSupport_pi
    (isConnectedSubgroup_top_pi hinf) hS f hf

end

end Singularity.Charts.Letter
