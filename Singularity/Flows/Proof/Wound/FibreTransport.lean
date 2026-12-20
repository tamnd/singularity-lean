/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.RadicialFibre

/-!
# Moving a universal fibre between separating bases and fields

This file is part of item R-W of the plan for Statement F (issue #1434). It collects the
bookkeeping for extending a universal fibre from a subfield `N` of `K` to `K`, one `p`-th root at a
time.

## Main results

* `Singularity.Model.IsUniversalFibre.of_isSeparable`: a universal fibre for one separating
  family `y` is universal for every family `y'` such that `K` is separable over `B(y')`.
* `Singularity.Model.IsUniversalFibre.comp_algEquiv`: a universal fibre moves along an isomorphism
  `K ≃ K'` of `k`-algebras, together with its base field, its constant term and its family.
* `Singularity.Model.map_inclusion_comap_val`: the trace of `B` on `N`, pushed into `N' ⊇ N`, is
  the trace of `B` on `N'`, when `B ≤ N`.
* `Singularity.Model.map_topEquiv_comap_val`: the trace of `B` on `⊤`, carried to `K`, is `B`.
* `Singularity.Model.fieldRange_inclusion_sup_adjoin`: inside `N ⊔ k⟮z⟯`, the image of `N` and `z`
  generate everything.

## Proof

For a fibre `Ψ` and a vector `v`, the map `h ↦ ∑_b v_b ∂_b Ψ(h)`, with `∂_b` the coefficient of
`X_b`, is a derivation along the constant term of `Ψ`, and it vanishes on `B` since `Ψ` is constant
there. If the linear part of `Ψ` on `y'` is singular, pick `v ≠ 0` in its kernel. The derivation
then vanishes on `B` and on `y'`, hence on all of `K` by separability, and so `v` is in the kernel
of the linear part on `y`, which is invertible. The transport along `e : K ≃ K'` reads every field
of the structure at `e⁻¹ h`. A contractive fibre of `K'` restricts along `e` to one of `K`, and the
factorization of the restriction is the one we need.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal IntermediateField

universe u

namespace Singularity

namespace Model

variable {k K K' P : Type u} [Field k] [Field K] [Field K'] [Field P] [Algebra k K] [Algebra k K']
  [Algebra k P] {w : Valuation P ℝ≥0} {m : ℕ}

/-- A universal fibre over `B` for the family `y` is a universal fibre for every family `y'` such
that `K` is separable over `B(y')`: the linear part is invertible on one separating family
exactly when it is invertible on every other. -/
theorem IsUniversalFibre.of_isSeparable {B : IntermediateField k K} {η : K →ₐ[k] P}
    {y y' : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsUniversalFibre w B η y Ψ) (hsep : Algebra.IsSeparable (adjoin B (Set.range y')) K) :
    IsUniversalFibre w B η y' Ψ where
  isContractiveFibre := hΨ.isContractiveFibre
  factor := hΨ.factor
  det_ne_zero := by
    classical
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h0d : IsDerivationAlong (RingHom.comp constantCoeff (Ψ : K →+* MvPowerSeries (Fin m) P))
        ⊤ fun _ => (0 : P) :=
      ⟨fun _ _ _ _ => (add_zero 0).symm, fun _ _ _ _ => by simp⟩
    have hd : IsDerivationAlong (RingHom.comp constantCoeff (Ψ : K →+* MvPowerSeries (Fin m) P))
        ⊤ fun x => 0 - ∑ b ∈ Finset.univ, v b * coeff (Finsupp.single b 1) (Ψ x) :=
      h0d.sub_sum_mul Finset.univ
        (fun b _ => Polydisc.isDerivationAlong_coeff_single (Ψ : K →+* MvPowerSeries (Fin m) P) b) v
    have hy' : ∀ a, 0 - ∑ b ∈ Finset.univ, v b * coeff (Finsupp.single b 1) (Ψ (y' a)) = 0 :=
      fun a => by
        have h := congrFun hMv a
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
        rw [zero_sub, neg_eq_zero, ← h]
        exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hB : ∀ c ∈ B, 0 - ∑ b ∈ Finset.univ, v b * coeff (Finsupp.single b 1) (Ψ c) = 0 :=
      fun c hc => by simp [hΨ.isContractiveFibre.eq_C c hc, coeff_C]
    refine hΨ.det_ne_zero (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, funext fun a => ?_⟩)
    have h := hd.eq_zero_of_isSeparable_adjoin hsep (fun _ _ => Subfield.mem_top _)
      (fun _ => Subfield.mem_top _) hB hy' (Subfield.mem_top (y a))
    simp only [zero_sub, neg_eq_zero] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- A universal fibre moves along an isomorphism `e : K ≃ K'` of `k`-algebras: `Ψ ∘ e⁻¹` is a
universal fibre of `K'` over `e(B)` for `η ∘ e⁻¹` and the family `e ∘ y`. -/
theorem IsUniversalFibre.comp_algEquiv (e : K ≃ₐ[k] K') {B : IntermediateField k K}
    {η : K →ₐ[k] P} {y : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsUniversalFibre w B η y Ψ) :
    IsUniversalFibre w (B.map (e : K →ₐ[k] K')) (η.comp (e.symm : K' →ₐ[k] K))
      (fun l => e (y l)) (Ψ.comp (e.symm : K' →ₐ[k] K)) where
  isContractiveFibre :=
    { constantCoeff_eq := fun h => hΨ.isContractiveFibre.constantCoeff_eq (e.symm h)
      valuation_coeff_le := fun h => hΨ.isContractiveFibre.valuation_coeff_le (e.symm h)
      eq_C := fun h hh => by
        obtain ⟨b, hb, rfl⟩ := (mem_map B).1 hh
        simpa using hΨ.isContractiveFibre.eq_C b hb }
  det_ne_zero := by simpa using hΨ.det_ne_zero
  factor Q _ _ w' i hi m' Ψ' hΨ' := by
    have heq : (i.comp (η.comp (e.symm : K' →ₐ[k] K))).comp (e : K →ₐ[k] K') = i.comp η :=
      AlgHom.ext fun x => by simp
    have hres : IsContractiveFibre w' B (i.comp η) (Ψ'.comp (e : K →ₐ[k] K')) := by
      rw [← heq]
      exact hΨ'.comp_map
    obtain ⟨τ, hτ, hfac⟩ := hΨ.factor Q w' i hi m' _ hres
    refine ⟨τ, hτ, fun h => ?_⟩
    simpa using hfac (e.symm h)

/-- Let `B ≤ N ≤ N'`. The trace of `B` on `N`, pushed into `N'` by the inclusion, is the trace of
`B` on `N'`. -/
theorem map_inclusion_comap_val {B N N' : IntermediateField k K} (hBN : B ≤ N) (hNN' : N ≤ N') :
    (B.comap N.val).map (inclusion hNN') = B.comap N'.val := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hx
    exact ha
  · intro hx
    have hx' : (x : K) ∈ B := hx
    exact (mem_map _).2 ⟨⟨x, hBN hx'⟩, hx', rfl⟩

/-- The trace of `B` on `⊤`, carried to `K` by the isomorphism `⊤ ≃ K`, is `B`. -/
theorem map_topEquiv_comap_val (B : IntermediateField k K) :
    (B.comap (⊤ : IntermediateField k K).val).map
      ((topEquiv : (⊤ : IntermediateField k K) ≃ₐ[k] K) : (⊤ : IntermediateField k K) →ₐ[k] K) =
      B := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hx
    exact ha
  · intro hx
    exact (mem_map _).2 ⟨⟨x, mem_top⟩, hx, rfl⟩

/-- Inside `N ⊔ k⟮z⟯`, the image of `N` under the inclusion and the element `z` generate the
whole field. -/
theorem fieldRange_inclusion_sup_adjoin (N : IntermediateField k K) (z : K) :
    (inclusion (le_sup_left : N ≤ N ⊔ k⟮z⟯)).fieldRange ⊔
      k⟮(⟨z, le_sup_right (a := N) (mem_adjoin_simple_self k z)⟩ : ↥(N ⊔ k⟮z⟯))⟯ = ⊤ := by
  set S := (inclusion (le_sup_left : N ≤ N ⊔ k⟮z⟯)).fieldRange ⊔
      k⟮(⟨z, le_sup_right (a := N) (mem_adjoin_simple_self k z)⟩ : ↥(N ⊔ k⟮z⟯))⟯
  have hle : N ⊔ k⟮z⟯ ≤ S.map (N ⊔ k⟮z⟯).val := by
    refine sup_le (fun a ha => ?_) ?_
    · exact (mem_map _).2 ⟨⟨a, le_sup_left (a := N) ha⟩,
        le_sup_left (a := (inclusion (le_sup_left : N ≤ N ⊔ k⟮z⟯)).fieldRange)
          (AlgHom.mem_fieldRange.2 ⟨⟨a, ha⟩, rfl⟩), rfl⟩
    · rw [adjoin_simple_le_iff]
      exact (mem_map _).2 ⟨_, le_sup_right (b := k⟮(⟨z, le_sup_right (a := N)
        (mem_adjoin_simple_self k z)⟩ : ↥(N ⊔ k⟮z⟯))⟯) (mem_adjoin_simple_self k _), rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, hax⟩ := (mem_map _).1 (hle x.2)
  rw [← (Subtype.ext hax : a = x)]
  exact ha

end Model

end Singularity
