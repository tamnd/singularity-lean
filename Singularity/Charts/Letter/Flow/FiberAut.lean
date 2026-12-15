/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.FiberAction

/-!
# Automorphisms of the parameter field acting on the finite rank support group

Part of block B3.4a of round R1 of Statement C (issue #1435). Fix a class `y₀` of a move system
`S` and write `L₀` for the defining field of `y₀`. Every automorphism of `κ` over `L₀` comes from
the stabilizer of `y₀` (`Words.MoveSystem.exists_stab_smul_eq`), and two stabilizer elements that
act alike on `κ` act alike on the finite rank support group at `y₀`. So the automorphisms of `κ`
over `L₀` act on that group through any lift, and the bound on supports carries over.

* `Words.MoveSystem.finiteRankSupportSubgroup.smul_eq_of_res_eq`: stabilizer elements that agree
  on `κ` act alike on the finite rank support group.
* `Words.MoveSystem.algEquivLift`: a chosen lift of an automorphism over `L₀` to the stabilizer.
* `Words.MoveSystem.instAlgEquivAction`: the action of `κ ≃ₐ[L₀] κ` on the finite rank support
  group; by `Words.MoveSystem.algEquiv_smul_eq_stab_smul` it is the action of any lift.
* `Words.MoveSystem.hasBoundedSupport_algEquiv`: every element has a support of rank at most `n`
  for this action.
* `Words.MoveSystem.not_isRkFinite_univ_sup_adjoin`: `κ` keeps infinite rank over the defining
  field with finitely many parameters adjoined.
* `Words.algEquivRestrictHom`: an automorphism over `E'` is one over `E` when `E ≤ E'`.
  `Words.algEquivActionOfLE`: the action pulled back to `κ ≃ₐ[E'] κ` for `L₀ ≤ E'`, a definition
  to install with `letI`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ]

/-- Restriction of automorphisms along `E ≤ E'`: an automorphism of `κ` over `E'` is one over
`E`. Mathlib's `AlgEquiv.restrictScalarsHom` needs a scalar tower, which two intermediate fields
with `E ≤ E'` do not carry. -/
def algEquivRestrictHom {E E' : IntermediateField F κ} (hle : E ≤ E') :
    (κ ≃ₐ[E'] κ) →* (κ ≃ₐ[E] κ) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => σ.commutes ⟨x, hle x.2⟩
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

@[simp] theorem algEquivRestrictHom_apply {E E' : IntermediateField F κ} (hle : E ≤ E')
    (σ : κ ≃ₐ[E'] κ) (c : κ) : algEquivRestrictHom hle σ c = σ c :=
  rfl

namespace MoveSystem

variable {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ}
  (S : MoveSystem F κ 𝒜 Y Ξ I N n)

/-- Two stabilizer elements that act alike on `κ` act alike on the finite rank support group:
`g⁻¹ * g'` fixes `κ` pointwise, so it commutes with every element of the group, and it fixes
the base point. -/
theorem finiteRankSupportSubgroup.smul_eq_of_res_eq {y₀ : Y} {g g' : S.Stab y₀}
    (hgg : ∀ c : κ, g • c = g' • c) (γ : S.finiteRankSupportSubgroup y₀) : g • γ = g' • γ := by
  obtain ⟨-, Z, -, hZ⟩ := γ.2
  have key := hZ (g⁻¹ * g') (fun t _ => by rw [mul_smul, ← hgg, inv_smul_smul])
    (S.fiberBasePoint y₀)
  rw [smul_fiberBasePoint, mul_smul] at key
  refine finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S ?_
  rw [finiteRankSupportSubgroup.smul_apply_fiberBasePoint,
    finiteRankSupportSubgroup.smul_apply_fiberBasePoint]
  calc g • γ.1 (S.fiberBasePoint y₀) = g • g⁻¹ • g' • γ.1 (S.fiberBasePoint y₀) := by rw [← key]
    _ = g' • γ.1 (S.fiberBasePoint y₀) := smul_inv_smul g _

/-- A lift of an automorphism of `κ` over the defining field of `y₀` to the stabilizer of `y₀`. -/
noncomputable def algEquivLift {y₀ : Y} (σ : κ ≃ₐ[S.defField (S.grade y₀)] κ) : S.Stab y₀ :=
  (S.exists_stab_smul_eq σ).choose

theorem algEquivLift_smul {y₀ : Y} (σ : κ ≃ₐ[S.defField (S.grade y₀)] κ) (c : κ) :
    S.algEquivLift σ • c = σ c :=
  (S.exists_stab_smul_eq σ).choose_spec c

/-- The automorphisms of `κ` over the defining field of `y₀` act on the finite rank support group
at `y₀` through their lifts to the stabilizer. -/
noncomputable instance instAlgEquivAction (y₀ : Y) :
    MulDistribMulAction (κ ≃ₐ[S.defField (S.grade y₀)] κ) (S.finiteRankSupportSubgroup y₀) where
  smul σ γ := S.algEquivLift σ • γ
  one_smul γ := by
    show S.algEquivLift (y₀ := y₀) 1 • γ = γ
    have h := finiteRankSupportSubgroup.smul_eq_of_res_eq S
      (g := S.algEquivLift (y₀ := y₀) 1) (g' := 1)
      (fun c => by simp only [algEquivLift_smul, AlgEquiv.one_apply, one_smul]) γ
    rw [h, one_smul]
  mul_smul σ τ γ := by
    show S.algEquivLift (σ * τ) • γ = S.algEquivLift σ • S.algEquivLift τ • γ
    rw [← mul_smul]
    exact finiteRankSupportSubgroup.smul_eq_of_res_eq S (g := S.algEquivLift (σ * τ))
      (g' := S.algEquivLift σ * S.algEquivLift τ)
      (fun c => by simp only [algEquivLift_smul, mul_smul, AlgEquiv.mul_apply]) γ
  smul_mul σ := MulDistribMulAction.smul_mul (S.algEquivLift σ)
  smul_one σ := MulDistribMulAction.smul_one (S.algEquivLift σ)

/-- An automorphism over the defining field acts as any of its lifts to the stabilizer. -/
theorem algEquiv_smul_eq_stab_smul {y₀ : Y} (σ : κ ≃ₐ[S.defField (S.grade y₀)] κ)
    (g : S.Stab y₀) (hg : ∀ c, g • c = σ c) (γ : S.finiteRankSupportSubgroup y₀) :
    σ • γ = g • γ := by
  show S.algEquivLift σ • γ = g • γ
  exact finiteRankSupportSubgroup.smul_eq_of_res_eq S (g := S.algEquivLift σ) (g' := g)
    (fun c => by rw [algEquivLift_smul, hg]) γ

/-- Every element of the finite rank support group at `y₀` has a support of rank at most `n` for
the action of the automorphisms of `κ` over the defining field of `y₀`. -/
theorem hasBoundedSupport_algEquiv (y₀ : Y) :
    Dimension.HasBoundedSupport (κ ≃ₐ[S.defField (S.grade y₀)] κ)
      (AlgebraicIndependent.matroid (S.defField (S.grade y₀)) κ)
      (S.finiteRankSupportSubgroup y₀) n := by
  intro γ
  obtain ⟨A, hA, hn, hs⟩ := S.hasBoundedSupport_finiteRankSupportSubgroup y₀ γ
  refine ⟨A, hA, hn, fun σ hσ => ?_⟩
  rw [S.algEquiv_smul_eq_stab_smul σ _ (S.algEquivLift_smul σ)]
  exact hs _ fun c hc => by rw [algEquivLift_smul, ← AlgEquiv.smul_def]; exact hσ hc

/-- With finitely many parameters adjoined to the defining field of `y`, `κ` keeps infinite rank:
the join has finite rank over `F`. -/
theorem not_isRkFinite_univ_sup_adjoin (hinf : ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite univ)
    (y : Y) (b : Fin N → κ) :
    ¬ (AlgebraicIndependent.matroid
      (S.defField (S.grade y) ⊔ IntermediateField.adjoin F (range b) : IntermediateField F κ)
        κ).IsRkFinite univ :=
  not_isRkFinite_univ_intermediateField _
    ((((S.defField_fin _).union (Matroid.isRkFinite_of_finite _ (finite_range b))).closure).subset
      (coe_sup_adjoin_subset_closure _ _)) hinf

end MoveSystem

variable {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ}
  {S : MoveSystem F κ 𝒜 Y Ξ I N n}

/-- The action of the automorphisms of `κ` over a field `E'` that contains the defining field of
`y₀`, through restriction to the defining field. It is a definition, to install with `letI`. -/
noncomputable abbrev algEquivActionOfLE {y₀ : Y} {E' : IntermediateField F κ}
    (hle : S.defField (S.grade y₀) ≤ E') :
    MulDistribMulAction (κ ≃ₐ[E'] κ) (S.finiteRankSupportSubgroup y₀) :=
  MulDistribMulAction.compHom _ (algEquivRestrictHom hle)

/-- For the pulled back action, an automorphism over `E'` acts as any of its lifts. -/
theorem algEquivActionOfLE_smul_eq {y₀ : Y} {E' : IntermediateField F κ}
    (hle : S.defField (S.grade y₀) ≤ E') (σ : κ ≃ₐ[E'] κ) (g : S.Stab y₀) (hg : ∀ c, g • c = σ c)
    (γ : S.finiteRankSupportSubgroup y₀) :
    (letI := algEquivActionOfLE hle; σ • γ) = g • γ :=
  S.algEquiv_smul_eq_stab_smul (algEquivRestrictHom hle σ) g
    (fun c => (hg c).trans (algEquivRestrictHom_apply hle σ c).symm) γ

end Singularity.Words
