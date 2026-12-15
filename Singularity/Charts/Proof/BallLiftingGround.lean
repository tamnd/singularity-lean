/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallLifting

/-!
# Ball lifting for flows that fix the ground field

This file is part of item SC14 of the proof of Statement C (Volume 10, Section 21.3, #1435). In the descent, a conclusion `S` of a configuration `Y` has variables that are Gauss over `K(a)`, and the next step needs them Gauss over a larger subfield `M` of countable transcendence degree. Ball lifting gives an isometric automorphism `j` of `Ω` that fixes `K(a)^h` and makes `j(u)` Gauss over `M`, and the transport carries `S` along `j` to the conclusion `j S` of `Y`. For the transport to keep the class of flows, that class has to be stable under `g ↦ j g j⁻¹`. This file checks it for the flows that fix the ground field and puts the steps together.

## Main results

* `Charts.groundFixingFlows_conj`: the class `Charts.groundFixingFlows` is stable under conjugation by an isometric automorphism that fixes `k`.
* `Charts.Configuration.Conclusion.IsConclusion.exists_lift`: in the model, over a field of characteristic `p`, a conclusion of a configuration for the flows that fix `k` can be replaced by one whose variables are Gauss over any `M ⊇ K(a)` of transcendence degree at most `ℵ₀`.

## The proof

For the conjugate `j g j⁻¹`, the absolute value is kept by each of the three maps, and an element of `k` is fixed by `j⁻¹`, then by `g`, then by `j`. For the lift, `Charts.isLarge_model` makes the model large, so ball lifting (`Charts.exists_isometric_gaussLift`) applies to the variables of `S`, with `K(a) ≤ M`. The automorphism `j` it gives fixes `K(a)^h`, hence `K` and the image of `k` in `K`, so `j` fixes the ground field. The transport `Charts.Configuration.Conclusion.IsConclusion.map` then makes `j S` a conclusion of `Y`, and its variables are `j(u)`, with the radii of `S`, which are Gauss over `M`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The class `Charts.groundFixingFlows` is stable under `g ↦ j g j⁻¹` for an isometric automorphism `j` of `Ω` that fixes `k`. -/
theorem groundFixingFlows_conj {j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hj : IsIsometric j) (hk : FixesGround k j) (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hg : groundFixingFlows k κ g) :
    groundFixingFlows k κ (j.symm.trans (g.trans j)) := by
  obtain ⟨hgi, hgk⟩ := hg
  have hk' : FixesGround k j.symm := fun c => (RingEquiv.symm_apply_eq j).2 (hk c).symm
  show IsIsometric _ ∧ FixesGround k _
  refine ⟨fun f => ?_, fun c => ?_⟩
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hj, hgi, hj.symm]
  · rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hk' c, hgk c, hk c]

namespace Configuration.Conclusion

/-- **Ball lifting of a conclusion** (#1435, item SC14). Let `k` have characteristic `p` and `κ ⊇ k` be algebraically closed with transcendence degree over `k` larger than `ℵ₀` and than `#k`. Let `S` be a conclusion of a configuration `Y` for the flows that fix `k`, and `M ⊇ K(a)` a subfield of `Ω` with `trdeg_k M ≤ ℵ₀`. Then `Y` has a conclusion `S₁` whose variables are Gauss over `M` with the radii of `S₁`. -/
theorem IsConclusion.exists_lift {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    {n : ℕ} {Y : Configuration k κ} (hY : Y.IsConfiguration (groundFixingFlows k κ) n)
    (S : Y.Conclusion) (hS : S.IsConclusion (groundFixingFlows k κ))
    (M : IntermediateField k (HahnSeries ℝ κ)) (hYM : adjoinTuple Y.field Y.a ≤ M)
    (hM : Algebra.trdeg k M ≤ Cardinal.aleph0) :
    ∃ S₁ : Y.Conclusion, S₁.IsConclusion (groundFixingFlows k κ) ∧ IsGaussTuple M S₁.u S₁.c := by
  obtain ⟨j, hj, hfix, hgauss⟩ :=
    exists_isometric_gaussLift (isLarge_model (p := p) h0 h1) hYM hM hS.radius_pos hS.gauss
  have hK : ∀ x ∈ Y.field, j x = x := apply_eq_of_mem_field hfix
  have hjk : FixesGround k j := fun c => hK _ (Y.field.algebraMap_mem c)
  exact ⟨S.map j hK, hS.map hY hj hfix fun g hg => groundFixingFlows_conj hj hjk g hg, hgauss⟩

end Configuration.Conclusion

end Singularity.Charts
