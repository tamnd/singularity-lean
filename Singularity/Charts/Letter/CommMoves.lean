/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Lipschitz.Action
import Singularity.Charts.Letter.PushClauses
import Singularity.Charts.Proof.BoundaryLaw

/-!
# Commuting with the moves by every tuple

The clause `Letter.CommutesWithMovesUpToNear Φ Θ` asks that the moves of `Φ` by the tuple `a`
itself commute with the Henselian point action `Θ` up to nearness. Every Henselian point action
commutes with the isometric `k`-automorphisms of `Ω`
(`Letter.HenselianPointAction.isAutEquivariant`), and this upgrades the clause to the moves by
every tuple `a'`.

The witness `j` of a move of `P` by `a'` agrees with `P` on `K`, so it fixes `k` and lies in the
isometric `k`-automorphisms. Its inverse `σ` carries the point `P` to the inclusion of `K`, the
tuple `a'` to `a`, and both moves to moves by `a` (`Charts.Moves.map`). Equivariance moves `σ`
through the action, the clause applies at the inclusion of `K` and the tuple `σ ∘ s`, and `σ` is
removed again since `j` keeps nearness.

## Main results

* `Letter.CommutesWithMovesUpToNear.all`: the clause for `a` gives the clause for every `a'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- **Commuting with all moves.** If the moves of `Φ` by `a` commute with `Θ` up to nearness, so
do the moves of `Φ` by every tuple `a'`. -/
theorem CommutesWithMovesUpToNear.all {Φ : Bridge.IsometricFamily K a}
    {Θ : HenselianPointAction K e} (h : CommutesWithMovesUpToNear Φ Θ) :
    CommutesWithAllMovesUpToNear Φ Θ := by
  intro P s hP hs b a' Q₁ Q₂ h₁ h₂
  obtain ⟨j, hj, hjP, hja, hQ₁⟩ := id h₁
  beta_reduce at hjP hQ₁
  have hσ : IsIsometric j.symm := fun x => by rw [← hj (j.symm x), RingEquiv.apply_symm_apply]
  have hk : ∀ c : k, j.symm (algebraMap k Ω c) = algebraMap k Ω c := fun c => by
    rw [RingEquiv.symm_apply_eq, hjP _ (algebraMap_mem K c), ofAmbient_of_mem (algebraMap_mem K c)]
    exact (P.commutes c).symm.trans (congrArg P (Subtype.ext rfl))
  let σ : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv hk
  have hσm : σ ∈ isometricAut k κ := mem_isometricAut.2 hσ
  have hσP : (σ : Ω →ₐ[k] Ω).comp P = K.val := AlgHom.ext fun x => by
    show j.symm (P x) = x
    rw [RingEquiv.symm_apply_eq, hjP _ x.2, ofAmbient_coe]
  have hσa : ⇑j.symm ∘ a' = a := funext fun i => by
    rw [Function.comp_apply, ← hja i, RingEquiv.symm_apply_apply]
  have hflow : IsIsometric (Φ.flow b) := by
    cases b
    · intro x
      rw [← Φ.isIsometric ((Φ.flow false) x)]
      exact congrArg absVal (Φ.g.apply_symm_apply x)
    · exact Φ.isIsometric
  have hQ₁pt : IsPt Q₁ := fun x => by
    have hx := hQ₁ x x.2
    rw [ofAmbient_coe] at hx
    show absVal (Q₁ x) = _
    rw [hx, hj, hflow]
  have m₁ : Φ.Moves b a K.val ((σ : Ω →ₐ[k] Ω).comp Q₁) := by
    have hm := Charts.Moves.map hσ h₁
    have e₁ : (⇑j.symm ∘ fun x => P (ofAmbient K x)) = fun x => K.val (ofAmbient K x) :=
      funext fun x => DFunLike.congr_fun hσP (ofAmbient K x)
    rw [hσa, e₁] at hm
    exact hm
  have hΘ := Θ.isAutEquivariant σ hσm P s hP hs
  rw [hσP] at hΘ
  have m₂ : Φ.Moves b a (Θ.act K.val fun i => σ (s i)) ((σ : Ω →ₐ[k] Ω).comp Q₂) := by
    rw [hΘ]
    have hm := Charts.Moves.map hσ h₂
    rw [hσa] at hm
    exact hm
  have hn := h K.val (fun i => σ (s i)) (fun _ => rfl) (fun i => (hσ (s i)).trans_le (hs i)) b _
    _ m₁ m₂
  rw [Θ.isAutEquivariant σ hσm Q₁ s hQ₁pt hs] at hn
  have e : ∀ R : K →ₐ[k] Ω, (R : K →+* Ω) = j.toRingHom.comp ((σ : Ω →ₐ[k] Ω).comp R : K →+* Ω) :=
    fun R => RingHom.ext fun x => (j.apply_symm_apply (R x)).symm
  have hn' := hn.comp hj
  rwa [← e, ← e] at hn'

end Singularity.Charts.Letter
