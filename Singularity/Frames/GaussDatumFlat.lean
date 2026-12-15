/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussDatum
import Singularity.Charts.ModelLarge
import Singularity.Charts.Proof.TorusFlowsFlat
import Singularity.Monomialization.Abhyankar.Inequality

/-!
# A solution of C♭ at the datum of a torus Gauss point

Item PC.8a of the route change for Statement P (issue #1432), part 7. Let `A` be a link frame with function field `K` over `k`, `w` a valuative point of the link and `σ : K → Ω` an isometric `k`-embedding for `|·|_w`. The datum at `σ` (`LinkFrame.gaussDatum`) has `K₀ = σ(K^T)` and `T_i = σ(t_i)`. Here we show it meets the hypotheses of the solution theorem for torus flows (`Charts.Datum.exists_isFlatSolution_of_torusFlows`), when `K₀` has LM and `T` is a Gauss tuple over `K₀`, and so it has a solution of C♭.

* `K₀` is finitely generated over `k` (`LinkFrame.fg_gaussBase`), from `fg_invariantSubfield`.
* There is a Gauss tuple of radius `1` over `σ(K)`, since `trdeg_k σ(K)` is finite (Theorem 5.2.6).
* Every `T_i` has a generic flow that is a torus flow for `T_i` over `K₀` (Lemma 21.1.7(c)).
* The model and the integral models of the moved chain flows come from the local ring at the centre of `w` (`LinkFrame.exists_hasIntegralModel_transportFlowAlgHom`), moved along `K₀(T) = σ(K)` (`LinkFrame.hasIntegralModel_equivOfEq`).
* The caps `min(Λ_l, e^(-1))` are positive.

The datum need not be full: `K₀` need only have LM, and no bound on `trdeg_k K₀` is used.

## Main results

* `LinkFrame.exists_isFlatSolution_gaussDatum`: the datum at `σ` has a solution of C♭.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry PowerSeries NNReal

namespace Singularity

open Charts

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

attribute [local instance] LinkFrame.algebraFunctionField

variable {κ : Type u} [Field κ] [Algebra k κ]

/-- Integral models move along an equality `L = L'` of subfields: if `α` on `L'` has an integral model over `B`, so does `α` read on `L`. -/
theorem hasIntegralModel_equivOfEq {L L' : IntermediateField k (HahnSeries ℝ κ)} (h : L = L')
    {B : Subalgebra k (HahnSeries ℝ κ)} {α : L' →ₐ[k] PowerSeries L'}
    (hα : HasIntegralModel L' B α) :
    HasIntegralModel L B ((mapAlgHom ((IntermediateField.equivOfEq h).symm : L' →ₐ[k] L)).comp
      (α.comp (IntermediateField.equivOfEq h : L →ₐ[k] L'))) := by
  subst h
  convert hα using 1
  exact AlgHom.ext fun x => PowerSeries.ext fun n => rfl

variable (σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ)

/-- The base field `K₀ = σ(K^T)` of the datum at `σ` is finitely generated over `k`. -/
theorem fg_gaussBase : (A.gaussBase σ).FG := by
  classical
  obtain ⟨S, hS⟩ := A.fg_invariantSubfield
  refine ⟨S.image σ, ?_⟩
  rw [gaussBase, ← hS, Finset.coe_image, IntermediateField.adjoin_map]

/-- The caps `min(Λ_l, e^(-1))` of the datum at `σ` are positive. -/
theorem gaussDatum_cap_pos (hA : A.FlowsFixBase) (x : A.X)
    (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (Ψ : Finset (HahnSeries ℝ κ))
    (l : Fin A.chainLength) : 0 < (A.gaussDatum σ hA x G Ψ).cap l :=
  lt_min (Real.toNNReal_pos.2 (A.radius_pos l)) (Real.toNNReal_pos.2 (Real.exp_pos _))

/-- **The model of the datum at `σ`.** If `σ` is isometric for a valuative point `w` and every flow of the chain read at the centre of `w` is integral there after scaling by the boundary, then the model of the datum at the centre is an affine model of `σ(K)` over which every translation has an integral model. -/
theorem gaussModel_spec_of_isometric (hA : A.FlowsFixBase) (w : A.Link) (hw : w.IsValuative)
    (hσ : ∀ a, absVal (σ a) = w.functionFieldValuation hw a)
    (hint : ∀ l, ∃ N, A.IsScaledIntegralAt (A.chainAt w.centre l) N w.centre) :
    IsAffineModelIn (adjoinTuple (A.gaussBase σ) (A.gaussCoord σ)) (A.gaussModel σ hA w.centre) ∧
      ∀ l, HasIntegralModel (adjoinTuple (A.gaussBase σ) (A.gaussCoord σ))
        (A.gaussModel σ hA w.centre) (A.gaussTranslation σ hA w.centre l) := by
  obtain ⟨B, hB, hBint⟩ := A.exists_hasIntegralModel_transportFlowAlgHom hA w hw σ hσ
  refine A.gaussModel_spec σ hA w.centre ⟨B, A.adjoinTuple_gaussBase σ ▸ hB, fun l => ?_⟩
  obtain ⟨N, hN⟩ := hint l
  exact hasIntegralModel_equivOfEq (A.adjoinTuple_gaussBase σ) (hBint l N hN)

/-- **A solution of C♭ at the datum of a torus Gauss point.** Let `k` have characteristic `p`, `κ ⊇ k` algebraically closed of transcendence degree over `k` larger than `ℵ₀` and than `#k`, and `G` a class of isometric automorphisms of `Ω` that contains the identity and is closed under composition on the right with isometric automorphisms fixing `k`. Let `w` be a valuative point of the link, `σ : K → Ω` an isometric `k`-embedding for `|·|_w`, and assume every flow of the chain read at the centre of `w` is integral there after scaling by the boundary. If `K₀ = σ(K^T)` has LM and `T = σ(t)` is a Gauss tuple of positive radii over `K₀`, then for every finite `Ψ ⊆ σ(K)^×` the datum at `σ` and the centre has a solution of C♭. The datum need not be full. -/
theorem exists_isFlatSolution_gaussDatum {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ) (h₁ : Cardinal.mk k < Algebra.trdeg k κ)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hA : A.FlowsFixBase) (w : A.Link) (hw : w.IsValuative)
    (hσ : ∀ a, absVal (σ a) = w.functionFieldValuation hw a)
    (hint : ∀ l, ∃ N, A.IsScaledIntegralAt (A.chainAt w.centre l) N w.centre)
    (hlm : HasLM (A.gaussBase σ))
    {c : Fin A.j → ℝ≥0} (hc : ∀ i, 0 < c i) (hT : IsGaussTuple (A.gaussBase σ) (A.gaussCoord σ) c)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ ψ ∈ Ψ, ψ ∈ σ.fieldRange ∧ ψ ≠ 0) :
    ∃ S : (A.gaussDatum σ hA w.centre G Ψ).Solution, S.IsFlatSolution G := by
  have hfg := A.fg_gaussBase σ
  have hK₀ : Algebra.trdeg k (A.gaussBase σ) ≤ Cardinal.aleph0 :=
    (Monomialization.trdeg_lt_aleph0_of_fg hfg).le
  have hK : Algebra.trdeg k (adjoinTuple (A.gaussBase σ) (A.gaussCoord σ)) ≤ Cardinal.aleph0 :=
    trdeg_adjoinTuple_le_aleph0 hK₀ _
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h₀ h₁ hK (N := A.j + 1) (fun _ => 1) fun _ => one_pos
  have ha := A.isGaussTuple_gaussTuple σ ⟨_, hω⟩
  have hflow : ∀ i, IsGenericFlow G (adjoinTuple (A.gaussBase σ) (A.gaussCoord σ))
      (A.gaussTuple σ) (A.gaussFlow σ G i) ∧
      IsTorusFlow (A.gaussBase σ) (A.gaussCoord σ) i (A.gaussTuple σ) (A.gaussFlow σ G i) :=
    fun i => A.gaussFlow_spec σ G i <| by
      obtain ⟨g, hg, hgT, -⟩ := exists_isTorusFlow_of_isGaussTuple_model h₀ h₁ hK₀ hGiso hG hG1
        hc hT ha i 0
      exact ⟨g, hg, hgT⟩
  obtain ⟨hB, hBint⟩ := A.gaussModel_spec_of_isometric σ hA w hw hσ hint
  exact Datum.exists_isFlatSolution_of_torusFlows (D := A.gaussDatum σ hA w.centre G Ψ) h₀ h₁
    hGiso hG hG1
    hfg hlm (hT.algebraicIndependent hc) (Nat.succ_pos _) ha (fun i => (hflow i).1)
    (fun i => ⟨i, (hflow i).2⟩) (fun i => ⟨i, (hflow i).2⟩)
    (A.gaussDatum_cap_pos σ hA w.centre G Ψ) hBint hB
    fun ψ hψ => A.gaussDatum_field σ hA w.centre G Ψ ▸ hΨ ψ hψ

end LinkFrame

end Singularity
