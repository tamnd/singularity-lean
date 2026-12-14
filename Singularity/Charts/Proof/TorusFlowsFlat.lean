/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Known
import Singularity.Charts.Proof.TinyRadius

/-!
# Solutions of C♭ from torus flows, at data that need not be full

Let `D` be a datum in which `K₀` is finitely generated over `k` and has LM, `T` is algebraically independent over `K₀`, `a` is a Gauss tuple of radius `1` over `K = K₀(T)`, every flow is a generic flow over `(K, a)` and a torus flow for some `T_i` over `K₀`, every `T_i` has such a flow, the caps are positive, `A` is an affine model of `K` over which the translations have integral models, and `Ψ ⊆ K^×`. Then `D` has a solution of C♭ (`Charts.Datum.exists_isFlatSolution_of_torusFlows`).

The datum need not be full, `trdeg_k K₀` is not bounded, and `K₀` need only have LM at its own embedding. So this is not Statement C or C♭, whose hypotheses include all of these; it is a tool for data built from a frame, as in item PC.8 of the route change for Statement P (issue #1432).

## The proof

Choose integral models `d_l` of the translations. The datum with no translations and with `Ψ ∪ {d_l}` (`Charts.Datum.dropTranslations`) has a solution of Statement C by Proposition 21.2.1 (`Charts.solution_of_torusFlows`), hence of C♭. Lemma TR in the form with explicit hypotheses (`Charts.Datum.exists_isFlatSolution_of_dropTranslations_of_fields`) gives a solution of C♭ for `D`.

## Main results

* `Charts.Datum.exists_isFlatSolution_of_torusFlows`: a solution of C♭ from torus flows, for a datum that need not be full.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

/-- **Solutions of C♭ from torus flows** (Proposition 21.2.1 with Lemma TR). Let `k` have characteristic `p`, `κ ⊇ k` algebraically closed of transcendence degree over `k` larger than `ℵ₀` and than `#k`, and `G` a class of isometric automorphisms of `Ω` that contains the identity and is closed under composition on the right with isometric automorphisms fixing `k`. Let `D` be a datum in which `K₀` is finitely generated and has LM, `T` is algebraically independent over `K₀`, `N > 0`, `a` is a Gauss tuple of radius `1` over `K`, every `g_t` is a generic flow over `(K, a)` and a torus flow for some `T_i` over `K₀`, every `T_i` has such a flow, the caps are positive, `A` is an affine model of `K` over which the translations have integral models, and `Ψ ⊆ K^×`. Then `D` has a solution of C♭. The datum need not be full, and this is not Statement C or C♭. -/
theorem exists_isFlatSolution_of_torusFlows {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ) (h₁ : Cardinal.mk k < Algebra.trdeg k κ)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) {D : Datum k κ} (hfg : D.K₀.FG) (hlm : HasLM D.K₀)
    (hT : AlgebraicIndependent D.K₀ D.T) (hN : 0 < D.N) (ha : IsGaussTuple D.field D.a fun _ => 1)
    (hflow : ∀ t, IsGenericFlow G D.field D.a (D.g t))
    (htorus : ∀ i, ∃ t, IsTorusFlow D.K₀ D.T i D.a (D.g t))
    (htorus' : ∀ t, ∃ i, IsTorusFlow D.K₀ D.T i D.a (D.g t)) (hcap : ∀ l, 0 < D.cap l)
    (hint : ∀ l, HasIntegralModel D.field D.A (D.α l)) (hA : IsAffineModelIn D.field D.A)
    (hΨ : ∀ ψ ∈ D.Ψ, ψ ∈ D.field ∧ ψ ≠ 0) :
    ∃ S : D.Solution, S.IsFlatSolution G := by
  classical
  choose _ d hd hd0 hdα using fun l => hint l
  have hΨ' : ∀ ψ ∈ (D.dropTranslations (Finset.univ.image d)).Ψ,
      ψ ∈ (D.dropTranslations (Finset.univ.image d)).field ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · exact hΨ ψ hψ
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨x, hx, s, hs, -, he⟩ := hd l
    exact ⟨he ▸ div_mem (hA.2.1 hx) (hA.2.1 hs), hd0 l⟩
  obtain ⟨S₀, hS₀, -, -⟩ := solution_of_torusFlows (D := D.dropTranslations (Finset.univ.image d))
    hGiso hfg hlm hT ha hflow htorus htorus' rfl hA hΨ'
  exact exists_isFlatSolution_of_dropTranslations_of_fields h₀ h₁ hGiso hG hG1 hfg hN ha hcap
    hint hA d hd hd0 hdα S₀ hS₀.isFlatSolution

end Datum

end Singularity.Charts
