/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparablyGenerated
import Singularity.Monomialization.Chart.Trivial

/-!
# Known cases of local monomialization

Section 20.4 of Volume 10 of the handbook. For now this file has Propositions 20.4.2 and 20.4.3.

Proposition 20.4.2: over a perfect `k`, a subfield finitely generated over `k` with the trivial absolute value has LM (`Charts.hasLM_of_trivial`). It has a separating transcendence basis over `k`, and Proposition 13.1.9 (`Monomialization.hasLM_of_isTranscendenceBasis`) gives the charts.

Proposition 20.4.3: the image `Q(K₀)` of a field `K₀ ⊆ Ω` under a `k`-embedding `Q : K₀ → Ω` keeps what hypothesis (H1) of Statement C asks of `K₀`. It is finitely generated over `k` if `K₀` is (`Charts.fg_fieldRange`), it has the same transcendence degree (`Charts.trdeg_fieldRange`), and it has LM at all embeddings if `K₀` has (`Charts.HasLMAtAllEmbeddings.image`). An embedding `Q'` of `Q(K₀)` composed with `Q` is an embedding of `K₀` with the same image, isometric or not. Nothing in Proposition 20.4.3 asks that `k` is perfect.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- Proposition 20.4.2 of Volume 10: over a perfect `k`, a subfield `L` finitely generated over `k` with the trivial absolute value has LM. It has a separating transcendence basis `w` over `k`, and for every affine model `A` the chart `(R_A; ; ; w)` of Proposition 13.1.9 is a monomial chart with monomial denominators over `A` in which every non-zero element of `L` is an adapted monomial. -/
theorem hasLM_of_trivial [PerfectField k] (hL : L.FG)
    (htriv : ∀ f ∈ L, f ≠ 0 → absVal f = 1) : HasLM L := by
  have := IntermediateField.essFiniteType_iff.2 hL
  obtain ⟨t, ht, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  have hrange : Set.range (Subtype.val ∘ t.equivFin.symm) = (t : Set L) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (t.equivFin.symm i).2
    · intro hx
      exact ⟨t.equivFin ⟨x, hx⟩, by simp⟩
  exact Monomialization.hasLM_of_isTranscendenceBasis htriv (ht.comp_equiv t.equivFin.symm)
    (by rwa [hrange])

/-- Proposition 20.4.3 of Volume 10, finite generation: the image of a subfield finitely generated over `k` under a `k`-embedding is finitely generated over `k`. -/
theorem fg_fieldRange (hL : L.FG) (Q : L →ₐ[k] HahnSeries ℝ κ) : Q.fieldRange.FG := by
  have := IntermediateField.essFiniteType_iff.2 hL
  exact IntermediateField.essFiniteType_iff.1
    (.of_surjective (AlgEquiv.ofInjectiveField Q).toAlgHom (AlgEquiv.ofInjectiveField Q).surjective)

/-- Proposition 20.4.3 of Volume 10, transcendence degree: a `k`-embedding keeps the transcendence degree over `k`. -/
theorem trdeg_fieldRange (Q : L →ₐ[k] HahnSeries ℝ κ) :
    Algebra.trdeg k Q.fieldRange = Algebra.trdeg k L :=
  (AlgEquiv.ofInjectiveField Q).trdeg_eq.symm

/-- Proposition 20.4.3 of Volume 10: if `L` has LM at all embeddings, so has its image under every `k`-embedding `Q`. For a `k`-embedding `Q'` of `Q(L)`, the embedding `Q' ∘ Q` of `L` has the image `Q'(Q(L))`, which has LM by the hypothesis on `L`. -/
theorem HasLMAtAllEmbeddings.image (h : HasLMAtAllEmbeddings L) (Q : L →ₐ[k] HahnSeries ℝ κ) :
    HasLMAtAllEmbeddings Q.fieldRange := by
  intro Q'
  let f : L →ₐ[k] Q.fieldRange :=
    Q.codRestrict Q.fieldRange.toSubalgebra fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
  have hr : (Q'.comp f).fieldRange = Q'.fieldRange := by
    ext x
    simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, congrArg Q' (Subtype.ext hx)⟩
  rw [← hr]
  exact h _

end Charts

end Singularity
