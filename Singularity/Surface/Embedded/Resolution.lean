/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.ResolutionStep
import Singularity.MainTheorem.SmallDimTwo

/-!
# Embedded resolution of curves on regular surfaces

Handbook: Volume 4, Theorem 3.1.8, used in Volume 10, Appendix A.7.2(a).

Let `X` be a regular integral variety of dimension `2` over a field and `D ⊊ X` a closed subset. Blow up a point at which the reduced preimage of `D` is not snc, and repeat. The measure of the preimage (`sncMeasure`), the multiset of the pairs of invariants at the bad points, goes down at each step in the relation `Relation.CutExpand GermPairLT` (`IsBlowup.cutExpand_sncMeasure`), which is well founded. So the process stops, and it stops at a regular surface on which the reduced preimage of `D` is an snc divisor. Each step keeps the surface a regular integral variety of dimension `2`, and the composite is proper and an isomorphism over a dense open set.

## Main results

* `exists_isSncDivisor_of_isBlowupSequence`: the induction, from any stage of the process.
* `embeddedResolutionOfCurves`: embedded resolution of curves on regular surfaces over a field, the statement `EmbeddedResolutionOfCurves` of Appendix A.7.2(a), [CJS20, Theorem 0.3].

## References

* [CJS20] V. Cossart, U. Jannsen and S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, 2020, Theorem 0.3. arXiv:0905.2191.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory TopologicalSpace Singularity.Algebra

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **The induction of the embedded resolution of curves.** Let `X` be a variety over `k`, `D` a closed subset of `X`, and `π : W ⟶ X` a composite of blowups of closed points, starting from the reduced structure on `D`, with `W` a regular integral variety of dimension `2`, `π` proper and an isomorphism over a nonempty open set with dense preimage, and the preimage of `D` not all of `W`. Then the sequence extends to one whose last surface carries the reduced preimage of `D` as an snc divisor. The proof is by well-founded induction on the measure of the preimage of `D`. -/
theorem exists_isSncDivisor_of_isBlowupSequence (f : X ⟶ Spec (.of k)) (D : Closeds X)
    (n : Multiset (Multiset ℕ∞ × ℕ∞)) :
    ∀ (W : Scheme.{u}) (π : W ⟶ X) (D' B' : W.IdealSheafData),
      IsBlowupSequence (Scheme.IdealSheafData.vanishingIdeal D)
          (fun W _ E => ∃ (Q : W) (hQ : IsClosed {Q}),
            E = Scheme.IdealSheafData.vanishingIdeal ⟨{Q}, hQ⟩) π D' B' →
      IsVariety W (π ≫ f) → IsIntegral W → IsRegularScheme W → topologicalKrullDim W = 2 →
      ((D.preimage π.continuous : Closeds W) : Set W) ≠ Set.univ → IsProper π →
      (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ Dense (π.base ⁻¹' U)) →
      sncMeasure (D.preimage π.continuous) = n →
      ∃ (X' : Scheme.{u}) (π : X' ⟶ X) (D' B' : X'.IdealSheafData),
        IsBlowupSequence (Scheme.IdealSheafData.vanishingIdeal D)
          (fun W _ E => ∃ (Q : W) (hQ : IsClosed {Q}),
            E = Scheme.IdealSheafData.vanishingIdeal ⟨{Q}, hQ⟩) π D' B' ∧
        IsRegularScheme X' ∧ IsProper π ∧
        (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ Dense (π.base ⁻¹' U)) ∧
        IsSncDivisor (Scheme.IdealSheafData.vanishingIdeal (D.preimage π.continuous)) := by
  have hwf : WellFounded (Relation.CutExpand GermPairLT) :=
    WellFounded.cutExpand (hr := wellFounded_germPairLT)
  induction n using hwf.induction with
  | _ n ih => ?_
  intro W π D' B' hs hv hi hr h2 hne hp hU hn
  by_cases hsnc : IsSncDivisor (Scheme.IdealSheafData.vanishingIdeal (D.preimage π.continuous))
  · exact ⟨W, π, D', B', hs, hr, hp, hU, hsnc⟩
  -- A bad point `w`, a closed point, and the blowup `ρ : W' ⟶ W` at `w`.
  rw [isSncDivisor_iff_sncBadLocus_eq_empty] at hsnc
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hsnc
  have hwc := ((finite_sncBadLocus (π ≫ f) hr h2.le hne).2 w hw).1
  have := Reduction.isNoetherian_of_isVariety (π ≫ f)
  obtain ⟨W', ρ, hρ⟩ := exists_isBlowup (Scheme.IdealSheafData.vanishingIdeal ⟨{w}, hwc⟩)
  obtain ⟨hv', hi', hr', h2', hpρ, hiso⟩ :=
    hρ.isRegularSurface_of_isClosed_singleton (π ≫ f) hr h2 hwc
  have hv'' : IsVariety W' ((ρ ≫ π) ≫ f) := by rw [Category.assoc]; exact hv'
  have hpre : D.preimage (ρ ≫ π).continuous = (D.preimage π.continuous).preimage ρ.continuous :=
    by ext x; exact Iff.rfl
  have hne' := hρ.preimage_ne_univ (π ≫ f) (by rw [h2]; exact_mod_cast two_pos) hne hwc
  rw [← hpre] at hne'
  -- The composite is an isomorphism over a nonempty open set with dense preimage.
  obtain ⟨U, -, hUi, hUd⟩ := hU
  have hwne : ({w}ᶜ : Set W).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have hnd : interior (closure ({w} : Set W)) = ∅ :=
      isNowhereDense_singleton hwc (by rw [h2]; exact_mod_cast two_pos)
    rw [h, closure_univ, interior_univ] at hnd
    exact (Set.nonempty_of_mem (Set.mem_univ w)).ne_empty hnd
  obtain ⟨y, hyw, hyU⟩ := hUd.inter_open_nonempty _ hwc.isOpen_compl hwne
  have hyS : y ∈ supportCompl (Scheme.IdealSheafData.vanishingIdeal ⟨{w}, hwc⟩) := by
    rw [← SetLike.mem_coe, coe_supportCompl_vanishingIdeal_singleton]
    exact hyw
  obtain ⟨V, hyV, hVi⟩ := exists_isIso_comp_restrict ρ π hyS hyU
  obtain ⟨y', hy'⟩ := hρ.exists_base_eq_of_notMem
    ((notMem_support_vanishingIdeal_singleton_iff hwc).mpr hyw)
  have hVd : Dense ((ρ ≫ π).base ⁻¹' V) :=
    (V.isOpen.preimage (ρ ≫ π).continuous).dense
      ⟨y', show π.base (ρ.base y') ∈ V by rw [hy']; exact hyV⟩
  -- The measure goes down, and the induction hypothesis applies.
  have hcut := hρ.cutExpand_sncMeasure (π ≫ f) hr h2 hne hw hwc
  rw [← hpre, hn] at hcut
  exact ih _ hcut W' (ρ ≫ π) _ _
    (hs.blowup (Scheme.IdealSheafData.vanishingIdeal ⟨{w}, hwc⟩) ⟨w, hwc, rfl⟩ ρ hρ)
    hv'' hi' hr' h2' hne' inferInstance ⟨V, ⟨_, hyV⟩, hVi, hVd⟩ rfl

/-- **Embedded resolution of curves on regular surfaces** [CJS20, Theorem 0.3], Appendix A.7.2(a) of Volume 10, for integral varieties over a field (Volume 4, Theorem 3.1.8). Let `X` be a regular integral variety of dimension `2` over a field and `D ⊊ X` a closed subset. A composite `π : X' ⟶ X` of blowups of closed points, proper and birational, makes `X'` regular and the reduced preimage of `D` an snc divisor. -/
theorem embeddedResolutionOfCurves : EmbeddedResolutionOfCurves.{u} := by
  intro k _ X f _ _ hX h2 D hD
  have hv : IsVariety X (𝟙 X ≫ f) := by rw [Category.id_comp]; infer_instance
  refine exists_isSncDivisor_of_isBlowupSequence f D _ X (𝟙 X) _ _ IsBlowupSequence.refl hv
    inferInstance hX h2 hD inferInstance ⟨⊤, ?_, inferInstance, ?_⟩ rfl
  · exact Set.univ_nonempty
  · simp

end Singularity
