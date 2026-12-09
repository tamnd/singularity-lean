/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ProjectiveLineClosedImmersion
import Singularity.Surface.Examples.DFourOneIdealEComponent

/-!
# `Ẽ` is a projective line and is regular in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(c).

Let `w : W ⟶ Spec A` be the blowup of Proposition 2.5.2 and let `Ẽ` be the reduced exceptional
curve, the reduced closed subscheme of `W` on the closure of its generic point `η_Ẽ`
(`Singularity.DFourOneIdeal.eReduced`). The morphism `eLift : ℙ¹_k ⟶ W` glued from the lines
`R = 0` of the two charts `s` is a closed immersion, by the closed immersion criterion for
morphisms glued from the projective line, and its image is the closure of `η_Ẽ`. Since `ℙ¹_k` is
reduced, the kernel of `eLift` is the ideal sheaf of `Ẽ`, so `eLift` identifies `ℙ¹_k` with `Ẽ`.
In particular `Ẽ` is regular.

## Main results

* `Singularity.DFourOneIdeal.isClosedImmersion_eLift`: `eLift` is a closed immersion.
* `Singularity.DFourOneIdeal.range_eLift`: the image of `eLift` is the closure of `η_Ẽ`.
* `Singularity.DFourOneIdeal.ker_eLift`: the kernel of `eLift` is the ideal sheaf of `Ẽ`.
* `Singularity.DFourOneIdeal.nonempty_iso_eReduced_and_isRegularScheme`: `Ẽ ≅ ℙ¹_k` and `Ẽ` is
  regular.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity

/-- A scheme isomorphic to a regular scheme is regular. -/
theorem isRegularScheme_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hX : IsRegularScheme X) :
    IsRegularScheme Y := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, e.hom x = y :=
    ⟨e.inv y, congrArg (fun g : Y ⟶ Y => g y) e.inv_hom_id⟩
  have := hX x
  exact IsRegularLocalRing.of_ringEquiv
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv.symm

end Singularity

namespace Singularity.DFourOneIdeal

/-! ### The kernel of the parametrization of the line `R = 0` -/

section Line

variable {k : Type u} [Field k]

variable (k) in
/-- The kernel of the parametrization `k[Y, R] → k[t]` of the line `R = 0` is `(R)`. -/
theorem ker_eLine : RingHom.ker (eLine k) = span {X 1} := by
  refine le_antisymm (fun a ha => ?_) ?_
  · have e : (Ideal.Quotient.mk (span {(X 1 : MvPolynomial (Fin 2) k)})).comp
        ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).toRingHom.comp (eLine k)) =
        Ideal.Quotient.mk _ := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · simp [eLine, MvPolynomial.algebraMap_eq]
      · fin_cases i
        · simp [eLine]
        · simp [eLine]
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← e, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.mem_ker.1 ha, map_zero, map_zero]
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    exact eLine_X_one

/-- The generic point of the line `R = 0` is the point `(R)` of `Spec k[Y, R]`. -/
theorem comap_eLine_bot :
    PrimeSpectrum.comap (eLine k) ⟨⊥, inferInstance⟩ = primeE k :=
  PrimeSpectrum.ext (by
    rw [PrimeSpectrum.comap_asIdeal, ← RingHom.ker_eq_comap_bot, ker_eLine]
    rfl)

end Line

/-! ### `eLift` is a closed immersion onto `Ẽ` -/

section Immersion

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}
  {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  {ψ ψ' : A →+* MvPolynomial (Fin 2) k}

/-- **`eLift` is a closed immersion.** The two parametrized lines are preimmersions over
`Spec k`, `W` is proper over `Spec A`, hence separated over `Spec k`, and the lines meet only
away from `u = 0`. -/
theorem isClosedImmersion_eLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    IsClosedImmersion (eLift hw hP h h') := by
  have := hw.isProper
  have := h.isPreimmersion_eLine
  have := h'.isPreimmersion_eLine
  exact isClosedImmersion_projectiveLineLift _ _ _
    (w ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
    ((Category.assoc _ _ _).trans h.eLine_comp_structure)
    ((Category.assoc _ _ _).trans h'.eLine_comp_structure)
    (fun _ _ hab => h.eLine_apply_eq_apply h' hab)

variable [IsNoetherianRing A]

/-- **The image of `eLift` is the closure of `η_Ẽ`.** -/
theorem range_eLift (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') (hω : ω ^ 2 + ω + 1 = 0) :
    Set.range (eLift hw hP h h') = closure {etaE hP hf hw} := by
  have := isClosedImmersion_eLift hw hP h h'
  refine (range_eLift_subset hP hf hw h h' hω).antisymm
    (closure_minimal (Set.singleton_subset_iff.2 ⟨projectiveLineChart k 0 ⟨⊥, inferInstance⟩, ?_⟩)
      (eLift hw hP h h').isClosedEmbedding.isClosed_range)
  refine (congrArg (fun g : Spec (CommRingCat.of (Polynomial k)) ⟶ W => g ⟨⊥, inferInstance⟩)
    (projectiveLineChart_zero_comp_eLift hw hP h h')).trans ?_
  change js (PrimeSpectrum.comap (eLine k) ⟨⊥, inferInstance⟩) = _
  rw [comap_eLine_bot, h.apply_primeE_eq hP hf hw hω]

/-- **The reduced exceptional curve `Ẽ`**: the ideal sheaf of the reduced closed subscheme of `W`
on the closure of `η_Ẽ`. -/
noncomputable def eReduced (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) : W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure {etaE hP hf hw})

/-- **The kernel of `eLift` is the ideal sheaf of `Ẽ`**, since `ℙ¹_k` is reduced. -/
theorem ker_eLift (hP : IsCubicPresentation k x y z) (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') (hω : ω ^ 2 + ω + 1 = 0) :
    (eLift hw hP h h').ker = eReduced hP hf hw := by
  rw [← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot (X := projectiveLine k),
    ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal,
    eReduced]
  congr 1
  ext1
  simp only [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_top,
    Set.image_univ, range_eLift hP hf hw h h' hω, closure_closure]

/-- **`Ẽ` is a projective line and is regular** (Proposition 2.5.2(c)). The reduced exceptional
curve `Ẽ` of `W` is isomorphic to `ℙ¹_k`, through `eLift`, and is a regular scheme. -/
theorem nonempty_iso_eReduced_and_isRegularScheme (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z))) (hω : ω ^ 2 + ω + 1 = 0) :
    Nonempty (projectiveLine k ≅ (eReduced hP hf hw).subscheme) ∧
      IsRegularScheme (eReduced hP hf hw).subscheme := by
  obtain ⟨ψ, h⟩ := exists_isSChart_sChart hP hf hw
  obtain ⟨js', ψ', h'⟩ := exists_isSChart_swap hP hf hw
  have := isClosedImmersion_eLift hw hP h h'
  let e : projectiveLine k ≅ (eReduced hP hf hw).subscheme :=
    asIso (eLift hw hP h h').toImage ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.subscheme (ker_eLift hP hf hw h h' hω))
  exact ⟨⟨e⟩, isRegularScheme_of_iso e (isRegularScheme_projectiveLine k)⟩

end Immersion

end Singularity.DFourOneIdeal
