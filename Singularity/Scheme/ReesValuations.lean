/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.HeightOneColon
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.NormalizedBlowupValuations
import Singularity.Scheme.ReesPoints

/-!
# Theorem 6.2.8(1): the Rees valuations detect integral closure

Let `ρ : Y ⟶ X` be the normalized blowup of `X` along an ideal sheaf `I` with nowhere dense
support. Theorem 6.2.8(1) of Volume 10 says that `f` lies in the integral closure of `I^n` if and
only if `v(f) ≥ n v(I)` for every Rees valuation `v` of `I`. At a Rees point `η` the local ring
`𝒪_{Y,η}` is a discrete valuation ring (`IsReesPoint.isDiscreteValuationRing`) and `I 𝒪_{Y,η}` is
principal, so the condition `v(f) ≥ n v(I)` says that the image of `f` lies in `(I 𝒪_{Y,η})^n`.
We state the theorem at the stalks of `X`: the Rees valuations that matter at `x` are those whose
point `η` maps to a generization of `x`.

The proof follows the book. If `f` is integral over `I^n`, its image in the normal local ring
`𝒪_{Y,η}` is integral over the principal ideal `(a^n)`, so it lies in `(a^n)`. Conversely, let
`v` be a valuation dominating `𝒪_{X,x}`; it dominates a point `y` of `Y` over `x` by the valuative
criterion. Write `I 𝒪_{Y,y} = (a)`. If the image of `f` were not in `(a^n)`, the form of
[Mat, Theorem 11.5] in `exists_height_one_of_notMem_span_singleton` gives a height one prime `𝔭`
minimal over `a`, with `s f ∉ (a^n)` for `s ∉ 𝔭`. It is the maximal ideal of the local ring at a
Rees point `η`, a generization of `y`, and the hypothesis at `η` gives such an `s`. So the image
of `f` is in `(a^n)`, hence `v(f) ≥ n v(I)`, and `f` is integral over `I^n` by Theorem 6.2.6.

## Main results

* `Singularity.IsNormalizedBlowup.mem_pullbackIdealAt_pow_of_forall_isReesPoint`: on the
  normalized blowup, an element of `𝒪_{Y,y}` whose image at every Rees point `η` specializing to
  `y` lies in `(I 𝒪_{Y,η})^n` lies in `(I 𝒪_{Y,y})^n`.
* `Singularity.IsNormalizedBlowup.isIntegralOverIdeal_pow_iff`: Theorem 6.2.8(1).
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace IsLocalRing

universe u

namespace Singularity

variable {X Y : Scheme.{u}} {ρ : Y ⟶ X} {I : X.IdealSheafData}

/-- The local step of **Theorem 6.2.8(1)** of Volume 10. Let `ρ : Y ⟶ X` be the normalized blowup
of a locally Noetherian scheme along `I` with nowhere dense support, `y` a point of `Y` and `F` an
element of `𝒪_{Y,y}`. If the image of `F` at each Rees point `η` that specializes to `y` lies in
`(I 𝒪_{Y,η})^n`, then `F` lies in `(I 𝒪_{Y,y})^n`.

Write `I 𝒪_{Y,y} = (a)`. If `F ∉ (a^n)` there is a height one prime `𝔭` minimal over `a^n` with
`s F ∉ (a^n)` for all `s ∉ 𝔭` ([Mat, Theorem 11.5]). The generization `η` of `y` with maximal ideal
`𝔭` is a Rees point by minimality, and `𝒪_{Y,η}` is the localization at `𝔭`, so the hypothesis at
`η` gives `s F ∈ (a^n)` for some `s ∉ 𝔭`. -/
theorem IsNormalizedBlowup.mem_pullbackIdealAt_pow_of_forall_isReesPoint
    [IsLocallyNoetherian X] (hI : IsNowhereDense (I.support : Set X))
    (hρ : IsNormalizedBlowup ρ I) (y : Y) (n : ℕ) (F : Y.presheaf.stalk y)
    (H : ∀ η, IsReesPoint ρ I η → ∀ h : η ⤳ y,
      (Y.presheaf.stalkSpecializes h).hom F ∈ pullbackIdealAt ρ I η ^ n) :
    F ∈ pullbackIdealAt ρ I y ^ n := by
  have := hρ.isLocallyNoetherian
  obtain ⟨hdom, hic⟩ := hρ.isDomain_isIntegrallyClosed y
  obtain ⟨a, ha, he⟩ := hρ.isInvertibleInverseImage hI y
  have he' : pullbackIdealAt ρ I y = Ideal.span {a} := he
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hpb : ∀ {η' : Y} (h' : η' ⤳ y),
      pullbackIdealAt ρ I η' = Ideal.span {(Y.presheaf.stalkSpecializes h').hom a} := by
    intro η' h'
    rw [pullbackIdealAt_eq_map_stalkSpecializes ρ I h', he', Ideal.map_span, Set.image_singleton]
  rw [he', Ideal.span_singleton_pow]
  by_contra hF
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hF
  obtain ⟨p, hp, -, hmin, hs⟩ := exists_height_one_of_notMem_span_singleton (pow_ne_zero n ha0) hF
  obtain ⟨η, h, hcomap, hfrac, hker⟩ := exists_specializes_comap_maximalIdeal y p
  have hap : a ∈ p := hp.mem_of_pow_mem n (hmin.1.2 (Ideal.mem_span_singleton_self _))
  have hle : ∀ {η' : Y} (h' : η' ⤳ y), ρ η' ∈ I.support →
      a ∈ (maximalIdeal (Y.presheaf.stalk η')).comap (Y.presheaf.stalkSpecializes h').hom := by
    intro η' h' hsupp
    rw [mem_support_iff_pullbackIdealAt_le, hpb h', Ideal.span_singleton_le_iff_mem] at hsupp
    exact hsupp
  have hrees : IsReesPoint ρ I η := by
    refine ⟨?_, fun η' h' hsupp => ?_⟩
    · rw [mem_support_iff_pullbackIdealAt_le, hpb h, Ideal.span_singleton_le_iff_mem]
      have : a ∈ (maximalIdeal (Y.presheaf.stalk η)).comap (Y.presheaf.stalkSpecializes h).hom :=
        hcomap ▸ hap
      exact this
    · have hp'p : (maximalIdeal (Y.presheaf.stalk η')).comap
          (Y.presheaf.stalkSpecializes (h'.trans h)).hom ≤ p := by
        rw [← hcomap]
        intro z hz
        have hz' : (Y.presheaf.stalkSpecializes h').hom ((Y.presheaf.stalkSpecializes h).hom z) ∈
            maximalIdeal (Y.presheaf.stalk η') := by
          rw [← TopCat.Presheaf.stalkSpecializes_comp] at hz
          exact hz
        exact le_maximalIdeal (Ideal.comap_isPrime (Y.presheaf.stalkSpecializes h').hom
          (maximalIdeal (Y.presheaf.stalk η'))).ne_top hz'
      have hp'a : Ideal.span {a ^ n} ≤ (maximalIdeal (Y.presheaf.stalk η')).comap
          (Y.presheaf.stalkSpecializes (h'.trans h)).hom := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.pow_mem_of_mem _ (hle (h'.trans h) hsupp) n hn
      have heq := le_antisymm hp'p (hmin.2 ⟨Ideal.comap_isPrime _ _, hp'a⟩ hp'p)
      exact eq_of_comap_maximalIdeal_eq (h'.trans h) h (heq.trans hcomap.symm)
  have hmem := H η hrees h
  rw [hpb h, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  obtain ⟨r, s, hsp, hcs⟩ := hfrac c
  have hz : (Y.presheaf.stalkSpecializes h).hom (s * F - r * a ^ n) = 0 := by
    simp only [map_sub, map_mul, map_pow]
    rw [← hc, ← hcs]
    ring
  obtain ⟨s', hs'p, hs'⟩ := hker _ hz
  refine hs (s' * s) (fun hmem => (hp.mem_or_mem hmem).elim hs'p hsp) ?_
  exact Ideal.mem_span_singleton'.2 ⟨s' * r, by linear_combination -hs'⟩

/-- **Theorem 6.2.8(1)** of Volume 10, at the stalks. Let `X` be an integral locally Noetherian
scheme with integrally closed local rings, `I` an ideal sheaf with nowhere dense support and
`ρ : Y ⟶ X` the normalized blowup along `I`. For `f` in `𝒪_{X,x}` and `n ≥ 0`, `f` is integral
over `I_x^n` if and only if for every Rees point `η` of `I` with `ρ(η)` a generization of `x`, the
image of `f` in `𝒪_{Y,η}` lies in `(I 𝒪_{Y,η})^n`. Since `𝒪_{Y,η}` is a discrete valuation ring
(`IsReesPoint.isDiscreteValuationRing`) with valuation the Rees valuation `v_η`, this says
`v_η(f) ≥ n v_η(I)`.

The book states the theorem for a quasi-excellent Noetherian domain. Here the local rings of `X`
are assumed integrally closed, so that `ρ` is an isomorphism over the complement of the support
of `I` (`IsNormalizedBlowup.isIso_restrict_supportCompl`) and the valuative criterion applies. -/
theorem IsNormalizedBlowup.isIntegralOverIdeal_pow_iff [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hI : IsNowhereDense (I.support : Set X)) (hρ : IsNormalizedBlowup ρ I) (x : X) (n : ℕ)
    (f : X.presheaf.stalk x) :
    IsIntegralOverIdeal (stalkIdeal I x ^ n) f ↔
      ∀ η : Y, IsReesPoint ρ I η → ∀ h : ρ η ⤳ x,
        (ρ.stalkMap η).hom ((X.presheaf.stalkSpecializes h).hom f) ∈
          pullbackIdealAt ρ I η ^ n := by
  have := hρ.isLocallyNoetherian
  have hmapI : ∀ {y : Y} (h : ρ y ⤳ x), (stalkIdeal I x).map
      ((ρ.stalkMap y).hom.comp (X.presheaf.stalkSpecializes h).hom) = pullbackIdealAt ρ I y := by
    intro y h
    rw [← Ideal.map_map, ← stalkIdeal_eq_map_stalkSpecializes I h]
    rfl
  constructor
  · intro hf η _ h
    obtain ⟨hdom, hic⟩ := hρ.isDomain_isIntegrallyClosed η
    obtain ⟨a, ha, he⟩ := hρ.isInvertibleInverseImage hI η
    have he' : pullbackIdealAt ρ I η = Ideal.span {a} := he
    have h1 := hf.map ((ρ.stalkMap η).hom.comp (X.presheaf.stalkSpecializes h).hom)
    rw [Ideal.map_pow, hmapI h, he', Ideal.span_singleton_pow,
      Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow,
      Algebra.integralClosurePow_span_singleton (pow_ne_zero n (nonZeroDivisors.ne_zero ha)),
      pow_one] at h1
    rw [he', Ideal.span_singleton_pow]
    exact h1
  intro H
  have hpt : ∀ (y : Y) (h : ρ y ⤳ x),
      (ρ.stalkMap y).hom ((X.presheaf.stalkSpecializes h).hom f) ∈ pullbackIdealAt ρ I y ^ n := by
    intro y h
    refine hρ.mem_pullbackIdealAt_pow_of_forall_isReesPoint hI y n _ fun η hη h' => ?_
    have e1 := congrArg (fun φ => φ.hom ((X.presheaf.stalkSpecializes h).hom f))
      (Scheme.Hom.stalkSpecializes_stalkMap (f := ρ) η y h')
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1
    have e2 : (X.presheaf.stalkSpecializes (ρ.base.hom.map_specializes h')).hom
        ((X.presheaf.stalkSpecializes h).hom f) =
          (X.presheaf.stalkSpecializes ((ρ.base.hom.map_specializes h').trans h)).hom f := by
      rw [← TopCat.Presheaf.stalkSpecializes_comp X.presheaf (ρ.base.hom.map_specializes h') h]
      rfl
    rw [← e1, e2]
    exact H η hη _
  rw [isIntegralOverIdeal_iff_forall_valuationSubring (K := X.functionField)]
  intro O hO hloc
  have := hρ.isProper
  have := hρ.isIso_restrict_supportCompl hX
  have hU : ((supportCompl I : X.Opens) : Set X).Nonempty :=
    (interior_eq_empty_iff_dense_compl.1 (I.support.isClosed.isNowhereDense_iff.1 hI)).nonempty
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of O :=
    CommRingCat.ofHom ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO)
  have hφloc : IsLocalHom φ.hom := hloc
  let g : Spec (.of O) ⟶ X := Spec.map φ ≫ X.fromSpecStalk x
  have hη : genericPoint X ∈ supportCompl I :=
    ((genericPoint_spec X).mem_open_set_iff (supportCompl I).2).2 (by simpa using hU)
  have hs : genericPoint X ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hφ : φ ≫ CommRingCat.ofHom (algebraMap O X.functionField) =
      X.presheaf.stalkSpecializes hs := by
    ext r
    rfl
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g =
      X.fromSpecStalk (genericPoint X) := by
    rw [← Spec.map_comp_assoc, hφ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  obtain ⟨l, hl⟩ := exists_valuationSubring_lift ρ (U := supportCompl I) O g (by
    rw [hgen]
    rintro _ ⟨t, rfl⟩
    have ht : X.fromSpecStalk (genericPoint X) t ∈ Set.range (X.fromSpecStalk (genericPoint X)) :=
      Set.mem_range_self t
    rw [Scheme.range_fromSpecStalk] at ht
    exact ht.mem_open (supportCompl I).2 hη)
  obtain ⟨h₁, h₂⟩ := SpecToEquivOfLocalRing_eq_iff.1
    ((SpecToEquivOfLocalRing X (.of O)).right_inv ⟨x, φ, hφloc⟩).symm
  have key : ∀ g' : Spec (.of O) ⟶ X, l ≫ ρ = g' →
      ∀ hi : Inseparable x (g' (closedPoint O)),
      φ = (X.presheaf.stalkCongr hi).hom ≫ Scheme.stalkClosedPointTo g' →
      ∃ h : ρ (l (closedPoint O)) ⤳ x, φ = X.presheaf.stalkSpecializes h ≫
        ρ.stalkMap (l (closedPoint O)) ≫ Scheme.stalkClosedPointTo l := by
    rintro _ rfl hi he
    rw [Scheme.stalkClosedPointTo_comp] at he
    exact ⟨hi.ge, he⟩
  obtain ⟨h, hφeq⟩ := key g hl _ h₂
  have hmem : φ.hom f ∈ (stalkIdeal I x ^ n).map φ.hom := by
    have h1 := Ideal.mem_map_of_mem (Scheme.stalkClosedPointTo l).hom (hpt _ h)
    rw [← hmapI h, ← Ideal.map_pow, Ideal.map_map] at h1
    rw [hφeq]
    exact h1
  obtain ⟨g₀, hg₀, hv⟩ := exists_valuation_le_of_mem_map O.valuation O.subtype
    (fun b => O.valuation_le_one b) φ.hom hmem
  exact ⟨g₀, hg₀, hv⟩

end Singularity
