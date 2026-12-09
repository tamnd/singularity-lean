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
* `Singularity.IsNormalizedBlowup.isIntegralOverIdeal_ideal_pow_iff`: Theorem 6.2.8(1) for the
  sections `f ∈ A = Γ(X, U)` over an affine open `U`, the form of the book for `X = Spec A`.
* `Singularity.ReesValuationsMinimal`: Theorem 6.2.8(2), no proper subset of the Rees valuations
  detects integral closure, as a named statement. The book cites it from [HS, Chapter 10] and
  does not use it.
* `Singularity.IsNormalizedBlowup.finite_setOf_isReesPoint`: a Noetherian scheme has finitely
  many Rees points along `I`.
* `Singularity.IsNormalizedBlowup.reesValuations`: Theorem 6.2.8 in the form of the book, for
  `X = Spec A`, with part (2) from `ReesValuationsMinimal`.

## Part (2)

Part (2) is not proved here. The usual proof (Huneke and Swanson, Theorem 10.1.6) produces, for
each Rees valuation `v_j`, elements of `A` that see the other Rees valuations but not `v_j`, from
the primary decomposition of `t⁻¹` in the integral closure of the extended Rees algebra
`A[It, t⁻¹]`. That needs the normalized blowup as the `Proj` of the integral closure of the Rees
algebra, while here a normalized blowup is given by its universal property. The book states part
(2) with a reference and does not use it, so it is the named statement `ReesValuationsMinimal`.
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
scheme, `I` an ideal sheaf with nowhere dense support and
`ρ : Y ⟶ X` the normalized blowup along `I`. For `f` in `𝒪_{X,x}` and `n ≥ 0`, `f` is integral
over `I_x^n` if and only if for every Rees point `η` of `I` with `ρ(η)` a generization of `x`, the
image of `f` in `𝒪_{Y,η}` lies in `(I 𝒪_{Y,η})^n`. Since `𝒪_{Y,η}` is a discrete valuation ring
(`IsReesPoint.isDiscreteValuationRing`) with valuation the Rees valuation `v_η`, this says
`v_η(f) ≥ n v_η(I)`.

The book states the theorem for a quasi-excellent Noetherian domain `A`, which is used only so that
the normalized blowup is Noetherian and proper (Theorem 6.2.4). Here these are part of the
definition of a normalized blowup, so `X` need not be normal or quasi-excellent. The map `ρ` is an
isomorphism over a nonempty open set (`IsNormalizedBlowup.exists_isIso_restrict`), so the
valuative criterion applies. -/
theorem IsNormalizedBlowup.isIntegralOverIdeal_pow_iff [IsIntegral X] [IsLocallyNoetherian X]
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
  obtain ⟨U, -, hU, hUiso⟩ := hρ.exists_isIso_restrict
    (interior_eq_empty_iff_dense_compl.1 (I.support.isClosed.isNowhereDense_iff.1 hI)).nonempty
  let φ : X.presheaf.stalk x ⟶ CommRingCat.of O :=
    CommRingCat.ofHom ((algebraMap (X.presheaf.stalk x) X.functionField).codRestrict O.toSubring hO)
  have hφloc : IsLocalHom φ.hom := hloc
  let g : Spec (.of O) ⟶ X := Spec.map φ ≫ X.fromSpecStalk x
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.2).2 (by simpa using hU)
  have hs : genericPoint X ⤳ x := (genericPoint_spec X).specializes (Set.mem_univ x)
  have hφ : φ ≫ CommRingCat.ofHom (algebraMap O X.functionField) =
      X.presheaf.stalkSpecializes hs := by
    ext r
    rfl
  have hgen : Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g =
      X.fromSpecStalk (genericPoint X) := by
    rw [← Spec.map_comp_assoc, hφ, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  obtain ⟨l, hl⟩ := exists_valuationSubring_lift ρ (U := U) O g (by
    rw [hgen]
    rintro _ ⟨t, rfl⟩
    have ht : X.fromSpecStalk (genericPoint X) t ∈ Set.range (X.fromSpecStalk (genericPoint X)) :=
      Set.mem_range_self t
    rw [Scheme.range_fromSpecStalk] at ht
    exact ht.mem_open U.2 hη)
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


/-- **Theorem 6.2.8(1)** of Volume 10 on an affine open. Let `X` be an integral locally Noetherian
scheme, `I` an ideal sheaf with nowhere dense support, `ρ : Y ⟶ X` the normalized blowup along
`I`, and `U` an affine open of `X` with ring `A = Γ(X, U)`. For `f ∈ A` and `n ≥ 0`, `f` is
integral over `I(U)^n` if and only if for every Rees point `η` of `I` over `U`, the image of `f`
in `𝒪_{Y,η}` lies in `(I 𝒪_{Y,η})^n`, that is `v_η(f) ≥ n v_η(I)`. For `X = Spec A` and `U = X`
this is the statement of the book.

One direction maps an equation of integral dependence to the stalk at `ρ η`. For the other,
integral closure is local (property (e) of Definition 6.2.1, `Algebra.map_integralClosurePow`),
so it suffices that the germ of `f` at each `x ∈ U` is integral over `I_x^n`, which is the stalk
form `IsNormalizedBlowup.isIntegralOverIdeal_pow_iff`: a Rees point over a generization of `x`
lies over `U`. -/
theorem IsNormalizedBlowup.isIntegralOverIdeal_ideal_pow_iff [IsIntegral X]
    [IsLocallyNoetherian X] (hI : IsNowhereDense (I.support : Set X)) (hρ : IsNormalizedBlowup ρ I)
    (U : X.affineOpens) (n : ℕ) (f : Γ(X, U)) :
    IsIntegralOverIdeal (I.ideal U ^ n) f ↔
      ∀ η : Y, IsReesPoint ρ I η → ∀ hη : ρ η ∈ U.1,
        (ρ.stalkMap η).hom ((X.presheaf.germ U.1 (ρ η) hη).hom f) ∈
          pullbackIdealAt ρ I η ^ n := by
  have hmap : ∀ z (hz : z ∈ U.1),
      (I.ideal U ^ n).map (X.presheaf.germ U.1 z hz).hom = stalkIdeal I z ^ n := fun z hz => by
    rw [Ideal.map_pow, ← stalkIdeal_eq_map_germ I U hz]
  constructor
  · intro hf η hη hηU
    have h := (hρ.isIntegralOverIdeal_pow_iff hI (ρ η) n _).1 (hmap _ hηU ▸ hf.map _) η hη
      (specializes_refl _)
    simpa using h
  intro H
  rw [Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow]
  refine ideal_le_of_map_germ_le U.2 (I := Ideal.span {f}) (fun z hz => ?_)
    (Ideal.mem_span_singleton_self f)
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨z, hz⟩
  have := U.2.isLocalization_stalk ⟨z, hz⟩
  have e := Algebra.map_integralClosurePow (U.2.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
    (X.presheaf.stalk z) (I.ideal U ^ n) 1
  change _ ≤ (Algebra.integralClosurePow (I.ideal U ^ n) 1).map
    (algebraMap Γ(X, U) (X.presheaf.stalk z))
  rw [e, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  change (X.presheaf.germ U.1 z hz).hom f ∈
    Algebra.integralClosurePow ((I.ideal U ^ n).map (X.presheaf.germ U.1 z hz).hom) 1
  rw [hmap z hz, ← Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow]
  refine (hρ.isIntegralOverIdeal_pow_iff hI z n _).2 fun η hη h => ?_
  have hηU : ρ η ∈ U.1 := h.mem_open U.1.isOpen hz
  have e2 : (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ U.1 z hz).hom f) =
      (X.presheaf.germ U.1 (ρ η) hηU).hom f := by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  rw [e2]
  exact H η hη hηU

/-- **Theorem 6.2.8(2)** of Volume 10 (Rees; [HS, Chapter 10]), as a named statement: no proper
subset of the Rees valuations has the property of part (1). Let `X = Spec A` be affine, integral
and Noetherian, `I` an ideal sheaf with nowhere dense support and `ρ : Y ⟶ X` the normalized
blowup along `I`. For every Rees point `η₀` there are `n` and `f ∈ A` such that `v_η(f) ≥ n v_η(I)`
at every other Rees point `η`, that is the image of `f` in `𝒪_{Y,η}` lies in `(I 𝒪_{Y,η})^n`, but
`f` is not integral over `I^n`. By part (1) (`IsNormalizedBlowup.isIntegralOverIdeal_ideal_pow_iff`)
the image of `f` at `η₀` is then not in `(I 𝒪_{Y,η₀})^n`. The book cites it and does not use it,
so it is not proved here. -/
def ReesValuationsMinimal : Prop :=
  ∀ (X Y : Scheme.{u}) [IsAffine X] [IsIntegral X] [IsLocallyNoetherian X] (ρ : Y ⟶ X)
    (I : X.IdealSheafData), IsNowhereDense (I.support : Set X) → IsNormalizedBlowup ρ I →
    ∀ η₀ : Y, IsReesPoint ρ I η₀ → ∃ (n : ℕ) (f : Γ(X, ⊤)),
      (∀ η : Y, IsReesPoint ρ I η → η ≠ η₀ →
        (ρ.stalkMap η).hom ((X.presheaf.germ ⊤ (ρ η) trivial).hom f) ∈
          pullbackIdealAt ρ I η ^ n) ∧
      ¬IsIntegralOverIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩ ^ n) f

/-- **Definition 6.2.3** of Volume 10, the finiteness of the Rees valuations. Let `ρ : Y ⟶ X` be
the normalized blowup of a Noetherian scheme `X` along `I`. Then `I` has finitely many Rees points.
The scheme `Y` is Noetherian, so the closed set `V(I 𝒪_Y) = ρ⁻¹(V(I))` is a finite union of
irreducible closed sets. A Rees point `η` lies in one of them, whose generic point is a
generization of `η` in `V(I 𝒪_Y)`, so it is `η`. Hence the Rees points are among these finitely
many generic points. -/
theorem IsNormalizedBlowup.finite_setOf_isReesPoint [IsNoetherian X]
    (hρ : IsNormalizedBlowup ρ I) : {η | IsReesPoint ρ I η}.Finite := by
  have := hρ.isLocallyNoetherian
  have := hρ.isProper
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian Y := {}
  obtain ⟨S, hS, hirr, hZ⟩ := NoetherianSpace.exists_finite_set_closeds_irreducible
    (⟨ρ ⁻¹' (I.support : Set X), I.support.isClosed.preimage ρ.continuous⟩ : Closeds Y)
  have hZ' : ⋃ t ∈ S, (t : Set Y) = ρ ⁻¹' (I.support : Set X) := by
    have h := congrArg SetLike.coe hZ
    rw [Closeds.coe_sSup, Set.sUnion_image,
      (hS.isClosed_biUnion fun t _ => t.isClosed).closure_eq] at h
    exact h.symm
  have hfin : (⋃ t ∈ S, {x | IsGenericPoint x (t : Set Y)}).Finite :=
    hS.biUnion fun t _ => Set.Subsingleton.finite fun x hx y hy => IsGenericPoint.eq hx hy
  refine hfin.subset fun η (hη : IsReesPoint ρ I η) => ?_
  have hmem : η ∈ ⋃ t ∈ S, (t : Set Y) := by
    rw [hZ']
    exact hη.1
  obtain ⟨t, ht, hηt⟩ := Set.mem_iUnion₂.1 hmem
  refine Set.mem_iUnion₂.2 ⟨t, ht, ?_⟩
  have hg := (hirr t ht).isGenericPoint_genericPoint t.isClosed
  have hgZ : (hirr t ht).genericPoint ∈ ⋃ t ∈ S, (t : Set Y) := Set.mem_iUnion₂.2 ⟨t, ht, hg.mem⟩
  rw [hZ'] at hgZ
  rw [← hη.2 _ (hg.specializes hηt) hgZ]
  exact hg

/-- **Theorem 6.2.8** of Volume 10 in the form of the book, under the named statement
`ReesValuationsMinimal` for part (2), which the book cites from [HS, Chapter 10]. Let `X = Spec A`
be affine, integral and Noetherian, `I` an ideal sheaf with nowhere dense support and `ρ : Y ⟶ X`
the normalized blowup along `I`. Then `I` has finitely many Rees points `η_1, …, η_s`, the points
of its Rees valuations `v_j` (`IsNormalizedBlowup.finite_setOf_isReesPoint`), and:

1. for `f ∈ A` and `n ≥ 0`, `f` is integral over `I^n` if and only if `v_j(f) ≥ n v_j(I)` for every
   `j`, that is the image of `f` in `𝒪_{Y,η_j}` lies in `(I 𝒪_{Y,η_j})^n`
   (`IsNormalizedBlowup.isIntegralOverIdeal_ideal_pow_iff` with `U = X`);
2. no proper subset `S` of the Rees points has the property in part 1: there are `n` and `f ∈ A`
   with `v_η(f) ≥ n v_η(I)` for every `η ∈ S` and `f` not integral over `I^n`. Take a Rees point
   `η₀` outside `S` and apply `ReesValuationsMinimal` at `η₀`. -/
theorem IsNormalizedBlowup.reesValuations (H : ReesValuationsMinimal.{u}) [IsAffine X]
    [IsIntegral X] [IsLocallyNoetherian X] (hI : IsNowhereDense (I.support : Set X))
    (hρ : IsNormalizedBlowup ρ I) :
    {η | IsReesPoint ρ I η}.Finite ∧
    (∀ (n : ℕ) (f : Γ(X, ⊤)), IsIntegralOverIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩ ^ n) f ↔
      ∀ η : Y, IsReesPoint ρ I η →
        (ρ.stalkMap η).hom ((X.presheaf.germ ⊤ (ρ η) trivial).hom f) ∈
          pullbackIdealAt ρ I η ^ n) ∧
    ∀ S : Set Y, S ⊆ {η | IsReesPoint ρ I η} → S ≠ {η | IsReesPoint ρ I η} →
      ∃ (n : ℕ) (f : Γ(X, ⊤)), (∀ η ∈ S,
        (ρ.stalkMap η).hom ((X.presheaf.germ ⊤ (ρ η) trivial).hom f) ∈
          pullbackIdealAt ρ I η ^ n) ∧
        ¬IsIntegralOverIdeal (I.ideal ⟨⊤, isAffineOpen_top X⟩ ^ n) f := by
  have : IsNoetherian X := {}
  refine ⟨hρ.finite_setOf_isReesPoint, fun n f => ?_, fun S hS hne => ?_⟩
  · rw [hρ.isIntegralOverIdeal_ideal_pow_iff hI ⟨⊤, isAffineOpen_top X⟩ n f]
    exact forall_congr' fun η => forall_congr' fun _ => ⟨fun h => h trivial, fun h _ => h⟩
  · obtain ⟨η₀, hη₀, hη₀S⟩ : ∃ η₀, IsReesPoint ρ I η₀ ∧ η₀ ∉ S := by
      by_contra! h
      exact hne (Set.Subset.antisymm hS fun η hη => h η hη)
    obtain ⟨n, f, hf, hnot⟩ := H X Y ρ I hI hρ η₀ hη₀
    exact ⟨n, f, fun η hη => hf η (hS hη) fun h => hη₀S (h ▸ hη), hnot⟩

end Singularity
