/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsIntegral
import Singularity.Frames.ClosureFrame
import Singularity.Frames.StableLift
import Singularity.Frames.TorusExpansion

/-!
# The chain conditions on closure frames

Item PC.3c of the plan for the restated Statement P on issue #1432. A closure frame `Z` of a link frame `A` (`LinkFrame.ClosureFrame`, Definition 11.4.8 of Volume 10 of the handbook), on the normalization `Ỹ` of an invariant closed subset `Y` of `X`, has the chain conditions (`LinkFrame.ChainConditions`, PC.1) when `A` has them. Item PC.10b builds the closure frames on the normalizations of the closures of strata as instances of this structure.

## The proof

The conditions are proved one field of `ChainConditions` at a time. The torus expansion exists for every link frame (PC.2, `LinkFrame.exists_isTorusExpansion`). For the group law field, let `η` be the generic point of `Ỹ` and `ξ` its image in `X`. A flow of `Z` is induced by a flow `θ` of `A`, a coaction of `X + Y + c X Y` with `c` regular at every point of `X`.

* The map `𝒪_{X,ξ} → K(Ỹ)` is onto (`LinkFrame.ClosureFrame.stalkMap_genericPoint_surjective`), and the flow of `Z` at the image of a germ `g ∈ 𝒪_{X,ξ}` has as coefficients the images of the coefficients of `θ(g)`, which lie in `𝒪_{X,ξ}` (a field of the closure frame).
* Let `a ∈ 𝒪_{X,ξ}` be the germ of `c`. The coaction identity for `θ` at `g` holds in `K(X)` between images of elements of `𝒪_{X,ξ}`, and `𝒪_{X,ξ}` injects into `K(X)`, so it holds in `𝒪_{X,ξ}`. Its image in `K(Ỹ)` is the coaction identity for the flow of `Z` with the constant `c_Z`, the image of `a`.
* The constant `c_Z` is regular at every point `z` of `Ỹ`: the germ `a'` of `c` at the image of `z` specializes to `a`, and the maps of stalks commute with specialization, so `c_Z` is the image of the germ of `a'` at `z`.

For the integrality field (item PC.1f), the theorem takes as hypothesis that each radius of `Z` is `e^(-N)` for a natural number `N`: a closure frame only asks for `Λ^Z_i ≤ Λ_{i'}`. Item PC.10b gives it by taking the radius of `Z` equal to that of `θ_{i'}`, or by shrinking (`LinkFrame.ChainConditions.withRadius`). The flows of `Z` are then integral of every level, with no comparison of the boundaries. Let `z` be a point of `Ỹ` over `y ∈ X`.

* The book form of the flow clause (`LinkFrame.ClosureFrame.FlowStalkMap`) asks that `θ_{i'}` sends germs at `y` to series of germs at `y`, so the flow of `Z` sends the image of `𝒪_{X,y}` to series over `𝒪_{Ỹ,z}`. The results below that use it take it as a hypothesis, since a closure frame now only asks it over `𝒪_{X,y}[1/a]` for a generator `a` of `π` at `y`.
* The map `Ỹ → X` is integral, so every germ at `z` is `e / u` with `u` a unit and `e`, `u` integral over `𝒪_{X,y}`, and every rational function of `Ỹ` is a quotient of images of `𝒪_{X,y}`. The integral closure lemma of item PC.4s.1c (`flow_mem_range_map_of_isIntegral`) and the unit step (`flow_mem_range_map_of_unit`) give every germ at `z` (`LinkFrame.ClosureFrame.flow_mem_range_map_of_forall`, for any `θ` with constant term the identity).

## Main results

* `LinkFrame.algebraMap_stalkSpecializes`: the map of a stalk to the function field factors through specialization.
* `LinkFrame.ClosureFrame.exists_germMap_eq`: every rational function of `Ỹ` is the image of a germ at `ξ` (`LinkFrame.ClosureFrame.germMap`).
* `LinkFrame.ClosureFrame.isRegularRatAt_germMap`: the image of the germ at `ξ` of a function regular on `X` is regular on `Ỹ`.
* `LinkFrame.ClosureFrame.isGroupLawCoaction_flow_of_flowStalkMap`: under the book form of the flow clause, the flows of `Z` are coactions of the laws carried from `A`.
* `LinkFrame.isIntegralElem_germ`, `LinkFrame.exists_germ_mul_eq`: along an integral morphism, the germs over the preimage of an affine open set are integral over the local ring below, and every germ is a quotient of two of them by a unit.
* `LinkFrame.ClosureFrame.flow_mem_range_map_of_forall`: a map with constant term the identity that sends the germs at `y` to series over `𝒪_{Ỹ,z}` sends every germ at `z` to a series of germs.
* `LinkFrame.ClosureFrame.flow_mem_range_map_of_flowStalkMap`, `LinkFrame.ClosureFrame.isScaledIntegral_flow_of_flowStalkMap`: under the book form of the flow clause, the flows of `Z` send germs to series of germs, so they are integral of every level.
* `LinkFrame.ClosureFrame.chainConditions_of_flowStalkMap`: under the book form of the flow clause, a closure frame of a frame with the chain conditions has the chain conditions, if its radii are of the form `e^(-N)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

/-- The coefficients of the powers of `X + Y + c X Y` are carried along a ring map. -/
theorem coeff_groupLaw_map {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (a : R) (m : ℕ)
    (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C (ψ a) * MvPolynomial.X 0 *
        MvPolynomial.X 1 : MvPolynomial (Fin 2) S) ^ m).coeff d =
      ψ (((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 *
        MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m).coeff d) := by
  rw [← MvPolynomial.coeff_map]
  congr 1
  simp

/-- On an irreducible scheme, the map of the stalk at `y` to the function field is the map of the stalk at `x` after specialization from `y` to `x`. -/
theorem algebraMap_stalkSpecializes {X : Scheme.{u}} [IrreducibleSpace X] {x y : X} (h : x ⤳ y)
    (t : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.stalkSpecializes h).hom t) =
      algebraMap (X.presheaf.stalk y) X.functionField t := by
  change (X.presheaf.stalkSpecializes _).hom ((X.presheaf.stalkSpecializes h).hom t) =
    (X.presheaf.stalkSpecializes _).hom t
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, TopCat.Presheaf.stalkSpecializes_comp]

/-- Specialization from a point to itself is the identity on the stalk. -/
theorem stalkSpecializes_refl_apply {X : Scheme.{u}} (x : X) (t : X.presheaf.stalk x) :
    (X.presheaf.stalkSpecializes (specializes_refl x)).hom t = t := by
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- Along an integral morphism `f : Y ⟶ X`, the germ at `z` of a section of `Y` over the preimage of an affine open set `U` is integral over the local ring of `X` at `f z`: an integral equation over `Γ(X, U)` gives one over `𝒪_{X,f z}`. -/
theorem isIntegralElem_germ {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f] {U : X.Opens}
    (hU : IsAffineOpen U) {z : Y} (hz : f z ∈ U) (s : Γ(Y, f ⁻¹ᵁ U)) :
    (f.stalkMap z).hom.IsIntegralElem (Y.presheaf.germ (f ⁻¹ᵁ U) z hz s) := by
  obtain ⟨p, hp, hps⟩ := f.isIntegral_app U hU s
  refine ⟨p.map (X.presheaf.germ U (f z) hz).hom, hp.map _, ?_⟩
  have hcomp : (f.stalkMap z).hom.comp (X.presheaf.germ U (f z) hz).hom =
      (Y.presheaf.germ (f ⁻¹ᵁ U) z hz).hom.comp (f.app U).hom :=
    RingHom.ext fun r => Scheme.Hom.germ_stalkMap_apply f U z hz r
  rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hps, map_zero]

/-- Along an affine morphism `f : Y ⟶ X`, every germ `s` of `Y` at `z` is `e / u` with `e`, `u` germs of sections over the preimage of an affine open set `U ∋ f z` and `u` a unit: the local ring is a localization of the sections over the affine open set `f⁻¹ U`. -/
theorem exists_germ_mul_eq {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] {U : X.Opens}
    (hU : IsAffineOpen U) {z : Y} (hz : f z ∈ U) (s : Y.presheaf.stalk z) :
    ∃ a t : Γ(Y, f ⁻¹ᵁ U), IsUnit (Y.presheaf.germ (f ⁻¹ᵁ U) z hz t) ∧
      s * Y.presheaf.germ (f ⁻¹ᵁ U) z hz t = Y.presheaf.germ (f ⁻¹ᵁ U) z hz a := by
  have hV := hU.preimage f
  let := Y.presheaf.algebra_section_stalk (U := f ⁻¹ᵁ U) ⟨z, hz⟩
  have := hV.isLocalization_stalk ⟨z, hz⟩
  obtain ⟨⟨a, t⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl s
  exact ⟨a, t, IsLocalization.map_units _ t, IsLocalization.mk'_spec _ a t⟩

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace ClosureFrame

variable (C : A.ClosureFrame)

/-- The map `𝒪_{X,y} → K(Ỹ)` for a point `z` of `Ỹ` over `y ∈ X`: the map of stalks followed by the map to the function field. -/
noncomputable def germMap (z : C.frame.X) :
    A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z) →+* C.frame.X.functionField :=
  (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField).comp
    ((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom

theorem germMap_apply (z : C.frame.X) (g : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)) :
    C.germMap z g = algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField
      (((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom g) :=
  rfl

/-- Every rational function of `Ỹ` is the image of a germ of `X` at the image `ξ` of the generic point of `Ỹ`. -/
theorem exists_germMap_eq (F : C.frame.X.functionField) :
    ∃ g, C.germMap (genericPoint C.frame.X) g = F := by
  obtain ⟨g, hg⟩ := C.stalkMap_genericPoint_surjective F
  exact ⟨g, (stalkSpecializes_refl_apply _ _).trans hg⟩

/-- Let `c` be a rational function of `X` regular at every point, with germ `a` at the image `ξ` of the generic point of `Ỹ`. The image of `a` in `K(Ỹ)` is regular at every point `z` of `Ỹ`: it is the image of the germ of `c` at the image of `z`. -/
theorem isRegularRatAt_germMap {c : A.X.functionField} (hc : ∀ x, A.IsRegularRatAt x c)
    (a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X)))
    (ha : algebraMap _ A.X.functionField a = c) (z : C.frame.X) :
    C.frame.IsRegularRatAt z (C.germMap (genericPoint C.frame.X) a) := by
  obtain ⟨a', ha'⟩ := hc ((C.ν ≫ C.ideal.subschemeι) z)
  have hz : genericPoint C.frame.X ⤳ z := (genericPoint_spec C.frame.X).specializes trivial
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply (C.ν ≫ C.ideal.subschemeι)
    (genericPoint C.frame.X) z hz a'
  rw [IsFractionRing.injective (A.X.presheaf.stalk _) A.X.functionField
    ((algebraMap_stalkSpecializes _ a').trans (ha'.trans ha.symm))] at key
  exact ⟨((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom a',
    key.symm.trans (stalkSpecializes_refl_apply _ _).symm⟩

/-- **The flows of a closure frame are coactions**, for the unscaled flow clause (`FlowStalkMap`). Let the flow `θ_{i'}` of `A` that induces the flow `i` of `Z` be a coaction of `X + Y + c X Y`, and let `a` be a germ of `c` at the image `ξ` of the generic point of `Ỹ`. Then the flow `i` of `Z` is a coaction of `X + Y + c_Z X Y`, with `c_Z` the image of `a` in `K(Ỹ)`. -/
theorem isGroupLawCoaction_flow_of_flowStalkMap (hC : C.FlowStalkMap) (i : Fin C.frame.chainLength)
    {c : A.X.functionField}
    (hθ : IsGroupLawCoaction (A.flow (C.flowIndex i)) c)
    (a : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X)))
    (ha : algebraMap _ A.X.functionField a = c) :
    IsGroupLawCoaction (C.frame.flow i) (C.germMap (genericPoint C.frame.X) a) := by
  subst ha
  intro F p q
  obtain ⟨g, rfl⟩ := C.exists_germMap_eq F
  simp only [germMap_apply]
  obtain ⟨hq, hq1, hq2⟩ := hC i _ g q
  obtain ⟨h', h'1, h'2⟩ := hC i _ hq p
  choose hm hm1 hm2 using hC i _ g
  have hR : algebraMap _ A.X.functionField h' = algebraMap _ A.X.functionField
      (∑ m ∈ Finset.range (p + q + 1), hm m *
        ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0 *
          MvPolynomial.X 1 : MvPolynomial (Fin 2) _) ^ m).coeff
          (Finsupp.single 0 p + Finsupp.single 1 q)) := by
    rw [← h'1, ← hq1, hθ, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hm1, coeff_groupLaw_map]
  rw [hq2, h'2, IsFractionRing.injective _ A.X.functionField hR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_mul, hm2, coeff_groupLaw_map, coeff_groupLaw_map]

/-- The image in `K(Ỹ)` of a germ `t` of `X` at the image of `z` is the image of the germ of `t` at the image `ξ` of the generic point of `Ỹ`. -/
theorem algebraMap_stalkMap_eq_germMap (z : C.frame.X)
    (t : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z)) :
    algebraMap _ C.frame.X.functionField (((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom t) =
      C.germMap (genericPoint C.frame.X) (A.X.presheaf.stalkSpecializes
        ((C.ν ≫ C.ideal.subschemeι).base.hom.map_specializes
          ((genericPoint_spec C.frame.X).specializes trivial)) t) := by
  have key := Scheme.Hom.stalkSpecializes_stalkMap_apply (C.ν ≫ C.ideal.subschemeι)
    (genericPoint C.frame.X) z ((genericPoint_spec C.frame.X).specializes trivial) t
  rw [germMap_apply, key]
  exact (algebraMap_stalkSpecializes _ _).symm

/-- Every rational function `F` of `Ỹ` is a quotient of images of germs of `X` at the image of a point `z` of `Ỹ`, with nonzero denominator. Write `F` as the image of a germ at the image `ξ` of the generic point, and that germ as a quotient of sections over an affine open set containing the image of `z`, hence `ξ`. -/
theorem exists_mul_eq_algebraMap (z : C.frame.X) (F : C.frame.X.functionField) :
    ∃ P Q : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z),
      algebraMap _ C.frame.X.functionField (((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom Q) ≠ 0 ∧
      algebraMap _ C.frame.X.functionField (((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom Q) * F =
        algebraMap _ C.frame.X.functionField (((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom P) := by
  have hξ := (C.ν ≫ C.ideal.subschemeι).base.hom.map_specializes
    ((genericPoint_spec C.frame.X).specializes (Set.mem_univ z))
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (C.ν ≫ C.ideal.subschemeι) z) (U := ⊤) trivial
  have hξU := hξ.mem_open U.isOpen hzU
  obtain ⟨g, rfl⟩ := C.exists_germMap_eq F
  let := A.X.presheaf.algebra_section_stalk (U := U) ⟨_, hξU⟩
  have := hU.isLocalization_stalk ⟨_, hξU⟩
  obtain ⟨⟨P, Q⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨_, hξU⟩).asIdeal.primeCompl g
  have hsp : ∀ r : Γ(A.X, U), A.X.presheaf.stalkSpecializes hξ
      (A.X.presheaf.germ U ((C.ν ≫ C.ideal.subschemeι) z) hzU r) =
        algebraMap Γ(A.X, U) (A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι)
          (genericPoint C.frame.X))) r := fun r => by
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
    rfl
  refine ⟨A.X.presheaf.germ U _ hzU P, A.X.presheaf.germ U _ hzU Q, ?_, ?_⟩
  · rw [algebraMap_stalkMap_eq_germMap, hsp]
    exact ((IsLocalization.map_units _ Q).map (C.germMap _)).ne_zero
  · rw [algebraMap_stalkMap_eq_germMap, algebraMap_stalkMap_eq_germMap, hsp, hsp, ← map_mul,
      IsLocalization.mk'_spec']

/-- **Germs go to series of germs.** Let `θ : K(Ỹ) → K(Ỹ)⟦T⟧` have constant term the identity and send the image of every germ of `X` at the image `y` of `z` to a series over `𝒪_{Ỹ,z}`. Every germ at `z` is `e / u` with `u` a unit and `e`, `u` integral over `𝒪_{X,y}`, since `Ỹ → X` is integral, and every rational function of `Ỹ` is a quotient of images of `𝒪_{X,y}`. So the integral closure lemma (`flow_mem_range_map_of_isIntegral`, item PC.4s.1c) and the unit step (`flow_mem_range_map_of_unit`) give `θ(f) ∈ 𝒪_{Ỹ,z}⟦T⟧` for every germ `f` at `z`. -/
theorem flow_mem_range_map_of_forall (θ : C.frame.X.functionField →+* PowerSeries C.frame.X.functionField)
    (hθ : ∀ g, PowerSeries.constantCoeff (θ g) = g) (z : C.frame.X)
    (hA : ∀ g : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z), θ (C.germMap z g) ∈
      (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range)
    (F : C.frame.X.presheaf.stalk z) :
    θ (algebraMap _ C.frame.X.functionField F) ∈
      (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range := by
  have : IsIntegralHom C.ν := C.isNormalization.isIntegralHom
  have := C.frame.isIntegrallyClosed z
  let := ((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom.toAlgebra
  have hA' : ∀ g : A.X.presheaf.stalk ((C.ν ≫ C.ideal.subschemeι) z),
      θ (algebraMap _ C.frame.X.functionField (algebraMap _ (C.frame.X.presheaf.stalk z) g)) ∈
        (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range :=
    hA
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (C.ν ≫ C.ideal.subschemeι) z) (U := ⊤) trivial
  have hint : ∀ s : Γ(C.frame.X, (C.ν ≫ C.ideal.subschemeι) ⁻¹ᵁ U),
      θ (algebraMap _ C.frame.X.functionField (C.frame.X.presheaf.germ _ z hzU s)) ∈
        (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range :=
    fun s => by
      refine flow_mem_range_map_of_isIntegral _ hA' (isIntegralElem_germ _ hU hzU s) ?_
      obtain ⟨P, Q, hQ, hPQ⟩ := C.exists_mul_eq_algebraMap z
        (algebraMap _ C.frame.X.functionField (C.frame.X.presheaf.germ _ z hzU s))
      refine ⟨P, Q, fun h0 => hQ ?_, IsFractionRing.injective _ C.frame.X.functionField ?_⟩
      · rw [show ((C.ν ≫ C.ideal.subschemeι).stalkMap z).hom Q = 0 from h0, map_zero]
      · rw [map_mul]
        exact hPQ
  obtain ⟨e, t, ht, het⟩ := exists_germ_mul_eq _ hU hzU F
  exact flow_mem_range_map_of_unit _ hθ ht het (hint e) (hint t)

/-- **The flows of a closure frame are integral**, for the unscaled flow clause (`FlowStalkMap`): the flow `i` of `Z` sends the image of `𝒪_{X,y}` to series over `𝒪_{Ỹ,z}`, so it sends every germ at `z` to a series of germs (`flow_mem_range_map_of_forall`). -/
theorem flow_mem_range_map_of_flowStalkMap (hC : C.FlowStalkMap) (i : Fin C.frame.chainLength)
    (z : C.frame.X) (F : C.frame.X.presheaf.stalk z) :
    C.frame.flow i (algebraMap _ C.frame.X.functionField F) ∈
      (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range :=
  C.flow_mem_range_map_of_forall _ (C.frame.constantCoeff_flow i) z (fun g => (mem_range_map_iff _ _).2 fun m => by
    obtain ⟨h, -, h2⟩ := hC i z g m
    exact ⟨_, h2.symm⟩) F

/-- The flows of a closure frame with the unscaled flow clause are scaled integral of every level `N`. -/
theorem isScaledIntegral_flow_of_flowStalkMap (hC : C.FlowStalkMap) (i : Fin C.frame.chainLength) (N : ℕ) :
    C.frame.IsScaledIntegral (C.frame.flow i) N :=
  fun z _ _ F => mem_scaledSubring.1 (mem_scaledSubring_of_map (C.flow_mem_range_map_of_flowStalkMap hC i z F))

/-- **The chain conditions on closure frames**, for the unscaled flow clause (`FlowStalkMap`). A closure frame `Z` of a frame `A` with the chain conditions has the chain conditions. The torus expansion exists for every link frame (PC.2). The flow `i` of `Z` is a coaction of the law `X + Y + c_Z X Y`, where `c_Z` is the image in `K(Ỹ)` of the germ of the constant `c` of the flow `θ_{i'}` of `A` at the image of the generic point of `Ỹ`. -/
theorem chainConditions_of_flowStalkMap (hC : C.FlowStalkMap) (hA : A.ChainConditions)
    (hrad : ∀ i, ∃ N : ℕ, C.frame.radius i = Real.exp (-(N : ℝ))) :
    C.frame.ChainConditions := by
  refine ⟨C.frame.exists_isTorusExpansion, fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, hc, hθ⟩ := hA.groupLaw (C.flowIndex i)
    obtain ⟨a, ha⟩ := hc ((C.ν ≫ C.ideal.subschemeι) (genericPoint C.frame.X))
    exact ⟨_, C.isRegularRatAt_germMap hc a ha, C.isGroupLawCoaction_flow_of_flowStalkMap hC i hθ a ha⟩
  · obtain ⟨N, hN⟩ := hrad i
    exact ⟨N, hN, C.isScaledIntegral_flow_of_flowStalkMap hC i N⟩

end ClosureFrame

end LinkFrame

end Singularity
