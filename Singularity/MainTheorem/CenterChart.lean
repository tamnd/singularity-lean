/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.CenterLift
import Singularity.MainTheorem.SmallDim
import Singularity.Statements.Embedded

/-!
# The chart at the center of a valuation

This file proves the second part of Step 4 of the proof of Corollary 22.2.5 of Volume 10 (local uniformization). Let `A ⊆ K` be an affine model of `K/k` and `V ⊇ A` a valuation ring of `K`. Let `σ : W ⟶ Spec A` be a morphism of finite type from an integral scheme that is an isomorphism over a nonempty open set, and let `l : Spec V ⟶ W` lift `Spec V ⟶ Spec A` (`Singularity.exists_valuationSubring_lift_spec`). Let `w` be the image of the closed point and `U'` an affine open set that contains it. Then `l` gives a ring map `Γ(W, U') ⟶ V`, which is injective, and its image `B` is an affine model with `A ⊆ B ⊆ V`. The stalk of `W` at `w` maps isomorphically onto the local ring of `B` at the center of `V`, as a subring of `K`. This is the identification `𝒪_{W,w} = B_{m_V ∩ B}` of the book.

## Main results

* `Singularity.primeIdealOf_top_Spec`: the prime of `Γ(Spec R, ⊤)` at a point of `Spec R`.
* `Singularity.sectionVal`: the ring map `Γ(W, U) → K` of pulling back sections along `l`, for an open set `U` that contains `w`.
* `Singularity.mem_primeIdealOf_iff`: a section over an affine open set lies in the prime at `w` exactly when its value is less than `1`.
* `Singularity.eq_genericPoint_of_lift`: `l` maps the generic point of `Spec V` to the generic point of `W`.
* `Singularity.sectionVal_injective`: the pull back of sections along `l` is injective on an affine open set that contains `w`.
* `Singularity.exists_stalk_equiv_centerLocalRing`: the affine model `B`, the image of `sectionVal` on `U'`, and the isomorphism of the stalk at `w` with the local ring of `B` at the center of `V`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

/-- The map on global sections of a morphism `Spec S ⟶ Spec R` that is `Spec.map f` is `f`. -/
theorem appLE_top_ΓSpecIso {R S : CommRingCat.{u}} {f : R ⟶ S} {g : Spec S ⟶ Spec R}
    (hg : g = Spec.map f) (e) :
    g.appLE ⊤ ⊤ e ≫ (Scheme.ΓSpecIso S).hom = (Scheme.ΓSpecIso R).hom ≫ f := by
  subst hg
  rw [show (Spec.map f).appLE ⊤ ⊤ e = (Spec.map f).app ⊤ from (Spec.map f).appLE_eq_app]
  exact Scheme.ΓSpecIso_naturality f

/-- The prime of `Γ(Spec R, ⊤)` at a point `x` of `Spec R` is the inverse image of `x` under the isomorphism `Γ(Spec R, ⊤) ≅ R`. -/
theorem primeIdealOf_top_Spec {R : CommRingCat.{u}} (x : Spec R) :
    ((isAffineOpen_top (Spec R)).primeIdealOf ⟨x, trivial⟩).asIdeal =
      x.asIdeal.comap (Scheme.ΓSpecIso R).hom.hom := by
  have h := congrArg PrimeSpectrum.asIdeal
    ((isAffineOpen_top (Spec R)).fromSpec_primeIdealOf ⟨x, trivial⟩)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  change Ideal.comap (Scheme.ΓSpecIso R).inv.hom _ = x.asIdeal at h
  rw [← h, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
    Ideal.comap_id]

variable {K : Type u} [Field K] {V : ValuationSubring K} {W : Scheme.{u}} {l : Spec (.of V) ⟶ W}

/-- The ring map `Γ(W, U) → K` of a morphism `l : Spec V ⟶ W` whose closed point lies in `U`: the pull back of sections along `l`, followed by `Γ(Spec V, ⊤) ≅ V ⊆ K`. -/
noncomputable def sectionVal (l : Spec (.of V) ⟶ W) {U : W.Opens} (hU : l (closedPoint V) ∈ U) :
    Γ(W, U) →+* K :=
  (algebraMap V K).comp (l.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem l hU).ge ≫
    (Scheme.ΓSpecIso (.of V)).hom).hom

theorem sectionVal_mem {U : W.Opens} (hU : l (closedPoint V) ∈ U) (x : Γ(W, U)) :
    sectionVal l hU x ∈ V :=
  ((l.appLE U ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem l hU).ge ≫
    (Scheme.ΓSpecIso (.of V)).hom).hom x).2

/-- `sectionVal` is compatible with the pull back of sections along a morphism `b : W' ⟶ W`. -/
theorem sectionVal_appLE {W' : Scheme.{u}} (b : W' ⟶ W) {l' : Spec (.of V) ⟶ W'} (hl : l' ≫ b = l)
    {U : W.Opens} {U' : W'.Opens} (e : U' ≤ b ⁻¹ᵁ U) (hU : l (closedPoint V) ∈ U)
    (hU' : l' (closedPoint V) ∈ U') (x : Γ(W, U)) :
    sectionVal l' hU' ((b.appLE U U' e).hom x) = sectionVal l hU x := by
  subst hl
  exact congrArg (fun φ => algebraMap V K ((φ ≫ (Scheme.ΓSpecIso (.of V)).hom).hom x))
    (Scheme.Hom.appLE_comp_appLE l' b U U' ⊤ e
      (Scheme.preimage_eq_top_of_closedPoint_mem l' hU').ge)

/-- For `l = Spec V ⟶ Spec A` given by `A ⊆ V`, `sectionVal` on `Γ(Spec A, ⊤)` is `Γ(Spec A, ⊤) ≅ A ⊆ K`. -/
theorem sectionVal_spec {A : Type u} [CommRing A] [Algebra A K] {hAV : ∀ a : A, algebraMap A K a ∈ V}
    {l : Spec (.of V) ⟶ Spec (.of A)}
    (hl : l = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)))
    (hU : l (closedPoint V) ∈ (⊤ : (Spec (.of A)).Opens)) (t : Γ(Spec (.of A), ⊤)) :
    sectionVal l hU t = algebraMap A K ((Scheme.ΓSpecIso (.of A)).hom t) :=
  congrArg (fun φ => algebraMap V K (φ.hom t)) (appLE_top_ΓSpecIso hl _)

/-- Let `l : Spec V ⟶ W` lift `Spec V ⟶ Spec A` along `σ : W ⟶ Spec A`. Then `sectionVal` maps the pull back of `t ∈ Γ(Spec A, ⊤)` to the image of `t` in `A ⊆ K`. -/
theorem sectionVal_pullback {A : Type u} [CommRing A] [Algebra A K]
    {hAV : ∀ a : A, algebraMap A K a ∈ V} {σ : W ⟶ Spec (.of A)}
    (hl : l ≫ σ = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)))
    {U : W.Opens} (hU : l (closedPoint V) ∈ U) (t : Γ(Spec (.of A), ⊤)) :
    sectionVal l hU ((σ.appLE ⊤ U (le_top.trans_eq σ.preimage_top.symm)).hom t) =
      algebraMap A K ((Scheme.ΓSpecIso (.of A)).hom t) := by
  exact (sectionVal_appLE σ hl (U := ⊤) (le_top.trans_eq σ.preimage_top.symm) trivial hU t).trans
    (sectionVal_spec rfl trivial t)

/-- The prime of `Γ(W, U)` at the image under `l` of a point `x` of `Spec V` is the inverse image of `x` under the pull back of sections along `l`. -/
theorem primeIdealOf_eq_comap {U : W.Opens} (hU : IsAffineOpen U) (hw : l (closedPoint V) ∈ U)
    (x : Spec (.of V)) :
    (hU.primeIdealOf ⟨l x, (Scheme.preimage_eq_top_of_closedPoint_mem l hw).ge
      (Set.mem_univ x)⟩).asIdeal = x.asIdeal.comap (l.appLE U ⊤
        (Scheme.preimage_eq_top_of_closedPoint_mem l hw).ge ≫ (Scheme.ΓSpecIso (.of V)).hom).hom := by
  rw [← IsAffineOpen.comap_primeIdealOf_appLE U hU ⊤ (isAffineOpen_top _)
    (Scheme.preimage_eq_top_of_closedPoint_mem l hw).ge (Set.mem_univ x)]
  change Ideal.comap _ _ = _
  rw [primeIdealOf_top_Spec, Ideal.comap_comap]
  rfl

/-- A section over an affine open set `U` lies in the prime at the image of the closed point of `Spec V` exactly when its value is less than `1`. -/
theorem mem_primeIdealOf_iff {U : W.Opens} (hU : IsAffineOpen U) (hw : l (closedPoint V) ∈ U)
    (x : Γ(W, U)) :
    x ∈ (hU.primeIdealOf ⟨_, hw⟩).asIdeal ↔ V.valuation (sectionVal l hw x) < 1 := by
  rw [primeIdealOf_eq_comap hU hw (closedPoint V), Ideal.mem_comap]
  change _ ∈ maximalIdeal V ↔ _
  exact V.valuation_lt_one_iff _

section Generic

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra A K] [IsFractionRing A K]
  {hAV : ∀ a : A, algebraMap A K a ∈ V} {σ : W ⟶ Spec (.of A)} {U : (Spec (.of A)).Opens}

/-- **The generic point goes to the generic point.** Let `σ : W ⟶ Spec A` be an isomorphism over a nonempty open set `U`, and let `l : Spec V ⟶ W` lift `Spec V ⟶ Spec A`. Then `l` maps the generic point of `Spec V` to the generic point of `W`. Both map to the generic point of `Spec A`, which lies in `U`, and `σ` is injective over `U`. -/
theorem eq_genericPoint_of_lift [IsIntegral W] [IsIso (σ ∣_ U)]
    (hU : (U : Set (Spec (.of A))).Nonempty)
    (hl : l ≫ σ = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)))
    {η : Spec (.of V)} (hη : η.asIdeal = ⊥) : l η = genericPoint W := by
  have hσ : ∀ y : W, σ y = genericPoint (Spec (.of A)) → y ∈ σ ⁻¹ᵁ U := fun y hy => by
    change σ y ∈ U
    rw [hy]
    exact ((genericPoint_spec _).mem_open_set_iff U.2).mpr (by simpa using hU)
  have h1 : σ (l η) = genericPoint (Spec (.of A)) := by
    rw [← Scheme.Hom.comp_apply, hl, Spec.map_apply, genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap _ η.asIdeal = ⊥
    rw [hη, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp fun a b h =>
      IsFractionRing.injective A K (congrArg Subtype.val h)
  have h2 : σ (genericPoint W) = genericPoint (Spec (.of A)) :=
    ((h1 ▸ (genericPoint_specializes (l η)).map σ.continuous).antisymm
      (genericPoint_specializes _)).eq
  have h3 := (σ ∣_ U).isOpenEmbedding.injective
    (a₁ := ⟨l η, hσ _ h1⟩) (a₂ := ⟨genericPoint W, hσ _ h2⟩)
    (Subtype.ext ((morphismRestrict_base_coe σ U ⟨l η, hσ _ h1⟩).trans
      (h1.trans (h2.symm.trans (morphismRestrict_base_coe σ U ⟨genericPoint W, hσ _ h2⟩).symm))))
  exact congrArg Subtype.val h3

/-- Let `σ : W ⟶ Spec A` be an isomorphism over a nonempty open set, with `W` integral, and let `l : Spec V ⟶ W` lift `Spec V ⟶ Spec A`. Then the pull back of sections along `l` is injective on each affine open set that contains the image of the closed point: its kernel is the prime at the generic point of `W`, which is `0`. -/
theorem sectionVal_injective [IsIntegral W] [IsIso (σ ∣_ U)]
    (hU : (U : Set (Spec (.of A))).Nonempty)
    (hl : l ≫ σ = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)))
    {U' : W.Opens} (hU' : IsAffineOpen U') (hw : l (closedPoint V) ∈ U') :
    Function.Injective (sectionVal l hw) := by
  have : Nonempty U' := ⟨⟨_, hw⟩⟩
  have hη := congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of V))
  have hker := primeIdealOf_eq_comap hU' hw (genericPoint (Spec (.of V)))
  have e1 : hU'.primeIdealOf ⟨l (genericPoint (Spec (.of V))),
      (Scheme.preimage_eq_top_of_closedPoint_mem l hw).ge (Set.mem_univ _)⟩ =
        genericPoint (Spec Γ(W, U')) := by
    rw [← hU'.primeIdealOf_genericPoint]
    congr 1
    exact Subtype.ext (eq_genericPoint_of_lift hU hl hη)
  rw [hη, e1, genericPoint_eq_bot_of_affine] at hker
  intro a b hab
  refine (RingHom.injective_iff_ker_eq_bot (l.appLE U' ⊤
    (Scheme.preimage_eq_top_of_closedPoint_mem l hw).ge ≫ (Scheme.ΓSpecIso (.of V)).hom).hom).mpr
      ?_ (Subtype.val_injective hab)
  rw [RingHom.ker_eq_comap_bot]
  exact hker.symm

end Generic

variable {k : Type u} [Field k] [Algebra k K] {A : Subalgebra k K}
  {hAV : ∀ a : A, algebraMap A K a ∈ V} {σ : W ⟶ Spec (.of A)} {U : (Spec (.of A)).Opens}

/-- **The chart at the center.** Let `A` be an affine model of `K/k` and `V ⊇ A` a valuation ring of `K`. Let `σ : W ⟶ Spec A` be a morphism of finite type from an integral scheme that is an isomorphism over a nonempty open set, and let `l : Spec V ⟶ W` lift `Spec V ⟶ Spec A`, with `w` the image of the closed point. Then there is an affine model `B` with `A ⊆ B ⊆ V` whose local ring at the center of `V`, as a subring `R` of `K`, is isomorphic to the stalk of `W` at `w`. The isomorphism maps the image of each `a ∈ A` to `a`. -/
theorem exists_stalk_equiv_centerLocalRing (hA : IsAffineModel A) [IsIntegral W]
    [LocallyOfFiniteType σ] [IsIso (σ ∣_ U)] (hU : (U : Set (Spec (.of A))).Nonempty)
    (hl : l ≫ σ = Spec.map (CommRingCat.ofHom ((algebraMap A K).codRestrict V hAV)))
    {U' : W.Opens} (hU' : IsAffineOpen U') (hw : l (closedPoint V) ∈ U') :
    ∃ (B : Subalgebra k K) (R : Subring K) (e : W.presheaf.stalk (l (closedPoint V)) ≃+* R),
      A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧ (R : Set K) = centerLocalRing V B ∧
      (∀ b, b ∈ B ↔ ∃ x, sectionVal l hw x = b) ∧
        ∀ t : Γ(Spec (.of A), ⊤), ((e (σ.stalkMap _
          ((Spec (.of A)).presheaf.germ ⊤ _ trivial t)) : R) : K) =
            (((Scheme.ΓSpecIso (.of A)).hom t : A) : K) := by
  have := hA.2
  have : Nonempty U' := ⟨⟨_, hw⟩⟩
  have htop : l ⁻¹ᵁ U' = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem l hw
  set w := l (closedPoint V)
  set σ' := σ.appLE ⊤ U' (le_top.trans_eq σ.preimage_top.symm)
  set χ := l.appLE U' ⊤ htop.ge ≫ (Scheme.ΓSpecIso (.of V)).hom
  let ψ : Γ(W, U') →+* K := sectionVal l hw
  have hψσ : ∀ t, ψ (σ'.hom t) = (((Scheme.ΓSpecIso (.of A)).hom t : A) : K) :=
    sectionVal_pullback hl hw
  have hψinj : Function.Injective ψ := sectionVal_injective hU hl hU' hw
  -- The stalk at `w` is the localization of `Γ(W, U')` at the prime of `w`.
  let _ := W.presheaf.algebra_section_stalk ⟨w, hw⟩
  have := hU'.isLocalization_stalk ⟨w, hw⟩
  set P := (hU'.primeIdealOf ⟨w, hw⟩).asIdeal
  have hPw : P = (maximalIdeal V).comap χ.hom := primeIdealOf_eq_comap hU' hw (closedPoint V)
  have hP : ∀ s, s ∈ P.primeCompl ↔ ψ s ≠ 0 ∧ (ψ s)⁻¹ ∈ V := fun s => by
    change s ∉ P ↔ _
    rw [hPw, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]
    constructor
    · rintro ⟨u, hu⟩
      have h1 : ψ s * ((u⁻¹ : Vˣ) : V) = 1 := by
        change ((χ.hom s : V) : K) * _ = 1
        rw [← hu]
        exact congrArg Subtype.val u.mul_inv
      exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1) ▸ (u⁻¹ : Vˣ).1.2⟩
    · rintro ⟨h0, hinv⟩
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  have hunit : ∀ s : P.primeCompl, IsUnit (ψ s) := fun s => ((hP s).1 s.2).1.isUnit
  let Φ : W.presheaf.stalk w →+* K := IsLocalization.lift hunit
  have hΦ : ∀ s, Φ (W.presheaf.germ U' w hw s) = ψ s := IsLocalization.lift_eq hunit
  have hΦmk : ∀ r (s : P.primeCompl), Φ (IsLocalization.mk' _ r s) = ψ r / ψ s := fun r s =>
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (mul_div_cancel₀ _ (hunit s).ne_zero).symm
  have hΦinj : Function.Injective Φ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun h => congrArg ψ (germ_injective_of_isIntegral W w hw h), fun h => congrArg _ (hψinj h)⟩
  -- The affine model `B`, the image of `Γ(W, U')`.
  let B : Subalgebra k K :=
    { ψ.range.toSubsemiring with
      algebraMap_mem' := fun c => ⟨σ'.hom ((Scheme.ΓSpecIso (.of A)).inv (algebraMap k A c)), by
        rw [hψσ, Iso.inv_hom_id_apply]
        rfl⟩ }
  have hmemB : ∀ b, b ∈ B ↔ ∃ s, ψ s = b := fun _ => Iff.rfl
  have hAB : A ≤ B := fun a ha => ⟨σ'.hom ((Scheme.ΓSpecIso (.of A)).inv ⟨a, ha⟩), by
    rw [hψσ, Iso.inv_hom_id_apply]⟩
  have hBV : ∀ b ∈ B, b ∈ V := by
    rintro _ ⟨s, rfl⟩
    exact sectionVal_mem hw s
  have hBfg : B.FG := by
    obtain ⟨S, hS⟩ := hA.1
    have hft : σ'.hom.FiniteType := HasRingHomProperty.appLE @LocallyOfFiniteType σ ‹_›
      ⟨⊤, isAffineOpen_top _⟩ ⟨U', hU'⟩ _
    let _ := σ'.hom.toAlgebra
    obtain ⟨T, hT⟩ := hft.out
    refine Subalgebra.fg_def.2 ⟨_, S.finite_toSet.union (T.finite_toSet.image ψ), ?_⟩
    refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · rintro _ (h | ⟨s, -, rfl⟩)
      · exact hAB (hS ▸ Algebra.subset_adjoin h)
      · exact ⟨s, rfl⟩
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ Algebra.adjoin Γ(Spec (.of A), ⊤) (T : Set Γ(W, U')) := hT ▸ Algebra.mem_top
    induction hs using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
    | algebraMap r =>
      change ψ (σ'.hom r) ∈ _
      rw [hψσ]
      exact Algebra.adjoin_mono Set.subset_union_left (hS ▸ ((Scheme.ΓSpecIso (.of A)).hom r).2)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hrange : Set.range Φ = centerLocalRing V B := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
      obtain ⟨h0, hinv⟩ := (hP s).1 s.2
      exact ⟨ψ r, ⟨r, rfl⟩, ψ s, ⟨s, rfl⟩, h0, hinv, hΦmk r s⟩
    · rintro ⟨_, ⟨r, rfl⟩, _, ⟨t, rfl⟩, h0, hinv, rfl⟩
      exact ⟨IsLocalization.mk' _ r ⟨t, (hP t).2 ⟨h0, hinv⟩⟩, hΦmk r _⟩
  refine ⟨B, Φ.range, RingEquiv.ofBijective Φ.rangeRestrict
    ⟨fun x y h => hΦinj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩, hAB,
    ⟨hBfg, isFractionRing_of_le hAB⟩, hBV, by rw [RingHom.coe_range, hrange], hmemB, fun t => ?_⟩
  change Φ _ = _
  have h₁ : W.presheaf.germ U' w hw (σ'.hom t) =
      σ.stalkMap w ((Spec (.of A)).presheaf.germ ⊤ (σ w) trivial t) := by
    rw [Scheme.Hom.germ_stalkMap_apply σ ⊤ w trivial t]
    simp only [σ', Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    exact W.presheaf.germ_res_apply _ _ _ _
  rw [← h₁, hΦ, hψσ]

end Singularity
