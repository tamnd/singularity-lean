/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ComponentGlue
import Singularity.Scheme.FiniteBirationalBlowup
import Singularity.Scheme.NormalizedBlowupCompositeNormal

/-!
# Proposition 6.2.9 for a normal scheme that is not integral

Proposition 6.2.9 of Volume 10 is stated for a normal Noetherian scheme `X`, and its proof begins with "we may assume that `X` is integral". This file makes that reduction for part 3 and for the last claim of part 1, and gives part 3 for a quasi-excellent `X` given Theorem 6.2.4. Part 2 holds on any locally Noetherian `X` (`IsNormalizedBlowup.comap_integralClosurePowSheaf_eq_pow`), and the rest of part 1 is affine local. So the whole proposition rests only on Theorem 6.2.4.

Let `X` be a Noetherian scheme whose local rings are integrally closed domains. It is covered by finitely many integral open sets `V` (`exists_finset_isIntegral_open`), and the hypotheses restrict to each of them (`normalizedBlowupHypotheses_restrict`).

1. An affine open of `V` is an affine open of `X` with the same ring of sections, so the bound `e` of Step 3 on each `V` gives one on `X` (`exists_integralClosurePow_succ_eq_of_isDomain`).
2. The integral closure of `J ^ d` commutes with restriction to `V` (`comap_integralClosurePowSheaf`), and blowups are local on the target (`isBlowup_of_iSup_eq_top`). So the normalized blowup is the blowup along the integral closure of `J ^ d` for `d` beyond the largest of the bounds on the `V` (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain`).
3. For the last claim of part 1 only the local rings of the blowup matter, so it is enough that each point of `X` has an integral open neighbourhood (`exists_isIntegral_open_of_isDomain`); this needs `X` only locally Noetherian. The hypothesis that the powers of `J` are integrally closed passes to a basic open inside that neighbourhood, since the integral closure commutes with localization (`IsBlowup.isNormalizedBlowup_of_integralClosurePow_le_of_isDomain`).

## Main results

* `Singularity.IsBlowupOver.isIso_of_comp_eq`: a morphism of blowups over an open set is an isomorphism.
* `Singularity.isBlowup_of_iSup_eq_top`: being the blowup along `D` is local on the target.
* `Singularity.comap_integralClosurePowSheaf`: the integral closure of a power commutes with restriction to an open set.
* `Singularity.exists_integralClosurePow_succ_eq_of_isDomain`: Step 3 of the proof of Proposition 6.2.9, with a uniform bound.
* `Singularity.IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain`: Proposition 6.2.9(3) for `X` with universally finite normalizations locally.
* `Singularity.IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isQuasiExcellent`: Proposition 6.2.9(3) for a quasi-excellent `X`, given Theorem 6.2.4.
* `Singularity.integralClosurePow_le_pow_affineBasicOpen`, `Singularity.integralClosurePow_le_pow_comap_ι`: integrally closed powers pass to basic opens and to open sets.
* `Singularity.IsBlowup.isNormalizedBlowup_of_integralClosurePow_le_of_isDomain`: Proposition 6.2.9(1), the last claim, for `X` that need not be integral.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- A morphism `k` between two blowups `f` and `f'` of the open set `U` of `X` along `D`, with `k ≫ f' = f`, is an isomorphism: it is the isomorphism of `IsBlowupOver.exists_iso` by the uniqueness of lifts. -/
theorem IsBlowupOver.isIso_of_comp_eq {Y Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X}
    {D : X.IdealSheafData} {U : X.Opens} (hf : IsBlowupOver f D U) (hf' : IsBlowupOver f' D U)
    (k : Y ⟶ Y') (hk : k ≫ f' = f) : IsIso k := by
  have := hf.locallyNoetherian
  obtain ⟨e, he⟩ := hf.exists_iso hf'
  obtain rfl : k = e.hom := hf'.hom_ext (by rw [hk]; exact hf.invertible) (hk.trans he.symm)
  infer_instance

/-- **Blowups are local on the target.** Let `X` be locally Noetherian and let the open sets `U i` cover `X`. If for every `i` the restriction `ρ⁻¹(U i) ⟶ U i` of `ρ : W ⟶ X` is the blowup of `U i` along the inverse image of `D`, then `ρ` is the blowup of `X` along `D`.

The scheme `W` is locally Noetherian and the inverse image of `D` on it is invertible, since both hold on the open sets `ρ⁻¹(U i)`. So `ρ` factors as `α ≫ b` through the blowup `b`. Over `U i`, both `ρ⁻¹(U i)` and `b⁻¹(U i)` are blowups of the open set `U i`, so `α` is an isomorphism over each `U i`. -/
theorem isBlowup_of_iSup_eq_top [IsLocallyNoetherian X] {W : Scheme.{u}} {ρ : W ⟶ X}
    {D : X.IdealSheafData} {ι : Type*} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsBlowup (ρ ∣_ U i) (D.comap (U i).ι)) : IsBlowup ρ D := by
  have hover : ∀ i, IsBlowupOver ((ρ ⁻¹ᵁ U i).ι ≫ ρ) D (U i) := fun i => by
    have := IsBlowup.isBlowupOver_comp (U i).ι (h i)
    rwa [morphismRestrict_ι, Scheme.Opens.opensRange_ι] at this
  have : IsLocallyNoetherian W :=
    (isLocallyNoetherian_iff_openCover
      (W.openCoverOfIsOpenCover _ (ρ.iSup_preimage_eq_top hU))).2
      fun i => (hover i).locallyNoetherian
  have hcover : ∀ w : W, ∃ i, ∃ v : ρ ⁻¹ᵁ U i, (ρ ⁻¹ᵁ U i).ι v = w := fun w => by
    have hw : ρ w ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hw
    exact ⟨i, ⟨w, hi⟩, rfl⟩
  obtain ⟨B, b, hb⟩ := exists_isBlowup D
  obtain ⟨α, hα, -⟩ := hb.universal W ρ
    (isInvertibleInverseImage_of_cover _ hcover fun i => (hover i).invertible)
  have : IsIso α := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
      (fun i => b ⁻¹ᵁ U i) (b.iSup_preimage_eq_top hU) fun i => ?_
    have key : ∀ V : W.Opens, V = ρ ⁻¹ᵁ U i → IsBlowupOver (V.ι ≫ ρ) D (U i) := by
      rintro V rfl
      exact hover i
    refine (key (α ⁻¹ᵁ b ⁻¹ᵁ U i) (by rw [← hα, Scheme.Hom.comp_preimage])).isIso_of_comp_eq
      (hb.restrict (U i)) (α ∣_ b ⁻¹ᵁ U i) ?_
    rw [morphismRestrict_ι_assoc, hα]
  rw [← hα]
  exact hb.iso_hom_comp (asIso α)

/-- The integral closure of `I ^ n` commutes with the inverse image along a ring isomorphism `φ` with inverse `ψ`. -/
theorem Algebra.integralClosurePow_comap {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (ψ : B →+* A) (hφψ : ∀ b, φ (ψ b) = b) (hψφ : ∀ a, ψ (φ a) = a) (I : Ideal B) (n : ℕ) :
    Algebra.integralClosurePow (I.comap φ) n = (Algebra.integralClosurePow I n).comap φ := by
  ext a
  refine ⟨fun ha => Algebra.integralClosurePow_mono Ideal.map_comap_le n
    (Algebra.map_mem_integralClosurePow φ ha), fun ha => ?_⟩
  have hI : I.map ψ ≤ I.comap φ := Ideal.map_le_iff_le_comap.2 fun b hb => by
    change φ (ψ b) ∈ I
    rwa [hφψ]
  have := Algebra.map_mem_integralClosurePow ψ (Ideal.mem_comap.1 ha)
  rw [hψφ] at this
  exact Algebra.integralClosurePow_mono hI n this

/-- The integral closure of `J ^ d` commutes with restriction to an open set `V`: on an affine open of `V` both are the integral closure of the `d`-th power of the sections of `J`, transported along the isomorphism of rings of sections. -/
theorem comap_integralClosurePowSheaf (J : X.IdealSheafData) (d : ℕ) (V : X.Opens) :
    (integralClosurePowSheaf J d).comap V.ι = integralClosurePowSheaf (J.comap V.ι) d := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, integralClosurePowSheaf_ideal,
    integralClosurePowSheaf_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Algebra.integralClosurePow_comap _ (V.ι.appIso U).hom.hom
    (Iso.hom_inv_id_apply (V.ι.appIso U)) (Iso.inv_hom_id_apply (V.ι.appIso U)) _ d).symm

/-- **Step 3 of the proof of Proposition 6.2.9 of Volume 10** for a scheme that need not be integral. Let `X` be a Noetherian scheme with universally finite normalizations locally, whose local rings are integrally closed domains, and let `J` be an ideal sheaf with nowhere dense support. There is `e ≥ 1` such that each point of `X` lies in an affine open `U` on which the integral closure of `J(U) ^ (n + 1)` is `J(U)` times that of `J(U) ^ n` for every `n ≥ e`.

On each of finitely many integral open sets `V` covering `X` this is the integral case (`exists_integralClosurePow_succ_eq_of_isNowhereDense`), and an affine open `U` of `V` is an affine open of `X` whose ring of sections is that of `U`. -/
theorem exists_integralClosurePow_succ_eq_of_isDomain [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X) (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) :
    ∃ e ≥ 1, ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ n ≥ e,
      Algebra.integralClosurePow (J.ideal U) (n + 1) =
        J.ideal U * Algebra.integralClosurePow (J.ideal U) n := by
  obtain ⟨V, t, hV, ht⟩ := exists_finset_isIntegral_open hD
  have hloc : ∀ x, ∃ e ≥ 1, ∀ v : V x, ∃ U : X.affineOpens, v.1 ∈ U.1 ∧ ∀ n ≥ e,
      Algebra.integralClosurePow (J.ideal U) (n + 1) =
        J.ideal U * Algebra.integralClosurePow (J.ideal U) n := fun x => by
    have := hV x
    obtain ⟨_, hNV, -, hJV⟩ := normalizedBlowupHypotheses_restrict hN hX hJ (V x)
    obtain ⟨e, he1, he⟩ := exists_integralClosurePow_succ_eq_of_isNowhereDense hNV hJV
    refine ⟨e, he1, fun v => ?_⟩
    obtain ⟨U, hvU, hU⟩ := he v
    have hs : Function.Surjective ((V x).ι.appIso U).inv.hom := fun b =>
      ⟨((V x).ι.appIso U).hom b, Iso.hom_inv_id_apply ((V x).ι.appIso U) b⟩
    refine ⟨⟨(V x).ι ''ᵁ U.1, U.2.image_of_isOpenImmersion _⟩, ⟨v, hvU, rfl⟩, fun n hn => ?_⟩
    have h := congrArg (Ideal.map ((V x).ι.appIso U).inv.hom) (hU n hn)
    rwa [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Algebra.integralClosurePow_comap _ ((V x).ι.appIso U).hom.hom
        (Iso.hom_inv_id_apply ((V x).ι.appIso U)) (Iso.inv_hom_id_apply ((V x).ι.appIso U)),
      Algebra.integralClosurePow_comap _ ((V x).ι.appIso U).hom.hom
        (Iso.hom_inv_id_apply ((V x).ι.appIso U)) (Iso.inv_hom_id_apply ((V x).ι.appIso U)),
      Ideal.map_mul, Ideal.map_comap_of_surjective _ hs, Ideal.map_comap_of_surjective _ hs,
      Ideal.map_comap_of_surjective _ hs] at h
  choose e he1 he using hloc
  refine ⟨max 1 (t.sup e), le_max_left _ _, fun x => ?_⟩
  have hx : x ∈ ⨆ y : t, V y.1 := by
    rw [ht]
    trivial
  obtain ⟨y, hy⟩ := Opens.mem_iSup.1 hx
  obtain ⟨U, hU, hUe⟩ := he y.1 ⟨x, hy⟩
  exact ⟨U, hU, fun n hn => hUe n ((Finset.le_sup y.2).trans ((le_max_right _ _).trans hn))⟩

/-- **Proposition 6.2.9(3) of Volume 10** for a scheme that need not be integral. Let `X` be a Noetherian scheme with universally finite normalizations locally, for example locally of finite type over a field, whose local rings are integrally closed domains, and let `J` be an ideal sheaf whose support is nowhere dense. Let `ρ : Y ⟶ X` be the normalized blowup along `J`. There is `e ≥ 1` such that for every `d ≥ e` the morphism `ρ` is the blowup along the integral closure of `J ^ d`, and the inverse image of this ideal sheaf on `Y` is the `d`-th power of the inverse image of `J`.

Over each of finitely many integral open sets `V` covering `X`, the restriction of `ρ` is the normalized blowup of `V` along `J|_V`, and the integral case (`IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf`) gives a bound. The largest of these bounds works on each `V`, and blowups are local on the target. -/
theorem IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isDomain [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X) (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Y : Scheme.{u}} {ρ : Y ⟶ X}
    (hρ : IsNormalizedBlowup ρ J) :
    ∃ e, 0 < e ∧ ∀ d ≥ e, IsBlowup ρ (integralClosurePowSheaf J d) ∧
      (integralClosurePowSheaf J d).comap ρ = J.comap ρ ^ d := by
  obtain ⟨V, t, hV, ht⟩ := exists_finset_isIntegral_open hD
  have hloc : ∀ x, ∃ e, ∀ d ≥ e,
      IsBlowup (ρ ∣_ V x) ((integralClosurePowSheaf J d).comap (V x).ι) := fun x => by
    have := hV x
    obtain ⟨_, hNV, hXV, hJV⟩ := normalizedBlowupHypotheses_restrict hN hX hJ (V x)
    obtain ⟨e, -, he⟩ :=
      (hρ.morphismRestrict (V x)).exists_isBlowup_integralClosurePowSheaf hNV hXV hJV
    refine ⟨e, fun d hd => ?_⟩
    rw [comap_integralClosurePowSheaf]
    exact (he d hd).1
  choose e he using hloc
  have := hρ.isLocallyNoetherian
  refine ⟨max 1 (t.sup e), Nat.one_pos.trans_le (le_max_left _ _), fun d hd =>
    ⟨isBlowup_of_iSup_eq_top (fun x : t => V x.1) ht fun x =>
      he x.1 d ((Finset.le_sup x.2).trans ((le_max_right _ _).trans hd)),
    hρ.comap_integralClosurePowSheaf_eq_pow hJ d⟩⟩

/-- **Proposition 6.2.9(3) of Volume 10** for a quasi-excellent scheme. Let `X` be a Noetherian scheme covered by affine opens with quasi-excellent rings of sections, whose local rings are integrally closed domains, and let `J` be an ideal sheaf whose support is nowhere dense. Let `ρ : Y ⟶ X` be the normalized blowup along `J`. Given Theorem 6.2.4 (`FiniteNormalizationOverQuasiExcellent`), there is `e ≥ 1` such that for every `d ≥ e` the morphism `ρ` is the blowup along the integral closure of `J ^ d`, and the inverse image of this ideal sheaf on `Y` is the `d`-th power of the inverse image of `J`. -/
theorem IsNormalizedBlowup.exists_isBlowup_integralClosurePowSheaf_of_isQuasiExcellent
    [IsNoetherian X] (h624 : FiniteNormalizationOverQuasiExcellent.{u})
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U))
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {Y : Scheme.{u}} {ρ : Y ⟶ X}
    (hρ : IsNormalizedBlowup ρ J) :
    ∃ e, 0 < e ∧ ∀ d ≥ e, IsBlowup ρ (integralClosurePowSheaf J d) ∧
      (integralClosurePowSheaf J d).comap ρ = J.comap ρ ^ d :=
  hρ.exists_isBlowup_integralClosurePowSheaf_of_isDomain (.of_isQuasiExcellent h624 hQE) hD hX hJ

/-- Let `U` be an affine open of `X` on which the integral closure of every power of `J(U)` is that power. The same holds on each basic open `D(f)` of `U`, since `Γ(X, D(f))` is the localization `Γ(X, U)_f` and the integral closure commutes with localization (`Algebra.map_integralClosurePow`). -/
theorem integralClosurePow_le_pow_affineBasicOpen {J : X.IdealSheafData} {U : X.affineOpens}
    (hU : ∀ n, Algebra.integralClosurePow (J.ideal U) n ≤ J.ideal U ^ n) (f : Γ(X, U.1))
    (n : ℕ) : Algebra.integralClosurePow (J.ideal (X.affineBasicOpen f)) n ≤
      J.ideal (X.affineBasicOpen f) ^ n := by
  have := U.2.isLocalization_basicOpen f
  rw [← J.map_ideal_basicOpen U f]
  change Algebra.integralClosurePow
      ((J.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f))) n ≤
    (J.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen f)) ^ n
  rw [← Algebra.map_integralClosurePow (Submonoid.powers f), ← Ideal.map_pow]
  exact Ideal.map_mono (hU n)

/-- Let `W` be an affine open of `X` on which the integral closure of every power of `J(W)` is that power, and let `W'` be an affine open of the open set `V` with image `W`. Then the same holds for the inverse image of `J` on `V` at `W'`, since the rings of sections of `W'` and `W` are isomorphic. -/
theorem integralClosurePow_le_pow_comap_ι {J : X.IdealSheafData} {V : X.Opens}
    {W : X.affineOpens} (hW : ∀ n, Algebra.integralClosurePow (J.ideal W) n ≤ J.ideal W ^ n)
    (W' : V.toScheme.affineOpens) (hW' : V.ι ''ᵁ W'.1 = W.1) (n : ℕ) :
    Algebra.integralClosurePow ((J.comap V.ι).ideal W') n ≤ (J.comap V.ι).ideal W' ^ n := by
  obtain rfl : (⟨V.ι ''ᵁ W'.1, W'.2.image_of_isOpenImmersion V.ι⟩ : X.affineOpens) = W :=
    Subtype.ext hW'
  let e := V.ι.appIso W'.1
  have hs : Function.Surjective e.inv.hom := fun b => ⟨e.hom b, Iso.hom_inv_id_apply e b⟩
  have hi : Function.Injective e.inv.hom := fun a a' h => by
    simpa using congrArg e.hom.hom h
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Algebra.integralClosurePow_comap _ e.hom.hom (Iso.hom_inv_id_apply e)
      (Iso.inv_hom_id_apply e)]
  have key : ∀ I : Ideal Γ(X, V.ι ''ᵁ W'.1), (I ^ n).comap e.inv.hom = I.comap e.inv.hom ^ n :=
    fun I => by
      conv_lhs => rw [← Ideal.map_comap_of_surjective _ hs I]
      rw [← Ideal.map_pow, Ideal.comap_map_of_bijective _ ⟨hi, hs⟩]
  exact (Ideal.comap_mono (hW n)).trans_eq (key _)

/-- **Proposition 6.2.9(1) of Volume 10, the last claim**, for a scheme that need not be integral. Let `X` be a locally Noetherian scheme whose local rings are integrally closed domains, and let `J` be an ideal sheaf with nowhere dense support such that each point of `X` lies in an affine open `U` on which every power of `J(U)` is integrally closed. Then the blowup `b : B ⟶ X` along `J` is normal, so it is the normalized blowup along `J`.

Each point of `B` lies over an integral open set `V` of `X` (`exists_isIntegral_open_of_isDomain`). The hypothesis on `J` passes to basic opens of `U` inside `V` (`integralClosurePow_le_pow_affineBasicOpen`) and then to `V` (`integralClosurePow_le_pow_comap_ι`). The restriction of `b` over `V` is the blowup of `V` along `J|_V` (`IsBlowup.isBlowup_morphismRestrict`), so the integral case (`IsBlowup.isIntegrallyClosed_stalk_of_integralClosurePow_le`) shows that the local rings of `B` are integrally closed domains. -/
theorem IsBlowup.isNormalizedBlowup_of_integralClosurePow_le_of_isDomain [IsLocallyNoetherian X]
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X))
    (hJn : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∀ n, Algebra.integralClosurePow (J.ideal U) n ≤ J.ideal U ^ n)
    {B : Scheme.{u}} {b : B ⟶ X} (hb : IsBlowup b J) : IsNormalizedBlowup b J := by
  have key : ∀ t : B, IsDomain (B.presheaf.stalk t) ∧ IsIntegrallyClosed (B.presheaf.stalk t) := by
    intro t
    obtain ⟨V, hV, hVi⟩ := exists_isIntegral_open_of_isDomain hD (b t)
    have hXV : ∀ v : V.toScheme, IsIntegrallyClosed (V.toScheme.presheaf.stalk v) := fun v => by
      have := hX (V.ι v)
      exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv
    have hJV : ∀ v : V.toScheme, ∃ W' : V.toScheme.affineOpens, v ∈ W'.1 ∧
        ∀ n, Algebra.integralClosurePow ((J.comap V.ι).ideal W') n ≤
          (J.comap V.ι).ideal W' ^ n := by
      intro v
      obtain ⟨U, hU, hUn⟩ := hJn (V.ι v)
      obtain ⟨f, hfV, hvf⟩ := U.2.exists_basicOpen_le (V := V) v hU
      have hle : (X.affineBasicOpen f).1 ≤ V.ι.opensRange := by
        rw [Scheme.Opens.opensRange_ι]
        exact hfV
      refine ⟨⟨V.ι ⁻¹ᵁ (X.affineBasicOpen f).1,
        (X.affineBasicOpen f).2.preimage_of_isOpenImmersion V.ι hle⟩, hvf,
        integralClosurePow_le_pow_comap_ι (integralClosurePow_le_pow_affineBasicOpen hUn f) _ ?_⟩
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]
    have hbV := hb.isBlowup_morphismRestrict V
    have := hVi
    have := hbV.isIntegral (isNowhereDense_support_comap_ι hJ V)
    obtain ⟨q, rfl⟩ : ∃ q : (b ⁻¹ᵁ V).toScheme, (b ⁻¹ᵁ V).ι q = t := ⟨⟨t, hV⟩, rfl⟩
    have := hbV.isIntegrallyClosed_stalk_of_integralClosurePow_le hXV hJV q
    let e := (asIso ((b ⁻¹ᵁ V).ι.stalkMap q)).commRingCatIsoToRingEquiv
    have : IsDomain (B.presheaf.stalk ((b ⁻¹ᵁ V).ι q)) := e.injective.isDomain e.toRingHom
    exact ⟨this, IsIntegrallyClosed.of_equiv e.symm⟩
  exact ⟨B, b, 𝟙 B, hb, ⟨fun t => (key t).1, fun t => (key t).2, inferInstance, ⊤, by simp,
    by simp, inferInstance⟩, Category.id_comp b⟩

end Singularity
