/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.NormalizedBlowupCompositeExists
import Singularity.Scheme.NormalizedBlowupLocal

/-!
# Proposition 6.2.10 for a normal scheme that is not integral

Proposition 6.2.10 of Volume 10 is stated for a normal quasi-excellent Noetherian scheme `X`, and its proof begins with "we may assume that `X` is integral". This file makes that reduction. Let `X` be a Noetherian scheme whose local rings are integrally closed domains. Then `X` is covered by finitely many integral open sets `V` (`exists_finset_isIntegral_open`), and the hypotheses of the proposition restrict to each of them (`normalizedBlowupHypotheses_restrict`).

The statements glue from the integral case as follows.

1. `𝒪_X → g_* 𝒪_Z` is an isomorphism, since it is one over each `V` and this is local on `X` (`isIso_c_of_iSup_eq_top`).
2. The ideal `J''_d = g_*((J 𝒪_Z)^d J')` commutes with restriction to `V` (`comap_ι_compositeIdeal`), so `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` holds over each `g⁻¹ V` for `d` large, hence on `Z` for `d` beyond the largest of finitely many bounds (`ext_of_comap_eq`).
3. Normalized blowups are local on the target (`isNormalizedBlowup_of_iSup_eq_top`), which gives parts 3 and 4.
4. Part 2 is a statement about the valuations of the function field of an integral open set `V`, and the integral case applies to the restriction of `g` over `V`.

## Main results

* `Singularity.isIso_c_of_iSup_eq_top`: `𝒪_X → f_* 𝒪_Y` is an isomorphism if it is one over each member of an open cover.
* `Singularity.exists_finset_isIntegral_open`: a Noetherian scheme whose local rings are domains is covered by finitely many integral open sets.
* `Singularity.IsNormalizedBlowup.isIso_c_of_isDomain`: the first claim of Proposition 6.2.10, `g_* 𝒪_Z = 𝒪_X`.
* `Singularity.IsNormalizedBlowup.map_compositeIdeal_ideal_of_isDomain`: the ideal `J''_d` is the push forward `g_*((J 𝒪_Z)^d J')`.
* `Singularity.IsNormalizedBlowup.exists_map_stalkIdeal_eq_pow_mul_of_isIntegral_open`: part 2 of Proposition 6.2.10, at a valuation of the function field of an integral open set.
* `Singularity.IsNormalizedBlowup.comp_of_comap_eq_of_isDomain`: part 3 of Proposition 6.2.10.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isDomain`: parts 1 and 4 of Proposition 6.2.10 for `X` with universally finite normalizations locally.
* `Singularity.IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent`: Proposition 6.2.10 for quasi-excellent `X`, given Theorem 6.2.4.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace Opposite

universe u

namespace Singularity

variable {X Z : Scheme.{u}}

/-- Let `f : Y ⟶ X` be a morphism of schemes and let the open sets `U i` cover `X`. If for every `i` the map `𝒪_{U i} → (f ∣_ U i)_* 𝒪` of the restriction of `f` over `U i` is an isomorphism, then so is `𝒪_X → f_* 𝒪_Y`. The images in `X` of the open sets of the `U i` form a basis of `X`, and on each of them the map of sections is that of the restriction of `f`, up to an isomorphism. -/
theorem isIso_c_of_iSup_eq_top {Y : Scheme.{u}} (f : Y ⟶ X) {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) (h : ∀ i, IsIso (f ∣_ U i).c) : IsIso f.c := by
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward _ f.base).obj Y.sheaf := ⟨f.c⟩
  have hB : Opens.IsBasis (Set.range fun p : Σ i, (U i).toScheme.Opens => (U p.1).ι ''ᵁ p.2) := by
    refine Opens.isBasis_iff_nbhd.2 ?_
    intro W x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ iSup U by rw [hU]; trivial)
    have e : (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ W) = U i ⊓ W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    refine ⟨_, ⟨⟨i, (U i).ι ⁻¹ᵁ W⟩, rfl⟩, ?_, ?_⟩
    · change x ∈ (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ W)
      rw [e]
      exact ⟨hi, hx⟩
    · change (U i).ι ''ᵁ ((U i).ι ⁻¹ᵁ W) ≤ W
      rw [e]
      exact inf_le_right
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hB fun p => by
    have := h p.1
    have h1 : IsIso ((f ∣_ U p.1).app p.2) := NatIso.isIso_app_of_isIso (f ∣_ U p.1).c (op p.2)
    have h2 : IsIso (f.app ((U p.1).ι ''ᵁ p.2) ≫
        Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f (U p.1) p.2)).op) := by
      rw [← morphismRestrict_app]
      exact h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.app _)
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f (U p.1) p.2)).op)
      (Functor.map_isIso _ _) h2
  exact (TopCat.Sheaf.forget _ _).map_isIso φ

/-- A Noetherian scheme whose local rings are domains is covered by finitely many integral open sets: each point has an integral open neighbourhood (`exists_isIntegral_open_of_isDomain`), and `X` is quasi-compact. -/
theorem exists_finset_isIntegral_open [IsNoetherian X]
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    ∃ (V : X → X.Opens) (t : Finset X), (∀ x, IsIntegral (V x)) ∧ (⨆ x : t, V x.1) = ⊤ := by
  choose V hxV hV using exists_isIntegral_open_of_isDomain hD
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  refine ⟨V, t, hV, top_le_iff.1 fun x _ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩

/-- The inverse image of an ideal sheaf with nowhere dense support on an open set `V` has nowhere dense support. -/
theorem isNowhereDense_support_comap_ι {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) (V : X.Opens) :
    IsNowhereDense ((J.comap V.ι).support : Set V) := by
  rw [show ((J.comap V.ι).support : Set V) = V.ι ⁻¹' J.support from
    Set.ext fun v => mem_support_comap V.ι J v]
  exact isNowhereDense_preimage_ι J.support.isClosed hJ V

/-- The hypotheses of Proposition 6.2.10 of Volume 10 restrict to an open set `V` of `X`: `V` is Noetherian, has universally finite normalizations locally and integrally closed local rings, and the inverse image of `J` has nowhere dense support. -/
theorem normalizedBlowupHypotheses_restrict [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X)
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) (V : X.Opens) :
    IsNoetherian V ∧ LocallyUniversallyFiniteNormalization V ∧
      (∀ v : V.toScheme, IsIntegrallyClosed (V.toScheme.presheaf.stalk v)) ∧
      IsNowhereDense ((J.comap V.ι).support : Set V) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact (V : Set X))
  refine ⟨⟨⟩, .of_locallyOfFiniteType V.ι hN, fun v => ?_, isNowhereDense_support_comap_ι hJ V⟩
  have := hX (V.ι v)
  exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv

/-- **Proposition 6.2.10** of Volume 10, the first claim, for a scheme that need not be integral. Let `X` be a Noetherian scheme whose local rings are integrally closed domains, with universally finite normalizations locally, and `g : Z ⟶ X` a normalized blowup along an ideal sheaf `J` whose support is nowhere dense. Then `𝒪_X → g_* 𝒪_Z` is an isomorphism of sheaves. It is one over each integral open set (`IsNormalizedBlowup.isIso_c`), and this is local on `X`. -/
theorem IsNormalizedBlowup.isIso_c_of_isDomain [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X) (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J) :
    IsIso g.c := by
  obtain ⟨V, t, hV, ht⟩ := exists_finset_isIntegral_open hD
  refine isIso_c_of_iSup_eq_top g (fun x : t => V x.1) ht fun x => ?_
  have := hV x.1
  obtain ⟨_, hNV, hXV, hJV⟩ := normalizedBlowupHypotheses_restrict hN hX hJ (V x.1)
  exact (hg.morphismRestrict _).isIso_c hNV hXV hJV

/-- **Proposition 6.2.10** of Volume 10, the ideal `J''_d`, for a scheme that need not be integral. Let `X` be a Noetherian scheme whose local rings are integrally closed domains, with universally finite normalizations locally, `g : Z ⟶ X` a normalized blowup along an ideal sheaf `J` whose support is nowhere dense, and `J'` an ideal sheaf on `Z`. Then `J''_d = compositeIdeal g J J' d` is the push forward `g_*((J 𝒪_Z)^d J')`: on every affine open set `U` of `X`, the isomorphism `g^#` maps `J''_d(U)` onto the sections of `(J 𝒪_Z)^d J'` over `g⁻¹ U`. -/
theorem IsNormalizedBlowup.map_compositeIdeal_ideal_of_isDomain [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X) (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    (J' : Z.IdealSheafData) (d : ℕ) (U : X.affineOpens) :
    ((compositeIdeal g J J' d).ideal U).map (g.app U.1).hom =
      idealSections (J.comap g ^ d * J') (g ⁻¹ᵁ U.1) := by
  have := hg.isProper
  have := hg.isIso_c_of_isDomain hN hD hX hJ
  exact map_compositeIdeal_ideal_of_isIso g J J' d U

/-- **Proposition 6.2.10(2)** of Volume 10 for a scheme that need not be integral. Let `X` be a locally Noetherian scheme whose local rings are integrally closed, `g : Z ⟶ X` the normalized blowup along an ideal sheaf `J` with nowhere dense support, and `J'` an ideal sheaf on `Z`. Let `J''` be an ideal sheaf on `X` with `J'' 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at every point `z` of `Z`, as in part 1. Let `V` be an integral open set of `X`, for instance one of the integral open sets that cover `X` when its local rings are domains (`exists_isIntegral_open_of_isDomain`), and let `O` be a valuation ring of the function field of `V` that dominates a point `x` of `V`. Then there is a point `z` of `g⁻¹ V` over `x` and a local map `ψ : 𝒪_{Z,z} ⟶ O` with `J''_x O = (J_x O)^d (J'_z O)`, that is, `v(J'') = d v(J) + v(J')` for the valuation `v` of `O`. The restriction of `g` over `V` is the normalized blowup of `V` along the inverse image of `J`, the equality of part 1 restricts to it, and the integral case (`IsNormalizedBlowup.exists_map_stalkIdeal_eq_pow_mul`) applies there. -/
theorem IsNormalizedBlowup.exists_map_stalkIdeal_eq_pow_mul_of_isIntegral_open
    [IsLocallyNoetherian X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {J : X.IdealSheafData} (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g J) {J' : Z.IdealSheafData} {J'' : X.IdealSheafData} {d : ℕ}
    (h : ∀ z, pullbackIdealAt g J'' z = pullbackIdealAt g J z ^ d * stalkIdeal J' z)
    (V : X.Opens) [IsIntegral V] (x : V.toScheme) (O : ValuationSubring V.toScheme.functionField)
    (hO : ∀ r, algebraMap (V.toScheme.presheaf.stalk x) V.toScheme.functionField r ∈ O)
    (hloc : IsLocalHom ((algebraMap (V.toScheme.presheaf.stalk x)
      V.toScheme.functionField).codRestrict O.toSubring hO)) :
    ∃ (z : (g ⁻¹ᵁ V).toScheme) (ψ : (g ⁻¹ᵁ V).toScheme.presheaf.stalk z ⟶ CommRingCat.of O),
      (g ∣_ V) z = x ∧ IsLocalHom ψ.hom ∧
      (stalkIdeal J'' (V.ι x)).map (((algebraMap (V.toScheme.presheaf.stalk x)
          V.toScheme.functionField).codRestrict O.toSubring hO).comp (V.ι.stalkMap x).hom) =
        (stalkIdeal J (V.ι x)).map (((algebraMap (V.toScheme.presheaf.stalk x)
            V.toScheme.functionField).codRestrict O.toSubring hO).comp (V.ι.stalkMap x).hom) ^ d *
          (stalkIdeal J' ((g ⁻¹ᵁ V).ι z)).map (ψ.hom.comp ((g ⁻¹ᵁ V).ι.stalkMap z).hom) := by
  have hc := comap_eq_of_pullbackIdealAt_eq h
  have hcV : (J''.comap V.ι).comap (g ∣_ V) =
      (J.comap V.ι).comap (g ∣_ V) ^ d * J'.comap (g ⁻¹ᵁ V).ι := by
    rw [← Scheme.IdealSheafData.comap_comp J'', ← Scheme.IdealSheafData.comap_comp J,
      morphismRestrict_ι, Scheme.IdealSheafData.comap_comp J'', hc, idealSheaf_comap_mul,
      idealSheaf_comap_pow, ← Scheme.IdealSheafData.comap_comp J]
  have hXV : ∀ v : V.toScheme, IsIntegrallyClosed (V.toScheme.presheaf.stalk v) := fun v => by
    have := hX (V.ι v)
    exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap v)).commRingCatIsoToRingEquiv
  obtain ⟨z, ψ, hz, hψ, he⟩ := (hg.morphismRestrict V).exists_map_stalkIdeal_eq_pow_mul hXV
    (isNowhereDense_support_comap_ι hJ V) (pullbackIdealAt_eq_of_comap_eq hcV) x O hO hloc
  refine ⟨z, ψ, hz, hψ, ?_⟩
  simp only [stalkIdeal_comap, pullbackIdealAt, Ideal.map_map] at he
  exact he

/-- **Proposition 6.2.10(3)** of Volume 10 for a scheme that need not be integral. Let `X` be a Noetherian scheme whose local rings are integrally closed domains, with universally finite normalizations locally, `p : X₁ ⟶ X` the normalized blowup along `J` with nowhere dense support, and `J'` an ideal sheaf on `X₁` with nowhere dense support. Let `J''` be an ideal sheaf on `X` with `J'' 𝒪_{X₁} = (J 𝒪_{X₁})^d J'` and `V(J'') ⊆ V(J) ∪ p(V(J'))`. Then for a normalized blowup `q : X₂ ⟶ X₁` along `J'`, the composite `q ≫ p` is the normalized blowup along `J J''`. Over each integral open set this is `IsNormalizedBlowup.comp_of_comap_eq`, and normalized blowups are local on the target. -/
theorem IsNormalizedBlowup.comp_of_comap_eq_of_isDomain {X₁ X₂ : Scheme.{u}} [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X) (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {p : X₁ ⟶ X} (hp : IsNormalizedBlowup p J)
    {J' : X₁.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set X₁))
    {J'' : X.IdealSheafData} {d : ℕ} (h : J''.comap p = J.comap p ^ d * J')
    (hs : (J''.support : Set X) ⊆ (J.support : Set X) ∪ p '' (J'.support : Set X₁))
    {q : X₂ ⟶ X₁} (hq : IsNormalizedBlowup q J') :
    IsNormalizedBlowup (q ≫ p) (J * J'') := by
  obtain ⟨V, t, hV, ht⟩ := exists_finset_isIntegral_open hD
  refine isNormalizedBlowup_of_iSup_eq_top (fun x : t => V x.1) ht fun x => ?_
  have := hV x.1
  obtain ⟨_, hNV, hXV, hJV⟩ := normalizedBlowupHypotheses_restrict hN hX hJ (V x.1)
  rw [morphismRestrict_comp, idealSheaf_comap_mul]
  refine (hp.morphismRestrict _).comp_of_comap_eq hNV hXV hJV
    (isNowhereDense_support_comap_ι hJ' _) (d := d) ?_ ?_ (hq.morphismRestrict _)
  · rw [← Scheme.IdealSheafData.comap_comp J'', ← Scheme.IdealSheafData.comap_comp J,
      morphismRestrict_ι, Scheme.IdealSheafData.comap_comp J'', h, idealSheaf_comap_mul,
      idealSheaf_comap_pow, ← Scheme.IdealSheafData.comap_comp J]
  · intro v hv
    rcases hs ((mem_support_comap _ _ _).1 hv) with h1 | ⟨z, hz, hzv⟩
    · exact Or.inl ((mem_support_comap _ _ _).2 h1)
    · have hzV : z ∈ p ⁻¹ᵁ V x.1 := show p z ∈ V x.1 by rw [hzv]; exact v.2
      exact Or.inr ⟨⟨z, hzV⟩, (mem_support_comap _ _ _).2 hz,
        Subtype.ext ((morphismRestrict_base_coe p (V x.1) ⟨z, hzV⟩).trans hzv)⟩

/-- **Proposition 6.2.10** of Volume 10 for a scheme that need not be integral. Let `X` be a Noetherian scheme whose local rings are integrally closed domains, with universally finite normalizations locally, for instance one locally of finite type over a field. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` (`compositeIdeal g J J' d`, a push forward by `IsNormalizedBlowup.map_compositeIdeal_ideal_of_isDomain`) has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`.

Cover `X` by finitely many integral open sets `V` and apply the integral case (`IsNormalizedBlowup.exists_isNormalizedBlowup_comp`) to `g ∣_ V`, which gives a bound `d₁ V`. Take `d₀` the largest of them. Since `J''_d` restricted to `V` is the ideal `J''_d` of `g ∣_ V` (`comap_ι_compositeIdeal`), the equality `J''_d 𝒪_Z = (J 𝒪_Z)^d J'` holds over each `g⁻¹ V`, hence on `Z` (`ext_of_comap_eq`). The support statement holds since `g` is proper, and the last claim is local on `X` (`isNormalizedBlowup_of_iSup_eq_top`). -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isDomain [IsNoetherian X]
    (hN : LocallyUniversallyFiniteNormalization X) (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set Z)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ z : Z, pullbackIdealAt g (compositeIdeal g J J' d) z =
        pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      ((compositeIdeal g J J' d).support : Set X) ⊆
        (J.support : Set X) ∪ g '' (J'.support : Set Z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Z), IsNormalizedBlowup q J' →
        IsNormalizedBlowup (q ≫ g) (compositeIdeal g J J' d) := by
  have := hg.isProper
  obtain ⟨V, t, hV, ht⟩ := exists_finset_isIntegral_open hD
  have hloc : ∀ x, ∃ d₁ : ℕ, ∀ d ≥ d₁,
      (compositeIdeal (g ∣_ V x) (J.comap (V x).ι) (J'.comap (g ⁻¹ᵁ V x).ι) d).comap
          (g ∣_ V x) =
        (J.comap (V x).ι).comap (g ∣_ V x) ^ d * J'.comap (g ⁻¹ᵁ V x).ι ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ g ⁻¹ᵁ V x), IsNormalizedBlowup q (J'.comap (g ⁻¹ᵁ V x).ι) →
        IsNormalizedBlowup (q ≫ (g ∣_ V x))
          (compositeIdeal (g ∣_ V x) (J.comap (V x).ι) (J'.comap (g ⁻¹ᵁ V x).ι) d) := fun x => by
    have := hV x
    obtain ⟨_, hNV, hXV, hJV⟩ := normalizedBlowupHypotheses_restrict hN hX hJ (V x)
    obtain ⟨d₁, hd₁⟩ := (hg.morphismRestrict (V x)).exists_isNormalizedBlowup_comp hNV hXV hJV
      (isNowhereDense_support_comap_ι hJ' (g ⁻¹ᵁ V x))
    exact ⟨d₁, fun d hd => ⟨comap_eq_of_pullbackIdealAt_eq (hd₁ d hd).1, (hd₁ d hd).2.2⟩⟩
  choose d₁ hd₁ using hloc
  refine ⟨t.sup d₁, fun d hd => ?_⟩
  have hd' : ∀ x : t, d₁ x.1 ≤ d := fun x => (Finset.le_sup x.2).trans hd
  have hcomap : (compositeIdeal g J J' d).comap g = J.comap g ^ d * J' := by
    refine ext_of_comap_eq (fun x : t => (g ⁻¹ᵁ V x.1).ι) ?_ fun x => ?_
    · simpa only [Scheme.Opens.opensRange_ι] using g.iSup_preimage_eq_top ht
    · rw [← Scheme.IdealSheafData.comap_comp, ← morphismRestrict_ι,
        Scheme.IdealSheafData.comap_comp (compositeIdeal g J J' d), comap_ι_compositeIdeal,
        (hd₁ x.1 d (hd' x)).1,
        idealSheaf_comap_mul, idealSheaf_comap_pow]
      simp only [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  refine ⟨pullbackIdealAt_eq_of_comap_eq hcomap,
    support_compositeIdeal_subset g g.isClosedMap J J' d, fun Y' q hq => ?_⟩
  refine isNormalizedBlowup_of_iSup_eq_top (fun x : t => V x.1) ht fun x => ?_
  rw [morphismRestrict_comp, comap_ι_compositeIdeal]
  exact (hd₁ x.1 d (hd' x)).2 _ _ (hq.morphismRestrict _)

/-- **Proposition 6.2.10** of Volume 10 for a quasi-excellent scheme, given Theorem 6.2.4 (`FiniteNormalizationOverQuasiExcellent`). Let `X` be a Noetherian scheme covered by affine open sets with quasi-excellent rings of sections, whose local rings are integrally closed domains. Let `g : Z ⟶ X` be the normalized blowup along an ideal sheaf `J` with nowhere dense support, and let `J'` be an ideal sheaf on `Z` with nowhere dense support. There is `d₀` such that for each `d ≥ d₀` the ideal sheaf `J''_d = g_*((J 𝒪_Z)^d J')` on `X` (`compositeIdeal g J J' d`, a push forward by `IsNormalizedBlowup.map_compositeIdeal_ideal_of_isDomain`) has `J''_d 𝒪_{Z,z} = (J 𝒪_{Z,z})^d J'_z` at each point `z` of `Z` and `V(J''_d) ⊆ V(J) ∪ g(V(J'))`, and for each normalized blowup `q : Y' ⟶ Z` along `J'`, the composite `q ≫ g` is the normalized blowup of `X` along `J''_d`. -/
theorem IsNormalizedBlowup.exists_isNormalizedBlowup_comp_of_isQuasiExcellent [IsNoetherian X]
    (h624 : FiniteNormalizationOverQuasiExcellent.{u})
    (hQE : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Algebra.IsQuasiExcellent Γ(X, U))
    (hD : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {J : X.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set X)) {g : Z ⟶ X} (hg : IsNormalizedBlowup g J)
    {J' : Z.IdealSheafData} (hJ' : IsNowhereDense (J'.support : Set Z)) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀,
      (∀ z : Z, pullbackIdealAt g (compositeIdeal g J J' d) z =
        pullbackIdealAt g J z ^ d * stalkIdeal J' z) ∧
      ((compositeIdeal g J J' d).support : Set X) ⊆
        (J.support : Set X) ∪ g '' (J'.support : Set Z) ∧
      ∀ (Y' : Scheme.{u}) (q : Y' ⟶ Z), IsNormalizedBlowup q J' →
        IsNormalizedBlowup (q ≫ g) (compositeIdeal g J J' d) :=
  hg.exists_isNormalizedBlowup_comp_of_isDomain (.of_isQuasiExcellent h624 hQE) hD hX hJ hJ'

end Singularity
