/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussIndependence
import Singularity.Control.KatoChartNearCharP
import Singularity.Control.Transitivity
import Singularity.Frames.LogRegularModel

/-!
# Visible sets are closed

For Statement P (node SG0V10110G), item B4 on issue #1432. The visible set `Vis_I(J)` of Definition 9.4.1 of Volume 10 of the handbook is closed in the link `L(X, π)`, and control at a dense set of points spreads to its closure.

Let `X` be an integral Noetherian scheme with integrally closed local rings, of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf with nowhere dense support and `I` admissible for `π`. Fix a normalized blowup `g : Z ⟶ X` along `I` and the Taylor ideal sheaf `T` on `Z` of Proposition 9.3.5, whose stalk at each point is `Tc_R(J R)` for every log chart, every lift of an absolute `p`-basis and every log Taylor map there (`taylorIdealSheaf_of_finiteType_charP`). For `v` in `L(Z, π 𝒪_Z)` over `w`, `I ▷_w J` holds exactly when `I` is good at `w` and `|T|_v ≤ |J 𝒪_Z|_v`: the value of the Taylor coefficient ideal does not depend on the blowup, the point or the data (Proposition 9.2.2(2), `norm_taylorCoeffIdeal_eq_of_liesOver`), and when `I` is good at `w` the centre of `v` is log regular, so data exist on `Z`. Restriction is a homeomorphism `L(Z, π 𝒪_Z) ≃ L(X, π)` (Theorem 7.3.5), the norms are continuous, and `Val(I)` is closed (Proposition 9.4.2(a)), so `Vis_I(J)` is closed.

## Main results

* `mem_visibleSet_iff`: `w ∈ Vis_I(J)` if and only if `w ∈ Val(I)` and `|T|_v ≤ |J 𝒪_Z|_v` at the point `v` over `w`.
* `isClosed_visibleSet`: `Vis_I(J)` is closed in `L(X, π)`.
* `controlsAt_of_subset_closure`: if `I ▷_v J` at every valuative point `v` of a set `N` and these points are dense in `N`, then `I ▷_u J` at every point `u` of `N`.
* `LinkFrame.isClosed_visibleSet`, `LinkFrame.controlsAt_of_subset_closure`: the same for a stable ideal of a link frame.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The visible set through a normalized blowup. Let `X` be an integral normal locally Noetherian scheme of finite type over an F-finite field `k` of characteristic `p`, `π` with nowhere dense support, `I` admissible for `π`, `g : Z ⟶ X` a normalized blowup along `I` and `T` an ideal sheaf on `Z` whose stalk at every point is the Taylor coefficient ideal `Tc_R(J R)` for all data there. For a point `v` of `L(Z, π 𝒪_Z)` with restriction `w`, `I ▷_w J` if and only if `I` is good at `w` and `|T|_v ≤ |J 𝒪_Z|_v`. When `I` is good at `w`, the centre of `v` is log regular (`validLocus_eq_setOf_liesOver`), so data exist at it, and the value of the Taylor coefficient ideal does not depend on the blowup, the point over `w` or the data (`norm_taylorCoeffIdeal_eq_of_liesOver`). -/
theorem mem_visibleSet_iff {p : ℕ} [Fact p.Prime] [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h]
    {π I J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I)
    {Z : Scheme.{u}} {g : Z ⟶ X} (hg : IsNormalizedBlowup g I) {T : Z.IdealSheafData}
    (hT : ∀ (z : Z) (C : LogChart (Z.presheaf.stalk z) (pullbackIdealAt g π z)) (n : ℕ)
      (b : Fin n → Z.presheaf.stalk z),
      (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun m => residue _ (b m))) →
      ∀ τ, IsLogTaylorMap C b τ → stalkIdeal T z = taylorCoeffIdeal τ (pullbackIdealAt g J z))
    (v : LinkPoint Z (π.comap g)) :
    LinkPoint.comap g v ∈ visibleSet p π I J ↔ LinkPoint.comap g v ∈ validLocus p π I ∧
      v.idealNorm T ≤ v.idealNorm (J.comap g) := by
  have := hg.isProper
  have := hg.isLocallyNoetherian
  have := hg.isIso_restrict_supportCompl hX
  have hsub : (π.support : Set X)ᶜ ⊆ supportCompl I := fun x hx hxI => hx (hI hxI)
  have hv : v.toBethPoint.LiesOver g (LinkPoint.comap g v).toBethPoint := by
    rw [LinkPoint.comap_toBethPoint]
    exact BethPoint.liesOver_comap g _
  -- At a point of the valid locus, the centre of `v` carries a chart, lifts and a Taylor map.
  have hdata : LinkPoint.comap g v ∈ validLocus p π I →
      ∃ (C : LogChart (Z.presheaf.stalk v.centre) (pullbackIdealAt g π v.centre)) (n : ℕ)
        (b : Fin n → Z.presheaf.stalk v.centre),
        (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk v.centre)) p,
          IsAbsolutePBasis p (fun m => residue _ (b m))) ∧ ∃ τ, IsLogTaylorMap C b τ := by
    intro hw
    rw [validLocus_eq_setOf_liesOver k hk h hπ hI hg] at hw
    obtain ⟨v', hv', hR⟩ := hw
    obtain ⟨v₁, rfl, hc⟩ := LinkPoint.exists_comap_eq_of_liesOver hv'
    obtain rfl := LinkPoint.comap_injective g hsub hc
    change IsLogRegular _ _ at hR
    rw [stalkIdeal_comap] at hR
    obtain ⟨C⟩ := hR
    obtain ⟨n, b, hb⟩ := exists_isAbsolutePBasis_lift k hk (g ≫ h) v₁.centre
    have hL := hasLogLifting_comap k hk (g ≫ h) (fun y => (hg.isNormal y).1) g π _ C b hb
    obtain ⟨τ, hτ, -⟩ := C.existsUnique_isLogTaylorMap hL (natCast_eq_zero_stalk k (g ≫ h) _)
    exact ⟨C, n, b, hb, τ, hτ⟩
  constructor
  · intro hw
    have hval : LinkPoint.comap g v ∈ validLocus p π I := ControlsAt.isGoodAt hw
    obtain ⟨Y, f, hf, w', hw', C', s', b', hb', τ', hτ', hle⟩ := hw
    obtain ⟨C, n, b, hb, τ, hτ⟩ := hdata hval
    refine ⟨hval, ?_⟩
    change v.norm (stalkIdeal T v.centre) ≤ v.norm (stalkIdeal (J.comap g) v.centre)
    rw [hT v.centre C n b hb τ hτ, stalkIdeal_comap,
      norm_taylorCoeffIdeal_eq_of_liesOver hX k hk h hπ hI hg hf hv hw' C hb hτ C' hb' hτ' J,
      hv.norm_pullbackIdealAt, ← hw'.norm_pullbackIdealAt]
    exact hle
  · rintro ⟨hval, hle⟩
    obtain ⟨C, n, b, hb, τ, hτ⟩ := hdata hval
    refine ⟨Z, g, hg, v.toBethPoint, hv, C, n, b, hb, τ, hτ, ?_⟩
    rw [← hT v.centre C n b hb τ hτ, ← stalkIdeal_comap]
    exact hle

/-- The visible set `Vis_I(J)` is closed in the link `L(X, π)`, for `X` an integral normal Noetherian scheme of finite type over an F-finite field of characteristic `p`, `π` with nowhere dense support and `I` admissible for `π`. Take a normalized blowup `g : Z ⟶ X` along `I` and the Taylor ideal sheaf `T` on `Z` (`taylorIdealSheaf_of_finiteType_charP`). By `mem_visibleSet_iff`, `Vis_I(J)` is `Val(I)`, which is closed (`isClosed_validLocus_charP`), intersected with the image of `{v : |T|_v ≤ |J 𝒪_Z|_v}` under the restriction homeomorphism `L(Z, π 𝒪_Z) ≃ L(X, π)` (Theorem 7.3.5, `LinkPoint.comapHomeomorph`); that set is closed since the norms are continuous. -/
theorem isClosed_visibleSet {p : ℕ} [Fact p.Prime] [IsIntegral X] [IsNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h]
    {π I : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I)
    (J : X.IdealSheafData) : IsClosed (visibleSet p π I J) := by
  obtain ⟨Z, g, hg⟩ := exists_isNormalizedBlowup X h I (hπ.mono hI)
  obtain ⟨T, -, hT⟩ := taylorIdealSheaf_of_finiteType_charP k hk h π I J Z g hg
  have := hg.isProper
  have := hg.isLocallyNoetherian
  have := hg.isIso_restrict_supportCompl hX
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have hsub : (π.support : Set X)ᶜ ⊆ supportCompl I := fun x hx hxI => hx (hI hxI)
  have hc : ∀ K : Z.IdealSheafData, Continuous fun v : LinkPoint Z (π.comap g) => v.idealNorm K :=
    fun K => (continuous_apply K).comp (show Continuous fun (v : LinkPoint Z (π.comap g))
      (K : Z.IdealSheafData) => v.idealNorm K from continuous_induced_dom)
  have hS : IsClosed {v : LinkPoint Z (π.comap g) | v.idealNorm T ≤ v.idealNorm (J.comap g)} :=
    isClosed_le (hc T) (hc (J.comap g))
  have heq : visibleSet p π I J = validLocus p π I ∩
      (LinkPoint.comapHomeomorph g hsub).symm ⁻¹'
        {v | v.idealNorm T ≤ v.idealNorm (J.comap g)} := by
    ext w
    obtain ⟨v, rfl⟩ := (LinkPoint.comapHomeomorph g hsub).surjective w
    rw [Set.mem_inter_iff, Set.mem_preimage, Homeomorph.symm_apply_apply,
      LinkPoint.comapHomeomorph_apply]
    exact mem_visibleSet_iff hX k hk h hπ hI hg hT v
  rw [heq]
  exact (isClosed_validLocus_charP k hk h hX hπ hI).inter
    (hS.preimage (LinkPoint.comapHomeomorph g hsub).symm.continuous)

/-- Control spreads from the valuative points of a set `N` of the link to all of `N` when those points are dense in `N`: if `I ▷_v J` at every valuative point `v` of `N` and `N` lies in the closure of its valuative points, then `I ▷_u J` at every `u ∈ N`, because `Vis_I(J)` is closed (`isClosed_visibleSet`). The density is a hypothesis here. -/
theorem controlsAt_of_subset_closure {p : ℕ} [Fact p.Prime] [IsIntegral X] [IsNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h]
    {π I J : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I)
    {N : Set (LinkPoint X π)} (hdense : N ⊆ closure {v | v ∈ N ∧ v.toBethPoint.IsValuative})
    (hN : ∀ v ∈ N, v.toBethPoint.IsValuative → ControlsAt p π I J v.toBethPoint) :
    ∀ u ∈ N, ControlsAt p π I J u.toBethPoint :=
  hdense.trans (closure_minimal (fun v hv => hN v hv.1 hv.2)
    (isClosed_visibleSet hX k hk h hπ hI J))

namespace LinkFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The visible set `Vis_I(J)` of a stable ideal `I` of a link frame over an F-finite field of characteristic `p` is closed in the link `L(A)`. A stable ideal is admissible for the boundary, which is invertible and so has nowhere dense support (`isClosed_visibleSet`). -/
theorem isClosed_visibleSet [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {I : A.X.IdealSheafData} (hI : A.IsStable I) (J : A.X.IdealSheafData) :
    IsClosed (visibleSet p A.boundary I J) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : QuasiCompact A.toBase := IsVariety.quasiCompact
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  exact Singularity.isClosed_visibleSet A.isIntegrallyClosed k hk A.toBase
    (isNowhereDense_support_of_invertible A.boundary_invertible) hI.2.1 J

/-- Control by a stable ideal `I` of a link frame spreads from the valuative points of a set `N` of the link `L(A)` to all of `N` when those points are dense in `N` (`controlsAt_of_subset_closure`). The density is a hypothesis here. -/
theorem controlsAt_of_subset_closure [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {I J : A.X.IdealSheafData} (hI : A.IsStable I) {N : Set A.Link}
    (hdense : N ⊆ closure {v | v ∈ N ∧ v.toBethPoint.IsValuative})
    (hN : ∀ v ∈ N, v.toBethPoint.IsValuative → ControlsAt p A.boundary I J v.toBethPoint) :
    ∀ u ∈ N, ControlsAt p A.boundary I J u.toBethPoint :=
  hdense.trans (closure_minimal (fun v hv => hN v hv.1 hv.2) (A.isClosed_visibleSet hk hI J))

end LinkFrame

end Singularity
