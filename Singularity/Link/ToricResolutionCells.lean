/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingVisible
import Singularity.Link.Models
import Singularity.Link.StratumPoint
import Singularity.Link.ToricResolutionChart
import Singularity.Link.ToricResolutionStrata

/-!
# Proposition 7.5.4(3): the monomial points of the strata

Let `Σ` be a regular fan whose cones lie in `σ`, `p : X_Σ → U_σ` the toric morphism, `π = (χ^{m_0})` and `η` the generic point of a stratum of `(X_Σ, p^* π)`, with local equations `z_D` of the components `D` through `η`. For weights `α ≥ 0`, a point `u` of the link of `(X_Σ, p^* π)` is the monomial point `Φ(α)` at `η` exactly when its values on `A = k[σ^∨ ∩ M]` are those of the toric seminorm `|·|_n` at `n = ∑ α_D v_D` (`Singularity.Fan.isMonomialAt_iff_toricNorm`). This is the description of the cells in Proposition 7.5.4(3) of Volume 10.

## The proof

* The point `η` is the generic point of the orbit of a nonzero cone `τ = ⟨b_l, l ∈ t⟩` of `Σ`, and its local ring is `k[S_τ]` localized at `I_{τ,τ}` (`Singularity.Fan.chartStalkEquiv`). The components through `η` are the `V(⟨b_l⟩)`, `l ∈ t`, and the equation of `V(⟨b_l⟩)` at `η` is a unit multiple of `χ^{ε_l}`.
* Monomial seminorms do not change under ring isomorphisms (`Singularity.monomialNorm_ringEquiv`) or under unit multiples of the parameters (`Singularity.monomialIdeal_eq_of_associated`). So the value at the monomial point of `f ∈ A` is `|f|_α` computed in `k[S_τ]_{I_{τ,τ}}` with parameters `χ^{ε_l}`, which is `|f|_n` (`Singularity.Toric.monomialNorm_algebraMap_eq_toricNorm`).
* Conversely, a point whose values are those of `|·|_n` has the values of the monomial point `Φ(α)`, which exists for `α ∈ Δ_S`. Two points of the link of `X_Σ` with the same values on `A` are equal, since `p` is a model and the link of the affine `U_σ` embeds in the functions on `A`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Monomial

variable {S T ι : Type*} [CommRing S] [CommRing T] [Fintype ι]

/-- Unit multiples of the parameters give the same ideal `I_t` (one inclusion). -/
theorem monomialIdeal_le_of_associated {z z' : ι → S} (h : ∀ i, Associated (z' i) (z i))
    (α : ι → ℝ) (t : ℝ) : monomialIdeal z α t ≤ monomialIdeal z' α t := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨c, hc⟩ := Associated.prod Finset.univ (fun i => z' i ^ β i) (fun i => z i ^ β i)
    fun i _ => (h i).pow_pow
  rw [SetLike.mem_coe, ← hc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨β, hβ, rfl⟩)

/-- Unit multiples of the parameters give the same ideals `I_t` of Definition 7.2.1. -/
theorem monomialIdeal_eq_of_associated {z z' : ι → S} (h : ∀ i, Associated (z i) (z' i))
    (α : ι → ℝ) (t : ℝ) : monomialIdeal z α t = monomialIdeal z' α t :=
  le_antisymm (monomialIdeal_le_of_associated (fun i => (h i).symm) α t)
    (monomialIdeal_le_of_associated h α t)

/-- If `g ∈ I'_t` implies `f ∈ I_t` for every `t`, then `|f|_α ≤ |g|'_α`. -/
theorem monomialNorm_le_of_mem {z : ι → S} {z' : ι → T} {α : ι → ℝ} {f : S} {g : T}
    (h : ∀ t : ℝ, g ∈ monomialIdeal z' α t → f ∈ monomialIdeal z α t) :
    monomialNorm z α f ≤ monomialNorm z' α g := by
  have : Nonempty {t : NNReal // g ∈ monomialIdeal z' α t} :=
    ⟨⟨0, by rw [NNReal.coe_zero]; exact mem_monomialIdeal_zero z' α g⟩⟩
  show _ ≤ ⨅ t : {t : NNReal // g ∈ monomialIdeal z' α t}, Real.exp (-(t : ℝ))
  exact le_ciInf fun t => monomialNorm_le_exp z α (h t t.2)

/-- If `f ∈ I_t` exactly when `g ∈ I'_t` for every `t`, then `|f|_α = |g|'_α`. -/
theorem monomialNorm_eq_of_mem_iff {z : ι → S} {z' : ι → T} {α : ι → ℝ} {f : S} {g : T}
    (h : ∀ t : ℝ, f ∈ monomialIdeal z α t ↔ g ∈ monomialIdeal z' α t) :
    monomialNorm z α f = monomialNorm z' α g :=
  le_antisymm (monomialNorm_le_of_mem fun t => (h t).2) (monomialNorm_le_of_mem fun t => (h t).1)

/-- Monomial seminorms are invariant under ring isomorphisms. -/
theorem monomialNorm_ringEquiv (e : S ≃+* T) (z : ι → S) (α : ι → ℝ) (f : S) :
    monomialNorm (fun i => e (z i)) α (e f) = monomialNorm z α f := by
  have h : ∀ t, e f ∈ monomialIdeal (fun i => e (z i)) α t ↔ f ∈ monomialIdeal z α t := by
    intro t
    constructor
    · intro hf
      have h2 := Ideal.mem_map_of_mem e.symm hf
      rw [map_monomialIdeal] at h2
      simpa [Function.comp_def] using h2
    · intro hf
      have h2 := Ideal.mem_map_of_mem e hf
      rw [map_monomialIdeal] at h2
      simpa [Function.comp_def] using h2
  exact monomialNorm_eq_of_mem_iff h

end Monomial

namespace Toric

variable {k : Type u} [Field k] {r : ℕ}

/-- The map `k[S_σ] → k[S_τ]` does not change the toric seminorms. -/
theorem toricNorm_faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) (n : Fin r → ℝ)
    (f : toricRing k σ) : toricNorm n (faceHom k h f) = toricNorm n f := by
  classical
  refine le_antisymm (toricNorm_le n (toricNorm_nonneg n f) fun m hm => ?_)
    (toricNorm_le n (toricNorm_nonneg n _) fun m hm => ?_)
  · have hs : (faceHom k h f).coeff.support ⊆
        f.coeff.support.image (AddSubmonoid.inclusion (monoid_anti h)) := by
      change (Finsupp.mapDomain _ f.coeff).support ⊆ _
      exact Finsupp.mapDomain_support
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 (hs hm)
    exact le_toricNorm n hm'
  · have hm' : AddSubmonoid.inclusion (monoid_anti h) m ∈ (faceHom k h f).coeff.support := by
      rw [Finsupp.mem_support_iff, coeff_faceHom]
      exact Finsupp.mem_support_iff.1 hm
    exact le_toricNorm n hm'

end Toric

attribute [local instance] isPrime_asIdeal_spec

namespace Fan

open Toric

variable {r : ℕ} {F : Fan r} {k : Type u} [Field k] {σ : PointedCone ℝ (Fin r → ℝ)}

/-- The germ at the point of the chart `U_τ` at `y` of the pullback of `f ∈ k[S_σ]` is the image of `f` in `k[S_τ]_y`. -/
theorem chartStalkEquiv_germ_toricSection (hF : ∀ τ ∈ F.cones, τ ≤ σ) (τ' : F.cones)
    (y : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ))) (f : toricRing k σ) :
    F.chartStalkEquiv k τ' y (((F.toricVariety k).presheaf.germ (F.toricMorphism k σ hF ⁻¹ᵁ ⊤)
      (F.ι k τ' y) trivial).hom (((F.toricMorphism k σ hF).app ⊤).hom (toricSection k σ f))) =
      algebraMap _ (Localization.AtPrime y.asIdeal) (faceHom k (hF τ' τ'.2) f) := by
  have h1 : F.stalkEquiv k τ' y (((F.toricVariety k).presheaf.germ (F.toricMorphism k σ hF ⁻¹ᵁ ⊤)
      (F.ι k τ' y) trivial).hom
      (((F.toricMorphism k σ hF).app ⊤).hom (toricSection k σ f))) =
      ((toricScheme k _).presheaf.germ ((F.ι k τ' ≫ F.toricMorphism k σ hF) ⁻¹ᵁ ⊤) y trivial).hom
        (((F.ι k τ' ≫ F.toricMorphism k σ hF).app ⊤).hom (toricSection k σ f)) :=
    Scheme.Hom.germ_stalkMap_apply (F.ι k τ') (F.toricMorphism k σ hF ⁻¹ᵁ ⊤) y trivial _
  have h2 : ∀ (g : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ)) ⟶ toricScheme k σ),
      g = Spec.map (CommRingCat.ofHom (faceHom k (hF τ' τ'.2)).toRingHom) →
      ((toricScheme k _).presheaf.germ (g ⁻¹ᵁ ⊤) y trivial).hom
          ((g.app ⊤).hom (toricSection k σ f)) =
        ((toricScheme k _).presheaf.germ ⊤ y trivial).hom
          ((Scheme.ΓSpecIso (.of (toricRing k (τ' : PointedCone ℝ (Fin r → ℝ))))).inv.hom
            (faceHom k (hF τ' τ'.2) f)) := by
    intro g hg
    subst hg
    have h : (Scheme.ΓSpecIso (.of (toricRing k (τ' : PointedCone ℝ (Fin r → ℝ))))).inv.hom
        (faceHom k (hF τ' τ'.2) f) =
        (Spec.map (CommRingCat.ofHom (faceHom k (hF τ' τ'.2)).toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso (.of (toricRing k σ))).inv.hom f) :=
      congr($(Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (faceHom k (hF τ' τ'.2)).toRingHom)).hom f)
    rw [h]
    rfl
  rw [chartStalkEquiv, RingEquiv.trans_apply, h1, h2 _ (F.ι_toricMorphism k σ hF τ')]
  exact stalkIso_hom_germ_top _ y

variable (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
  {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
  (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))

/-- The value on `f ∈ A` of a point `u` of the link of `(X_Σ, p^* π)` is the value of `u` on the germ at `η` of the pullback of `f`, for `η` a specialization of the centre of `u`. -/
theorem sectionValue_comap_toricSection
    (u : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)))
    {η : F.toricVariety k} (h : u.centre ⤳ η) (f : toricRing k σ) :
    BethPoint.sectionValue ⊤ (LinkPoint.comap (F.toricMorphism k σ hF) u).toBethPoint
        (toricSection k σ f) =
      u.seminorm (((F.toricVariety k).presheaf.stalkSpecializes h).hom
        (((F.toricVariety k).presheaf.germ (F.toricMorphism k σ hF ⁻¹ᵁ ⊤) η trivial).hom
          (((F.toricMorphism k σ hF).app ⊤).hom (toricSection k σ f)))) := by
  rw [sectionValue_top_eq]
  have h1 := congr($((F.toricVariety k).presheaf.germ_stalkSpecializes
    (U := F.toricMorphism k σ hF ⁻¹ᵁ ⊤) (show η ∈ F.toricMorphism k σ hF ⁻¹ᵁ ⊤ from trivial)
      h).hom (((F.toricMorphism k σ hF).app ⊤).hom (toricSection k σ f)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  rw [h1]
  exact congrArg u.seminorm (Scheme.Hom.germ_stalkMap_apply _ _ _ _ _)

include hσ in
/-- Two points of the link of `(X_Σ, p^* π)` with the same values on `A = k[σ^∨ ∩ M]` are equal, when `p` is a model. -/
theorem eq_of_sectionValue_toricSection
    (hp : IsModel (F.toricMorphism k σ hF) (toricBoundary k σ m₀))
    {u u' : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))}
    (h : ∀ f, BethPoint.sectionValue ⊤ (LinkPoint.comap (F.toricMorphism k σ hF) u).toBethPoint
        (toricSection k σ f) =
      BethPoint.sectionValue ⊤ (LinkPoint.comap (F.toricMorphism k σ hF) u').toBethPoint
        (toricSection k σ f)) : u = u' := by
  have : IsNoetherianRing (toricRing k σ) := isNoetherianRing_toricRing (k := k) hσ.1
  have : IsLocallyNoetherian (toricScheme k σ) := inferInstance
  refine hp.comap_bijective.1 (LinkPoint.isEmbedding_sectionValue_top.injective ?_)
  funext g
  have e : toricSection k σ ((Scheme.ΓSpecIso (.of (toricRing k σ))).hom g) = g := by
    rw [toricSection]
    exact CommRingCat.inv_hom_apply (Scheme.ΓSpecIso (.of (toricRing k σ))) g
  have := h ((Scheme.ΓSpecIso (.of (toricRing k σ))).hom g)
  rw [e] at this
  exact this

/-- At a point `y` of the chart `U_τ'`, `τ' = ⟨b_l, l ∈ t⟩`, with `y ∈ V(⟨b_l⟩)`, the stalk of the ideal of `V(⟨b_l⟩)`, carried to `k[S_τ']_{I_{τ',τ'}}`, is generated by `χ^{ε_l}` in `k[S_τ']_y`. -/
theorem map_stalkIdeal_componentIdeal_ι {τ' : F.cones}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hbt : (τ' : PointedCone ℝ (Fin r → ℝ)) = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))))
    {l : Fin r} (hl : l ∈ t) (hρ : cone {b l} ∈ F.cones)
    (y : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ)))
    (hyρ : orbitIdeal k (τ' : PointedCone ℝ (Fin r → ℝ)) (cone {b l}) ≤ y.asIdeal) :
    (stalkIdeal (componentIdeal (F.orbitClosure k ⟨cone {b l}, hρ⟩)) (F.ι k τ' y)).map
        (F.chartStalkEquiv k τ' y) =
      Ideal.span {(algebraMap (toricRing k (τ' : PointedCone ℝ (Fin r → ℝ)))
        (Localization.AtPrime y.asIdeal) (dualChar k hbt l))} := by
  have hle : cone {b l} ≤ (τ' : PointedCone ℝ (Fin r → ℝ)) := cone_basis_le hbt hl
  rw [componentIdeal_orbitClosure, stalkIdeal_radical, map_radical_ringEquiv,
    map_stalkIdeal_ι (F.comap_ι_orbitIdealSheaf k ⟨cone {b l}, hρ⟩ τ') y,
    (isPrime_map_orbitIdeal hle _ hyρ).radical, orbitIdeal_cone_basis hbt hl, Ideal.map_span,
    Set.image_singleton]
  rfl

include hσ hτ hm₀ in
/-- Coordinates at a point `x = ι_τ(y)` of the chart of its orbit cone `τ`, with local equations `z_D` of the components `D` through `x`: `τ = ⟨b_l, l ∈ t⟩` for a basis `b` of `ℤ^r`, the components through `x` are the `V(⟨b_{j(D)}⟩)` for a bijection `j` onto `t`, so `v_D = b_{j(D)}`, and `z_D` is a unit multiple of `χ^{ε_{j(D)}}` in `k[S_τ]_y`. -/
theorem exists_chartParameters (hreg : IsRegularFan F.cones) {τ' : F.cones}
    {y : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ))} (hx : F.IsOrbitCone k (F.ι k τ' y) τ')
    {T : Finset (Set (F.toricVariety k))}
    {z : T → (F.toricVariety k).presheaf.stalk (F.ι k τ' y)}
    (hz : IsLocalEquations ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))
      (F.ι k τ' y) T z) :
    ∃ (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) (t : Finset (Fin r))
      (hbt : (τ' : PointedCone ℝ (Fin r → ℝ)) =
        PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) (j : T → Fin r),
      Function.Injective j ∧ (∀ i, j i ∈ t) ∧ (∀ l ∈ t, ∃ i, j i = l) ∧
        (∀ i, F.rayVector k i.1 = b (j i)) ∧
        ∀ i, Associated (F.chartStalkEquiv k τ' y (z i))
          (algebraMap _ (Localization.AtPrime y.asIdeal) (dualChar k hbt (j i))) := by
  classical
  obtain ⟨b, t, hbt⟩ := hreg τ' τ'.2
  have hτ'F : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ∈ F.cones := hbt ▸ τ'.2
  have hface : ∀ l ∈ t, cone {b l} ∈ F.cones := fun l hl => by
    have hτ'' : cone (t.image b) ∈ F.cones := by
      rw [← hull_basis_eq_cone]
      exact hτ'F
    exact F.isFan.2.2.1 _ hτ'' _ (isFace_cone_of_subset (linearIndepOn_image_basis b t)
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem b hl)))
  have hTx : ∀ i : T, i.1 ∈ componentsThrough
      ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) (F.ι k τ' y) := fun i => by
    rw [← hz.1]
    exact i.2
  -- the components through `x` are the `V(⟨b_l⟩)`, `l ∈ t`
  have hT : ∀ i : T, ∃ l, ∃ hl : l ∈ t, i.1 = F.orbitClosure k ⟨cone {b l}, hface l hl⟩ := by
    intro i
    obtain ⟨v, hv, hle, hvi⟩ := (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).1 (hTx i)
    obtain ⟨l, hl, rfl⟩ := exists_eq_basis_of_cone_le F.isFan hτ'F hv.1 hv.2
      (by rw [← hbt]; exact hle)
    exact ⟨l, hl, hvi⟩
  choose j hjt hj using hT
  have hray : ∀ i, F.rayVector k i.1 = b (j i) := fun i => by
    rw [hj i]
    exact rayVector_orbitClosure ⟨isPrimitive_basis b (j i), hface (j i) (hjt i)⟩
  have key : ∀ l l' (hl : l ∈ t) (hl' : l' ∈ t), l = l' →
      F.orbitClosure k ⟨cone {b l}, hface l hl⟩ =
        F.orbitClosure k ⟨cone {b l'}, hface l' hl'⟩ := by
    rintro l _ hl hl' rfl
    rfl
  have hjinj : Function.Injective j := fun i i' e =>
    Subtype.ext ((hj i).trans ((key (j i) (j i') (hjt i) (hjt i') e).trans (hj i').symm))
  have htj : ∀ l ∈ t, ∃ i, j i = l := by
    intro l hl
    have hmem : F.orbitClosure k ⟨cone {b l}, hface l hl⟩ ∈
        (T : Set (Set (F.toricVariety k))) := by
      rw [hz.1]
      exact (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).2
        ⟨b l, ⟨isPrimitive_basis b l, hface l hl⟩, cone_basis_le hbt hl, rfl⟩
    refine ⟨⟨_, hmem⟩, b.injective ?_⟩
    have e := hray ⟨_, hmem⟩
    rw [rayVector_orbitClosure ⟨isPrimitive_basis b l, hface l hl⟩] at e
    exact e.symm
  refine ⟨b, t, hbt, j, hjinj, hjt, htj, hray, fun i => ?_⟩
  have : IsDomain (Localization.AtPrime y.asIdeal) :=
    IsLocalization.isDomain_localization y.asIdeal.primeCompl_le_nonZeroDivisors
  refine Ideal.span_singleton_eq_span_singleton.1 ?_
  have h1 := congrArg (Ideal.map (F.chartStalkEquiv k τ' y)) (hz.2 i)
  rw [Ideal.map_span, Set.image_singleton] at h1
  rw [← h1]
  have hyρ : orbitIdeal k (τ' : PointedCone ℝ (Fin r → ℝ)) (cone {b (j i)}) ≤ y.asIdeal := by
    have hmem := (hTx i).2
    rw [hj i] at hmem
    exact (F.ι_mem_orbitClosure_iff k y).1 hmem
  have h2 := map_stalkIdeal_componentIdeal_ι (k := k) hbt (hjt i) (hface (j i) (hjt i)) y hyρ
  rw [← hj i] at h2
  exact h2

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the cells. Let `Σ` be a regular fan whose cones lie in `σ`, with `p` a model, `η` the generic point of a stratum of `(X_Σ, p^* π)` with local equations `z` of the components through `η`, and `α ∈ Δ_S`. A point `u` of the link is the monomial point `Φ(α)` at `η` exactly when its value on every `f ∈ A` is `|f|_n`, `n = ∑ α_D v_D`. -/
theorem isMonomialAt_iff_toricNorm (hreg : IsRegularFan F.cones)
    (hp : IsModel (F.toricMorphism k σ hF) (toricBoundary k σ m₀))
    {η : F.toricVariety k}
    (hη : IsStratumPoint ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η)
    {T : Finset (Set (F.toricVariety k))} {z : T → (F.toricVariety k).presheaf.stalk η}
    (hz : IsLocalEquations ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η T z)
    {α : T → ℝ}
    (hα : α ∈ stratumSimplex ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η T)
    (u : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))) :
    u.IsMonomialAt η z α ↔ ∀ f, BethPoint.sectionValue ⊤
      (LinkPoint.comap (F.toricMorphism k σ hF) u).toBethPoint (toricSection k σ f) =
        toricNorm (∑ i, α i • toReal (F.rayVector k i.1)) f := by
  classical
  obtain ⟨τ', hx⟩ := F.exists_isOrbitCone k η
  obtain ⟨-, rfl⟩ := (isStratumPoint_iff hσ hF hτ m₀ hm₀ hreg hx).1 hη
  set y0 : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ)) :=
    ⟨orbitIdeal k (τ' : PointedCone ℝ (Fin r → ℝ)) (τ' : PointedCone ℝ (Fin r → ℝ)),
      isPrime_orbitIdeal k le_rfl⟩ with hy0
  have hy0P : y0.asIdeal.IsPrime := isPrime_orbitIdeal k le_rfl
  obtain ⟨b, t, hbt, j, hjinj, hjt, htj, hray, hassoc⟩ :=
    exists_chartParameters (y := y0) hσ hF hτ m₀ hm₀ hreg hx hz
  have hn : ∑ i, α i • toReal (F.rayVector k i.1) = ∑ i, α i • toReal (b (j i)) := by
    simp only [hray]
  rw [hn]
  set e := F.chartStalkEquiv k τ' y0 with he
  -- the value of a monomial point
  have hval : ∀ v : LinkPoint (F.toricVariety k)
      ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)), v.IsMonomialAt (F.orbitPoint k τ') z α →
      ∀ f, BethPoint.sectionValue ⊤ (LinkPoint.comap (F.toricMorphism k σ hF) v).toBethPoint
        (toricSection k σ f) = toricNorm (∑ i, α i • toReal (b (j i))) f := by
    rintro v ⟨h, hh⟩ f
    rw [sectionValue_comap_toricSection hF m₀ v h, hh]
    refine (monomialNorm_ringEquiv e z α _).symm.trans ?_
    rw [← toricNorm_faceHom (hF τ' τ'.2), ← monomialNorm_algebraMap_eq_toricNorm hbt hjinj hjt htj
      y0.asIdeal rfl hα.1]
    refine monomialNorm_eq_of_mem_iff fun s => ?_
    rw [monomialIdeal_eq_of_associated (z := fun i => e (z i)) hassoc]
    exact Iff.of_eq (congrArg (· ∈ Singularity.monomialIdeal _ α s)
      (chartStalkEquiv_germ_toricSection hF τ' y0 f))
  refine ⟨hval u, fun hu => ?_⟩
  obtain ⟨u', hu'⟩ := LinkPoint.exists_isMonomialAt_of_isStratumPoint_of_hom (F.toSpec k)
    (isSncPair_comap_toricBoundary hσ hF hτ m₀ hm₀ hreg) hη hz hα
  have e' : u = u' := eq_of_sectionValue_toricSection hσ hF m₀ hp fun f => by
    rw [hu f, hval u' hu' f]
  rw [e']
  exact hu'

end Fan

end Singularity
