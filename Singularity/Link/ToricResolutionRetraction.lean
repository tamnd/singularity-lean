/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Divisorial
import Singularity.Link.SkeletonRetraction
import Singularity.Link.ToricResolutionSkeleton

/-!
# Proposition 7.5.4(3): the retraction

Let `Σ` be a regular fan whose cones lie in `σ`, `p : X_Σ → U_σ` the toric morphism, with `p` a model, and `π = (χ^{m_0})`. For a point `w` of the link of `(X_Σ, p^* π)`, let `n(w)` be the vector with `⟨m, n(w)⟩ = -log |χ^m|_w` for `m ∈ S_σ = σ^∨ ∩ M`. This file proves that the retraction `r(w)` onto the skeleton is the point whose values on `A = k[σ^∨ ∩ M]` are those of the toric seminorm `|·|_{n(w)}` (`Singularity.Fan.isRetraction_iff_toricNorm`), the last part of Proposition 7.5.4(3) of Volume 10.

## The proof

* Let `x` be the centre of `w`, with orbit cone `τ = ⟨b_l, l ∈ t⟩` and local equations `z_D` of the components `D` through `x`. In `k[S_τ]`, `χ^m = ∏_l (χ^{ε_l})^{⟨m, b_l⟩} χ^{m'}` with `χ^{m'}` a unit, and `z_D` is a unit multiple of `χ^{ε_l}` for `D = V(⟨b_l⟩)`. So `-log |χ^m|_w = ∑_D ⟨m, v_D⟩ α_D(w)` (`Singularity.Fan.neg_log_sectionValue_single`), and `|·|_{n(w)}` is `|·|_n` for `n = ∑_D α_D(w) v_D`.
* The retraction `r(w)` is the monomial point `Φ_S(α(w))` at the generic point of the stratum through `x`, whose values on `A` are those of `|·|_n` (`Singularity.Fan.isMonomialAt_iff_toricNorm`). Conversely, a point with these values has the values of `r(w)`, so it is `r(w)`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace Fan

open Toric

attribute [local instance] isPrime_asIdeal_spec

variable {r : ℕ} {F : Fan r} {k : Type u} [Field k] {σ : PointedCone ℝ (Fin r → ℝ)}
  (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
  {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
  (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))

include hσ hτ hm₀ in
/-- For a multiplicative seminorm `s ≤ 1` on the local ring at `x`, positive on local equations `z_D` of the components `D` through `x`, `-log s(χ^m) = ∑_D ⟨m, v_D⟩ (-log s(z_D))` for `m ∈ S_σ`. -/
theorem neg_log_seminorm_germ_single (hreg : IsRegularFan F.cones) {x : F.toricVariety k}
    {T : Finset (Set (F.toricVariety k))} {z : T → (F.toricVariety k).presheaf.stalk x}
    (hz : IsLocalEquations ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x T z)
    (s : MulRingSeminorm ((F.toricVariety k).presheaf.stalk x)) (hs : ∀ f, s f ≤ 1)
    (hpos : ∀ i, 0 < s (z i)) (m : monoid σ) :
    -Real.log (s (((F.toricVariety k).presheaf.germ (F.toricMorphism k σ hF ⁻¹ᵁ ⊤) x trivial).hom
        (((F.toricMorphism k σ hF).app ⊤).hom
          (toricSection k σ (AddMonoidAlgebra.single m 1))))) =
      ∑ i, -Real.log (s (z i)) * (((m : Fin r → ℤ) ⬝ᵥ F.rayVector k i.1 : ℤ) : ℝ) := by
  classical
  obtain ⟨τ', hx⟩ := F.exists_isOrbitCone k x
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hx.1
  obtain ⟨b, t, hbt, j, hjinj, hjt, htj, hray, hassoc⟩ :=
    exists_chartParameters hσ hF hτ m₀ hm₀ hreg hx hz
  set e := F.chartStalkEquiv k τ' y with he
  set m' : monoid (τ' : PointedCone ℝ (Fin r → ℝ)) :=
    AddSubmonoid.inclusion (monoid_anti (hF τ' τ'.2)) m with hm'
  obtain ⟨w, hw, hsingle⟩ := exists_single_eq_prod_mul (k := k) hbt hjinj hjt htj m'
  have hg : ((F.toricVariety k).presheaf.germ (F.toricMorphism k σ hF ⁻¹ᵁ ⊤) (F.ι k τ' y)
      trivial).hom (((F.toricMorphism k σ hF).app ⊤).hom
        (toricSection k σ (AddMonoidAlgebra.single m 1))) =
      e.symm (algebraMap _ (Localization.AtPrime y.asIdeal)
        (AddMonoidAlgebra.single m' 1 : toricRing k (τ' : PointedCone ℝ (Fin r → ℝ)))) := by
    rw [← faceHom_single (k := k) (hF τ' τ'.2) m 1, ← chartStalkEquiv_germ_toricSection hF τ' y,
      RingEquiv.symm_apply_apply]
  have hunit : s (e.symm (algebraMap _ (Localization.AtPrime y.asIdeal)
      (AddMonoidAlgebra.single w 1 : toricRing k (τ' : PointedCone ℝ (Fin r → ℝ))))) = 1 :=
    seminorm_eq_one_of_isUnit hs
      (((isUnit_single_of_dotProduct_eq_zero hbt hw).map _).map _)
  have hzi : ∀ i, s (e.symm (algebraMap _ (Localization.AtPrime y.asIdeal)
      (dualChar k hbt (j i)))) = s (z i) := fun i => by
    obtain ⟨v, hv⟩ := (hassoc i).map e.symm
    rw [RingEquiv.symm_apply_apply] at hv
    rw [← hv, map_mul, seminorm_eq_one_of_isUnit hs v.isUnit, mul_one]
  rcases eq_or_ne (s 1) 0 with h0 | h0
  · have hzero : ∀ f, s f = 0 := fun f => by rw [← mul_one f, map_mul, h0, mul_zero]
    simp only [hzero, Real.log_zero, neg_zero, zero_mul, Finset.sum_const_zero]
  have h1 : s 1 = 1 := by
    have h := map_mul s 1 1
    rw [mul_one] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let sm : (F.toricVariety k).presheaf.stalk (F.ι k τ' y) →* ℝ :=
    { toFun := s, map_one' := h1, map_mul' := map_mul s }
  have hprod : ∀ (g : T → (F.toricVariety k).presheaf.stalk (F.ι k τ' y)) (n : T → ℕ),
      s (∏ i, g i ^ n i) = ∏ i, s (g i) ^ n i := fun g n =>
    (map_prod sm _ _).trans (Finset.prod_congr rfl fun i _ => map_pow sm _ _)
  rw [hg, hsingle, map_mul, map_mul, map_prod, map_prod, map_mul, hunit, mul_one]
  simp only [map_pow]
  rw [hprod]
  simp only [hzi]
  rw [Real.log_prod fun i _ => (pow_pos (hpos i) _).ne', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow, hray i]
  have h0 : 0 ≤ (m' : Fin r → ℤ) ⬝ᵥ b (j i) := (mem_monoid_basis_iff hbt).1 m'.2 (j i) (hjt i)
  have e' : (((m' : Fin r → ℤ) ⬝ᵥ b (j i)).toNat : ℝ) = (((m : Fin r → ℤ) ⬝ᵥ b (j i) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rfl
  rw [e']
  ring

include hσ hτ hm₀ in
/-- The value of a point `w` of the link of `(X_Σ, p^* π)` on a character: `-log |χ^m|_w = ⟨m, ∑_D α_D(w) v_D⟩` for `m ∈ S_σ`, the sum over local equations of the components `D` through the centre of `w`. -/
theorem neg_log_sectionValue_single (hreg : IsRegularFan F.cones)
    (w : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)))
    {T : Finset (Set (F.toricVariety k))} {z : T → (F.toricVariety k).presheaf.stalk w.centre}
    (hz : IsLocalEquations ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) w.centre T z)
    (m : monoid σ) :
    -Real.log (BethPoint.sectionValue ⊤ (LinkPoint.comap (F.toricMorphism k σ hF) w).toBethPoint
        (toricSection k σ (AddMonoidAlgebra.single m 1))) =
      toReal (m : Fin r → ℤ) ⬝ᵥ ∑ i : T, w.componentWeight i.1 • toReal (F.rayVector k i.1) := by
  have hπ := isSncPair_comap_toricBoundary (k := k) hσ hF hτ m₀ hm₀ hreg
  rw [sectionValue_comap_toricSection hF m₀ w (specializes_refl _)]
  simp only [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, RingHom.id_apply]
  rw [neg_log_seminorm_germ_single hσ hF hτ m₀ hm₀ hreg hz w.seminorm w.le_one
    (LinkPoint.seminorm_pos hπ w hz), dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, toReal_dotProduct, LinkPoint.componentWeight,
    LinkPoint.idealNorm_componentIdeal w.toBethPoint hz i]

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the retraction. Let `Σ` be a regular fan whose cones lie in `σ`, with `p` a model. For points `w`, `u` of the link of `(X_Σ, p^* π)` and `n` with `⟨m, n⟩ = -log |χ^m|_w` for `m ∈ S_σ`, the point `u` is the retraction `r(w)` exactly when its values on `A = k[σ^∨ ∩ M]` are those of `|·|_n`. -/
theorem isRetraction_iff_toricNorm (hreg : IsRegularFan F.cones)
    (hp : IsModel (F.toricMorphism k σ hF) (toricBoundary k σ m₀))
    (w u : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)))
    (n : Fin r → ℝ)
    (hn : ∀ m : monoid σ, toReal (m : Fin r → ℤ) ⬝ᵥ n = -Real.log (BethPoint.sectionValue ⊤
      (LinkPoint.comap (F.toricMorphism k σ hF) w).toBethPoint
        (toricSection k σ (AddMonoidAlgebra.single m 1)))) :
    w.IsRetraction u ↔ ∀ f, BethPoint.sectionValue ⊤
      (LinkPoint.comap (F.toricMorphism k σ hF) u).toBethPoint (toricSection k σ f) =
        toricNorm n f := by
  classical
  have hπ := isSncPair_comap_toricBoundary (k := k) hσ hF hτ m₀ hm₀ hreg
  obtain ⟨T, z, hz⟩ := hπ.exists_isLocalEquations w.centre
  have hnorm : toricNorm n =
      toricNorm (σ := σ) (k := k) (∑ i : T, w.componentWeight i.1 • toReal (F.rayVector k i.1)) := by
    funext f
    unfold toricNorm
    congr 1
    funext m
    rw [hn m.1, neg_log_sectionValue_single hσ hF hτ m₀ hm₀ hreg w hz m.1]
  have hfwd : ∀ u : LinkPoint (F.toricVariety k)
      ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)), w.IsRetraction u →
      ∀ f, BethPoint.sectionValue ⊤ (LinkPoint.comap (F.toricMorphism k σ hF) u).toBethPoint
        (toricSection k σ f) = toricNorm n f := by
    rintro u ⟨η, hη, -, hcomp, T', z', hz', hu⟩ f
    have hTT : T' = T := Finset.coe_injective (hz'.1.trans (hcomp.trans hz.1.symm))
    subst hTT
    have hα : (fun i : T' => w.componentWeight i.1) ∈
        stratumSimplex ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η T' := by
      obtain ⟨-, h0, hsum⟩ := LinkPoint.componentWeight_mem_stratumSimplex hπ w hz
      refine ⟨h0, ?_⟩
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiη : i.1 ∈ componentsThrough
          ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η := by
        rw [← hz'.1]
        exact i.2
      have hix : i.1 ∈ componentsThrough
          ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) w.centre := by
        rw [← hz.1]
        exact i.2
      have h1 := boundaryMultiplicity_eq_dotProduct_rayVector hσ hF hτ m₀ hm₀ hreg hiη
      have h2 := boundaryMultiplicity_eq_dotProduct_rayVector hσ hF hτ m₀ hm₀ hreg hix
      have h3 : (boundaryMultiplicity ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))
          η i.1 : ℝ) = (boundaryMultiplicity
            ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) w.centre i.1 : ℝ) := by
        exact_mod_cast h1.trans h2.symm
      rw [h3]
    rw [hnorm]
    exact (isMonomialAt_iff_toricNorm hσ hF hτ m₀ hm₀ hreg hp hη hz' hα u).1 hu f
  refine ⟨hfwd u, fun hu => ?_⟩
  obtain ⟨u', hu'⟩ := LinkPoint.exists_isRetraction (F.toSpec k) hπ w
  have e : u = u' := eq_of_sectionValue_toricSection hσ hF m₀ hp fun f => by
    rw [hu f, hfwd u' hu' f]
  rw [e]
  exact hu'

end Fan

end Singularity
