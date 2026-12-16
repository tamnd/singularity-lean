/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableDescent
import Singularity.Frames.WallClassZero
import Singularity.Frames.WallDegree
import Singularity.Frames.WallGaussLead
import Singularity.Frames.WallGaussProduct
import Singularity.Frames.WallModelChart

/-!
# The class zero condition at a Gauss point

This file proves the condition (W0) of the plan for Statement P(a) at a point `γ` of the link where two Gauss points agree, the step (G.4b) of item PC.5c.2 of issue #1432. Let `q : X_T ⟶ X_S` restrict the cube frame `C` on `T = S ∪ {v}` to `C₀` on `S`, let `Ξ` be an ideal sheaf of `X_T` and `s` a stable ideal sheaf of `X_S` that is good at the restriction of `γ`. Assume that the Gauss points of `Ξ` and `q^* s` at the rescaled point `γ̂` agree, that every normalized blowup along `Ξ` factors locally, near the centre of each point over `γ̂`, through every normalized blowup along `q^* s`, and that these centres are log regular for the cube boundary. Proposition 9.3.8 (`exists_commonLogRefinement`) gives these three hypotheses for `Ξ = s'_l` and `s_m = q^* s`. Then `C.ClassZeroAt κ v Ξ γ` holds: every wall model `D_y` at such a centre has a homogeneous chart for the cube boundary all of whose free weights lie in `H_y`.

Where this fits in the assembly of Statement P. The consumers of (W0) are `Restricts.isGoodAt_sliceIdeal_of_classZeroAt` and `Restricts.controlsAt_sliceIdeal_of_classZeroAt` (Frames/WallSliceControl.lean), feeding clause 1 of `LinkFrame.CubeSliceGluing`. That statement asks for one ideal `r` for all `w`, so (W0) is needed for **one** ideal `Ξ⁺` at the points `u = γ_σ(w)` for **every** point `w` of the cube link of `X_S` with `-N_v < δ(w) < 0`, points of every rational rank. The theorem here is pointwise in `γ` but keeps `Ξ` fixed, and it does not assume (W0) at an arbitrary coordinate graded point: it is to be applied to the single ideal `Ξ⁺` at each such `γ`, with `hη`, `hfac` and `hlog` supplied at that `γ` by Proposition 9.3.8.

The proof applies `GaussChoice.dz_mem_unitDegrees` to the choice `c₁` of Gauss data on `ρ` built from the homogeneous chart, and to the choice `c₂` of `Restricts.exists_gaussChoice_prod`, whose chart is a product `ℕ^V × Q₀` over a normalized blowup `f₀ : Y₀ ⟶ X_S` along `s`. The comparison map `φ` is the stalk map of the local factorization, and `ι = e⁻¹`. The germs of `Y₀` go to fractions of degree `0` and the coordinate `t_v` goes to `T`. If `t_v` is a unit at the centre of `c₂`, then `1 ∈ H_y` and there is nothing to prove. Otherwise the leading parts come from `LogChart.exists_lead_prod`, applied to the numerator and the denominator of the free coefficient `ζ_k` of each parameter `ζ_k T^(d_k)`.

## Main results

* `Singularity.GaussChoice.dz_mem_unitDegrees_prod`: the ring level step, for a product chart.
* `Singularity.LinkFrame.CubeFrame.Restricts.classZeroAt_of_gaussPoint_eq`: (W0) at a point where the Gauss points of `Ξ` and `q^* s` agree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped LaurentPolynomial

universe u

namespace Singularity

set_option backward.isDefEq.respectTransparency false in
/-- The square `g ≫ f = g' ≫ f'` on stalks: the stalk maps of `f` and `g` compose to the stalk maps of `f'` and `g'`, after the identification of the stalks of `X` at the two equal points. -/
theorem stalkMap_comp_of_comp_eq {X Y Z W : Scheme.{u}} {f : Y ⟶ X} {g : W ⟶ Y} {f' : Z ⟶ X}
    {g' : W ⟶ Z} (h : g ≫ f = g' ≫ f') (w : W) (hs : f' (g' w) ⤳ f (g w)) :
    f.stalkMap (g w) ≫ g.stalkMap w =
      X.presheaf.stalkSpecializes hs ≫ f'.stalkMap (g' w) ≫ g'.stalkMap w := by
  rw [← Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_congr_hom _ _ h, Scheme.Hom.stalkMap_comp]
  rfl

namespace GaussChoice

open WallQuotient

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {π I₁ I₂ : X.IdealSheafData} {w : BethPoint X}

/-- **(G) for a product chart.** In the setting of `GaussChoice.dz_mem_unitDegrees`, let the chart of `c₂` be a product `ℕ^V × Q₀` of a chart `C₀` of a local ring `R₀`, with monomial `j(e^c) t^b` at `(b, c)`, along a map `j : R₀ → 𝒪_{Z,x}` with a retraction `r` that kills the `t_v`. Let `ι ∘ φ` send `j(a)` to the fraction `Φ(a) T^0` and every `t_v` to `T`. If each parameter of `c₁` goes under `ι` to a fraction `ζ_k T^(d_k)` with `ζ_k Φ(b) = Φ(a)` for some `a ≠ 0` and `b ≠ 0` in `R₀`, then every `d_k` lies in `H_y`. The leading parts of `j(a) t^(d_k⁺)` and `j(b) t^(d_k⁻)` come from `LogChart.exists_lead_prod`, and their monomials have `t`-degrees `d_k⁺` and `d_k⁻`. -/
theorem dz_mem_unitDegrees_prod (hp : ∀ x : X, (p : X.presheaf.stalk x) = 0)
    (c₁ : GaussChoice p π I₁ w) (c₂ : GaussChoice p π I₂ w)
    (φ : c₂.Y.presheaf.stalk c₂.point.centre →+* c₁.Y.presheaf.stalk c₁.point.centre)
    (hφ : IsLocalHom φ ∧ Function.Injective φ ∧ ∀ J : X.IdealSheafData,
      pullbackIdealAt c₁.f J c₁.point.centre = (pullbackIdealAt c₂.f J c₂.point.centre).map φ)
    (hgauss : ∀ g, c₁.gaussSeminorm (φ g) = c₂.gaussSeminorm g)
    (hL : c₂.chart.HasLogLifting p c₂.b)
    (hv0 : ∀ a, 0 < c₂.point.seminorm (c₂.chart.mono a))
    {F : Type*} [Field F] {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] (hD : IsGraded D)
    (ι : c₁.Y.presheaf.stalk c₁.point.centre →+* Localization.AtPrime y)
    (hι : Function.Injective ι) {R₀ : Type u} [CommRing R₀] [IsLocalRing R₀]
    [IsNoetherianRing R₀] {P₀ : Ideal R₀} {C₀ : LogChart R₀ P₀} {V : Type*} [Fintype V] (v₀ : V)
    {j : R₀ →+* c₂.Y.presheaf.stalk c₂.point.centre} {t : V → c₂.Y.presheaf.stalk c₂.point.centre}
    {ψ : c₂.chart.monoid ≃+ (V →₀ ℕ) × C₀.monoid}
    (hψ : ∀ x, c₂.chart.mono x = j (C₀.mono (ψ x).2) * ∏ v, t v ^ (ψ x).1 v)
    {r : c₂.Y.presheaf.stalk c₂.point.centre →+* R₀} (hrj : ∀ z, r (j z) = z)
    (hrt : ∀ v, r (t v) = 0) (Φ : R₀ → F)
    (hΦ : ∀ a, IsFrac D y (Φ a) 0 ∧ ι (φ (j a)) = frac D y (Φ a) 0)
    (h11 : IsFrac D y 1 1) (ht : ∀ v, ι (φ (t v)) = frac D y 1 1)
    (dz : Fin c₁.chart.dim → ℤ)
    (hζ : ∀ k, ∃ (a b : R₀) (ζ : F), a ≠ 0 ∧ b ≠ 0 ∧ IsFrac D y ζ (dz k) ∧
      ι (c₁.chart.param k) = frac D y ζ (dz k) ∧ ζ * Φ b = Φ a) :
    ∀ k, dz k ∈ unitDegrees D y := by
  classical
  have := c₂.isNormalizedBlowup.isLocallyNoetherian
  have hp₂ : (p : c₂.Y.presheaf.stalk c₂.point.centre) = 0 := by
    rw [← map_natCast (c₂.f.stalkMap c₂.point.centre).hom, hp, map_zero]
  have hp₀ : (p : R₀) = 0 := by rw [← map_natCast r, hp₂, map_zero]
  have : CharP R₀ p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp₀
  have : CharP (c₂.Y.presheaf.stalk c₂.point.centre) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 hp₂
  let : Algebra (ZMod p) R₀ := ZMod.algebra _ _
  let : Algebra (ZMod p) (c₂.Y.presheaf.stalk c₂.point.centre) := ZMod.algebra _ _
  have hpow : ∀ n : ℕ, IsFrac D y 1 n := fun n => by simpa using h11.pow n
  have hsum : ∀ b : V →₀ ℕ, ι (φ (∏ v, t v ^ b v)) = frac D y 1 ((∑ v, b v : ℕ) : ℤ) := by
    intro b
    rw [map_prod, map_prod]
    simp only [map_pow, ht]
    rw [Finset.prod_pow_eq_pow_sum, frac_pow h11, one_pow, mul_one]
  have hΦ2 : ∀ a, ι (φ (j a)) = frac D y (Φ a) 0 := fun a => (hΦ a).2
  have hone : ∀ n : ℕ, ∑ v, (Finsupp.single v₀ n) v = n := fun n => by
    simp [Finsupp.single_apply]
  refine dz_mem_unitDegrees hp c₁ c₂ φ hφ hgauss hL hv0 hD ι hι
    (κ := fun x => Φ (C₀.mono (ψ x).2)) (deg := fun x => ((∑ v, (ψ x).1 v : ℕ) : ℤ))
    (fun x => ((hΦ _).1.mul (hpow _)).of_eq (mul_one _) (zero_add _))
    (fun x => by rw [hψ, map_mul, map_mul, hΦ2, hsum, frac_mul (hΦ _).1 (hpow _), mul_one,
      zero_add]) dz ?_
  intro k μ hμ
  obtain ⟨a, b, ζ, ha, hb, hζf, hζe, hζab⟩ := hζ k
  obtain ⟨s, S, c, hS, hSψ, hf1, hf2⟩ :=
    LogChart.exists_lead_prod hψ (ZMod p) hrj hrt hμ ha (Finsupp.single v₀ (dz k).toNat)
  obtain ⟨s', S', d, hS', hSψ', hg1, hg2⟩ :=
    LogChart.exists_lead_prod hψ (ZMod p) hrj hrt hμ hb (Finsupp.single v₀ (-dz k).toNat)
  refine ⟨_, _, s, s', S, S', c, d, ?_, hS, hf1, hf2, hS', hg1, hg2, fun x hx x' hx' => ?_⟩
  · apply hι
    simp only [LogChart.mono_symm_prod hψ, C₀.mono_zero, map_one, one_mul, map_mul, hΦ2, hsum,
      hone, hζe]
    rw [frac_mul (hΦ b).1 (hpow _), frac_mul hζf ((hΦ b).1.mul (hpow _)),
      frac_mul (hΦ a).1 (hpow _), mul_one, mul_one, hζab]
    congr 1
    omega
  · simp only [hSψ x hx, hSψ' x' hx', hone]
    omega

end GaussChoice

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- The square of `Restricts`: `X_T` is the base change of `𝔸^(T \ S)_A ⟶ A` along `X_S ⟶ A`. -/
theorem Restricts.isPullback_sdiffCoords (hq : C.Restricts C₀ q) :
    IsPullback (C.sdiffCoords S) q (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X) C₀.proj := by
  obtain ⟨h, hproj, hcoord, -⟩ := hq
  obtain rfl : q = restrictMap C C₀ h :=
    C₀.hom_ext (by simp [restrictMap, hproj]) fun v => by simp [restrictMap, hcoord]
  exact isPullback_restrictMap C C₀ h

open WallQuotient in
/-- **(W0) at a Gauss point** (step (G.4b) of item PC.5c.2). Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `γ` a point of the cube link of `X_T`, and `s` a stable ideal sheaf of `X_S` good at the restriction of `γ`. Let `Ξ` be an ideal sheaf of `X_T` such that:

* `hη`: the Gauss points of `Ξ` and `q^* s` at `γ̂` agree;
* `hfac`: every normalized blowup along `Ξ` factors, near the centre of each point over `γ̂`, through every normalized blowup along `q^* s`;
* `hlog`: the centres of the points over `γ̂` on the normalized blowups along `Ξ` are log regular for the cube boundary.

Then `C.ClassZeroAt κ v Ξ γ` holds. Proposition 9.3.8 (`exists_commonLogRefinement`) gives the three hypotheses with `Ξ = s'_l` and `s_m = q^* s`. The assembly of Statement P applies this at every point `γ = γ_σ(w)` of the cube link with one fixed ideal `Ξ⁺`, as the input `hW0` of `Restricts.isGoodAt_sliceIdeal_of_classZeroAt`. -/
theorem Restricts.classZeroAt_of_gaussPoint_eq [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ : C.frame.X.IdealSheafData} {s : C₀.frame.X.IdealSheafData} (hs : C₀.frame.IsStable s)
    {γ : C.frame.Link} (hγ : γ ∈ C.cubeLink) (hgood : C₀.IsGoodAt p s (restrictLink hq γ))
    (G : GaussPointOnLink p C.cubeBoundary)
    (hη : ∃ (h₁ : IsAdmissible C.cubeBoundary Ξ) (h₂ : IsAdmissible C.cubeBoundary (s.comap q))
      (g₁ : C.IsGoodAt p Ξ γ) (g₂ : C.IsGoodAt p (s.comap q) γ),
      G.point Ξ (C.rescaleLink ⟨γ, hγ⟩) h₁ g₁ = G.point (s.comap q) (C.rescaleLink ⟨γ, hγ⟩) h₂ g₂)
    (hfac : ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
      ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale γ) →
      ∀ ⦃Y : Scheme.{u}⦄ ⦃g : Y ⟶ C.frame.X⦄, IsNormalizedBlowup g (s.comap q) →
        ∃ W : Z.Opens, w'.centre ∈ W ∧ ∃ k : W.toScheme ⟶ Y, k ≫ g = W.ι ≫ ρ)
    (hlog : ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
      ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale γ) →
        IsLogRegular (Z.presheaf.stalk w'.centre) (pullbackIdealAt ρ C.cubeBoundary w'.centre)) :
    C.ClassZeroAt κ v Ξ γ := by
  classical
  intro Z ρ hρ w' hw' D y _ e hW
  obtain ⟨h₁, h₂, g₁, g₂, hGG⟩ := hη
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C₀.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C₀.frame.X :=
    LocallyOfFiniteType.isLocallyNoetherian C₀.frame.toBase
  have hX := C.frame.isIntegrallyClosed
  have hX₀ := C₀.frame.isIntegrallyClosed
  have hπ : IsNowhereDense (C.cubeBoundary.support : Set C.frame.X) :=
    isNowhereDense_support_of_invertible C.cubeBoundary_invertible
  have hπ₀ : IsNowhereDense (C₀.cubeBoundary.support : Set C₀.frame.X) :=
    isNowhereDense_support_of_invertible C₀.cubeBoundary_invertible
  have := hρ.isProper
  have := hρ.isLocallyNoetherian
  obtain ⟨Ch⟩ := hW.exists_homChart hq hκ hv hT hρ (hlog hρ w' hw')
  refine ⟨Ch, ?_⟩
  -- The choice `c₁` of Gauss data on `ρ`, with the chart `Ch.chart` moved along `e`.
  have hP : ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e).map e =
      pullbackIdealAt ρ C.cubeBoundary w'.centre :=
    Ideal.map_comap_of_surjective _ e.surjective _
  obtain ⟨n₁, b₁, hb₁⟩ := exists_isAbsolutePBasis_lift k hk (ρ ≫ C.frame.toBase) w'.centre
  have hL₁ := hasLogLifting_comap k hk (ρ ≫ C.frame.toBase) (fun y => (hρ.isNormal y).1) ρ
    C.cubeBoundary w'.centre (Ch.chart.mapEquiv e hP) b₁ hb₁
  obtain ⟨τ₁, hτ₁, -⟩ := (Ch.chart.mapEquiv e hP).existsUnique_isLogTaylorMap hL₁
    (natCast_eq_zero_stalk k (ρ ≫ C.frame.toBase) w'.centre)
  let c₁ : GaussChoice p C.cubeBoundary Ξ (C.rescaleLink ⟨γ, hγ⟩).toBethPoint :=
    ⟨Z, ρ, hρ, w', hw', Ch.chart.mapEquiv e hP, n₁, b₁, hb₁, τ₁, hτ₁⟩
  -- The choice `c₂` with a product chart, and the comparison map `φ`.
  obtain ⟨c₂, Y₀, f₀, g, hf₀, hpb, hL₂, hv₂, C₂₀, ψ, hψ⟩ : ∃ (c₂ : GaussChoice p C.cubeBoundary
      (s.comap q) (C.rescaleLink ⟨γ, hγ⟩).toBethPoint) (Y₀ : Scheme.{u}) (f₀ : Y₀ ⟶ C₀.frame.X)
      (g : c₂.Y ⟶ Y₀), IsNormalizedBlowup f₀ s ∧ IsPullback g c₂.f f₀ q ∧
      c₂.chart.HasLogLifting p c₂.b ∧ (∀ a, 0 < c₂.point.seminorm (c₂.chart.mono a)) ∧
      ∃ (C₂₀ : LogChart (Y₀.presheaf.stalk (g c₂.point.centre))
          (pullbackIdealAt f₀ C₀.cubeBoundary (g c₂.point.centre)))
        (ψ : c₂.chart.monoid ≃+ ({v : ULift.{u} ↥(T \ S) // c₂.Y.presheaf.germ ⊤ c₂.point.centre
          trivial ((c₂.f ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X v)) ∈
            maximalIdeal (c₂.Y.presheaf.stalk c₂.point.centre)} →₀ ℕ) × C₂₀.monoid),
        ∀ x : c₂.chart.monoid, c₂.chart.mono x =
          (g.stalkMap c₂.point.centre).hom (C₂₀.mono (ψ x).2) *
            ∏ v : {v : ULift.{u} ↥(T \ S) // c₂.Y.presheaf.germ ⊤ c₂.point.centre trivial
              ((c₂.f ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X v)) ∈
                maximalIdeal (c₂.Y.presheaf.stalk c₂.point.centre)},
              c₂.Y.presheaf.germ ⊤ c₂.point.centre trivial
                ((c₂.f ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X v.1)) ^ (ψ x).1 v :=
    hq.exists_gaussChoice_prod hk hs hγ hgood
  obtain ⟨W, hW', kW, hkW⟩ := hfac hρ w' hw' c₂.isNormalizedBlowup
  have hk : kW ≫ c₂.f = W.ι ≫ c₁.f := hkW
  have hx := GaussChoice.map_centre_eq (w := C.rescaleLink ⟨γ, hγ⟩) hX h₂ c₁ c₂ hW' hk
  have hφ := GaussChoice.stalkHom_spec (w := C.rescaleLink ⟨γ, hγ⟩) hX hπ h₁ h₂ c₁ c₂ hW' hk hx
  have hgauss := GaussChoice.gaussSeminorm_stalkHom (w := C.rescaleLink ⟨γ, hγ⟩) hX h₂ c₁ c₂ hW' hk hx
    (by rw [← G.point_toBethPoint_eq_gaussBeth (w := C.rescaleLink ⟨γ, hγ⟩) h₁ g₁ c₁,
      ← G.point_toBethPoint_eq_gaussBeth (w := C.rescaleLink ⟨γ, hγ⟩) h₂ g₂ c₂, hGG])
    (by rw [← G.point_toBethPoint_eq_gaussBeth (w := C.rescaleLink ⟨γ, hγ⟩) h₂ g₂ c₂]
        exact (G.point _ (C.rescaleLink ⟨γ, hγ⟩) h₂ g₂).idealNorm_boundary)
  have hfx : ρ w'.centre = c₂.f c₂.point.centre := by
    have h1 := congrArg (fun h : W.toScheme ⟶ C.frame.X => h ⟨w'.centre, hW'⟩) hkW
    exact h1.symm.trans (congrArg c₂.f hx)
  have hsp : c₁.f c₁.point.centre ⤳ c₂.f c₂.point.centre := specializes_of_eq hfx
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = GaussChoice.stalkHom (w := C.rescaleLink ⟨γ, hγ⟩) c₁ c₂ hW' kW hx := ⟨_, rfl⟩
  rw [← hφdef] at hφ hgauss
  -- Germs of `X_T` at the centre of `c₂` whose image is `c T^d` go to the fraction `c T^d`.
  have hE : ∀ (m : C.frame.X.presheaf.stalk (c₂.f c₂.point.centre))
      (c : C₀.frame.X.functionField) (d : ℤ), algebraMap _ C.frame.X.functionField m =
        laurentMap κ v (LaurentPolynomial.C c * LaurentPolynomial.T d) →
      IsFrac D y c d ∧ e.symm (φ ((c₂.f.stalkMap c₂.point.centre).hom m)) = frac D y c d := by
    intro m c d hm
    rw [hφdef, GaussChoice.stalkHom_stalkMap (w := C.rescaleLink ⟨γ, hγ⟩) c₁ c₂ hW' hk hx hsp m]
    exact hW.symm_stalkMap_eq_frac hq hκ hv hT (by rw [algebraMap_stalkSpecializes]; exact hm)
  -- Germs of `X_S` go to fractions of degree `0`.
  have hqf : q (c₂.f c₂.point.centre) = f₀ (g c₂.point.centre) := by
    rw [← Scheme.Hom.comp_apply c₂.f q, ← hpb.w, Scheme.Hom.comp_apply]
  have hβE : ∀ β : C₀.frame.X.presheaf.stalk (f₀ (g c₂.point.centre)),
      IsFrac D y (algebraMap _ C₀.frame.X.functionField β) 0 ∧
        e.symm (φ ((g.stalkMap c₂.point.centre).hom ((f₀.stalkMap _).hom β))) =
          frac D y (algebraMap _ C₀.frame.X.functionField β) 0 := by
    intro β
    have h1 := congrArg (fun F => F.hom β)
      (stalkMap_comp_of_comp_eq hpb.w c₂.point.centre (specializes_of_eq hqf))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h1]
    refine hE _ _ 0 ?_
    rw [laurentMap_C_mul_T, zpow_zero, mul_one, ← algebraMap_stalkSpecializes
      (specializes_of_eq hqf) β]
    exact (RingHom.congr_fun (hκ (c₂.f c₂.point.centre)) _).symm
  -- Germs of `Y₀` go to fractions of degree `0`, through the function field of `X_S`.
  have hsN := hπ₀.mono (C₀.isAdmissible_cubeBoundary_of_isStable hs)
  have := hf₀.isLocallyNoetherian
  have : IsIntegral Y₀ := hf₀.isIntegral hX₀ hsN
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : C₀.frame.X.functionField ≃+* Y₀.functionField,
      ∀ (z : Y₀) (f : C₀.frame.X.presheaf.stalk (f₀ z)),
        Ψ (algebraMap _ _ f) = algebraMap _ _ ((f₀.stalkMap z).hom f) :=
    ⟨_, hf₀.functionFieldEquiv_algebraMap hX₀ hsN⟩
  have hΦ : ∀ a : Y₀.presheaf.stalk (g c₂.point.centre),
      IsFrac D y (Ψ.symm (algebraMap _ Y₀.functionField a)) 0 ∧
        e.symm (φ ((g.stalkMap c₂.point.centre).hom a)) =
          frac D y (Ψ.symm (algebraMap _ Y₀.functionField a)) 0 := by
    intro a
    obtain ⟨β', β, hβ, hββ⟩ := IsFractionRing.div_surjective
      (A := C₀.frame.X.presheaf.stalk (f₀ (g c₂.point.centre)))
      (Ψ.symm (algebraMap _ Y₀.functionField a))
    have hβ0 : algebraMap _ C₀.frame.X.functionField β ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hβ
    have hβ' : algebraMap _ C₀.frame.X.functionField β' =
        Ψ.symm (algebraMap _ Y₀.functionField a) * algebraMap _ _ β := by
      rw [← hββ, div_mul_cancel₀ _ hβ0]
    have hmul : a * (f₀.stalkMap _).hom β = (f₀.stalkMap _).hom β' := by
      apply IsFractionRing.injective (Y₀.presheaf.stalk (g c₂.point.centre)) Y₀.functionField
      rw [map_mul, ← hΨ, ← hΨ, hβ', map_mul, RingEquiv.apply_symm_apply]
    have h2 := congrArg (fun x => e.symm (φ ((g.stalkMap c₂.point.centre).hom x))) hmul
    simp only [map_mul] at h2
    rw [(hβE β).2, (hβE β').2, mul_comm] at h2
    obtain ⟨h3, h4⟩ := isFrac_div_of_mul_eq_of_isFrac hW.isGraded (hβE β).1 (hβE β').1 hβ0 h2
    rw [sub_zero, hββ] at h3 h4
    exact ⟨h3, h4.symm⟩
  -- The coordinate `t_v` goes to `T`.
  have hvT : (v : Patching.Var) ∈ T \ S := Finset.mem_sdiff.2 ⟨v.2, hv⟩
  have hdown : ∀ v' : ULift.{u} ↥(T \ S), v' = ULift.up ⟨(v : Patching.Var), hvT⟩ := fun v' =>
    ULift.ext (Subtype.ext ((Finset.mem_insert.1 ((Finset.ext_iff.1 hT _).1
      (Finset.mem_sdiff.1 v'.down.2).1)).resolve_right (Finset.mem_sdiff.1 v'.down.2).2))
  have ht : ∀ v' : ULift.{u} ↥(T \ S), IsFrac D y 1 1 ∧
      e.symm (φ (c₂.Y.presheaf.germ ⊤ c₂.point.centre trivial
        ((c₂.f ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X v')))) = frac D y 1 1 := by
    intro v'
    obtain rfl := hdown v'
    have hg : c₂.Y.presheaf.germ ⊤ c₂.point.centre trivial ((c₂.f ≫ C.sdiffCoords S).appTop
        (AffineSpace.coord A.X (ULift.up ⟨(v : Patching.Var), hvT⟩))) =
        (c₂.f.stalkMap c₂.point.centre).hom (C.frame.X.presheaf.germ ⊤ (c₂.f c₂.point.centre)
          trivial ((C.sdiffCoords S).appTop
            (AffineSpace.coord A.X (ULift.up ⟨(v : Patching.Var), hvT⟩)))) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact (Scheme.Hom.germ_stalkMap_apply c₂.f ⊤ c₂.point.centre trivial _).symm
    rw [hg]
    refine hE _ 1 1 ?_
    have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨c₂.f c₂.point.centre, trivial⟩⟩
    rw [laurentMap_C_mul_T, map_one, one_mul, zpow_one]
    simp only [sdiffCoords, AffineSpace.homOfVector_appTop_coord]
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := C.frame.X) (U := ⊤)
      (x := c₂.f c₂.point.centre) trivial _
  have h11 : IsFrac D y 1 1 := (ht (ULift.up ⟨(v : Patching.Var), hvT⟩)).1
  by_cases hm : ∀ v' : ULift.{u} ↥(T \ S), c₂.Y.presheaf.germ ⊤ c₂.point.centre trivial
      ((c₂.f ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X v')) ∈
        maximalIdeal (c₂.Y.presheaf.stalk c₂.point.centre)
  swap
  · -- `t_v` is a unit at the centre of `c₂`, so `T` is a unit of `D_y` and `1 ∈ H_y`.
    push Not at hm
    obtain ⟨v', hv'⟩ := hm
    have hu := ((notMem_maximalIdeal.1 hv').map φ).map e.symm
    rw [(ht v').2] at hu
    obtain ⟨-, hinv⟩ := h11.inv_of_notMem fun h => (mem_maximalIdeal _).1 h hu
    have h1 : (1 : ℤ) ∈ unitDegrees D y := mem_unitDegrees.2 ⟨1, one_ne_zero, h11, hinv⟩
    intro i
    simpa using zsmul_mem h1 (Ch.dz i)
  -- The free coefficients `ζ_k` are quotients of germs of `Y₀`.
  have hζ : ∀ i, ∃ (a b : Y₀.presheaf.stalk (g c₂.point.centre)) (ζ : C₀.frame.X.functionField),
      a ≠ 0 ∧ b ≠ 0 ∧ IsFrac D y ζ (Ch.dz i) ∧
        e.symm (c₁.chart.param i) = frac D y ζ (Ch.dz i) ∧
          ζ * Ψ.symm (algebraMap _ Y₀.functionField b) =
            Ψ.symm (algebraMap _ Y₀.functionField a) := by
    intro i
    have hζ0 : Ch.freeCoef i ≠ 0 := by
      have : IsNoetherianRing (Localization.AtPrime y) :=
        isNoetherianRing_of_ringEquiv _ e.symm
      intro h0
      apply Ch.chart.param_notMem_boundaryIdeal i
      rw [Ch.param_eq, h0, frac_zero]
      exact Ideal.zero_mem _
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective
      (A := Y₀.presheaf.stalk (g c₂.point.centre)) (Ψ (Ch.freeCoef i))
    have hb0 : algebraMap _ Y₀.functionField b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    refine ⟨a, b, Ch.freeCoef i, fun ha => ?_, nonZeroDivisors.ne_zero hb, Ch.isFrac_free i,
      (e.symm_apply_apply _).trans (Ch.param_eq i), ?_⟩
    · rw [ha, map_zero, zero_div] at hab
      exact hζ0 (Ψ.injective (hab.symm.trans (map_zero Ψ).symm))
    · apply Ψ.injective
      rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← hab,
        div_mul_cancel₀ _ hb0]
  -- The product chart: a retraction of `g^*` that kills `t_v`, and the ring level step.
  obtain ⟨r, hrj, hrt⟩ := exists_stalk_retraction
    (hpb.flip.paste_horiz hq.isPullback_sdiffCoords) c₂.point.centre hm
  refine GaussChoice.dz_mem_unitDegrees_prod (fun x => natCast_eq_zero_stalk k C.frame.toBase x)
    c₁ c₂ φ hφ hgauss hL₂ hv₂ hW.isGraded e.symm.toRingHom e.symm.injective (C₀ := C₂₀)
    ⟨ULift.up ⟨(v : Patching.Var), hvT⟩, hm _⟩ hψ hrj (fun v' => hrt v'.1)
    (fun a => Ψ.symm (algebraMap _ Y₀.functionField a)) ?_ h11 ?_ Ch.dz ?_
  · exact hΦ
  · exact fun v' => (ht v'.1).2
  · exact hζ

end LinkFrame.CubeFrame

end Singularity
