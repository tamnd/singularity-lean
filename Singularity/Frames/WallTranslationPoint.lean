/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.WallTranslationCentreClosure
import Singularity.Frames.WallTranslationInhomogeneous

/-!
# The rescaled translation at a point of a normalized blowup

This file proves the pointwise form of part (A) of item PC.4s.3c of issue #1432
(comment 7649392215). Let `A_T` be a cube frame over `A`, `s` a stable ideal of `X_T`,
`ρ : Z ⟶ X_T` a normalized blowup along `s` with `Z` integral, `v ∈ T`, and let `θ^Z` extend the
translation `∂/∂t_v` along `ι : K_T → K(Z)` with constant term the identity. Let `z ∈ Z` have a
Noetherian normal stalk of characteristic `p`, with the lifting property for every log chart of
`π_T 𝒪_{Z,z}`, and let `g` generate the boundary `π` at `ρ z`, with image `G` in `𝒪_{Z,z}`.
Suppose that for every generator `g` of `π` at `ρ z` the rescaled flow `∑ G^(N m) θ^Z_m T^m`
maps `𝒪_{Z,z}` into `𝒪_{Z,z}⟦X⟧` and satisfies the stable bound for the Gauss values of the
ideal `J`. Then it maps the integral closure of `Tc_τ(J)` into series with coefficients in it.

The proof restricts `A_T` to the cube frame `A_S` of `S = T \ {v}` along `q : X_T ⟶ X_S`
(`LinkFrame.CubeFrame.restricts_restrictMap`), takes a graded model `D_y ≅ 𝒪_{Z,z}`
(`LinkFrame.CubeFrame.Restricts.exists_gradedModel`) and a generator `g₀` of the boundary of
`X_S` at `q (ρ z)`, whose image `q^* g₀` generates `π` at `ρ z`, and applies
`LinkFrame.CubeFrame.Restricts.coeffsIn_integralClosurePow_of_isHomogeneousPrime` or
`LinkFrame.CubeFrame.Restricts.coeffsIn_integralClosurePow_of_not_isHomogeneousPrime` according
as `y` is homogeneous or not. Since `g = r q^* g₀` for some `r`, the rescaling by `G` differs from
the rescaling by the image of `q^* g₀` by the powers of the image of `r`
(`coeffsIn_rescale_mul_algebraMap`).

## Main results

* `Singularity.coeffsIn_rescale_mul_algebraMap`: multiplying the rescaling factor by an element of
  `R` keeps the coefficients in an ideal of `R`.
* `Singularity.LinkFrame.CubeFrame.coeffsIn_integralClosurePow_translation`: the rescaled
  translation keeps the integral closure of the Taylor coefficient ideal at every point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped LaurentPolynomial

universe u

namespace Singularity

/-- **Rescaling by a multiple keeps the coefficients in an ideal.** If the rescaled series
`∑ a^m s_m T^m` has coefficients in an ideal `I` of `R`, so does `∑ (a r)^m s_m T^m` for every
`r ∈ R`. -/
theorem coeffsIn_rescale_mul_algebraMap {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {I : Ideal R} {a : K} (r : R) {f : PowerSeries K} (h : CoeffsIn I (PowerSeries.rescale a f)) :
    CoeffsIn I (PowerSeries.rescale (a * algebraMap R K r) f) := by
  intro m
  obtain ⟨y, hy, e⟩ := h m
  refine ⟨r ^ m * y, I.mul_mem_left _ hy, ?_⟩
  rw [map_mul, map_pow, e, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, mul_pow]
  ring

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {T : Finset Patching.Var}
  {Z : Scheme.{u}} [IsIntegral Z]

/-- **The rescaled translation keeps the integral closure of the Taylor coefficient ideals at a
point** (item PC.4s.3c (A)). Let `A_T` be a cube frame over `A`, `s` a stable ideal of `X_T` and
`ρ : Z ⟶ X_T` a normalized blowup along `s` with `Z` integral, let `ι : K_T → K(Z)` be compatible
with the maps of stalks, `v ∈ T`, and let `θ^Z` extend the translation `∂/∂t_v` along `ι` with
constant term the identity. Let `z ∈ Z` have a Noetherian normal stalk of characteristic `p` with
the lifting property for every log chart of `π_T 𝒪_{Z,z}` and all lifts of an absolute `p`-basis.
Suppose that for every generator `g` of the boundary `π` at `ρ z`, with image `G` in `𝒪_{Z,z}`,
the rescaled flow `∑ G^(N m) θ^Z_m T^m` maps `𝒪_{Z,z}` into `𝒪_{Z,z}⟦X⟧`, and the Gauss value of
each of its coefficients on `J` is at most that of `Tc_τ'(J)` for every log Taylor map `τ'` and
positive form. Then for every generator `g` and log Taylor map `τ` the rescaled flow maps the
integral closure of `Tc_τ(J)` into series with coefficients in it. -/
theorem coeffsIn_integralClosurePow_translation (C : A.CubeFrame T)
    {s : C.frame.X.IdealSheafData} (hs : C.frame.IsStable s) {ρ : Z ⟶ C.frame.X}
    (hρ : IsNormalizedBlowup ρ s) (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ z f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f)) (v : T)
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ x, θ (ι x) = PowerSeries.map ι
      (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) x))
    (hθ0 : ∀ x, PowerSeries.constantCoeff (θ x) = x) (z : Z)
    [IsNoetherianRing (Z.presheaf.stalk z)] [IsIntegrallyClosed (Z.presheaf.stalk z)] (N : ℕ)
    (hint : ∀ g : C.frame.X.presheaf.stalk (ρ z),
      stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g} → ∀ F : Z.presheaf.stalk z,
        CoeffsIn (⊤ : Ideal (Z.presheaf.stalk z))
          (PowerSeries.rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
            (θ (algebraMap _ Z.functionField F))))
    (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 (Z.presheaf.stalk z)]
    [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] {p : ℕ} [Fact p.Prime]
    (hp : (p : Z.presheaf.stalk z) = 0)
    (hLall : ∀ (L' : LogChart (Z.presheaf.stalk z) (pullbackIdealAt ρ C.cubeBoundary z)) {m : ℕ}
      (b' : Fin m → Z.presheaf.stalk z), (∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
        IsAbsolutePBasis p (fun i => residue _ (b' i))) → L'.HasLogLifting p b')
    (L : LogChart (Z.presheaf.stalk z) (pullbackIdealAt ρ C.cubeBoundary z)) {n : ℕ}
    {b : Fin n → Z.presheaf.stalk z}
    {τ : Z.presheaf.stalk z →+* MvPowerSeries (L.TaylorVars n) (Z.presheaf.stalk z)}
    (hb : ∃ _ : ExpChar (ResidueField (Z.presheaf.stalk z)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m)))
    (hτ : IsLogTaylorMap L b τ) (J : Ideal (Z.presheaf.stalk z))
    (hst : ∀ g : C.frame.X.presheaf.stalk (ρ z),
      stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g} →
      ∀ (L' : LogChart (Z.presheaf.stalk z) (pullbackIdealAt ρ C.cubeBoundary z)) {m : ℕ}
      (b' : Fin m → Z.presheaf.stalk z)
      (τ' : Z.presheaf.stalk z →+* MvPowerSeries (L'.TaylorVars m) (Z.presheaf.stalk z)),
      IsLogTaylorMap L' b' τ' → ∀ (ℓ : Fin L'.rank → ℤ) (hℓ : ∀ a ∈ L'.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a),
      ∀ f ∈ J, ∀ (k : ℕ) (x : Z.presheaf.stalk z), algebraMap _ Z.functionField x =
        PowerSeries.coeff k (PowerSeries.rescale
          (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
          (θ (algebraMap _ Z.functionField f))) →
        gaussValue (LogChart.levelSeminorm (C := L') 𝕜 hℓ) τ' x ≤
          seminormIdeal (LogChart.levelSeminorm (C := L') 𝕜 hℓ) (taylorCoeffIdeal τ' J))
    (g : C.frame.X.presheaf.stalk (ρ z))
    (hg : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g}) {F : Z.presheaf.stalk z}
    (hF : F ∈ Algebra.integralClosurePow (taylorCoeffIdeal τ J) 1) :
    CoeffsIn (Algebra.integralClosurePow (taylorCoeffIdeal τ J) 1)
      (PowerSeries.rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
        (θ (algebraMap _ Z.functionField F))) := by
  classical
  set C₀ := A.cubeFrame (T.erase v)
  set q := restrictMap C C₀ (Finset.erase_subset _ _)
  have hq : C.Restricts C₀ q := restricts_restrictMap C C₀ _
  obtain ⟨-, -, -, κ, hκ⟩ := restricts_restrictMap C C₀ (Finset.erase_subset _ _)
  have hv : (v : Patching.Var) ∉ T.erase v := Finset.notMem_erase _ _
  have hT : T = insert (v : Patching.Var) (T.erase v) := (Finset.insert_erase v.2).symm
  obtain ⟨D, y, hy, hD, hDN, e, he, -⟩ := hq.exists_gradedModel hκ hv hT hs hρ z
  obtain ⟨g₀, -, hg₀⟩ := C₀.frame.boundary_invertible (q (ρ z))
  set g' := (q.stalkMap (ρ z)).hom g₀ with hg'_def
  have hg' : stalkIdeal C.frame.boundary (ρ z) = Ideal.span {g'} := by
    rw [hq.stalkIdeal_boundary, pullbackIdealAt, hg₀, Ideal.map_span, Set.image_singleton]
  have hκg : κ (algebraMap _ _ g₀) = algebraMap _ C.frame.X.functionField g' :=
    RingHom.congr_fun (hκ (ρ z)) g₀
  have hc : ι (κ (algebraMap _ _ g₀ ^ N)) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom g') ^ N := by
    rw [map_pow, map_pow, hκg, hι]
  obtain ⟨r, hr⟩ : g' ∣ g := Ideal.span_singleton_le_span_singleton.1 (hg.symm.trans hg').le
  have hG : algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom g') ^ N *
        algebraMap _ Z.functionField ((ρ.stalkMap z).hom r ^ N) := by
    rw [hr, map_mul, map_mul, mul_pow, map_pow]
  rw [hG]
  refine coeffsIn_rescale_mul_algebraMap _ ?_
  rw [← hc]
  have hint' (F : Z.presheaf.stalk z) : CoeffsIn (⊤ : Ideal (Z.presheaf.stalk z))
      (PowerSeries.rescale (ι (κ (algebraMap _ _ g₀ ^ N)))
        (θ (algebraMap _ Z.functionField F))) := by
    rw [hc]
    exact hint g' hg' F
  by_cases hyh : WallQuotient.IsHomogeneousPrime D y
  · refine hq.coeffsIn_integralClosurePow_of_isHomogeneousPrime hκ hv hT ρ z ι (hι z) hD hyh e
      he θ hθ hθ0 hg₀ N hint' 𝕜 hp hLall L hb hτ J ?_ hF
    intro L' m b' τ' hτ' ℓ hℓ f hf j x hx
    rw [hc] at hx
    exact hst g' hg' L' b' τ' hτ' ℓ hℓ f hf j x hx
  · exact hq.coeffsIn_integralClosurePow_of_not_isHomogeneousPrime hκ hv hT ρ z ι (hι z) hD hyh
      e he θ hθ hθ0 _ hint' 𝕜 L (hLall L b hb) hp hb hτ J hF

end LinkFrame.CubeFrame

end Singularity
