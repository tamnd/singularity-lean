/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquivLifting
import Singularity.Frames.WallTranslationCentre
import Singularity.Frames.WallTranslationDichotomy
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal

/-!
# The rescaled translation at a homogeneous centre

This file proves the case of part (A) of item PC.4s.3c of issue #1432 (comment 7649392215) where
the centre is homogeneous. Let `X_T → X_S` restrict the cube frame `A_T` to `A_S` with
`T = S ∪ {v}`, let `ρ : Z ⟶ X_T` with `Z` integral, and let `e : D_y ≅ 𝒪_{Z,z}` be a model of a
stalk of `Z` by a graded Noetherian subring `D` of `K_S[T, T⁻¹]` with `y` homogeneous, compatible
with the Laurent map `T ↦ t_v`, as in `LinkFrame.CubeFrame.Restricts.exists_wallModel`. Let `θ^Z`
extend the translation `∂/∂t_v` along `ι : K_T → K(Z)` with constant term the identity, let `g₀`
generate the boundary `π` of `X_S` at the image of `z`, and suppose that the rescaled flow
`∑ ι(g₀)^(N m) θ^Z_m T^m` maps `𝒪_{Z,z}` into `𝒪_{Z,z}⟦X⟧`.

The conjugate `Θ` of the rescaled flow by `e` is a scaled translation of `D_y` with constant
`c = g₀^N` (`LinkFrame.CubeFrame.exists_isScaledTranslation`), with slope `r / s` for
`r = c t^0` and `s = t` (`WallQuotient.isSlope_frac`). The ideal `e⁻¹(π_T 𝒪_{Z,z})` is generated
by a fraction, so it has a homogeneous chart (`WallQuotient.nonempty_homChart_of_eq_span_frac`).
The lifting property and the stable bound for the Gauss values move from `𝒪_{Z,z}` to `D_y` along
`e` (`Singularity.Control.ChartEquivLifting`), and the dichotomy
`WallQuotient.coeff_mem_integralClosurePow_of_homChart` applies.

## Main results

* `Singularity.LinkFrame.CubeFrame.Restricts.coeffsIn_integralClosurePow_of_isHomogeneousPrime`:
  the rescaled flow keeps the integral closure of every Taylor coefficient ideal at a homogeneous
  centre, under the stable bound for the Gauss values.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField} {Z : Scheme.{u}} [IsIntegral Z]

omit [IsIntegral Z] in
/-- **The boundary of `X_T` at a point of `Z` lies in the radical of `π_S`.** -/
theorem Restricts.pullbackIdealAt_cubeBoundary_le_radical (hq : C.Restricts C₀ q) {v : T}
    (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S) (ρ : Z ⟶ C.frame.X)
    (z : Z) {g₀ : C₀.frame.X.presheaf.stalk (q (ρ z))}
    (hg₀ : stalkIdeal C₀.frame.boundary (q (ρ z)) = Ideal.span {g₀}) :
    pullbackIdealAt ρ C.cubeBoundary z ≤
      (Ideal.span {ρ.stalkMap z ((q.stalkMap (ρ z)).hom g₀)}).radical := by
  rw [hq.pullbackIdealAt_cubeBoundary hv hT, pullbackIdealAt_comp]
  have h₁ := Ideal.map_mono (f := (ρ.stalkMap z).hom)
    (C₀.pullbackIdealAt_cubeBoundary_le_radical q (ρ z) hg₀)
  have h₂ := Ideal.map_radical_le (f := (ρ.stalkMap z).hom)
    (I := Ideal.span {(q.stalkMap (ρ z)).hom g₀})
  rw [Ideal.map_span, Set.image_singleton] at h₂
  exact Ideal.mul_le_left.trans (h₁.trans h₂)

set_option maxHeartbeats 1000000 in
/-- **The rescaled translation at a homogeneous centre keeps the integral closure of the Taylor
coefficient ideals** (item PC.4s.3c (A)). Let `X_T → X_S` restrict `A_T` to `A_S` with
`T = S ∪ {v}`, let `e : D_y ≅ 𝒪_{Z,z}` be compatible with the Laurent map as in
`Restricts.exists_wallModel`, with `D` graded and Noetherian and `y` homogeneous, and let `θ^Z`
extend the translation `∂/∂t_v` along `ι` with constant term the identity. Let `g₀` generate the
boundary `π` of `X_S` at the image of `z`, and suppose that the rescaled flow
`∑ ι(g₀)^(N m) θ^Z_m(F) T^m` has coefficients in `𝒪_{Z,z}` for every `F ∈ 𝒪_{Z,z}`. Let `𝒪_{Z,z}`
be Noetherian and normal of characteristic `p`, with the lifting property for every log chart for
`π_T 𝒪_{Z,z}` and all lifts of an absolute `p`-basis of the residue field, and let `τ` be a log
Taylor map for a log chart `L` for `π_T 𝒪_{Z,z}` and such lifts `b`. Suppose the stable bound: for
every log Taylor map `τ'` for a log chart for `π_T 𝒪_{Z,z}`, every positive form `λ` of it, every
`f ∈ J` and every coefficient `y` of the rescaled flow of `f`, the Gauss value of `y` at the
monomial valuation of `λ` is at most the value of `Tc_τ'(J)`. Then the rescaled flow maps the
integral closure of `Tc_τ(J)` into series with coefficients in it. -/
theorem Restricts.coeffsIn_integralClosurePow_of_isHomogeneousPrime (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    (ρ : Z ⟶ C.frame.X) (z : Z) [IsNoetherianRing (Z.presheaf.stalk z)]
    [IsIntegrallyClosed (Z.presheaf.stalk z)] (ι : C.frame.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap (C.frame.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    {D : Subring C₀.frame.X.functionField[T;T⁻¹]} {y : Ideal D} [y.IsPrime] [IsNoetherianRing D]
    (hD : WallQuotient.IsGraded D) (hy : WallQuotient.IsHomogeneousPrime D y)
    (e : Localization.AtPrime y ≃+* Z.presheaf.stalk z)
    (he : ∀ (a : D) (s : y.primeCompl) (g : C.frame.X.presheaf.stalk (ρ z)),
      e (IsLocalization.mk' _ a s) = ρ.stalkMap z g →
        laurentMap κ v a = algebraMap _ C.frame.X.functionField g * laurentMap κ v (s : D))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ x, θ (ι x) = PowerSeries.map ι
      (C.frame.flow (Fin.cast C.chainLength_eq.symm (Fin.natAdd A.chainLength (C.order v))) x))
    (hθ0 : ∀ x, PowerSeries.constantCoeff (θ x) = x) {g₀ : C₀.frame.X.presheaf.stalk (q (ρ z))}
    (hg₀ : stalkIdeal C₀.frame.boundary (q (ρ z)) = Ideal.span {g₀}) (N : ℕ)
    (hint : ∀ F : Z.presheaf.stalk z, CoeffsIn (⊤ : Ideal (Z.presheaf.stalk z))
      (PowerSeries.rescale (ι (κ (algebraMap _ _ g₀ ^ N)))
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
    (hst : ∀ (L' : LogChart (Z.presheaf.stalk z) (pullbackIdealAt ρ C.cubeBoundary z)) {m : ℕ}
      (b' : Fin m → Z.presheaf.stalk z)
      (τ' : Z.presheaf.stalk z →+* MvPowerSeries (L'.TaylorVars m) (Z.presheaf.stalk z)),
      IsLogTaylorMap L' b' τ' → ∀ (ℓ : Fin L'.rank → ℤ) (hℓ : ∀ a ∈ L'.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a),
      ∀ f ∈ J, ∀ (k : ℕ) (x : Z.presheaf.stalk z), algebraMap _ Z.functionField x =
        PowerSeries.coeff k (PowerSeries.rescale (ι (κ (algebraMap _ _ g₀ ^ N)))
          (θ (algebraMap _ Z.functionField f))) →
        gaussValue (LogChart.levelSeminorm (C := L') 𝕜 hℓ) τ' x ≤
          seminormIdeal (LogChart.levelSeminorm (C := L') 𝕜 hℓ) (taylorCoeffIdeal τ' J))
    {F : Z.presheaf.stalk z} (hF : F ∈ Algebra.integralClosurePow (taylorCoeffIdeal τ J) 1) :
    CoeffsIn (Algebra.integralClosurePow (taylorCoeffIdeal τ J) 1)
      (PowerSeries.rescale (ι (κ (algebraMap _ _ g₀ ^ N)))
        (θ (algebraMap _ Z.functionField F))) := by
  set R := Localization.AtPrime y
  obtain ⟨Θ, hΘ, hΘeq⟩ := exists_isScaledTranslation hq hκ hv hT ρ z ι hι hD e he θ hθ _ hint
  have hΘ0 (x : R) : PowerSeries.constantCoeff (Θ x) = x := by
    have h := congrArg (PowerSeries.coeff 0) (hΘeq x)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (θ _), hθ0] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact e.injective (IsFractionRing.injective _ Z.functionField h)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.symm
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e.symm
  let : Algebra 𝕜 R := (e.symm.toRingHom.comp (algebraMap 𝕜 _)).toAlgebra
  -- A homogeneous chart for `e⁻¹(π_T)`.
  have hP : (pullbackIdealAt ρ C.cubeBoundary z).map e.symm =
      (pullbackIdealAt ρ C.cubeBoundary z).comap e := Ideal.map_symm e
  have hP' : ((pullbackIdealAt ρ C.cubeBoundary z).comap e).map e =
      pullbackIdealAt ρ C.cubeBoundary z := Ideal.map_comap_of_surjective _ e.surjective _
  obtain ⟨a, ha, hπ⟩ := hq.comap_cubeBoundary_eq_span_frac hκ hv hT ρ z hD e he
  obtain ⟨Ch⟩ := WallQuotient.nonempty_homChart_of_eq_span_frac hD hy (L.mapEquiv e.symm hP) ha hπ
  -- The lifting property and the Taylor maps on `D_y`.
  have hLD : ∀ {m : ℕ} (b' : Fin m → R), (∃ _ : ExpChar (ResidueField R) p,
      IsAbsolutePBasis p (fun i ↦ residue _ (b' i))) → Ch.chart.HasLogLifting p b' :=
    fun b' hb' ↦ LogChart.HasLogLifting.of_mapEquiv e hP'
      (hLall _ _ (exists_isAbsolutePBasis_mapEquiv e hb'))
  set bD : Fin n → R := fun m ↦ e.symm (b m)
  have hbD := exists_isAbsolutePBasis_mapEquiv e.symm hb
  have hpD : (p : R) = 0 := e.injective (by rw [map_natCast, hp, map_zero])
  obtain ⟨τD, hτD, -⟩ := LogChart.existsUnique_isLogTaylorMap (hLD bD hbD) hpD
  have hτ' := hτD.mapEquiv e hP'
  have hL' := hLall (Ch.chart.mapEquiv e hP') _ (exists_isAbsolutePBasis_mapEquiv e hbD)
  -- The Taylor coefficient ideals.
  set JD := J.comap e
  have hJ : JD.map e = J := Ideal.map_comap_of_surjective _ e.surjective J
  have hTcJ : taylorCoeffIdeal (taylorMapEquiv e τD) J = (taylorCoeffIdeal τD JD).map e := by
    have h := taylorCoeffIdeal_mapEquiv e τD JD
    rw [hJ] at h
    exact h
  have hTc : taylorCoeffIdeal τD JD = (taylorCoeffIdeal τ J).comap e := by
    have h : (taylorCoeffIdeal τD JD).map e = taylorCoeffIdeal τ J :=
      hTcJ.symm.trans (taylorCoeffIdeal_eq_of_isLogTaylorMap hL' (hLall L b hb) hp hτ' hτ J)
    rw [← h]
    exact (Ideal.comap_map_of_bijective _ e.bijective).symm
  have hcl (I : Ideal (Z.presheaf.stalk z)) :
      Algebra.integralClosurePow (I.comap e) 1 = (Algebra.integralClosurePow I 1).comap e :=
    Algebra.integralClosurePow_comap (e : R →+* Z.presheaf.stalk z) e.symm e.apply_symm_apply
      e.symm_apply_apply I 1
  -- The slope.
  obtain ⟨hc, hce⟩ := hq.isFrac_stalkMap hκ hv hT ρ z hD e he g₀
  obtain ⟨h1, h1e⟩ := hq.isFrac_coord hκ hv hT ρ z hD e he
  have hcN : WallQuotient.IsFrac D y (algebraMap _ _ g₀ ^ N) 0 := by
    have h := hc.pow N
    rwa [mul_zero] at h
  have hrN : WallQuotient.frac D y (algebraMap _ _ g₀ ^ N) 0 =
      WallQuotient.frac D y (algebraMap _ _ g₀) 0 ^ N := by
    rw [WallQuotient.frac_pow hc, mul_zero]
  have hg₀ne : algebraMap _ C₀.frame.X.functionField g₀ ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr fun h0 ↦ ?_
    obtain ⟨a₀, ha₀, hab⟩ := C₀.frame.boundary_invertible (q (ρ z))
    rw [hg₀, h0, Ideal.span_singleton_eq_bot.mpr rfl, eq_comm, Ideal.span_singleton_eq_bot] at hab
    exact nonZeroDivisors.ne_zero ha₀ hab
  have hr : WallQuotient.frac D y (algebraMap _ _ g₀ ^ N) 0 ≠ 0 :=
    WallQuotient.frac_ne_zero hcN (pow_ne_zero _ hg₀ne)
  have hs : WallQuotient.frac D y 1 1 ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (WallQuotient.frac_ne_zero h1 one_ne_zero)
  have hrπ : (pullbackIdealAt ρ C.cubeBoundary z).comap e ≤
      (Ideal.span {WallQuotient.frac D y (algebraMap _ _ g₀ ^ N) 0}).radical := by
    intro x hx
    obtain ⟨j, hj⟩ :=
      hq.pullbackIdealAt_cubeBoundary_le_radical hv hT ρ z hg₀ (Ideal.mem_comap.mp hx)
    rw [← hce, ← map_pow, Ideal.mem_span_singleton] at hj
    have hdvd : WallQuotient.frac D y (algebraMap _ _ g₀) 0 ∣ x ^ j := by
      simpa using map_dvd e.symm hj
    refine ⟨j * N, Ideal.mem_span_singleton.mpr ?_⟩
    rw [hrN, pow_mul]
    exact pow_dvd_pow_of_dvd hdvd N
  have hle : pullbackIdealAt ρ C.cubeBoundary z ≤
      Ideal.span {e (WallQuotient.frac D y 1 1)} := by
    rw [h1e, hq.pullbackIdealAt_cubeBoundary hv hT]
    exact Ideal.mul_le_right
  have hsπ : (pullbackIdealAt ρ C.cubeBoundary z).comap e ≤
      (Ideal.span {WallQuotient.frac D y 1 1}).radical := by
    intro x hx
    have h := hle (Ideal.mem_comap.mp hx)
    rw [Ideal.mem_span_singleton] at h
    exact Ideal.le_radical (Ideal.mem_span_singleton.mpr (by simpa using map_dvd e.symm h))
  -- The stable bound on `D_y`.
  have hst' : ∀ (ℓ : Fin Ch.chart.rank → ℤ) (hℓ : ∀ a ∈ Ch.chart.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a),
      ∀ f ∈ JD, ∀ k : ℕ, gaussValue (LogChart.levelSeminorm (C := Ch.chart) 𝕜 hℓ) τD
        (PowerSeries.coeff k (Θ f)) ≤
          seminormIdeal (LogChart.levelSeminorm (C := Ch.chart) 𝕜 hℓ) (taylorCoeffIdeal τD JD) := by
    intro ℓ hℓ f hf k
    have hval (x : R) : LogChart.levelSeminorm (C := Ch.chart.mapEquiv e hP') 𝕜 hℓ (e x) =
        LogChart.levelSeminorm (C := Ch.chart) 𝕜 hℓ x :=
      LogChart.levelSeminorm_mapEquiv Ch.chart e hP' 𝕜 𝕜 hℓ hℓ x
    have h := hst _ _ _ hτ' ℓ hℓ (e f) hf k (e (PowerSeries.coeff k (Θ f))) (by
      have h := congrArg (PowerSeries.coeff k) (hΘeq f)
      rwa [PowerSeries.coeff_map] at h)
    have h1 := gaussValue_taylorMapEquiv e τD hval (PowerSeries.coeff k (Θ f))
    have h2 : seminormIdeal (LogChart.levelSeminorm (C := Ch.chart.mapEquiv e hP') 𝕜 hℓ)
        (taylorCoeffIdeal (taylorMapEquiv e τD) J) =
          seminormIdeal (LogChart.levelSeminorm (C := Ch.chart) 𝕜 hℓ) (taylorCoeffIdeal τD JD) :=
      (congrArg _ hTcJ).trans (seminormIdeal_map_ringEquiv e hval _)
    exact h1.symm.le.trans (h.trans h2.le)
  -- The dichotomy.
  have hFD : e.symm F ∈ Algebra.integralClosurePow (taylorCoeffIdeal τD JD) 1 := by
    rw [hTc, hcl, Ideal.mem_comap, e.apply_symm_apply]
    exact hF
  intro m
  have hm := WallQuotient.coeff_mem_integralClosurePow_of_homChart Ch 𝕜 hD hpD hLD Ch.chart
    (hLD bD hbD) hbD hτD hΘ hΘ0 hr hs (WallQuotient.isSlope_frac hcN h1) hrπ hsπ JD hst' hFD m
  rw [hTc, hcl, Ideal.mem_comap] at hm
  refine ⟨_, hm, ?_⟩
  have h := congrArg (PowerSeries.coeff m) (hΘeq (e.symm F))
  rw [PowerSeries.coeff_map, e.apply_symm_apply] at h
  exact h

end LinkFrame.CubeFrame

end Singularity
