/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement
import Singularity.Control.QuadricConePoints
import Singularity.Control.StepE6Control
import Singularity.Link.ToricIdealSheaf
import Singularity.Scheme.Normalization
import Singularity.Scheme.ToricPlaneBlowup

/-!
# Example 9.3.4 of Volume 10: the points of `X_{I'}` over the monomial points

Let `k` be a field, `X = A² = Spec k[x, y]` with boundary `π = (x)`, and `X_{I'}` the normalized blowup of `X` along `I' = (x, y²)`. For a weight `n` with `n_0 = 1` and `|f|_n ≤ 1` on the quadric cone, the monomial point `w` of `X` with weight `n` is a point of the link `L(X, π)` (`Singularity.QuadricCone.planeLinkPoint`). The point `chartBethPoint` of `X_{I'}` given by `|·|_n` on the chart `x ≠ 0` lies over `w`, and it is the only point of `X_{I'}` over `w`.

## The proof

* `chartBethPoint` lies over its image `planePoint` by construction (`Singularity.BethPoint.liesOver_comap`).
* The ideal `I'` is admissible for `π`: its zero set `x = y = 0` lies in that of `x`.
* `X = A²` is integral, Noetherian and normal, and `X_{I'} → X` is a normalized blowup along an admissible ideal, so a point of the link has at most one point over it on `X_{I'}` (`Singularity.BethPoint.eq_of_liesOver_of_isNormalizedBlowup`).
* For `n = (1, 1/2)` the point `chartBethPoint` is centred at the generic point of the curve `x = y = 0`, where `X_{I'}` is log regular for the inverse image of `π`, so `I'` is good at the monomial point by Proposition 9.2.5(4) (`Singularity.isGoodAt_iff_isLogRegular`).
* For `n = (1, 3/4)` the only point of `X_{I'}` over the monomial point is `chartBethPoint`, centred at the vertex of the chart `x ≠ 0`, where `X_{I'}` is not log regular for the inverse image of `π`. By Proposition 9.4.2(a) (`Singularity.validLocus_eq_setOf_liesOver`) the monomial point is not good for `I'`.

## Main results

* `Singularity.QuadricCone.chartBethPoint_liesOver`: `chartBethPoint` lies over the monomial point.
* `Singularity.QuadricCone.eq_planePoint`: a point of `X^beth` with `|f| = |f|_n` for `f ∈ k[x, y]` is the monomial point.
* `Singularity.QuadricCone.eq_chartBethPoint`: for `n_0 = 1`, `chartBethPoint` is the only point of `X_{I'}` over the monomial point.
* `Singularity.QuadricCone.isGoodAt_planePoint_edgeWeight`: `I'` is good at the monomial point with `|x| = e^{-1}` and `|y| = e^{-1/2}`.
* `Singularity.QuadricCone.not_isGoodAt_planePoint_vertexWeight`: `I'` is not good at the monomial point with `|x| = e^{-1}` and `|y| = e^{-3/4}`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace QuadricCone

open Toric

variable {k : Type u} [Field k] {n : Fin 2 → ℝ} (hn : ∀ f, toricSeminorm k quadricCone n f ≤ 1)

/-- The point `chartBethPoint` of `X_{I'}` lies over the monomial point `planePoint` of `X`. -/
theorem chartBethPoint_liesOver :
    (chartBethPoint hn).LiesOver (Algebra.blowupSchemeToSpec (blowupIdeal k)) (planePoint hn) :=
  BethPoint.liesOver_comap _ _

/-- A point of `X^beth` with `|f| = |f|_n` for `f ∈ k[x, y]` is the monomial point `planePoint`: the values on `Γ(X, X) = k[x, y]` determine a point of `X^beth` (Proposition 7.1.3(3)). -/
theorem eq_planePoint {w : BethPoint (toricScheme k (cone planeBasis))}
    (hw : ∀ f, BethPoint.sectionValue ⊤ w (toricSection k (cone planeBasis) f) = toricNorm n f) :
    w = planePoint hn := by
  have : IsNoetherianRing (toricRing k (cone planeBasis)) := isNoetherianRing_toricRing k ⟨_, rfl⟩
  refine BethPoint.isEmbedding_sectionValue_top.injective (funext fun s => ?_)
  have hs : toricSection k (cone planeBasis) ((Scheme.ΓSpecIso _).hom s) = s :=
    Iso.hom_inv_id_apply _ _
  rw [← hs, hw, sectionValue_planePoint]

variable (k) in
/-- The ideal `I' = (x, y²)` is admissible for `π = (x)`: its zero set `x = y = 0` lies in the zero set of `x`. -/
theorem isAdmissible_blowupIdeal :
    IsAdmissible (Algebra.specIdealSheaf (Ideal.span {planeX k}))
      (Algebra.specIdealSheaf (blowupIdeal k)) := by
  rw [IsAdmissible, Fan.support_specIdealSheaf, Fan.support_specIdealSheaf]
  exact PrimeSpectrum.zeroLocus_anti_mono_ideal
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 (planeX_mem_blowupIdeal k)))

/-- **Example 9.3.4 of Volume 10**: for `n_0 = 1`, `chartBethPoint` is the only point of `X_{I'}` over the monomial point with weight `n`, since `X_{I'} → X` is a normalized blowup along an admissible ideal and `X = A²` is normal. -/
theorem eq_chartBethPoint (hn0 : n 0 = 1) {v : BethPoint (Algebra.blowupScheme (blowupIdeal k))}
    (hv : v.LiesOver (Algebra.blowupSchemeToSpec (blowupIdeal k)) (planePoint hn)) :
    v = chartBethPoint hn := by
  have : IsNoetherianRing (toricRing k (cone planeBasis)) := isNoetherianRing_toricRing k ⟨_, rfl⟩
  have : IsIntegrallyClosed (toricRing k (cone planeBasis)) :=
    isIntegrallyClosed_toricRing k isToricCone_cone_planeBasis
  have : IsIntegrallyClosed Γ(toricScheme k (cone planeBasis), ⊤) :=
    IsIntegrallyClosed.of_equiv (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm
  exact BethPoint.eq_of_liesOver_of_isNormalizedBlowup (w := planeLinkPoint hn hn0)
    (fun x => isIntegrallyClosed_stalk_of_isAffineOpen (isAffineOpen_top _) x trivial)
    (isAdmissible_blowupIdeal k) (isNormalizedBlowup_blowupIdeal k) hv (chartBethPoint_liesOver hn)

variable (k) in
/-- **Example 9.3.4 of Volume 10**: `I' = (x, y²)` is good at the monomial point with `|x| = e^{-1}` and `|y| = e^{-1/2}`, for a field `k` of characteristic `p` with `[k : k^p]` finite. The point `chartBethPoint` of `X_{I'}` over it is centred at the generic point of the curve `x = y = 0` (`chartBethPoint_centre_edgeWeight`), where `X_{I'}` is log regular (`isLogRegular_edgePoint`), so Proposition 9.2.5(4) applies (`Singularity.isGoodAt_iff_isLogRegular`). -/
theorem isGoodAt_planePoint_edgeWeight {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) :
    IsGoodAt p (Algebra.specIdealSheaf (Ideal.span {planeX k}))
      (Algebra.specIdealSheaf (blowupIdeal k)) (planePoint (toricSeminorm_edgeWeight_le_one k)) := by
  refine (isGoodAt_iff_isLogRegular k hk (Spec.map (CommRingCat.ofHom
    (algebraMap k (toricRing k (cone planeBasis)))))).2 ⟨_, _, isNormalizedBlowup_blowupIdeal k,
      _, chartBethPoint_liesOver _, ?_⟩
  rw [chartBethPoint_centre_edgeWeight]
  exact isLogRegular_edgePoint k

variable (k) in
/-- The boundary `π = (x)` of `A²` has nowhere dense support. -/
theorem isNowhereDense_support_planeX :
    IsNowhereDense ((Algebra.specIdealSheaf (Ideal.span {planeX k})).support :
      Set (toricScheme k (cone planeBasis))) := by
  refine isNowhereDense_support_of_ne_bot fun h => ?_
  have h0 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (toricRing k (cone planeBasis))) ∈
      ((Algebra.specIdealSheaf (Ideal.span {planeX k})).support :
        Set (toricScheme k (cone planeBasis))) := by
    rw [h, Scheme.IdealSheafData.support_bot, TopologicalSpace.Closeds.coe_top]
    exact Set.mem_univ _
  rw [Fan.support_specIdealSheaf] at h0
  exact single_ne_zero_monoid _
    (Ideal.mem_bot.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 h0 (Ideal.subset_span rfl)))

variable (k) in
/-- **Example 9.3.4 of Volume 10**: `I' = (x, y²)` is not good at the monomial point with `|x| = e^{-1}` and `|y| = e^{-3/4}`, for a field `k` of characteristic `p` with `[k : k^p]` finite. The only point of `X_{I'}` over it is `chartBethPoint` (`eq_chartBethPoint`), centred at the vertex `P` of the chart `x ≠ 0` (`chartBethPoint_centre_vertexWeight`), where `X_{I'}` is not log regular (`not_isLogRegular_vertexPoint`), so Proposition 9.4.2(a) applies (`Singularity.validLocus_eq_setOf_liesOver`). -/
theorem not_isGoodAt_planePoint_vertexWeight {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) :
    ¬ IsGoodAt p (Algebra.specIdealSheaf (Ideal.span {planeX k}))
      (Algebra.specIdealSheaf (blowupIdeal k))
        (planePoint (toricSeminorm_vertexWeight_le_one k)) := by
  have : IsNoetherianRing (toricRing k (cone planeBasis)) := isNoetherianRing_toricRing k ⟨_, rfl⟩
  intro hg
  have hw : planeLinkPoint (toricSeminorm_vertexWeight_le_one k) (by simp [vertexWeight]) ∈
      validLocus p _ (Algebra.specIdealSheaf (blowupIdeal k)) := hg
  rw [validLocus_eq_setOf_liesOver k hk
    (Spec.map (CommRingCat.ofHom (algebraMap k (toricRing k (cone planeBasis)))))
    (isNowhereDense_support_planeX k)
    (isAdmissible_blowupIdeal k) (isNormalizedBlowup_blowupIdeal k)] at hw
  obtain ⟨v, hv, hR⟩ := hw
  obtain rfl := eq_chartBethPoint _ (by simp [vertexWeight]) hv
  change IsLogRegular _ _ at hR
  rw [stalkIdeal_comap, chartBethPoint_centre_vertexWeight] at hR
  exact not_isLogRegular_vertexPoint k hR

end QuadricCone

end Singularity
