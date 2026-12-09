/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Reduction.SncOpen
import Singularity.Surface.Blowup.ExceptionalPoints
import Singularity.Surface.Examples.DFourOneIdealLogRegular
import Singularity.Surface.Examples.DFourOneLinkCentre

/-!
# Step 5 of Example 2.5.1 on the link: `𝔪` is log regular at the centres of the points of `C`

Handbook: Volume 10, Example 2.5.1, Steps 4 and 5.

Let `k` be a field of characteristic 2 with `ω^2 + ω + 1 = 0` in `k`, let
`A = k[x, y, z]/(z^2 + x^3 + y^3)` (`Singularity.DFourOneIdeal.coordRing`) and let `X_1` be the
blowup of `X = Spec A` along `𝔪 = (x, y, z)`. Step 5 says that at the centre on `X_1` of a point of
the closed set `C` of the link (`Singularity.DFourOneIdeal.linkC`) the pair `(X_1, 𝔪 𝒪_{X_1})` is log
regular. This file proves it (`Singularity.DFourOneIdeal.isLogRegularAt_reduction_of_mem_linkC`).

By Step 4 (`Singularity.DFourOneIdeal.reduction_eq_pointQ_iff`) a point of the link is centred at
`q_j` exactly when it lies in `U_j`, so the centres of the points of `C` are not among
`q_0, q_1, q_2`. The support of the ideal sheaf `I_Q` (`Singularity.DFourOneIdeal.idealQ`) consists
of these three points (`Singularity.DFourOneIdeal.eq_pointQ_of_mem_support_idealQ`): on the chart of
`z` the ideal `I_Q` is the unit ideal, a point of the chart of `y` in the support has `x_2 = x/y`
invertible and so lies on the chart of `x`, and on the chart of `x` a prime containing
`(x, z_1, 1 + y_1^3)` contains `y_1 + ω^j` for some `j`, because
`1 + y_1^3 = (y_1 + 1)(y_1 + ω)(y_1 + ω^2)`, hence it is the maximal ideal `Q_j` of `q_j`. Away from
the support of `I_Q` the pair is log regular by `Singularity.DFourOneIdeal.isLogRegularAt_blowupScheme_maxIdeal`.

To compare primes of the chart with points of `X_1`, `Singularity.DFourOneIdeal.chartIdealOf_blowupSchemeChartι`
says that the prime ideal of the point `ι_a(p)` of the chart `D₊(a t)` is `p`.

## Main results

* `Singularity.DFourOneIdeal.chartIdealOf_blowupSchemeChartι`: the prime ideal of the image of `p`
  under the chart `Spec A[I/a] ⟶ Bl_I A` is `p`.
* `Singularity.DFourOneIdeal.eq_pointQ_of_mem_support_idealQ`: the support of `I_Q` is contained in
  `{q_0, q_1, q_2}`.
* `Singularity.DFourOneIdeal.isLogRegularAt_reduction_of_mem_linkC`: **Step 5 of Example 2.5.1**,
  `(X_1, 𝔪 𝒪_{X_1})` is log regular at the centre of every point of `C`.
-/

open AlgebraicGeometry CategoryTheory Opposite Ideal Singularity.Algebra Singularity.Monomialization

universe u

namespace Singularity.DFourOneIdeal

section Chart

variable {A : Type u} [CommRing A] {I : Ideal A} {a : A}

/-- A point `ι(p)` of the chart `D₊(a t)` lies in the basic open set of the section `r` of
`A[I/a]` exactly when `p` lies in the basic open set of `r`. -/
theorem blowupSchemeChartι_mem_basicOpen_iff (ha : a ∈ I) (p : PrimeSpectrum (idealChart I a))
    (r : idealChart I a) :
    blowupSchemeChartι ha p ∈ (blowupScheme I).basicOpen (blowupSchemeChartSections ha r) ↔
      p ∈ PrimeSpectrum.basicOpen r := by
  set U := blowupSchemeChartOpen ha
  set E := blowupSchemeChartIso ha
  set t := (Scheme.ΓSpecIso (CommRingCat.of (idealChart I a))).inv r
  have hcs : blowupSchemeChartSections ha r = U.topIso.hom (E.hom.appTop t) := rfl
  have ht : E.inv.appTop (E.hom.appTop t) = t := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  refine Iff.trans ?_
    (SetLike.ext_iff.1 (basicOpen_eq_of_affine (R := CommRingCat.of (idealChart I a)) r) p)
  rw [hcs,
    show (Spec (CommRingCat.of (idealChart I a))).basicOpen t =
      E.inv ⁻¹ᵁ U.toScheme.basicOpen (E.hom.appTop t) by
        rw [Scheme.preimage_basicOpen_top, ht],
    Scheme.Opens.topIso_hom]
  erw [Scheme.basicOpen_res_eq]
  rw [← blowupSchemeChartIso_inv_ι ha]
  exact Scheme.Opens.mem_basicOpen_toScheme.symm

/-- **The prime ideal of a point of a chart.** The prime ideal of `A[I/a]` of the image of `p`
under the chart `ι : Spec A[I/a] ⟶ Bl_I A` is `p`. -/
theorem chartIdealOf_blowupSchemeChartι (ha : a ∈ I) (p : PrimeSpectrum (idealChart I a))
    (hp : blowupSchemeChartι ha p ∈ blowupSchemeChartOpen ha) :
    chartIdealOf ha (blowupSchemeChartι ha p) hp = p.asIdeal := by
  ext r
  rw [chartIdealOf, Ideal.mem_comap, ← not_iff_not,
    ← mem_basicOpen_iff_notMem_primeIdealOf (isAffineOpen_blowupSchemeChartOpen ha) hp,
    ← PrimeSpectrum.mem_basicOpen]
  exact blowupSchemeChartι_mem_basicOpen_iff ha p r

end Chart

section Support

variable {k : Type u} [Field k]

/-- `k[x, y, z]/(z^2 + x^3 + y^3)` with its coordinates satisfies `IsCubicPresentation`. -/
theorem isCubicPresentation_coordRing : IsCubicPresentation k (xA k) (yA k) (zA k) :=
  isCubicPresentation_quotient k

/-- The equation `z^2 + x^3 + y^3 = 0` in `A`. -/
theorem cubic_coordRing : zA k ^ 2 + xA k ^ 3 + yA k ^ 3 = 0 := by
  rw [xA, yA, zA, ← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- If `ω^2 + ω + 1 = 0` and a prime ideal contains `1 + y^3`, then it contains `y + ω^j` for some
`j`, since `1 + y^3 = (y + 1)(y + ω)(y + ω^2)`. -/
theorem exists_add_pow_mem_of_one_add_pow_three_mem {R : Type*} [CommRing R] {P : Ideal R}
    [P.IsPrime] {ω y : R} (hω : ω ^ 2 + ω + 1 = 0) (h : 1 + y ^ 3 ∈ P) :
    ∃ j : Fin 3, y + ω ^ (j : ℕ) ∈ P := by
  have hc := cube_add_cube_eq hω y 1
  rw [one_pow, mul_one, mul_one, add_comm] at hc
  rw [hc] at h
  rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
  · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  · exact ⟨2, h⟩

variable [CharP k 2] {ω : k} (hω : ω ^ 2 + ω + 1 = 0)

omit [CharP k 2] in
/-- A point of the chart `Spec A[𝔪/y]` in the support of `I_Q` lies on the chart of `x`: there
`1 + x_2^3` vanishes, so `x_2 = x/y` does not. -/
theorem mem_chartOpenX_of_mem_support_idealQ
    {P : blowupScheme (maxIdeal (xA k) (yA k) (zA k))}
    (hP : P ∈ (idealQ (cubic_coordRing (k := k))).support) :
    P ∈ blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k)) := by
  rcases mem_chartOpen P with hx | hy | hz
  · exact hx
  · obtain ⟨p, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem _ hy
    have hpQ : chartYIdeal (xA k) (yA k) (zA k) ≤ p.asIdeal := by
      have h : p ∈ ((idealQ (cubic_coordRing (k := k))).comap
          (blowupSchemeChartι mem_maxIdeal_y)).support := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hP
      rw [comap_idealQ_chartY] at h
      exact (mem_support_specIdealSheaf _ p).1 h
    have hx2 : idealChartDiv (mem_maxIdeal_x (y := yA k) (z := zA k)) (yA k) ∉ p.asIdeal := by
      intro h
      have h1 : 1 + idealChartDiv (mem_maxIdeal_x (y := yA k) (z := zA k)) (yA k) ^ 3 ∈
          p.asIdeal :=
        hpQ (subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have h3 := p.asIdeal.sub_mem h1 (p.asIdeal.pow_mem_of_mem h 3 (by norm_num))
      rw [add_sub_cancel_right] at h3
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h3)
    obtain ⟨p', hp'⟩ := (exists_blowupSchemeChartι_eq_iff mem_maxIdeal_x mem_maxIdeal_y p).2 hx2
    rw [← hp']
    exact blowupSchemeChartι_mem_blowupSchemeChartOpen _ p'
  · exfalso
    obtain ⟨p, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem _ hz
    have h : p ∈ ((idealQ (cubic_coordRing (k := k))).comap
        (blowupSchemeChartι mem_maxIdeal_z)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hP
    rw [comap_idealQ_chartZ] at h
    exact p.isPrime.ne_top (top_le_iff.1 ((mem_support_specIdealSheaf _ p).1 h))

include hω in
/-- **The support of `I_Q` is `{q_0, q_1, q_2}`.** A point of `X_1` in the support of `I_Q` is one of
the points `q_j = (x, y_1 + ω^j, z_1)` of the chart of `x`. -/
theorem eq_pointQ_of_mem_support_idealQ {P : blowupScheme (maxIdeal (xA k) (yA k) (zA k))}
    (hP : P ∈ (idealQ (cubic_coordRing (k := k))).support) : ∃ j, P = pointQ hω j := by
  have hPx := mem_chartOpenX_of_mem_support_idealQ hP
  obtain ⟨p, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem _ hPx
  have hpQ : chartXIdeal (xA k) (yA k) (zA k) ≤ p.asIdeal := by
    have h : p ∈ ((idealQ (cubic_coordRing (k := k))).comap
        (blowupSchemeChartι mem_maxIdeal_x)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hP
    rw [comap_idealQ_chartX] at h
    exact (mem_support_specIdealSheaf _ p).1 h
  have hω' := congrArg (algebraMap (coordRing k) (idealChart (maxIdeal (xA k) (yA k) (zA k)) (xA k)))
    (omega_coordRing hω)
  rw [map_add, map_add, map_pow, map_one, map_zero] at hω'
  have hy : 1 + idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k)) (xA k) ^ 3 ∈ p.asIdeal :=
    hpQ (subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  obtain ⟨j, hj⟩ := exists_add_pow_mem_of_one_add_pow_three_mem hω' hy
  have hle : idealQj ω j ≤ p.asIdeal := by
    rw [idealQj, span_le]
    rintro t (rfl | rfl | rfl)
    · exact hpQ (subset_span (Set.mem_insert _ _))
    · exact hj
    · exact hpQ (subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have heq : p.asIdeal = idealQj ω j :=
    eq_of_le_of_isPrime ((algebraMap (coordRing k) _).comp (algebraMap k (coordRing k)))
      (exists_sub_mem_idealQj (ω := ω) j) hle
  refine ⟨j, eq_of_chartIdealOf_eq _ hPx (pointQ_mem_chartX hω j) ?_⟩
  rw [chartIdealOf_blowupSchemeChartι, chartIdealOf_pointQ, heq]

include hω in
/-- **Step 5 of Example 2.5.1.** Let `k` have characteristic 2 and contain `ω` with
`ω^2 + ω + 1 = 0`, let `A = k[x, y, z]/(z^2 + x^3 + y^3)` and let `X_1` be the blowup of `Spec A`
along `𝔪`. At the centre on `X_1` of every point `w` of `C = L(X, 𝔪) \ (U_0 ∪ U_1 ∪ U_2)`, the
scheme `X_1` is log regular for `𝔪 𝒪_{X_1}`. -/
theorem isLogRegularAt_reduction_of_mem_linkC {w : LinkPoint (surface k) (idealM k)}
    (hw : w ∈ linkC ω) :
    IsLogRegularAt ((specIdealSheaf (maxIdeal (xA k) (yA k) (zA k))).comap
      (blowupSchemeToSpec _)) (LinkPoint.reduction (isModel_blowup k) w) := by
  refine isLogRegularAt_blowupScheme_maxIdeal isCubicPresentation_coordRing cubic_coordRing
    CharTwo.two_eq_zero hω _ fun hQ => ?_
  obtain ⟨j, hj⟩ := eq_pointQ_of_mem_support_idealQ hω hQ
  exact hw j ((reduction_eq_pointQ_iff hω j w).1 hj)

end Support

end Singularity.DFourOneIdeal
