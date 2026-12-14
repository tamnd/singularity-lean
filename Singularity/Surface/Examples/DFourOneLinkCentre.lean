/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Blowup
import Singularity.Monomialization.Valuation.BlowupCenter
import Singularity.Surface.Blowup.UniversalLocal
import Singularity.Surface.Examples.DFourOneIrreducible
import Singularity.Surface.Examples.DFourOneLinkTopology

/-!
# The centres `q_j` on `X_1` in Example 2.5.1

Handbook: Volume 10, Example 2.5.1, Step 4.

Let `k` be a field of characteristic 2 with `ω ∈ k`, `ω^2 + ω + 1 = 0`, let
`A = k[x, y, z]/(z^2 + x^3 + y^3)`, `X = Spec A`, `π` the ideal sheaf of `𝔪 = (x, y, z)`, and
let `p : X_1 ⟶ X` be the blowup of `X` along `𝔪`. Since `A` is a domain, `p` is a model of
`(X, π)`, so each point `w` of the link `L(X, π)` has a reduction `red_{X_1}(w)`, the centre on
`X_1` of the lift of `w` (Definition 7.6.2). Step 4 of Example 2.5.1 says that the reduction of
`w` is the point `q_j = (x, y_1 + ω^j, z_1)` of the chart `A[𝔪/x]` of `X_1`, with `y = x y_1` and
`z = x z_1`, exactly when `w` lies in `U_j = {|y + ω^j x|_w < e^{-1}}`.

The proof works on the chart. If the centre of the lift `v` of `w` lies on the chart `D₊(a t)` of
`a ∈ 𝔪`, then `|b|_w ≤ |a|_w` for every `b ∈ 𝔪`, since `b = a (b/a)` on the chart. On `U_j` the
values `|x|_w = e^{-1}` and `|y + ω^j x|_w < e^{-1}`, `|z|_w ≤ e^{-3/2}` rule out the charts of
`y + ω^j x` and of `z`, so the centre lies on the chart of `x`. Its prime ideal is
`{r | |r|_v < 1}` (Proposition 7.1.3(3)), which contains `x`, `y_1 + ω^j` and `z_1`. Every element
of `A[𝔪/x]` is a constant of `k` modulo `Q_j = (x, y_1 + ω^j, z_1)`, so a prime ideal that
contains `Q_j` is `Q_j`.

## Main results

* `Singularity.DFourOneIdeal.isModel_blowup`: the blowup `X_1 ⟶ X` along `𝔪` is a model of
  `(X, π)`.
* `Singularity.DFourOneIdeal.chartIdealOf`: the prime ideal of `A[I/a]` of a point of the chart
  `D₊(a t)`, and `mem_chartIdealOf_iff`: it is `{r | |r|_v < 1}` at the centre of `v`.
* `Singularity.DFourOneIdeal.idealQj`: the ideal `Q_j = (x, y_1 + ω^j, z_1)` of `A[𝔪/x]`.
* `Singularity.DFourOneIdeal.reduction_mem_chartX`: the reduction of a point of `U_j` lies on the
  chart of `x`.
* `Singularity.DFourOneIdeal.chartIdealOf_reduction_eq`: its prime ideal is `Q_j`.
* `Singularity.DFourOneIdeal.pointQ`: the point `q_j` of `X_1`, with
  `Singularity.DFourOneIdeal.chartIdealOf_pointQ`: `q_j` lies on the chart of `x` with prime ideal
  `Q_j`.
* `Singularity.DFourOneIdeal.reduction_eq_pointQ_iff`: `red_{X_1}(w) = q_j` if and only if
  `w ∈ U_j`.
-/

open AlgebraicGeometry CategoryTheory Singularity.Algebra Singularity.Monomialization

universe u

namespace Singularity.DFourOneIdeal

/-! ### The seminorm of a point on a chart of a blowup -/

section Chart

variable {A : Type u} [CommRing A] {I : Ideal A} {a : A} (v : BethPoint (blowupScheme I))
  (ha : a ∈ I) (hc : v.centre ∈ blowupSchemeChartOpen ha)

/-- The seminorm `r ↦ |r|_v` on the chart `A[I/a]`, for a point `v` of the Berkovich space of the
blowup of `Spec A` along `I` whose centre lies on the chart `D₊(a t)`. -/
noncomputable def chartSeminorm : MulRingSeminorm (idealChart I a) :=
  comapSeminorm v.seminorm
    (((blowupScheme I).presheaf.germ _ v.centre hc).hom.comp
      (blowupSchemeChartSections ha).toRingHom)

theorem chartSeminorm_le_one (r : idealChart I a) : chartSeminorm v ha hc r ≤ 1 :=
  (comapSeminorm_apply _ _ r).trans_le (v.le_one _)

theorem chartSeminorm_eq_sectionValue (r : idealChart I a) :
    chartSeminorm v ha hc r =
      BethPoint.sectionValue (blowupSchemeChartOpen ha) v (blowupSchemeChartSections ha r) :=
  (BethPoint.sectionValue_of_mem hc _).symm

/-- On the chart, the value of `b ∈ A` is the value of the global section `b` of the blowup. -/
theorem chartSeminorm_algebraMap (b : A) :
    chartSeminorm v ha hc (algebraMap A (idealChart I a) b) =
      BethPoint.sectionValue ⊤ v (blowupGlobalSection I b) := by
  have h := (RingEquiv.symm_apply_eq _).1 (blowupSchemeChartSections_symm_res ha b)
  rw [sectionValue_top_eq, chartSeminorm, comapSeminorm_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, ← h]
  exact congrArg v.seminorm ((blowupScheme I).presheaf.germ_res_apply _ _ _ _)

/-- If the centre of `v` lies on the chart of `a`, then `|b|_v ≤ |a|_v` for `b ∈ I`, since
`b = a (b/a)` on the chart. -/
theorem chartSeminorm_algebraMap_le {b : A} (hb : b ∈ I) :
    chartSeminorm v ha hc (algebraMap A (idealChart I a) b) ≤
      chartSeminorm v ha hc (algebraMap A (idealChart I a) a) := by
  rw [algebraMap_eq_mul_idealChartDiv hb, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (chartSeminorm_le_one v ha hc _)

theorem idealChartDiv_add' {b c : A} (hb : b ∈ I) (hc : c ∈ I) :
    idealChartDiv (add_mem hb hc) a = idealChartDiv hb a + idealChartDiv hc a :=
  Subtype.ext (by simp only [coe_idealChartDiv, Subalgebra.coe_add, map_add, add_mul])

theorem idealChartDiv_mul' (c : A) {b : A} (hb : b ∈ I) :
    idealChartDiv (I.mul_mem_left c hb) a = algebraMap A (idealChart I a) c * idealChartDiv hb a :=
  Subtype.ext (by
    simp only [coe_idealChartDiv, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul, mul_assoc])

theorem idealChartDiv_self' : idealChartDiv ha a = 1 :=
  Subtype.ext (by
    rw [coe_idealChartDiv, OneMemClass.coe_one]
    exact IsLocalization.Away.mul_invSelf a)

/-- The prime ideal of `A[I/a]` of a point `P` of the chart `D₊(a t)`. -/
noncomputable def chartIdealOf (P : blowupScheme I) (hP : P ∈ blowupSchemeChartOpen ha) :
    Ideal (idealChart I a) :=
  ((isAffineOpen_blowupSchemeChartOpen ha).primeIdealOf ⟨P, hP⟩).asIdeal.comap
    (blowupSchemeChartSections ha)

instance (P : blowupScheme I) (hP : P ∈ blowupSchemeChartOpen ha) :
    (chartIdealOf ha P hP).IsPrime :=
  Ideal.IsPrime.comap _

theorem chartIdealOf_congr {P P' : blowupScheme I} (h : P = P')
    (hP : P ∈ blowupSchemeChartOpen ha) (hP' : P' ∈ blowupSchemeChartOpen ha) :
    chartIdealOf ha P hP = chartIdealOf ha P' hP' := by
  subst h
  rfl

/-- **Proposition 7.1.3(3) on the chart.** The prime ideal of the centre of `v` is
`{r | |r|_v < 1}`. -/
theorem mem_chartIdealOf_iff (r : idealChart I a) :
    r ∈ chartIdealOf ha v.centre hc ↔ chartSeminorm v ha hc r < 1 := by
  rw [chartIdealOf, Ideal.mem_comap, BethPoint.mem_primeIdealOf_iff _ hc,
    chartSeminorm_eq_sectionValue]

/-- A point of the chart is determined by its prime ideal. -/
theorem eq_of_chartIdealOf_eq {P P' : blowupScheme I} (hP : P ∈ blowupSchemeChartOpen ha)
    (hP' : P' ∈ blowupSchemeChartOpen ha) (h : chartIdealOf ha P hP = chartIdealOf ha P' hP') :
    P = P' := by
  have hU := isAffineOpen_blowupSchemeChartOpen ha
  have hI : hU.primeIdealOf ⟨P, hP⟩ = hU.primeIdealOf ⟨P', hP'⟩ :=
    PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _
      (blowupSchemeChartSections ha).surjective h)
  have := congrArg (fun q => hU.fromSpec q) hI
  simpa only [hU.fromSpec_primeIdealOf] using this

end Chart

/-- The germ of the global section `b` of the blowup, written as the pullback of `b` along the
blowup map. -/
theorem germ_blowupGlobalSection {A : Type u} [CommRing A] (I : Ideal A) (x : blowupScheme I)
    (b : A) :
    (blowupScheme I).presheaf.germ ⊤ x trivial (blowupGlobalSection I b) =
      (blowupScheme I).presheaf.germ (blowupSchemeToSpec I ⁻¹ᵁ ⊤) x trivial
        ((blowupSchemeToSpec I).app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv b)) :=
  rfl

/-! ### Rings with a residue field `k` -/

section Residue

variable {k : Type*} [Field k] {R : Type*} [CommRing R] (C : k →+* R)

/-- If every element of `R` is a constant of `k` modulo `Q`, then a prime ideal that contains `Q`
is `Q`: a nonzero constant is a unit. -/
theorem eq_of_le_of_isPrime {Q P : Ideal R} [P.IsPrime] (hQ : ∀ r, ∃ c, r - C c ∈ Q)
    (hP : Q ≤ P) : P = Q := by
  refine le_antisymm (fun r hr => ?_) hP
  obtain ⟨c, hc⟩ := hQ r
  by_cases h0 : c = 0
  · rwa [h0, map_zero, sub_zero] at hc
  · exfalso
    have hcP : C c ∈ P := by
      have := P.sub_mem hr (hP hc)
      rwa [sub_sub_cancel] at this
    exact Ideal.IsPrime.ne_top ‹_› (P.eq_top_of_isUnit_mem hcP ((isUnit_iff_ne_zero.2 h0).map C))

end Residue

/-! ### The blowup `X_1` of `X` along `𝔪` -/

section Blowup

variable {k : Type u} [Field k]

theorem toSection_injective : Function.Injective (toSection k) := fun f g h => by
  have key : ∀ f, (Scheme.ΓSpecIso (.of (coordRing k))).hom.hom (toSection k f) = f := fun f => by
    change (Scheme.ΓSpecIso (.of (coordRing k))).hom.hom
      ((Scheme.ΓSpecIso (.of (coordRing k))).inv.hom f) = f
    rw [← CommRingCat.comp_apply, CategoryTheory.Iso.inv_hom_id, CommRingCat.id_apply]
  rw [← key f, ← key g, h]

/-- The value at a point `w` of the link of `b ∈ A` is the value of the global section `b` of
`X_1` at the lift of `w`. -/
theorem sectionValue_lift
    (hp : IsModel (blowupSchemeToSpec (maxIdeal (xA k) (yA k) (zA k))) (idealM k))
    (w : LinkPoint (surface k) (idealM k)) (b : coordRing k) :
    BethPoint.sectionValue ⊤ (LinkPoint.lift hp w).toBethPoint
      (blowupGlobalSection (maxIdeal (xA k) (yA k) (zA k)) b) = linkValue w b := by
  have hL := BethPoint.liesOver_comap (blowupSchemeToSpec _) (LinkPoint.lift hp w).toBethPoint
  rw [← LinkPoint.comap_toBethPoint, LinkPoint.comap_lift] at hL
  obtain ⟨_, hL⟩ := hL
  rw [sectionValue_top_eq, linkValue, sectionValue_top_eq, germ_blowupGlobalSection]
  exact hL ⊤ trivial (toSection k b)

/-- On a chart of `X_1` that contains the reduction of `w`, the value of `b ∈ A` is `|b|_w`. -/
theorem chartSeminorm_lift
    (hp : IsModel (blowupSchemeToSpec (maxIdeal (xA k) (yA k) (zA k))) (idealM k))
    (w : LinkPoint (surface k) (idealM k)) {a : coordRing k}
    (ha : a ∈ maxIdeal (xA k) (yA k) (zA k))
    (hc : (LinkPoint.lift hp w).centre ∈ blowupSchemeChartOpen ha) (b : coordRing k) :
    chartSeminorm (LinkPoint.lift hp w).toBethPoint ha hc (algebraMap _ _ b) = linkValue w b :=
  (chartSeminorm_algebraMap _ ha hc b).trans (sectionValue_lift hp w b)

/-- If the reduction of `w` lies on the chart of `a ∈ 𝔪`, then `|b|_w ≤ |a|_w` for `b ∈ 𝔪`. -/
theorem linkValue_le_of_mem_chartOpen
    (hp : IsModel (blowupSchemeToSpec (maxIdeal (xA k) (yA k) (zA k))) (idealM k))
    (w : LinkPoint (surface k) (idealM k)) {a b : coordRing k}
    (ha : a ∈ maxIdeal (xA k) (yA k) (zA k)) (hb : b ∈ maxIdeal (xA k) (yA k) (zA k))
    (hc : (LinkPoint.lift hp w).centre ∈ blowupSchemeChartOpen ha) :
    linkValue w b ≤ linkValue w a := by
  rw [← chartSeminorm_lift hp w ha hc, ← chartSeminorm_lift hp w ha hc]
  exact chartSeminorm_algebraMap_le _ ha hc hb

/-- If the reduction of `w` lies on the chart of `x`, then `|x|_w = e^{-1}`. -/
theorem linkValue_x_of_mem_chartX
    (hp : IsModel (blowupSchemeToSpec (maxIdeal (xA k) (yA k) (zA k))) (idealM k))
    (w : LinkPoint (surface k) (idealM k))
    (hc : (LinkPoint.lift hp w).centre ∈
      blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k))) :
    linkValue w (xA k) = Real.exp (-1) := by
  rw [← max_linkValue w, max_eq_left (linkValue_le_of_mem_chartOpen hp w _ mem_maxIdeal_y hc),
    max_eq_left (linkValue_le_of_mem_chartOpen hp w _ mem_maxIdeal_z hc)]

/-- The ideal `𝔪 = (x, y, z)` is `(x, y + c x, z)`. -/
theorem span_range_linear {R : Type*} [CommRing R] (x y z c : R) :
    Ideal.span (Set.range ![x, y + c * x, z]) = maxIdeal x y z := by
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (h | h | h) <;> rw [h]
    · exact mem_maxIdeal_x
    · exact add_mem mem_maxIdeal_y (Ideal.mul_mem_left _ _ mem_maxIdeal_x)
    · exact mem_maxIdeal_z
  · rw [maxIdeal, Ideal.span_le]
    rintro _ (h | h | h) <;> rw [h]
    · exact Ideal.subset_span (by simp)
    · rw [show y = y + c * x - c * x by ring]
      exact sub_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_left _ _
        (Ideal.subset_span (by simp)))
    · exact Ideal.subset_span (by simp)

variable [CharP k 2]

theorem xA_ne_zero : xA k ≠ 0 := fun h => by
  have := seminormE_x (k := k)
  rw [h, map_zero] at this
  exact (Real.exp_pos _).ne this

variable (k) in
/-- **The blowup `X_1 ⟶ X` along `𝔪` is a model of `(X, π)`** (Example 2.5.1). `A` is a
Noetherian domain, so `X` is reduced and the support `V(𝔪)` of `π` has empty interior: a nonempty
open set contains the generic point, which is not in `V(x)`. -/
theorem isModel_blowup :
    IsModel (blowupSchemeToSpec (maxIdeal (xA k) (yA k) (zA k))) (idealM k) := by
  have : IsDomain (coordRing k) := isDomain_quotient_f
  refine (isBlowup_blowupSchemeToSpec _).isModel le_rfl ?_
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  have hg : genericPoint (surface k) ∈ ((idealM k).support : Set (surface k)) :=
    interior_subset (((genericPoint_spec (surface k)).mem_open_set_iff isOpen_interior).mpr
      ⟨P, trivial, hP⟩)
  have hne : ((surface k).basicOpen (toSection k (xA k)) : Set (surface k)).Nonempty := by
    by_contra h
    refine xA_ne_zero (k := k) (toSection_injective ?_)
    rw [map_zero]
    exact (basicOpen_eq_bot_iff _).1 ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).1 h)
  obtain ⟨y, hy⟩ := hne
  have hb : genericPoint (surface k) ∈ (surface k).basicOpen (toSection k (xA k)) :=
    ((genericPoint_spec (surface k)).mem_open_set_iff ((surface k).basicOpen _).isOpen).mpr
      ⟨y, trivial, hy⟩
  rw [idealM_eq, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff] at hg
  exact hg _ (Ideal.subset_span (Set.mem_insert _ _)) hb

end Blowup

/-! ### The chart of `x` -/

section ChartX

variable {k : Type u} [Field k]

/-- The ideal `Q_j = (x, y_1 + ω^j, z_1)` of the chart `A[𝔪/x]`, with `y = x y_1` and
`z = x z_1`. -/
noncomputable def idealQj (ω : k) (j : Fin 3) :
    Ideal (idealChart (maxIdeal (xA k) (yA k) (zA k)) (xA k)) :=
  Ideal.span {algebraMap _ _ (xA k),
    idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k)) (xA k) +
      algebraMap (coordRing k) _ (algebraMap k (coordRing k) ω) ^ (j : ℕ),
    idealChartDiv (mem_maxIdeal_z (x := xA k) (y := yA k)) (xA k)}

/-- **Every element of `A[𝔪/x]` is a constant modulo `Q_j`.** The chart is generated over `A` by
`y_1` and `z_1`, since `(α x + β y + γ z)/x = α + β y_1 + γ z_1`, and `A` is generated over `k` by
`x`, `y` and `z`, which lie in `Q_j`. -/
theorem exists_sub_mem_of_chartX {Q : Ideal (idealChart (maxIdeal (xA k) (yA k) (zA k)) (xA k))}
    {δ : k} (hx : algebraMap _ _ (xA k) ∈ Q)
    (hy : idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k)) (xA k) +
      algebraMap (coordRing k) _ (algebraMap k (coordRing k) δ) ∈ Q)
    (hz : idealChartDiv (mem_maxIdeal_z (x := xA k) (y := yA k)) (xA k) ∈ Q)
    (r : idealChart (maxIdeal (xA k) (yA k) (zA k)) (xA k)) :
    ∃ c : k, r - algebraMap (coordRing k) _ (algebraMap k (coordRing k) c) ∈ Q := by
  obtain ⟨C, hC'⟩ : ∃ C : k →+* idealChart (maxIdeal (xA k) (yA k) (zA k)) (xA k),
      ∀ c, algebraMap (coordRing k) _ (algebraMap k (coordRing k) c) = C c :=
    ⟨(algebraMap (coordRing k) _).comp (algebraMap k (coordRing k)), fun _ => rfl⟩
  simp only [hC'] at hy ⊢
  have hadd : ∀ {r s}, (∃ c, r - C c ∈ Q) → (∃ c, s - C c ∈ Q) → ∃ c, r + s - C c ∈ Q := by
    rintro r s ⟨c, hr⟩ ⟨d, hs⟩
    refine ⟨c + d, ?_⟩
    rw [map_add, show r + s - (C c + C d) = (r - C c) + (s - C d) by ring]
    exact add_mem hr hs
  have hmul : ∀ {r s}, (∃ c, r - C c ∈ Q) → (∃ c, s - C c ∈ Q) → ∃ c, r * s - C c ∈ Q := by
    rintro r s ⟨c, hr⟩ ⟨d, hs⟩
    refine ⟨c * d, ?_⟩
    rw [map_mul, show r * s - C c * C d = (r - C c) * s + C c * (s - C d) by ring]
    exact add_mem (Q.mul_mem_right _ hr) (Q.mul_mem_left _ hs)
  have hgen : ∀ i : Fin 3, algebraMap (coordRing k) (idealChart (maxIdeal (xA k) (yA k) (zA k))
      (xA k)) (Ideal.Quotient.mk _ (MvPolynomial.X i)) ∈ Q := by
    intro i
    fin_cases i
    · exact hx
    · change algebraMap _ _ (yA k) ∈ Q
      rw [algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k))]
      exact Q.mul_mem_right _ hx
    · change algebraMap _ _ (zA k) ∈ Q
      rw [algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_z (x := xA k) (y := yA k))]
      exact Q.mul_mem_right _ hx
  have hA : ∀ b : coordRing k, ∃ c, algebraMap (coordRing k) _ b - C c ∈ Q := by
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨c, ?_⟩
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, hC', sub_self]
      exact Q.zero_mem
    | add p q hp hq =>
      rw [map_add, map_add]
      exact hadd hp hq
    | mul_X p i _ =>
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero, map_mul, map_mul]
      exact Q.mul_mem_left _ (hgen i)
  have hy' : ∃ c, idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k)) (xA k) - C c ∈ Q :=
    ⟨-δ, by rw [map_neg, sub_neg_eq_add]; exact hy⟩
  have hz' : ∃ c, idealChartDiv (mem_maxIdeal_z (x := xA k) (y := yA k)) (xA k) - C c ∈ Q :=
    ⟨0, by rw [map_zero, sub_zero]; exact hz⟩
  have hdiv : ∀ {a} (ha : a ∈ maxIdeal (xA k) (yA k) (zA k)),
      ∃ c, idealChartDiv ha (xA k) - C c ∈ Q := by
    intro a ha
    obtain ⟨α, b, hb, rfl⟩ := Ideal.mem_span_insert.1 ha
    obtain ⟨β, b', hb', rfl⟩ := Ideal.mem_span_insert.1 hb
    obtain ⟨γ, rfl⟩ := Ideal.mem_span_singleton'.1 hb'
    have e : idealChartDiv ha (xA k) =
        algebraMap _ _ α * idealChartDiv (mem_maxIdeal_x (y := yA k) (z := zA k)) (xA k) +
          (algebraMap _ _ β * idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k)) (xA k) +
            algebraMap _ _ γ * idealChartDiv (mem_maxIdeal_z (x := xA k) (y := yA k)) (xA k)) := by
      rw [← idealChartDiv_mul', ← idealChartDiv_mul', ← idealChartDiv_mul', ← idealChartDiv_add',
        ← idealChartDiv_add']
    rw [e, idealChartDiv_self', mul_one]
    exact hadd (hA α) (hadd (hmul (hA β) hy') (hmul (hA γ) hz'))
  obtain ⟨r, hr⟩ := r
  induction hr using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    exact hdiv ha
  | algebraMap b => exact hA b
  | add u v hu hv ihu ihv =>
    exact hadd (r := ⟨u, hu⟩) (s := ⟨v, hv⟩) ihu ihv
  | mul u v hu hv ihu ihv =>
    exact hmul (r := ⟨u, hu⟩) (s := ⟨v, hv⟩) ihu ihv

variable [CharP k 2] {ω : k} (hω : ω ^ 2 + ω + 1 = 0) (j : Fin 3)

omit [CharP k 2] in
include hω in
theorem omega_coordRing :
    algebraMap k (coordRing k) ω ^ 2 + algebraMap k (coordRing k) ω + 1 = 0 := by
  have := congrArg (algebraMap k (coordRing k)) hω
  rwa [map_add, map_add, map_pow, map_one, map_zero] at this

include hω in
/-- **Step 4 of Example 2.5.1: the reduction of a point of `U_j` lies on the chart of `x`.**
On the chart of `y + ω^j x`, `|x|_w ≤ |y + ω^j x|_w < e^{-1}`, and on the chart of `z`,
`|x|_w ≤ |z|_w ≤ e^{-3/2}`, while `|x|_w = e^{-1}` on `U_j`. -/
theorem reduction_mem_chartX {w : LinkPoint (surface k) (idealM k)} (hw : w ∈ linkU ω j) :
    LinkPoint.reduction (isModel_blowup k) w ∈
      blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k)) := by
  have hm := max_linkValue w
  simp only [linkValue_eq] at hm
  have hw' : linkSeminorm w (yA k + algebraMap k (coordRing k) ω ^ (j : ℕ) * xA k) <
      Real.exp (-1) := by
    rw [← linkValue_eq]
    exact hw
  have hx : linkValue w (xA k) = Real.exp (-1) := by
    rw [linkValue_eq]
    exact (eq_of_lt_of_link (linkSeminorm_le_one w) zA_sq (omega_coordRing hω) hm j hw').1
  have hz : linkValue w (zA k) ≤ Real.exp (-3 / 2) := by
    rw [linkValue_eq]
    exact (max_eq_and_le_of_link (linkSeminorm_le_one w) zA_sq hm).2
  have h32 : Real.exp (-3 / 2) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
  obtain ⟨i, hi, hc⟩ := exists_mem_blowupSchemeChartOpen _
    (span_range_linear (xA k) (yA k) (zA k) (algebraMap k (coordRing k) ω ^ (j : ℕ)))
    (LinkPoint.reduction (isModel_blowup k) w)
  fin_cases i
  · exact hc
  · have h := linkValue_le_of_mem_chartOpen (isModel_blowup k) w hi mem_maxIdeal_x hc
    change linkValue w (xA k) ≤ linkValue w (yA k + _ * xA k) at h
    have h' := h.trans_lt (show linkValue w (yA k + _ * xA k) < Real.exp (-1) from hw)
    rw [hx] at h'
    exact (lt_irrefl _ h').elim
  · have h := linkValue_le_of_mem_chartOpen (isModel_blowup k) w hi mem_maxIdeal_x hc
    change linkValue w (xA k) ≤ linkValue w (zA k) at h
    have h' := h.trans hz
    rw [hx] at h'
    exact absurd h' (not_le.2 h32)

/-- On the chart of `x`, a point `w` of the link lies in `U_j` if and only if
`|y_1 + ω^j|_v < 1` at its lift `v`, since `y + ω^j x = x (y_1 + ω^j)` and `|x|_w = e^{-1}`. -/
theorem mem_linkU_iff_of_mem_chartX (w : LinkPoint (surface k) (idealM k))
    (hc : (LinkPoint.lift (isModel_blowup k) w).centre ∈
      blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k))) :
    w ∈ linkU ω j ↔ chartSeminorm (LinkPoint.lift (isModel_blowup k) w).toBethPoint _ hc
      (idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k)) (xA k) +
        algebraMap (coordRing k) _ (algebraMap k (coordRing k) ω) ^ (j : ℕ)) < 1 := by
  have hx : chartSeminorm (LinkPoint.lift (isModel_blowup k) w).toBethPoint _ hc
      (algebraMap _ _ (xA k)) = Real.exp (-1) := by
    rw [chartSeminorm_lift]
    exact linkValue_x_of_mem_chartX _ w hc
  rw [← lt_one_iff_of_chart hx]
  change linkValue w _ < _ ↔ _
  rw [← chartSeminorm_lift (isModel_blowup k) w _ hc, map_add, map_mul, map_pow,
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := xA k) (z := zA k))]

include hω in
/-- On `U_j`, the prime ideal of the reduction contains `Q_j`. -/
theorem idealQj_le_chartIdealOf {w : LinkPoint (surface k) (idealM k)} (hw : w ∈ linkU ω j) :
    idealQj ω j ≤ chartIdealOf _ (LinkPoint.lift (isModel_blowup k) w).centre
      (reduction_mem_chartX hω j hw) := by
  have hc : (LinkPoint.lift (isModel_blowup k) w).centre ∈
      blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k)) :=
    reduction_mem_chartX hω j hw
  have hx : chartSeminorm (LinkPoint.lift (isModel_blowup k) w).toBethPoint _ hc
      (algebraMap _ _ (xA k)) = Real.exp (-1) := by
    rw [chartSeminorm_lift]
    exact linkValue_x_of_mem_chartX _ w hc
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  rw [idealQj, Ideal.span_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe] <;>
    refine (mem_chartIdealOf_iff (LinkPoint.lift (isModel_blowup k) w).toBethPoint _ hc _).2 ?_
  · rw [hx]
    exact he1
  · exact (mem_linkU_iff_of_mem_chartX j w hc).1 hw
  · have hz : chartSeminorm (LinkPoint.lift (isModel_blowup k) w).toBethPoint _ hc
        (algebraMap _ _ (xA k) * idealChartDiv (mem_maxIdeal_z (x := xA k) (y := yA k)) (xA k)) ≤
          Real.exp (-3 / 2) := by
      rw [← algebraMap_eq_mul_idealChartDiv, chartSeminorm_lift, linkValue_eq]
      have hm := max_linkValue w
      simp only [linkValue_eq] at hm
      exact (max_eq_and_le_of_link (linkSeminorm_le_one w) zA_sq hm).2
    exact (le_of_chart hx hz).trans_lt (Real.exp_lt_one_iff.2 (by norm_num))

omit [CharP k 2] in
/-- Every element of the chart is a constant modulo `Q_j`. -/
theorem exists_sub_mem_idealQj (r : idealChart (maxIdeal (xA k) (yA k) (zA k)) (xA k)) :
    ∃ c : k, r - algebraMap (coordRing k) _ (algebraMap k (coordRing k) c) ∈ idealQj ω j := by
  refine exists_sub_mem_of_chartX (δ := ω ^ (j : ℕ)) (Ideal.subset_span (by simp)) ?_
    (Ideal.subset_span (by simp)) r
  rw [map_pow, map_pow]
  exact Ideal.subset_span (by simp)

include hω in
/-- **Step 4 of Example 2.5.1: the reduction of a point of `U_j` is `q_j`.** Its prime ideal on
the chart of `x` is `Q_j = (x, y_1 + ω^j, z_1)`. -/
theorem chartIdealOf_reduction_eq {w : LinkPoint (surface k) (idealM k)} (hw : w ∈ linkU ω j) :
    chartIdealOf _ (LinkPoint.reduction (isModel_blowup k) w) (reduction_mem_chartX hω j hw) =
      idealQj ω j :=
  eq_of_le_of_isPrime ((algebraMap (coordRing k) _).comp (algebraMap k (coordRing k)))
    (exists_sub_mem_idealQj j) (idealQj_le_chartIdealOf hω j hw)

/-- The point `F_j` of the link of Step 6. -/
noncomputable def linkPointF : LinkPoint (surface k) (idealM k) :=
  (exists_linkPoint_eq_seminormF hω j).choose

theorem linkPointF_mem : linkPointF hω j ∈ linkU ω j :=
  (exists_linkPoint_eq_seminormF hω j).choose_spec.1

/-- **The point `q_j` of `X_1`** (Example 2.5.1, Step 4): the reduction on `X_1` of the divisorial
point `|·|_{F_j}` of `U_j`. It is the point `(x, y_1 + ω^j, z_1)` of the chart of `x`
(`Singularity.DFourOneIdeal.chartIdealOf_pointQ`). -/
noncomputable def pointQ : blowupScheme (maxIdeal (xA k) (yA k) (zA k)) :=
  LinkPoint.reduction (isModel_blowup k) (linkPointF hω j)

theorem pointQ_mem_chartX :
    pointQ hω j ∈ blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k)) :=
  reduction_mem_chartX hω j (linkPointF_mem hω j)

/-- **`q_j = (x, y_1 + ω^j, z_1)`** on the chart of `x`. -/
theorem chartIdealOf_pointQ : chartIdealOf _ (pointQ hω j) (pointQ_mem_chartX hω j) = idealQj ω j :=
  chartIdealOf_reduction_eq hω j (linkPointF_mem hω j)

/-- **Step 4 of Example 2.5.1.** A point `w` of the link reduces to `q_j` on `X_1` if and only if
it lies in `U_j = {|y + ω^j x|_w < e^{-1}}`. -/
theorem reduction_eq_pointQ_iff (w : LinkPoint (surface k) (idealM k)) :
    LinkPoint.reduction (isModel_blowup k) w = pointQ hω j ↔ w ∈ linkU ω j := by
  constructor
  · intro h
    have hc : (LinkPoint.lift (isModel_blowup k) w).centre ∈
        blowupSchemeChartOpen (mem_maxIdeal_x (y := yA k) (z := zA k)) := by
      change LinkPoint.reduction (isModel_blowup k) w ∈ _
      rw [h]
      exact pointQ_mem_chartX hω j
    have h' : (LinkPoint.lift (isModel_blowup k) w).centre = pointQ hω j := h
    rw [mem_linkU_iff_of_mem_chartX j w hc, ← mem_chartIdealOf_iff,
      chartIdealOf_congr _ h' hc (pointQ_mem_chartX hω j), chartIdealOf_pointQ]
    exact Ideal.subset_span (by simp)
  · intro hw
    exact eq_of_chartIdealOf_eq _ (reduction_mem_chartX hω j hw) (pointQ_mem_chartX hω j)
      ((chartIdealOf_reduction_eq hω j hw).trans (chartIdealOf_pointQ hω j).symm)

end ChartX

end Singularity.DFourOneIdeal
