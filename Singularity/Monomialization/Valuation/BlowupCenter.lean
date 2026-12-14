/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.AffineCenter
import Singularity.Monomialization.Valuation.BlowupFunctionField

/-!
# The centre of a valuation on the blowup scheme

Proposition 4.2.4(b) of Volume 10 of the handbook, for the blowup scheme. Let `B ⊆ K` have fraction field `K`, let `J = (g_1, ..., g_m)` be a nonzero ideal of `B`, and let `V` be a valuation ring of `K` that contains `B`. The blowup `Y = Proj (⊕ J^n t^n)` of `Spec B` along `J` is an integral scheme with function field `K` (`Valuation/BlowupFunctionField.lean`), so `V` is a valuation ring of the function field of `Y`. Then:

* `V` has exactly one centre `y` on `Y` (`existsUnique_isCenter_blowup`);
* `y` lies in the chart `D₊(g_i t) = Spec B[J/g_i]` if and only if `v(g_i) = min_j v(g_j)` (`mem_blowupSchemeChartOpen_iff`);
* then `y` is the prime `m_V ∩ B[J/g_i]` of the chart (`isCenter_blowup_iff`), and the local ring of `Y` at `y` is the localization `Singularity.centerLocalRing V B[J/g_i]` of the chart at that prime (`range_stalk_blowup_eq_centerLocalRing`).

`Valuation/CenterBlowup.lean` proves these statements for the charts as subrings of `K`. This file states them for the points of the blowup scheme, in the sense of `Singularity.Scheme.IsCenter`.

## Affine open sets

The proofs use a criterion for centres on an affine open set `U` of an integral scheme `X` that contains the generic point (`isCenter_iff_of_isAffineOpen`). The stalk of `X` at a point `x ∈ U` is the localization of `Γ(X, U)` at the prime `p_x` of `x` (Mathlib `IsAffineOpen.isLocalization_stalk`). So `x` is a centre of `V` if and only if the image of `Γ(X, U)` in the function field lies in `V` and `p_x` is the inverse image of the maximal ideal of `V`. The algebra behind this is `dominates_iff_of_isLocalization`. If the image of `Γ(X, U)` lies in `V`, then the inverse image of the maximal ideal is the prime of a point of `U`, and that point is a centre (`exists_isCenter_of_isAffineOpen`).

## The function field of the blowup

The isomorphism `blowupFunctionFieldEquiv g hi` from the function field of the blowup to `K` is built from the chart `D₊(g_i t)`. It does not depend on the index `i` (`blowupFunctionFieldEquiv_eq`): the image of `b ∈ B` in the function field is the germ of the global section `blowupGlobalSection` given by the structure map to `Spec B` (`blowupFunctionFieldEquiv_symm_algebraMap`), and `K` is the fraction field of `B`. So the valuation ring `V` of `K` gives one valuation ring `blowupValuationSubring g hi V` of the function field of the blowup (`blowupValuationSubring_eq`), and the statements above compare all the charts at once.

## Main results

* `Singularity.Monomialization.isCenter_iff_of_isAffineOpen`: centres on an affine open set.
* `Singularity.Monomialization.exists_isCenter_of_isAffineOpen`: existence of a centre on an affine open set.
* `Singularity.Monomialization.mem_range_stalk_iff_of_isAffineOpen`: the image of a stalk in the function field.
* `Singularity.Monomialization.blowupFunctionFieldEquiv_eq`: the identification of the function field does not depend on the chart.
* `Singularity.Monomialization.blowupValuationSubring`: the valuation ring of the function field of the blowup given by `V`.
* `Singularity.Monomialization.isCenter_blowup_iff`: **Proposition 4.2.4(b)**, the centre on a chart.
* `Singularity.Monomialization.existsUnique_isCenter_blowup`: the centre on the blowup scheme.
* `Singularity.Monomialization.mem_blowupSchemeChartOpen_iff`: **Proposition 4.2.4(b)**, the chart criterion on the blowup scheme.
* `Singularity.Monomialization.range_stalk_blowup_eq_centerLocalRing`: the local ring at the centre.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite Singularity.Scheme Singularity.Algebra

universe u

namespace Singularity.Monomialization

/-! ### Domination of a localization -/

/-- Let `S` be the localization of `R` at the prime `p`, with maps `f : S → F` and `φ : R → F` to a field that agree on `R`, and let `V` be a valuation ring of `F`. Then `V` dominates the image of `S` if and only if `φ(R) ⊆ V` and `p` is the inverse image of the maximal ideal of `V`. -/
theorem dominates_iff_of_isLocalization {R S F : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    [Field F] [Algebra R S] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]
    (f : S →+* F) (φ : R →+* F) (hc : ∀ r, f (algebraMap R S r) = φ r)
    (V : ValuationSubring F) :
    ((∀ s, f s ∈ V) ∧ ∀ s ∈ maximalIdeal S, V.valuation (f s) < 1) ↔
      (∀ r, φ r ∈ V) ∧ ∀ r, r ∈ p ↔ V.valuation (φ r) < 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hR : ∀ r, φ r ∈ V := fun r => hc r ▸ h1 _
    refine ⟨hR, fun r => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · rw [← hc]
      exact h2 _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff S p r).2 hr)
    · by_contra hr'
      obtain ⟨u, hu⟩ := IsLocalization.map_units S (⟨r, hr'⟩ : p.primeCompl)
      have hmul : φ r * f ↑u⁻¹ = 1 := by
        rw [← hc, ← hu, ← map_mul, Units.mul_inv, map_one]
      rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem V _).1 hr with h0 | hinv
      · rw [h0, zero_mul] at hmul
        exact zero_ne_one hmul
      · exact hinv (by rw [inv_eq_of_mul_eq_one_right hmul]; exact h1 _)
  · rintro ⟨hR, hp⟩
    have hv : ∀ s : S, ∃ r : R, V.valuation (f s) = V.valuation (φ r) ∧
        (s ∈ maximalIdeal S ↔ r ∈ p) := by
      intro s
      obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl s
      refine ⟨r, ?_, IsLocalization.AtPrime.mk'_mem_maximal_iff S p r t⟩
      have ht : V.valuation (φ t) = 1 :=
        le_antisymm ((V.valuation_le_one_iff _).2 (hR t)) (not_lt.1 fun h => t.2 ((hp t).2 h))
      have hs := congrArg f (IsLocalization.mk'_spec S r t)
      rw [map_mul, hc, hc] at hs
      rw [← hs, map_mul, ht, mul_one]
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · obtain ⟨r, hr, -⟩ := hv s
      rw [← V.valuation_le_one_iff, hr, V.valuation_le_one_iff]
      exact hR r
    · obtain ⟨r, hr, hm⟩ := hv s
      rw [hr]
      exact (hp r).1 (hm.1 hs)

/-! ### Centres on an affine open set -/

section Affine

variable {X : AlgebraicGeometry.Scheme.{u}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
  (hη : genericPoint X ∈ U)

include hη in
/-- The germ at `x ∈ U` of a section over `U`, mapped to the function field, is its germ at the generic point. -/
theorem algebraMap_stalk_germ (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.germ U x hx).hom s) =
      (X.presheaf.germ U (genericPoint X) hη).hom s :=
  congrArg (fun f => f.hom s) (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hx
    ((genericPoint_spec X).specializes trivial))

/-- **Centres on an affine open set.** Let `U` be an affine open set of an integral scheme `X` that contains the generic point, and let `V` be a valuation ring of the function field. A point `x ∈ U` is a centre of `V` if and only if the germs of the sections over `U` lie in `V` and the prime of `Γ(X, U)` at `x` is the set of the sections `s` with `v(s) < 1`. -/
theorem isCenter_iff_of_isAffineOpen (V : ValuationSubring X.functionField) (x : X) (hx : x ∈ U) :
    IsCenter V x ↔ (∀ s : Γ(X, U), (X.presheaf.germ U _ hη).hom s ∈ V) ∧
      ∀ s : Γ(X, U), s ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔
        V.valuation ((X.presheaf.germ U _ hη).hom s) < 1 := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have _ := hU.isLocalization_stalk ⟨x, hx⟩
  exact dominates_iff_of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal _ _
    (algebraMap_stalk_germ hη x hx) V

include hU in
/-- **A centre on an affine open set.** If the germs of the sections over an affine open set `U` that contains the generic point lie in `V`, then `V` has a centre in `U`: the point whose prime is the inverse image of the maximal ideal of `V`. -/
theorem exists_isCenter_of_isAffineOpen (V : ValuationSubring X.functionField)
    (hV : ∀ s : Γ(X, U), (X.presheaf.germ U _ hη).hom s ∈ V) :
    ∃ x, x ∈ U ∧ IsCenter V x := by
  let φ : Γ(X, U) →+* V := (X.presheaf.germ U _ hη).hom.codRestrict V.toSubring hV
  let q : PrimeSpectrum Γ(X, U) := ⟨(maximalIdeal V).comap φ, Ideal.comap_isPrime _ _⟩
  have hq : hU.fromSpec q ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨q, rfl⟩
  refine ⟨hU.fromSpec q, hq, (isCenter_iff_of_isAffineOpen hU hη V _ hq).2 ⟨hV, fun s => ?_⟩⟩
  have hpq : hU.primeIdealOf ⟨_, hq⟩ = q :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨_, hq⟩)
  rw [hpq]
  exact ValuationSubring.valuation_lt_one_iff V (φ s)

/-- **The local ring at a point of an affine open set.** Let `U` be an affine open set that contains the generic point, and let `x ∈ U`. The image of the stalk at `x` in the function field is the set of the fractions `a / t` of germs of sections over `U` with `t` outside the prime of `x`. -/
theorem mem_range_stalk_iff_of_isAffineOpen (x : X) (hx : x ∈ U) (z : X.functionField) :
    z ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) ↔
      ∃ a t : Γ(X, U), t ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ∧
        z = (X.presheaf.germ U _ hη).hom a / (X.presheaf.germ U _ hη).hom t := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have _ := hU.isLocalization_stalk ⟨x, hx⟩
  have hc : ∀ s : Γ(X, U), algebraMap (X.presheaf.stalk x) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk x) s) = (X.presheaf.germ U _ hη).hom s :=
    algebraMap_stalk_germ hη x hx
  have hmk : ∀ (a : Γ(X, U)) (t : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl),
      algebraMap (X.presheaf.stalk x) X.functionField
        (IsLocalization.mk' (X.presheaf.stalk x) a t) =
        (X.presheaf.germ U _ hη).hom a / (X.presheaf.germ U _ hη).hom t := by
    intro a t
    have ht : (X.presheaf.germ U _ hη).hom t ≠ 0 := by
      rw [← hc]
      exact ((IsLocalization.map_units (X.presheaf.stalk x) t).map
        (algebraMap (X.presheaf.stalk x) X.functionField)).ne_zero
    have hs := congrArg (algebraMap (X.presheaf.stalk x) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk x) a t)
    rw [map_mul, hc, hc] at hs
    exact eq_div_of_mul_eq ht hs
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨⟨a, t⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl s
    exact ⟨a, t, t.2, hmk a t⟩
  · rintro ⟨a, t, ht, rfl⟩
    exact ⟨IsLocalization.mk' _ a (⟨t, ht⟩ : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl),
      hmk a _⟩

end Affine

/-! ### Global sections of the blowup -/

section Global

variable {A : Type u} [CommRing A] (I : Ideal A) {x : A}

/-- The global section of the blowup of `Spec A` along `I` given by `a ∈ A`, through the structure map to `Spec A`. -/
noncomputable def blowupGlobalSection (a : A) : Γ(blowupScheme I, ⊤) :=
  (blowupSchemeToSpec I).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)

variable {I}

/-- The global section given by `a ∈ A`, restricted to the chart `D₊(x t)`, is the image of `a` in `A[I/x]`. -/
theorem blowupSchemeChartSections_symm_res (hx : x ∈ I) (a : A) :
    (blowupSchemeChartSections hx).symm (((blowupScheme I).presheaf.map
      (homOfLE le_top : blowupSchemeChartOpen hx ⟶ ⊤).op).hom (blowupGlobalSection I a)) =
      algebraMap A (idealChart I x) a := by
  have h1 : (blowupScheme I).presheaf.map (homOfLE le_top : blowupSchemeChartOpen hx ⟶ ⊤).op ≫
      (blowupSchemeChartOpen hx).topIso.inv = (blowupSchemeChartOpen hx).ι.appTop := by
    rw [Scheme.Opens.ι_appTop]
    exact ((blowupScheme I).presheaf.map_comp _ _).symm
  have key : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (blowupSchemeToSpec I).appTop ≫
      (blowupScheme I).presheaf.map (homOfLE le_top : blowupSchemeChartOpen hx ⟶ ⊤).op ≫
      (blowupSchemeChartOpen hx).topIso.inv ≫ (blowupSchemeChartIso hx).inv.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (idealChart I x))).hom =
      CommRingCat.ofHom (algebraMap A (idealChart I x)) := by
    rw [reassoc_of% h1, ← Scheme.Hom.comp_appTop_assoc, ← Scheme.Hom.comp_appTop_assoc,
      ← Category.assoc (blowupSchemeChartIso hx).inv, blowupSchemeChartIso_inv_ι, blowupSchemeChartι_toSpec, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f.hom a) key

end Global

/-! ### The function field of the blowup does not depend on the chart -/

section Blowup

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type*} {B : Subalgebra k K}
  [IsFractionRing B K] (g : ι → B) [IsIntegral (blowupScheme (Ideal.span (Set.range g)))]

/-- The isomorphism `blowupFunctionFieldEquiv g hi` sends the germ at the generic point of the global section given by `b ∈ B` to `b`. -/
theorem blowupFunctionFieldEquiv_germ_global {i : ι} (hi : (g i : K) ≠ 0) (b : B) :
    blowupFunctionFieldEquiv g hi (((blowupScheme (Ideal.span (Set.range g))).presheaf.germ ⊤
      (genericPoint _) trivial).hom (blowupGlobalSection _ b)) = b := by
  have hx : g i ∈ Ideal.span (Set.range g) := Ideal.subset_span ⟨i, rfl⟩
  have hη := genericPoint_mem_blowupSchemeChartOpen hx fun h => hi (by rw [h, ZeroMemClass.coe_zero])
  have hs := blowupSchemeChartSections_symm_res hx b
  rw [RingEquiv.symm_apply_eq] at hs
  have hg : ((blowupScheme (Ideal.span (Set.range g))).presheaf.germ ⊤ (genericPoint _)
      trivial).hom (blowupGlobalSection _ b) =
      ((blowupScheme (Ideal.span (Set.range g))).presheaf.germ (blowupSchemeChartOpen hx)
        (genericPoint _) hη).hom (blowupSchemeChartSections hx
          (algebraMap B (idealChart (Ideal.span (Set.range g)) (g i)) b)) := by
    rw [← hs]
    exact (congrArg (fun f => f.hom (blowupGlobalSection _ b))
      (TopCat.Presheaf.germ_res (blowupScheme (Ideal.span (Set.range g))).presheaf
        (homOfLE le_top) (genericPoint _) hη)).symm
  rw [hg, blowupFunctionFieldEquiv_germ]
  exact chartToField_algebraMap g hi b

/-- The inverse of `blowupFunctionFieldEquiv g hi` sends `b ∈ B` to the germ of the global section given by `b`. -/
theorem blowupFunctionFieldEquiv_symm_algebraMap {i : ι} (hi : (g i : K) ≠ 0) (b : B) :
    (blowupFunctionFieldEquiv g hi).symm (b : K) =
      ((blowupScheme (Ideal.span (Set.range g))).presheaf.germ ⊤ (genericPoint _)
        trivial).hom (blowupGlobalSection _ b) := by
  rw [RingEquiv.symm_apply_eq, blowupFunctionFieldEquiv_germ_global]

/-- **The identification of the function field does not depend on the chart.** For `g_i ≠ 0` and `g_j ≠ 0`, the isomorphisms from the function field of the blowup to `K` built from the charts `D₊(g_i t)` and `D₊(g_j t)` are equal. -/
theorem blowupFunctionFieldEquiv_eq {i j : ι} (hi : (g i : K) ≠ 0) (hj : (g j : K) ≠ 0) :
    blowupFunctionFieldEquiv g hi = blowupFunctionFieldEquiv g hj := by
  have h : (blowupFunctionFieldEquiv g hi).symm.toRingHom =
      (blowupFunctionFieldEquiv g hj).symm.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b =>
      (blowupFunctionFieldEquiv_symm_algebraMap g hi b).trans
        (blowupFunctionFieldEquiv_symm_algebraMap g hj b).symm)
  have h' : (blowupFunctionFieldEquiv g hi).symm = (blowupFunctionFieldEquiv g hj).symm :=
    RingEquiv.ext fun z => RingHom.congr_fun h z
  simpa using congrArg RingEquiv.symm h'

/-! ### The centre on the blowup -/

omit [IsFractionRing B K] [IsIntegral (blowupScheme (Ideal.span (Set.range g)))] in
theorem mem_span_range (j : ι) : g j ∈ Ideal.span (Set.range g) :=
  Ideal.subset_span ⟨j, rfl⟩

omit [IsFractionRing B K] in
/-- For `g_j ≠ 0`, the chart `D₊(g_j t)` contains the generic point of the blowup. -/
theorem genericPoint_mem_chartOpen {j : ι} (hj : (g j : K) ≠ 0) :
    genericPoint (blowupScheme (Ideal.span (Set.range g))) ∈
      blowupSchemeChartOpen (mem_span_range g j) :=
  genericPoint_mem_blowupSchemeChartOpen _ fun h => hj (by rw [h, ZeroMemClass.coe_zero])

/-- The valuation ring of the function field of the blowup given by a valuation ring `V` of `K`, through `blowupFunctionFieldEquiv g hi`. It does not depend on `i` (`blowupValuationSubring_eq`). -/
noncomputable def blowupValuationSubring {i : ι} (hi : (g i : K) ≠ 0) (V : ValuationSubring K) :
    ValuationSubring (blowupScheme (Ideal.span (Set.range g))).functionField :=
  V.comap (blowupFunctionFieldEquiv g hi :
    (blowupScheme (Ideal.span (Set.range g))).functionField →+* K)

theorem blowupValuationSubring_eq {i j : ι} (hi : (g i : K) ≠ 0) (hj : (g j : K) ≠ 0)
    (V : ValuationSubring K) : blowupValuationSubring g hi V = blowupValuationSubring g hj V := by
  rw [blowupValuationSubring, blowupValuationSubring, blowupFunctionFieldEquiv_eq g hi hj]

variable {V : ValuationSubring K}

/-- On the chart `D₊(g_j t)`, the isomorphism of function fields sends the germ of a section `w` to the element of `B[g_1/g_j, ..., g_m/g_j]` that corresponds to `w`. -/
theorem blowupFunctionFieldEquiv_germ_chart {i j : ι} (hi : (g i : K) ≠ 0) (hj : (g j : K) ≠ 0)
    (w : Γ(blowupScheme (Ideal.span (Set.range g)),
      blowupSchemeChartOpen (mem_span_range g j))) :
    blowupFunctionFieldEquiv g hi (((blowupScheme (Ideal.span (Set.range g))).presheaf.germ _
      (genericPoint _) (genericPoint_mem_chartOpen g hj)).hom w) =
      chartToField g hj ((blowupSchemeChartSections _).symm w) := by
  rw [blowupFunctionFieldEquiv_eq g hi hj, ← blowupFunctionFieldEquiv_germ g hj,
    RingEquiv.apply_symm_apply]

/-- **Proposition 4.2.4(b), the centre on a chart of the blowup.** Let `V` be a valuation ring of `K`, a valuation ring of the function field of the blowup through `blowupFunctionFieldEquiv`. A point `y` of the chart `D₊(g_j t) = Spec B[J/g_j]` is the centre of `V` if and only if the chart `B[J/g_j]` maps into `V` and the prime of `y` is `m_V ∩ B[J/g_j]`. -/
theorem isCenter_blowup_iff {i j : ι} (hi : (g i : K) ≠ 0) (hj : (g j : K) ≠ 0)
    (y : blowupScheme (Ideal.span (Set.range g)))
    (hy : y ∈ blowupSchemeChartOpen (mem_span_range g j)) :
    IsCenter (blowupValuationSubring g hi V) y ↔
      (∀ z : idealChart (Ideal.span (Set.range g)) (g j), chartToField g hj z ∈ V) ∧
        ∀ z : idealChart (Ideal.span (Set.range g)) (g j), blowupSchemeChartSections _ z ∈
          ((isAffineOpen_blowupSchemeChartOpen _).primeIdealOf ⟨y, hy⟩).asIdeal ↔
          V.valuation (chartToField g hj z) < 1 := by
  have key1 : ∀ w, ((blowupScheme (Ideal.span (Set.range g))).presheaf.germ _ (genericPoint _)
      (genericPoint_mem_chartOpen g hj)).hom w ∈ blowupValuationSubring g hi V ↔
        chartToField g hj ((blowupSchemeChartSections _).symm w) ∈ V := fun w => by
    rw [← blowupFunctionFieldEquiv_germ_chart g hi hj, blowupValuationSubring,
      ValuationSubring.mem_comap, RingHom.coe_coe]
  have key2 : ∀ w, (blowupValuationSubring g hi V).valuation
      (((blowupScheme (Ideal.span (Set.range g))).presheaf.germ _ (genericPoint _)
        (genericPoint_mem_chartOpen g hj)).hom w) < 1 ↔
        V.valuation (chartToField g hj ((blowupSchemeChartSections _).symm w)) < 1 := fun w => by
    rw [← blowupFunctionFieldEquiv_germ_chart g hi hj, valuation_lt_one_iff_eq_zero_or_inv_notMem,
      valuation_lt_one_iff_eq_zero_or_inv_notMem, blowupValuationSubring,
      ValuationSubring.mem_comap, RingHom.coe_coe, map_inv₀ (blowupFunctionFieldEquiv g hi),
      (blowupFunctionFieldEquiv g hi).map_eq_zero_iff]
  rw [isCenter_iff_of_isAffineOpen (isAffineOpen_blowupSchemeChartOpen _)
    (genericPoint_mem_chartOpen g hj) _ y hy]
  simp only [key1, key2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun z => ?_, fun z => ?_⟩
    · simpa using h1 (blowupSchemeChartSections _ z)
    · simpa using h2 (blowupSchemeChartSections _ z)
  · rintro ⟨h1, h2⟩
    exact ⟨fun w => h1 _, fun w => by simpa using h2 ((blowupSchemeChartSections _).symm w)⟩

/-- On the chart `D₊(g_j t)` with `v(g_j)` minimal, the valuation ring `V` has a centre. -/
theorem exists_isCenter_blowup_of_le (hB : ∀ b ∈ B, b ∈ V) {i j : ι} (hi : (g i : K) ≠ 0)
    (hj : (g j : K) ≠ 0) (hmin : ∀ j', V.valuation (g j' : K) ≤ V.valuation (g j : K)) :
    ∃ y, y ∈ blowupSchemeChartOpen (mem_span_range g j) ∧
      IsCenter (blowupValuationSubring g hi V) y := by
  obtain ⟨y, hy, h⟩ := exists_isCenter_of_isAffineOpen (isAffineOpen_blowupSchemeChartOpen _)
    (genericPoint_mem_chartOpen g hj)
    (blowupValuationSubring g hi V) fun w => by
      rw [blowupValuationSubring, ValuationSubring.mem_comap, RingHom.coe_coe, blowupFunctionFieldEquiv_germ_chart g hi hj]
      exact (chartToField_mem_iff hB g hj).2 hmin _ (Subtype.prop _)
  exact ⟨y, hy, h⟩

/-- **The centre on the blowup scheme.** Let `B ⊆ V`, and let `g` be a finite family in `B` with `g_i ≠ 0`. Then `V` has exactly one centre on the blowup of `Spec B` along `J = (g_1, ..., g_m)`. -/
theorem existsUnique_isCenter_blowup [Finite ι] (hB : ∀ b ∈ B, b ∈ V) {i : ι}
    (hi : (g i : K) ≠ 0) :
    ∃! y, IsCenter (blowupValuationSubring g hi V) y := by
  obtain ⟨j, hj, hmin⟩ := exists_blowupChart_le hB g ⟨i, hi⟩
  obtain ⟨y, -, h⟩ :=
    exists_isCenter_blowup_of_le g hB hi hj ((blowupChart_le_iff hB g hj).1 hmin)
  exact ⟨y, h, fun y' h' => eq_of_isCenter h' h⟩

/-- **Proposition 4.2.4(b), the chart criterion on the blowup scheme.** Let `B ⊆ V`, let `y` be the centre of `V` on the blowup, and let `g_j ≠ 0`. Then `y` lies in the chart `D₊(g_j t) = Spec B[J/g_j]` if and only if `v(g_j) = min_j' v(g_j')`. In the multiplicative notation of Lean this is `v(g_j') ≤ v(g_j)` for each `j'`. -/
theorem mem_blowupSchemeChartOpen_iff (hB : ∀ b ∈ B, b ∈ V) {i j : ι} (hi : (g i : K) ≠ 0)
    (hj : (g j : K) ≠ 0) {y : blowupScheme (Ideal.span (Set.range g))}
    (h : IsCenter (blowupValuationSubring g hi V) y) :
    y ∈ blowupSchemeChartOpen (mem_span_range g j) ↔
      ∀ j', V.valuation (g j' : K) ≤ V.valuation (g j : K) := by
  constructor
  · intro hy
    exact (chartToField_mem_iff hB g hj).1 fun z hz =>
      ((isCenter_blowup_iff g hi hj y hy).1 h).1 ⟨z, hz⟩
  · intro hmin
    obtain ⟨y', hy', h'⟩ := exists_isCenter_blowup_of_le g hB hi hj hmin
    rwa [eq_of_isCenter h h']

/-- **Proposition 4.2.4(b), the local ring at the centre.** Let `y` be the centre of `V` on the blowup, in the chart `D₊(g_j t)`. The stalk of the blowup at `y`, mapped to `K`, is the local ring `Singularity.centerLocalRing V B[g_1/g_j, ..., g_m/g_j]`: the localization of the chart at the centre `m_V ∩ B[J/g_j]`. -/
theorem range_stalk_blowup_eq_centerLocalRing {i j : ι} (hi : (g i : K) ≠ 0)
    (hj : (g j : K) ≠ 0) {y : blowupScheme (Ideal.span (Set.range g))}
    (hy : y ∈ blowupSchemeChartOpen (mem_span_range g j))
    (h : IsCenter (blowupValuationSubring g hi V) y)
    (hV : ∀ b : blowupChart B g j, (b : K) ∈ V) :
    Set.range (fun s : (blowupScheme (Ideal.span (Set.range g))).presheaf.stalk y =>
      blowupFunctionFieldEquiv g hi (algebraMap _ _ s)) = centerLocalRing V (blowupChart B g j) := by
  have hη := genericPoint_mem_chartOpen g hj
  have hU := isAffineOpen_blowupSchemeChartOpen (mem_span_range g j)
  have hp := ((isCenter_blowup_iff g hi hj y hy).1 h).2
  -- The element of the chart `B[g_1/g_j, ..., g_m/g_j]` given by a section over `D₊(g_j t)`.
  let c : Γ(blowupScheme (Ideal.span (Set.range g)),
      blowupSchemeChartOpen (mem_span_range g j)) ≃ blowupChart B g j :=
    ((blowupSchemeChartSections _).symm.trans (idealChartEquiv g hj)).toEquiv
  have hc : ∀ w, ((c w : blowupChart B g j) : K) = blowupFunctionFieldEquiv g hi
      (((blowupScheme (Ideal.span (Set.range g))).presheaf.germ _ _ hη).hom w) := fun w => by
    rw [blowupFunctionFieldEquiv_germ_chart g hi hj]
    rfl
  have hcp : ∀ w, w ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ↔ c w ∉ valuationCenter V _ hV := by
    intro w
    rw [mem_valuationCenter_iff, not_iff_not]
    have := hp ((blowupSchemeChartSections _).symm w)
    rw [RingEquiv.apply_symm_apply] at this
    exact this
  ext z
  rw [mem_centerLocalRing_iff V _ hV]
  constructor
  · rintro ⟨s, rfl⟩
    dsimp only
    obtain ⟨a, t, ht, hz⟩ := (mem_range_stalk_iff_of_isAffineOpen hU hη y hy
      (algebraMap _ _ s)).1 ⟨s, rfl⟩
    refine ⟨c a, c t, (hcp t).1 ht, ?_⟩
    rw [hz, map_div₀, hc, hc]
  · rintro ⟨a, t, ht, rfl⟩
    obtain ⟨s, hs⟩ := (mem_range_stalk_iff_of_isAffineOpen hU hη y hy
      ((blowupFunctionFieldEquiv g hi).symm (a / t))).2
      ⟨c.symm a, c.symm t, (hcp _).2 (by rwa [Equiv.apply_symm_apply]), by
        rw [RingEquiv.symm_apply_eq, map_div₀, ← hc, ← hc, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]⟩
    exact ⟨s, by dsimp only; rw [hs, RingEquiv.apply_symm_apply]⟩

end Blowup

end Singularity.Monomialization
