/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.CenterAlong
import Singularity.Valuation.DecompositionField
import Singularity.Surface.Blowup.IdealChart

/-!
# Centres under blowups

Proposition 4.2.4 of Volume 10 of the handbook. Let `f : Y ⟶ X` be a proper birational morphism with `X` separated, and let `v` be a valuation with centre `x` on `X`.

(a) The valuation `v` has exactly one centre `y` on `Y`, and `f(y) = x`.

(b) Let `Y` be the blowup of an ideal `J`, let `Spec A ⊆ X` be an affine open set that contains `x`, and let `g_1, ..., g_m ∈ A` generate `J`. The centre lies in the chart `Spec A[J/g_i]`, with `A[J/g_i] = A[g_1/g_i, ..., g_m/g_i] ⊆ K`, if and only if `v(g_i) = min_j v(g_j)`. Then `y` is the prime `m_v ∩ A[J/g_i]`, and the local ring of `Y` at `y` is the localization of `A[J/g_i]` at it.

## Part (a)

A centre of a valuation ring `V` on an integral scheme is `Singularity.Scheme.IsCenter`. For a dominant morphism `f : Y ⟶ X` of integral schemes, `functionFieldMap f` is the map `K(X) → K(Y)` of function fields. A valuation ring `V` of `K(Y)` restricts to the valuation ring `V ∩ K(X)` of `K(X)`. When `f` is birational, the map of function fields is an isomorphism, and this is the identification of the book. The point `x` of `X` is a centre of `V ∩ K(X)` if and only if it is a centre of `V` along `f` in the sense of `Singularity.Scheme.IsCenterAlong` (`isCenterAlong_iff_isCenter_comap`). Part (a) (`existsUnique_isCenter_and_map_eq`) then follows from `Singularity.Scheme.existsUnique_isCenter_of_isCenterAlong`, whose proof is the proof of the book: the valuative criterion of properness lifts `Spec V ⟶ X` to `Spec V ⟶ Y`, and `Y` is separated, so the centre is unique. We do not need that `f` is birational, only that it is proper and dominant.

## Part (b)

Part (b) is stated in `K`. Let `A` be a `k`-subalgebra of `K` contained in `V`, and let `g : ι → A` be a finite family. The chart `blowupChart A g i` is the subring `A[g_1/g_i, ..., g_m/g_i]` of `K`. It is contained in `V` if and only if `v(g_i) ≤ v(g_j)` for each `j`, in the additive notation of the book (`blowupChart_le_iff`). There is always such an index `i` with `g_i ≠ 0`, when some `g_j` is not zero (`exists_blowupChart_le`). Then the centre of `V` on the chart is the prime `m_V ∩ A[J/g_i]` (`Singularity.valuationCenter`), and the local ring `Singularity.centerLocalRing` at it is the localization of the chart (`mem_centerLocalRing_iff`, for any `B ⊆ V`).

The blowup of `Spec A` along `J = (g_1, ..., g_m)` is `Singularity.Algebra.blowupScheme`, with the charts `Spec A[J/g_i]` of `Singularity.Algebra.blowupSchemeChartι`, where `A[J/g_i]` is the subring `Singularity.idealChart` of the localization `A_{g_i}`. For `g_i ≠ 0` the map `chartToField` from `A_{g_i}` to `K` is injective, and it maps `A[J/g_i]` onto `blowupChart A g i` (`map_idealChart_eq_blowupChart`). So the coordinate ring of the chart of the blowup scheme is the subring `A[g_1/g_i, ..., g_m/g_i]` of `K` (`idealChartEquiv`), and the chart criterion holds for it in that form (`chartToField_mem_iff`).

## Main results

* `Singularity.Monomialization.functionFieldMap`: the map of function fields of a dominant morphism.
* `Singularity.Monomialization.isCenterAlong_iff_isCenter_comap`: a centre along `f` is a centre of the restricted valuation ring.
* `Singularity.Monomialization.existsUnique_isCenter_of_isCenter_comap`: the centre over `x` on `Y`.
* `Singularity.Monomialization.existsUnique_isCenter_and_map_eq`: **Proposition 4.2.4(a).**
* `Singularity.Monomialization.blowupChart`: the chart `A[g_1/g_i, ..., g_m/g_i]`.
* `Singularity.Monomialization.blowupChart_le_iff`: **Proposition 4.2.4(b)**, the chart criterion.
* `Singularity.Monomialization.exists_blowupChart_le`: some chart contains the centre.
* `Singularity.Monomialization.mem_centerLocalRing_iff`: the local ring at the centre is the localization at `m_V ∩ B`.
* `Singularity.Monomialization.chartToField`: the map `A_{g_i} → K`.
* `Singularity.Monomialization.map_idealChart_eq_blowupChart`: the chart `A[J/g_i]` of the blowup scheme maps onto `A[g_1/g_i, ..., g_m/g_i]`.
* `Singularity.Monomialization.idealChartEquiv`: the ring isomorphism of the two charts.
* `Singularity.Monomialization.chartToField_mem_iff`: **Proposition 4.2.4(b)** on the chart of the blowup scheme.

## What is not proved

Part (b) is proved for the affine charts, and the chart `Singularity.idealChart` of the blowup scheme is identified with the subring `blowupChart A g i` of `K`. The function field of `Singularity.Algebra.blowupScheme` is identified with `K` in `Valuation/BlowupFunctionField.lean`, and the centre of `V` as a point of that scheme in the sense of `Singularity.Scheme.IsCenter` is in `Valuation/BlowupCenter.lean`.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing Singularity.Scheme

universe u

namespace Singularity.Monomialization

/-! ### Part (a) -/

section Scheme

variable {X Y : AlgebraicGeometry.Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
  [IsDominant f]

/-- The map `K(X) → K(Y)` of function fields of a dominant morphism `f : Y ⟶ X` of integral schemes. It is the map of stalks at the generic point of `Y`, since `f` maps the generic point of `Y` to the generic point of `X`. -/
noncomputable def functionFieldMap : X.functionField →+* Y.functionField :=
  stalkToFunctionFieldAlong f (specializes_of_eq (map_genericPoint_of_isDominant f))

/-- The map `𝒪_{X,x} → K(Y)` along `f` is the map `𝒪_{X,x} → K(X)` followed by the map of function fields. -/
theorem stalkToFunctionFieldAlong_eq {x : X} (hx : f (genericPoint Y) ⤳ x)
    (s : X.presheaf.stalk x) :
    stalkToFunctionFieldAlong f hx s =
      functionFieldMap f (algebraMap (X.presheaf.stalk x) X.functionField s) := by
  have h : X.presheaf.stalkSpecializes hx =
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) ≫
        X.presheaf.stalkSpecializes (specializes_of_eq (map_genericPoint_of_isDominant f)) := by
    rw [TopCat.Presheaf.stalkSpecializes_comp]
  change (X.presheaf.stalkSpecializes hx ≫ f.stalkMap (genericPoint Y)).hom s = _
  rw [h]
  rfl

/-- For a dominant morphism `f : Y ⟶ X`, a point `x` of `X` is a centre along `f` of a valuation ring `V` of `K(Y)` if and only if it is a centre of the valuation ring `V ∩ K(X)` of `K(X)`. -/
theorem isCenterAlong_iff_isCenter_comap {V : ValuationSubring Y.functionField} {x : X} :
    IsCenterAlong f V x ↔ IsCenter (V.comap (functionFieldMap f)) x := by
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨fun s => ?_, fun s hs => ?_⟩
    · rw [ValuationSubring.mem_comap, ← stalkToFunctionFieldAlong_eq f hx]
      exact h1 s
    · rw [Singularity.valuation_comap_lt_one_iff, ← stalkToFunctionFieldAlong_eq f hx]
      exact h2 s hs
  · rintro ⟨h1, h2⟩
    have hx : f (genericPoint Y) ⤳ x := by
      rw [map_genericPoint_of_isDominant f]
      exact (genericPoint_spec X).specializes trivial
    refine ⟨hx, fun s => ?_, fun s hs => ?_⟩
    · rw [stalkToFunctionFieldAlong_eq f hx]
      exact h1 s
    · rw [stalkToFunctionFieldAlong_eq f hx, ← Singularity.valuation_comap_lt_one_iff]
      exact h2 s hs

/-- Let `f : Y ⟶ X` be a proper dominant morphism of integral schemes, with `X` separated, and let `V` be a valuation ring of the function field of `Y`. If `x` is a centre on `X` of the valuation ring `V ∩ K(X)`, then `V` has exactly one centre `y` on `Y` with `f y = x`. -/
theorem existsUnique_isCenter_of_isCenter_comap [IsProper f] [X.IsSeparated]
    {V : ValuationSubring Y.functionField} {x : X}
    (hx : IsCenter (V.comap (functionFieldMap f)) x) :
    ∃! y : Y, IsCenter V y ∧ f y = x :=
  existsUnique_isCenter_of_isCenterAlong ((isCenterAlong_iff_isCenter_comap f).2 hx)

omit [IsIntegral X] [IsIntegral Y] [IsDominant f] in
/-- If `f : Y ⟶ X` is proper and `X` is separated, then `Y` is separated. -/
theorem isSeparated_of_isProper [IsProper f] [X.IsSeparated] : Y.IsSeparated :=
  ⟨by rw [← CategoryTheory.Limits.terminal.comp_from f]; infer_instance⟩

/-- **Proposition 4.2.4(a).** Let `f : Y ⟶ X` be a proper dominant morphism of integral schemes, with `X` separated, and let `V` be a valuation ring of the function field of `Y`. Let `x` be a centre on `X` of the valuation ring `V ∩ K(X)`. Then `V` has exactly one centre `y` on `Y`, and `f y = x`. -/
theorem existsUnique_isCenter_and_map_eq [IsProper f] [X.IsSeparated]
    {V : ValuationSubring Y.functionField} {x : X}
    (hx : IsCenter (V.comap (functionFieldMap f)) x) :
    (∃! y : Y, IsCenter V y) ∧ ∀ y : Y, IsCenter V y → f y = x := by
  have := isSeparated_of_isProper f
  obtain ⟨y, ⟨hy, hfy⟩, -⟩ := existsUnique_isCenter_of_isCenter_comap f hx
  exact ⟨⟨y, hy, fun z hz => eq_of_isCenter hz hy⟩, fun z hz => eq_of_isCenter hz hy ▸ hfy⟩

end Scheme

/-! ### Part (b) -/

section Chart

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}

/-- The chart `A[J/g_i] = A[g_1/g_i, ..., g_m/g_i]` of the blowup of the ideal `J = (g_1, ..., g_m)` of `A`, as a `k`-subalgebra of `K`. -/
def blowupChart (A : Subalgebra k K) (g : ι → A) (i : ι) : Subalgebra k K :=
  A ⊔ Algebra.adjoin k (Set.range fun j => (g j : K) / g i)

theorem le_blowupChart (A : Subalgebra k K) (g : ι → A) (i : ι) : A ≤ blowupChart A g i :=
  le_sup_left

theorem div_mem_blowupChart (A : Subalgebra k K) (g : ι → A) (i j : ι) :
    (g j : K) / g i ∈ blowupChart A g i :=
  le_sup_right (a := A) (Algebra.subset_adjoin ⟨j, rfl⟩)

/-- **Proposition 4.2.4(b), the chart criterion.** Let `A ⊆ V`, and let `g_i ≠ 0`. The chart `A[g_1/g_i, ..., g_m/g_i]` is contained in `V` if and only if `v(g_i) = min_j v(g_j)`. In the multiplicative notation of Lean this is `v(g_j) ≤ v(g_i)` for each `j`. -/
theorem blowupChart_le_iff {V : ValuationSubring K} {A : Subalgebra k K} (hA : ∀ a ∈ A, a ∈ V)
    (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0) :
    (∀ z ∈ blowupChart A g i, z ∈ V) ↔ ∀ j, V.valuation (g j) ≤ V.valuation (g i) := by
  have hpos : 0 < V.valuation (g i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hi)
  constructor
  · intro h j
    have hj := (V.valuation_le_one_iff _).2 (h _ (div_mem_blowupChart A g i j))
    rwa [map_div₀, div_le_one₀ hpos] at hj
  · intro h
    let S : Subalgebra k K :=
      { V.toSubring with algebraMap_mem' := fun r => hA _ (A.algebraMap_mem r) }
    have hS : blowupChart A g i ≤ S := by
      refine sup_le (fun a ha => hA a ha) (Algebra.adjoin_le ?_)
      rintro _ ⟨j, rfl⟩
      exact (V.valuation_le_one_iff _).1 (by rw [map_div₀, div_le_one₀ hpos]; exact h j)
    exact fun z hz => hS hz

/-- **Some chart contains the centre.** Let `A ⊆ V`, and let `g` be a finite family in `A`, not all zero. Then there is an index `i` with `g_i ≠ 0` and `A[g_1/g_i, ..., g_m/g_i] ⊆ V`: an index where `v(g_i)` is the minimum. -/
theorem exists_blowupChart_le [Finite ι] {V : ValuationSubring K} {A : Subalgebra k K}
    (hA : ∀ a ∈ A, a ∈ V) (g : ι → A) (hg : ∃ j, (g j : K) ≠ 0) :
    ∃ i, (g i : K) ≠ 0 ∧ ∀ z ∈ blowupChart A g i, z ∈ V := by
  obtain ⟨j, hj⟩ := hg
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => V.valuation (g j : K)
  have hi0 : (g i : K) ≠ 0 := by
    intro h0
    have h := hi j
    rw [h0, map_zero] at h
    exact hj ((Valuation.zero_iff _).1 (le_antisymm h zero_le))
  exact ⟨i, hi0, (blowupChart_le_iff hA g hi0).2 hi⟩

/-- An element `b` of `A ⊆ V` lies in the centre `m_V ∩ A` if and only if `v(b) < 1`. -/
theorem mem_valuationCenter_iff {V : ValuationSubring K} {A : Subalgebra k K}
    {h : ∀ a : A, (a : K) ∈ V} {b : A} :
    b ∈ valuationCenter V A h ↔ V.valuation (b : K) < 1 := by
  rw [valuationCenter, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]
  rfl

/-- An element `b` of `A ⊆ V` lies outside the centre `m_V ∩ A` if and only if `b ≠ 0` and `b⁻¹ ∈ V`. -/
theorem notMem_valuationCenter_iff {V : ValuationSubring K} {A : Subalgebra k K}
    {h : ∀ a : A, (a : K) ∈ V} {b : A} :
    b ∉ valuationCenter V A h ↔ (b : K) ≠ 0 ∧ (b : K)⁻¹ ∈ V := by
  rw [mem_valuationCenter_iff, Singularity.valuation_lt_one_iff_eq_zero_or_inv_notMem, not_or, not_not]

/-- **The local ring at the centre.** If `B ⊆ V`, for instance a chart `A[g_1/g_i, ..., g_m/g_i]` that contains the centre, then the local ring `Singularity.centerLocalRing V B` is the set of the fractions `a / s` with `a, s ∈ B` and `s` outside the centre `m_V ∩ B`: it is the localization of `B` at the centre. -/
theorem mem_centerLocalRing_iff (V : ValuationSubring K) (B : Subalgebra k K)
    (h : ∀ b : B, (b : K) ∈ V) (z : K) :
    z ∈ centerLocalRing V B ↔ ∃ a s : B, s ∉ valuationCenter V B h ∧ z = a / s := by
  simp only [notMem_valuationCenter_iff]
  constructor
  · rintro ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨s, hs⟩, ⟨hs0, hsV⟩, rfl⟩
  · rintro ⟨a, s, ⟨hs0, hsV⟩, rfl⟩
    exact ⟨a, a.2, s, s.2, hs0, hsV, rfl⟩

/-! ### The chart of the blowup scheme -/

/-- The map `A_{g_i} → K` that sends `a / g_i^n` to the fraction `a / g_i^n` of `K`, for `g_i ≠ 0`. -/
noncomputable def chartToField {A : Subalgebra k K} (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0) :
    Localization.Away (g i) →+* K :=
  IsLocalization.Away.lift (g i) (g := algebraMap A K) (isUnit_iff_ne_zero.2 hi)

theorem chartToField_algebraMap {A : Subalgebra k K} (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0)
    (a : A) : chartToField g hi (algebraMap A _ a) = a :=
  IsLocalization.Away.lift_eq _ _ a

theorem chartToField_invSelf {A : Subalgebra k K} (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0) :
    chartToField g hi (IsLocalization.Away.invSelf (g i)) = (g i : K)⁻¹ := by
  have h := congrArg (chartToField g hi) (IsLocalization.Away.mul_invSelf (S := Localization.Away (g i)) (g i))
  rw [map_mul, chartToField_algebraMap, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem chartToField_injective {A : Subalgebra k K} (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0) :
    Function.Injective (chartToField g hi) :=
  (IsLocalization.lift_injective_iff _).2 fun x y =>
    ⟨fun h => (chartToField_algebraMap g hi x).symm.trans
      ((congrArg _ h).trans (chartToField_algebraMap g hi y)), fun h => by rw [Subtype.ext h]⟩

/-- For `a` in the ideal `J = (g_1, ..., g_m)` of `A`, the fraction `a / g_i` is in the chart `A[g_1/g_i, ..., g_m/g_i]`. -/
theorem div_mem_blowupChart_of_mem_span {A : Subalgebra k K} (g : ι → A) (i : ι) {a : A}
    (ha : a ∈ Ideal.span (Set.range g)) : (a : K) / g i ∈ blowupChart A g i := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact div_mem_blowupChart A g i j
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
    exact mul_mem (le_blowupChart A g i c.2) hx

/-- **The affine charts of the blowup scheme.** Let `J = (g_1, ..., g_m)` be an ideal of `A ⊆ K`, and let `g_i ≠ 0`. The map `A_{g_i} → K` sends the chart `A[J/g_i]` of the blowup scheme (`Singularity.idealChart`) onto the subring `A[g_1/g_i, ..., g_m/g_i]` of `K`. -/
theorem map_idealChart_eq_blowupChart {A : Subalgebra k K} (g : ι → A) {i : ι}
    (hi : (g i : K) ≠ 0) :
    (idealChart (Ideal.span (Set.range g)) (g i)).toSubring.map (chartToField g hi) =
      (blowupChart A g i).toSubring := by
  apply le_antisymm
  · rw [Subring.map_le_iff_le_comap]
    let T : Subalgebra A (Localization.Away (g i)) :=
      { (blowupChart A g i).toSubring.comap (chartToField g hi) with
        algebraMap_mem' := fun a => by
          show chartToField g hi (algebraMap A _ a) ∈ blowupChart A g i
          rw [chartToField_algebraMap]
          exact le_blowupChart A g i a.2 }
    have hT : idealChart (Ideal.span (Set.range g)) (g i) ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, rfl⟩
      show chartToField g hi (algebraMap A _ a * IsLocalization.Away.invSelf (g i)) ∈
        blowupChart A g i
      rw [map_mul, chartToField_algebraMap, chartToField_invSelf, ← div_eq_mul_inv]
      exact div_mem_blowupChart_of_mem_span g i ha
    exact fun x hx => hT hx
  · let U : Subalgebra k K :=
      { (idealChart (Ideal.span (Set.range g)) (g i)).toSubring.map (chartToField g hi) with
        algebraMap_mem' := fun r => Subring.mem_map.2
          ⟨algebraMap A _ (algebraMap k A r), Subalgebra.algebraMap_mem _ _,
            chartToField_algebraMap g hi _⟩ }
    have hU : blowupChart A g i ≤ U := by
      refine sup_le (fun a ha => Subring.mem_map.2
        ⟨algebraMap A _ ⟨a, ha⟩, Subalgebra.algebraMap_mem _ _, chartToField_algebraMap g hi _⟩)
        (Algebra.adjoin_le ?_)
      rintro _ ⟨j, rfl⟩
      refine Subring.mem_map.2 ⟨_, div_mem_idealChart (Ideal.subset_span ⟨j, rfl⟩), ?_⟩
      rw [map_mul, chartToField_algebraMap, chartToField_invSelf, ← div_eq_mul_inv]
    exact fun z hz => hU hz

/-- The ring isomorphism from the chart `A[J/g_i]` of the blowup scheme to the subring `A[g_1/g_i, ..., g_m/g_i]` of `K`, for `g_i ≠ 0`. -/
noncomputable def idealChartEquiv {A : Subalgebra k K} (g : ι → A) {i : ι}
    (hi : (g i : K) ≠ 0) :
    idealChart (Ideal.span (Set.range g)) (g i) ≃+* blowupChart A g i :=
  (Subring.equivMapOfInjective _ _ (chartToField_injective g hi)).trans
    (RingEquiv.subringCongr (map_idealChart_eq_blowupChart g hi))

theorem coe_idealChartEquiv {A : Subalgebra k K} (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0)
    (x : idealChart (Ideal.span (Set.range g)) (g i)) :
    (idealChartEquiv g hi x : K) = chartToField g hi x :=
  rfl

/-- **Proposition 4.2.4(b) on the chart of the blowup scheme.** Let `A ⊆ V`, and let `g_i ≠ 0`. The chart `A[J/g_i]` of the blowup scheme maps into `V` under `A_{g_i} → K` if and only if `v(g_i) = min_j v(g_j)`. -/
theorem chartToField_mem_iff {V : ValuationSubring K} {A : Subalgebra k K}
    (hA : ∀ a ∈ A, a ∈ V) (g : ι → A) {i : ι} (hi : (g i : K) ≠ 0) :
    (∀ x ∈ idealChart (Ideal.span (Set.range g)) (g i), chartToField g hi x ∈ V) ↔
      ∀ j, V.valuation (g j : K) ≤ V.valuation (g i : K) := by
  rw [← blowupChart_le_iff hA g hi]
  constructor
  · intro h z hz
    have hz' : z ∈ (blowupChart A g i).toSubring := hz
    rw [← map_idealChart_eq_blowupChart g hi] at hz'
    obtain ⟨x, hx, rfl⟩ := Subring.mem_map.1 hz'
    exact h x hx
  · intro h x hx
    have hx' : chartToField g hi x ∈ (blowupChart A g i).toSubring := by
      rw [← map_idealChart_eq_blowupChart g hi]
      exact Subring.mem_map.2 ⟨x, hx, rfl⟩
    exact h _ hx'

end Chart

end Singularity.Monomialization
