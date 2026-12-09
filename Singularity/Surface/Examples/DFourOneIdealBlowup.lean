/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.ChartCover
import Singularity.Surface.Blowup.InvertibleDivide
import Singularity.Surface.Blowup.ProductIso
import Singularity.Surface.Examples.DFourOneIdeal

/-!
# The blowup along `𝔪 J` is the blowup of `Bl_𝔪 X` along `I_Q`

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `A` be a Noetherian ring with elements `x, y, z` such that `f = z^2 + x^3 + y^3 = 0`, let
`X = Spec A`, `𝔪 = (x, y, z)` and `J = (z^2) + z 𝔪^2 + 𝔪^4`, and let `p : X_1 ⟶ X` be the blowup
along `𝔪`. Step 8 of Example 2.5.1 computes `J 𝒪_{X_1}` on the three charts of `X_1`
(`Singularity.DFourOneIdeal.idealJ_chart`). This file glues the three computations. There is an
ideal sheaf `I_Q` on `X_1` with `J 𝒪_{X_1} = (𝔪 𝒪_{X_1})^3 I_Q`. On chart 1 it is
`(x, z_1, 1 + y_1^3)`, on chart 2 it is `(y, z_2, 1 + x_2^3)` and on chart 3 it is the unit ideal.
Over a field of characteristic 2 that contains a primitive cube root of unity, it is the ideal of
the three points `q_0, q_1, q_2`. With the blowup of a product of ideals [Stacks, Tag 080A]
(`Singularity.IsBlowup.exists_iso_comp_of_comap_eq`), the blowup `W` of `X` along `𝔪 J` is the
blowup of `X_1` along `I_Q`, which is the first claim of the proof of Proposition 2.5.2.

## Main results

* `Singularity.DFourOneIdeal.comap_idealJ_eq`: `J 𝒪_{X_1} = (𝔪 𝒪_{X_1})^3 I_Q`.
* `Singularity.DFourOneIdeal.comap_idealQ_chartX`, `comap_idealQ_chartY` and
  `comap_idealQ_chartZ`: the ideal sheaf `I_Q` on the three charts.
* `Singularity.DFourOneIdeal.exists_iso_blowup_mul_idealJ`: `Bl_{𝔪 J} X ≅ Bl_{I_Q} X_1` over `X`.
* `Singularity.DFourOneIdeal.exists_isBlowup_idealQ`: the blowup `q` of `X_1` along `I_Q` exists,
  and `q ≫ p` is the blowup of `X` along `𝔪 J`.

## What is not proved

The other claims of Proposition 2.5.2 are open. That `W` is regular needs Serre's theorem that a
localization of a regular ring is regular. That `ρ⁻¹(0)` is a divisor with simple normal
crossings and dual graph `D_4`, and that `𝔪 𝒪_W` is the ideal of `2 Ẽ + F_0 + F_1 + F_2`, need
Weil divisors of the components of a scheme and the dual graph of an exceptional divisor.

## References

* [Sta] The Stacks project authors, *The Stacks project*, Tag 080A.
-/

open AlgebraicGeometry CategoryTheory Singularity.Algebra Ideal

universe u

namespace Singularity.DFourOneIdeal

/-! ### The ideals under a ring map and on the three charts -/

section Rings

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The image of `𝔪 = (x, y, z)` under a ring map `φ` is `(φ x, φ y, φ z)`. -/
theorem map_maxIdeal (φ : R →+* S) (x y z : R) :
    (maxIdeal x y z).map φ = maxIdeal (φ x) (φ y) (φ z) := by
  simp only [maxIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]

/-- The image of `J` under a ring map `φ` is the ideal `J` of `(φ x, φ y, φ z)`. -/
theorem map_idealJ (φ : R →+* S) (x y z : R) :
    (idealJ x y z).map φ = idealJ (φ x) (φ y) (φ z) := by
  simp only [idealJ, Ideal.map_sup, Ideal.map_mul, Ideal.map_pow, map_maxIdeal, Ideal.map_span,
    Set.image_singleton, map_pow]

/-- The ideal `𝔪 = (x, y, z)` does not depend on the order of `x`, `y` and `z`. -/
theorem maxIdeal_rotate (x y z : R) : maxIdeal x y z = maxIdeal z x y := by
  simp only [maxIdeal]
  congr 1
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **Chart 1.** Let `t` be a non-zero-divisor with `(t z_1)^2 + t^3 + (t y_1)^3 = 0`. Then
`(t, t y_1, t z_1) = (t)` and `J = (t)^3 (t, z_1, 1 + y_1^3)`. -/
theorem chartX {t y₁ z₁ : S} (ht : t ∈ nonZeroDivisors S)
    (hf : (t * z₁) ^ 2 + t ^ 3 + (t * y₁) ^ 3 = 0) :
    maxIdeal t (t * y₁) (t * z₁) = span {t} ∧
      idealJ t (t * y₁) (t * z₁) = span {t} ^ 3 * span {t, z₁, 1 + y₁ ^ 3} := by
  have hg : z₁ ^ 2 + t * (1 + y₁ ^ 3) = 0 :=
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem ht 2)).1 (by linear_combination hf)
  exact ⟨maxIdeal_chart, by rw [idealJ_chart hg, maxIdeal_chart]⟩

/-- **Chart 2.** Let `t` be a non-zero-divisor with `(t z_2)^2 + (t x_2)^3 + t^3 = 0`. Then
`(t x_2, t, t z_2) = (t)` and `J = (t)^3 (t, z_2, 1 + x_2^3)`. -/
theorem chartY {t x₂ z₂ : S} (ht : t ∈ nonZeroDivisors S)
    (hf : (t * z₂) ^ 2 + (t * x₂) ^ 3 + t ^ 3 = 0) :
    maxIdeal (t * x₂) t (t * z₂) = span {t} ∧
      idealJ (t * x₂) t (t * z₂) = span {t} ^ 3 * span {t, z₂, 1 + x₂ ^ 3} := by
  rw [maxIdeal_swap, idealJ_swap]
  exact chartX ht (by linear_combination hf)

/-- **Chart 3.** Let `t` be a non-zero-divisor with `t^2 + (t x_3)^3 + (t y_3)^3 = 0`. Then
`(t x_3, t y_3, t) = (t)` and `J` is the unit ideal, which is `(t)^3` times the unit ideal. -/
theorem chartZ {t x₃ y₃ : S} (ht : t ∈ nonZeroDivisors S)
    (hf : t ^ 2 + (t * x₃) ^ 3 + (t * y₃) ^ 3 = 0) :
    maxIdeal (t * x₃) (t * y₃) t = span {t} ∧
      idealJ (t * x₃) (t * y₃) t = span {t} ^ 3 * ⊤ := by
  have hg : 1 + t * (x₃ ^ 3 + y₃ ^ 3) = 0 :=
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem ht 2)).1 (by linear_combination hf)
  have hu : IsUnit t := IsUnit.of_mul_eq_one (-(x₃ ^ 3 + y₃ ^ 3)) (by linear_combination -hg)
  exact ⟨by rw [maxIdeal_rotate, maxIdeal_chart], by
    rw [idealJ_chart_three hg, span_singleton_eq_top.2 hu, top_pow, top_mul]⟩

end Rings

/-! ### The ideal sheaf `I_Q` on the blowup along `𝔪` -/

section Blowup

variable {A : Type u} [CommRing A] {x y z : A}

theorem mem_maxIdeal_x : x ∈ maxIdeal x y z := subset_span (by simp)

theorem mem_maxIdeal_y : y ∈ maxIdeal x y z := subset_span (by simp)

theorem mem_maxIdeal_z : z ∈ maxIdeal x y z := subset_span (by simp)

/-- Each point of the blowup along `𝔪` lies on the chart of `x`, of `y` or of `z`. -/
theorem mem_chartOpen (P : blowupScheme (maxIdeal x y z)) :
    P ∈ blowupSchemeChartOpen (mem_maxIdeal_x (y := y) (z := z)) ∨
      P ∈ blowupSchemeChartOpen (mem_maxIdeal_y (x := x) (z := z)) ∨
        P ∈ blowupSchemeChartOpen (mem_maxIdeal_z (x := x) (y := y)) := by
  have hspan : span (Set.range ![x, y, z]) = maxIdeal x y z := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    rfl
  obtain ⟨i, hi, hP⟩ := exists_mem_blowupSchemeChartOpen ![x, y, z] hspan P
  fin_cases i
  · exact Or.inl hP
  · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr hP)

/-- The pullback of the ideal sheaf of `K` to the blowup along `I`, restricted to the chart of
`a ∈ I`, is the ideal sheaf of `K A[I/a]`. -/
theorem comap_comap_blowupSchemeChartι (I K : Ideal A) {a : A} (ha : a ∈ I) :
    ((specIdealSheaf K).comap (blowupSchemeToSpec I)).comap (blowupSchemeChartι ha) =
      specIdealSheaf (K.map (algebraMap A (idealChart I a))) := by
  rw [← Scheme.IdealSheafData.comap_comp, blowupSchemeChartι_toSpec, comap_specIdealSheaf]

/-- The ideal `I_Q = (x, z_1, 1 + y_1^3)` on the chart of `x`. -/
noncomputable def chartXIdeal (x y z : A) : Ideal (idealChart (maxIdeal x y z) x) :=
  span {algebraMap A _ x, idealChartDiv mem_maxIdeal_z x, 1 + idealChartDiv mem_maxIdeal_y x ^ 3}

/-- The ideal `I_Q = (y, z_2, 1 + x_2^3)` on the chart of `y`. -/
noncomputable def chartYIdeal (x y z : A) : Ideal (idealChart (maxIdeal x y z) y) :=
  span {algebraMap A _ y, idealChartDiv mem_maxIdeal_z y, 1 + idealChartDiv mem_maxIdeal_x y ^ 3}

variable (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
include hf

theorem map_idealJ_chartX :
    (idealJ x y z).map (algebraMap A (idealChart (maxIdeal x y z) x)) =
      span {algebraMap A _ x} ^ 3 * chartXIdeal x y z := by
  have h := congrArg (algebraMap A (idealChart (maxIdeal x y z) x)) hf
  rw [map_idealJ, algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_z (x := x) (y := y))]
  simp only [map_add, map_pow, map_zero] at h
  rw [algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_z (x := x) (y := y))] at h
  rw [chartXIdeal]
  exact (chartX (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) x) h).2

theorem map_idealJ_chartY :
    (idealJ x y z).map (algebraMap A (idealChart (maxIdeal x y z) y)) =
      span {algebraMap A _ y} ^ 3 * chartYIdeal x y z := by
  have h := congrArg (algebraMap A (idealChart (maxIdeal x y z) y)) hf
  rw [map_idealJ, algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_z (x := x) (y := y))]
  simp only [map_add, map_pow, map_zero] at h
  rw [algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_z (x := x) (y := y))] at h
  rw [chartYIdeal]
  exact (chartY (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) y)
    (by linear_combination h)).2

theorem map_idealJ_chartZ :
    (idealJ x y z).map (algebraMap A (idealChart (maxIdeal x y z) z)) =
      span {algebraMap A _ z} ^ 3 * ⊤ := by
  have h := congrArg (algebraMap A (idealChart (maxIdeal x y z) z)) hf
  rw [map_idealJ, algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z))]
  simp only [map_add, map_pow, map_zero] at h
  rw [algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_x (y := y) (z := z)),
    algebraMap_eq_mul_idealChartDiv (mem_maxIdeal_y (x := x) (z := z))] at h
  exact (chartZ (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) z)
    (by linear_combination h)).2

omit hf in
/-- On the chart of `a ∈ 𝔪`, the pullback of `𝔪` is the ideal sheaf of `(a)`. -/
theorem comap_maxIdeal_chart {a : A} (ha : a ∈ maxIdeal x y z) :
    ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _)).comap
        (blowupSchemeChartι ha) =
      specIdealSheaf (span {algebraMap A (idealChart (maxIdeal x y z) a) a}) := by
  rw [comap_comap_blowupSchemeChartι, map_idealChart_eq_span ha]

omit hf in
/-- On the chart of `a ∈ 𝔪` where `J A[𝔪/a] = (a)^3 Q`, the pullback of `J` is `(𝔪 𝒪)^3` times
the ideal sheaf of `Q`. -/
theorem comap_idealJ_chart {a : A} (ha : a ∈ maxIdeal x y z)
    {Q : Ideal (idealChart (maxIdeal x y z) a)}
    (hQ : (idealJ x y z).map (algebraMap A _) = span {algebraMap A _ a} ^ 3 * Q) :
    ((specIdealSheaf (idealJ x y z)).comap (blowupSchemeToSpec _)).comap
        (blowupSchemeChartι ha) =
      ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _)).comap
          (blowupSchemeChartι ha) ^ 3 * specIdealSheaf Q := by
  rw [comap_comap_blowupSchemeChartι, hQ, comap_maxIdeal_chart, specIdealSheaf_mul,
    specIdealSheaf_pow]

variable [IsNoetherianRing A]

omit hf in
/-- The blowup of `Spec A` along `𝔪` is a Noetherian scheme. -/
theorem isNoetherian_blowupScheme : IsNoetherian (blowupScheme (maxIdeal x y z)) :=
  { toIsLocallyNoetherian := isLocallyNoetherian_blowupScheme _
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (blowupSchemeToSpec _) }

/-- **Step 8 of Example 2.5.1, on the scheme `X_1`.** There is an ideal sheaf `I_Q` on `X_1` with
`J 𝒪_{X_1} = (𝔪 𝒪_{X_1})^3 I_Q`. -/
theorem exists_comap_idealJ_eq :
    ∃ Q : (blowupScheme (maxIdeal x y z)).IdealSheafData,
      (specIdealSheaf (idealJ x y z)).comap (blowupSchemeToSpec _) =
        ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _)) ^ 3 * Q := by
  have := isNoetherian_blowupScheme (x := x) (y := y) (z := z)
  refine exists_eq_pow_mul_of_charts (fun P => ?_) (fun P => ?_)
  · obtain ⟨a, ha, h⟩ := isInvertibleInverseImage_blowupSchemeToSpec (maxIdeal x y z) P
    exact ⟨a, ha, by rw [stalkIdeal_comap, pullbackIdealAt, h]⟩
  · rcases mem_chartOpen P with hP | hP | hP
    · obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem _ hP
      exact ⟨_, inferInstance, _, inferInstance, _, ⟨P, rfl⟩,
        comap_idealJ_chart _ (map_idealJ_chartX hf)⟩
    · obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem _ hP
      exact ⟨_, inferInstance, _, inferInstance, _, ⟨P, rfl⟩,
        comap_idealJ_chart _ (map_idealJ_chartY hf)⟩
    · obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem _ hP
      exact ⟨_, inferInstance, _, inferInstance, _, ⟨P, rfl⟩,
        comap_idealJ_chart _ (map_idealJ_chartZ hf)⟩

/-- The ideal sheaf `I_Q` on `X_1 = Bl_𝔪 X` of Example 2.5.1, with
`J 𝒪_{X_1} = (𝔪 𝒪_{X_1})^3 I_Q`. -/
noncomputable def idealQ : (blowupScheme (maxIdeal x y z)).IdealSheafData :=
  (exists_comap_idealJ_eq hf).choose

/-- **Step 8 of Example 2.5.1.** `J 𝒪_{X_1} = (𝔪 𝒪_{X_1})^3 I_Q`. -/
theorem comap_idealJ_eq :
    (specIdealSheaf (idealJ x y z)).comap (blowupSchemeToSpec _) =
      ((specIdealSheaf (maxIdeal x y z)).comap (blowupSchemeToSpec _)) ^ 3 * idealQ hf :=
  (exists_comap_idealJ_eq hf).choose_spec

/-- On the chart of `x`, `I_Q` is the ideal sheaf of `(x, z_1, 1 + y_1^3)`. -/
theorem comap_idealQ_chartX :
    (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_x) =
      specIdealSheaf (chartXIdeal x y z) := by
  refine comap_eq_specIdealSheaf_of_eq_pow_mul (comap_idealJ_eq hf)
    (blowupSchemeChartι mem_maxIdeal_x)
    (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) x) (comap_maxIdeal_chart _) ?_
  rw [comap_comap_blowupSchemeChartι, map_idealJ_chartX hf]

/-- On the chart of `y`, `I_Q` is the ideal sheaf of `(y, z_2, 1 + x_2^3)`. -/
theorem comap_idealQ_chartY :
    (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_y) =
      specIdealSheaf (chartYIdeal x y z) := by
  refine comap_eq_specIdealSheaf_of_eq_pow_mul (comap_idealJ_eq hf)
    (blowupSchemeChartι mem_maxIdeal_y)
    (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) y) (comap_maxIdeal_chart _) ?_
  rw [comap_comap_blowupSchemeChartι, map_idealJ_chartY hf]

/-- On the chart of `z`, `I_Q` is the unit ideal sheaf. -/
theorem comap_idealQ_chartZ :
    (idealQ hf).comap (blowupSchemeChartι mem_maxIdeal_z) =
      specIdealSheaf ⊤ := by
  refine comap_eq_specIdealSheaf_of_eq_pow_mul (comap_idealJ_eq hf)
    (blowupSchemeChartι mem_maxIdeal_z)
    (algebraMap_mem_nonZeroDivisors_idealChart (maxIdeal x y z) z) (comap_maxIdeal_chart _) ?_
  rw [comap_comap_blowupSchemeChartι, map_idealJ_chartZ hf]

/-- **Proposition 2.5.2, `Bl_{𝔪 J} X = Bl_{I_Q} X_1`.** Let `w : W ⟶ X` be the blowup along `𝔪 J`
and `q : Z ⟶ X_1` the blowup along `I_Q`. Then there is an isomorphism `e : W ≅ Z` with
`e.hom ≫ q ≫ p = w`, where `p : X_1 ⟶ X` is the blowup along `𝔪`. -/
theorem exists_iso_blowup_mul_idealJ {W Z : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
    {q : Z ⟶ blowupScheme (maxIdeal x y z)}
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (hq : IsBlowup q (idealQ hf)) :
    ∃ e : W ≅ Z, e.hom ≫ q ≫ blowupSchemeToSpec _ = w :=
  IsBlowup.exists_iso_comp_of_comap_eq (by rwa [specIdealSheaf_mul] at hw)
    (isBlowup_blowupSchemeToSpec _) (comap_idealJ_eq hf) hq

/-- **The blowup of `X_1` along `I_Q` exists**, and its composite with `p : X_1 ⟶ X` is the
blowup of `X` along `𝔪 J`. -/
theorem exists_isBlowup_idealQ :
    ∃ (Z : Scheme.{u}) (q : Z ⟶ blowupScheme (maxIdeal x y z)), IsBlowup q (idealQ hf) ∧
      IsBlowup (q ≫ blowupSchemeToSpec _) (specIdealSheaf (maxIdeal x y z * idealJ x y z)) := by
  have := isLocallyNoetherian_blowupScheme (maxIdeal x y z)
  obtain ⟨Z, q, hq⟩ := exists_isBlowup (idealQ hf)
  refine ⟨Z, q, hq, ?_⟩
  rw [specIdealSheaf_mul]
  exact (isBlowup_blowupSchemeToSpec _).isBlowup_comp_of_comap_eq (comap_idealJ_eq hf) hq

end Blowup

end Singularity.DFourOneIdeal
