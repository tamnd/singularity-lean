/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Translation
import Singularity.Charts.Examples.CorankOne

/-!
# The radius of the translation at the corank one point

Example 20.1.10(2) and (3) of Volume 10 of the handbook, part of Step 1 of the worked example 20.4.6. Let `x = t` and let `y ∈ Ω` be transcendental over `k(x)`, and let `L = k(x, y)`. The coordinate translation `α` of `L` along `y` for the chart `(k[x, y]_{(x, y)}; x; y; )` has the same radius as the translation `g(Y) ↦ g(Y + T)` of `k(x)(Y)` of Example 18.3.9, for the absolute value `g ↦ |g(y)|` (`radius_eq_translation_radius`). For the corank one point `y = ∑_m t^{q_m}` of Example 18.3.9 this radius is `|x|` (`radius_eq_absVal_x`), and `α` is tight at no radius (`not_isTightAt`).

## The proof

The map `g ↦ g(y)` is an isomorphism of `k(x)(Y)` onto `L`: it is injective since `k(x)(Y)` is a field, it lands in `L` since `k(x)` goes to series in `x`, and its image is a subfield that contains `k`, `x` and `y`. Both `α ∘ ev` and `ev ∘ θ` are ring maps out of `k(x)(Y)` that fix `k`, fix `x` and send `Y` to `y + T`, so they are equal, and the isomorphism carries one Hasse-Schmidt map to the other (`HasseSchmidtMap.radius_eq_of_ringEquiv`). The radius `|x|` of `θ` is `CorankOne.translation_radius`. By Lemma 20.1.9(a), `α` could be tight only at `|x|`, and there `|coeff_e α(f)| |x|^e < |f|` for `f ≠ 0` and `e ≥ 1` (`RatFuncTranslation.translation_lt`).

## Main results

* `CorankOnePoint.evL`, `CorankOnePoint.ev_surjective`: the map `g ↦ g(y)` maps `k(x)(Y)` onto `k(x, y)`.
* `CorankOnePoint.comp_evL`: `α(g(y)) = g(y + T)`.
* `CorankOnePoint.radius_eq_translation_radius`: the radius of `α` is that of the translation of `k(x)(Y)`.
* `CorankOnePoint.radius_eq_absVal_x`: Example 20.1.10(2), `r(α) = |x|` at the corank one point.
* `CorankOnePoint.not_isTightAt`: Example 20.1.10(3), `α` is tight at no radius.
-/

open Polynomial HahnSeries
open scoped NNReal

universe u

namespace Singularity.Charts.CorankOnePoint

open CorankOne RatFuncTranslation

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {y : HahnSeries ℝ κ} (hy : ∀ P : (RatFunc k)[X], P ≠ 0 → eval₂ (embed κ) y P ≠ 0)

/-- The embedding of `k(x)` in `Ω` lands in `k(x, y)`. -/
theorem embed_mem (a : RatFunc k) :
    embed κ a ∈ IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} := by
  have h (p : k[X]) : embed κ (algebraMap k[X] (RatFunc k) p) ∈
      IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} := by
    rw [embed_algebraMap, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ (p.coeff i))
      (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) _)
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) a
  rw [map_div₀]
  exact div_mem (h p) (h q)

/-- The map `g ↦ g(y)` sends `k(x)(Y)` into `k(x, y)`. -/
theorem ev_mem (g : RatFunc (RatFunc k)) :
    ev (embed κ) y hy g ∈ IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} := by
  have h (P : (RatFunc k)[X]) : ev (embed κ) y hy (algebraMap _ (RatFunc (RatFunc k)) P) ∈
      IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} := by
    rw [ev_algebraMap, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (embed_mem _) (pow_mem
      (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) _)
  obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := (RatFunc k)[X]) g
  rw [map_div₀]
  exact div_mem (h P) (h Q)

/-- The map `g ↦ g(y)` sends the constant `c ∈ k` of `k(x)(Y)` to `c`. -/
theorem ev_algebraMap_C_C (c : k) :
    ev (embed κ) y hy (algebraMap _ _ (C (algebraMap k[X] (RatFunc k) (C c)))) =
      algebraMap k (HahnSeries ℝ κ) c := by
  rw [ev_algebraMap, eval₂_C, embed_algebraMap, eval₂_C]
  rfl

/-- The map `g ↦ g(y)` as a ring map of `k(x)(Y)` onto `k(x, y)`. -/
noncomputable def evL :
    RatFunc (RatFunc k) →+* IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} :=
  (ev (embed κ) y hy).codRestrict _ (ev_mem hy)

/-- The map `g ↦ g(y)` maps `k(x)(Y)` onto `k(x, y)`: its image is a subfield that contains `k`, `x` and `y`. -/
theorem ev_surjective : Function.Surjective (evL hy) := by
  let T : IntermediateField k (HahnSeries ℝ κ) := (ev (embed κ) y hy).fieldRange.toIntermediateField
    fun c => RingHom.mem_fieldRange.2 ⟨_, ev_algebraMap_C_C hy c⟩
  have hle : IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} ≤ T := by
    rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨RingHom.mem_fieldRange.2 ⟨algebraMap _ _ (C (algebraMap k[X] (RatFunc k) X)), ?_⟩,
      RingHom.mem_fieldRange.2 ⟨algebraMap _ _ X, by rw [ev_algebraMap, eval₂_X]⟩⟩
    rw [ev_algebraMap, eval₂_C, embed_algebraMap, eval₂_X]
  intro f
  obtain ⟨g, hg⟩ := RingHom.mem_fieldRange.1 (hle f.2)
  exact ⟨g, Subtype.ext hg⟩

/-- The coordinate translation `α` of `k(x, y)` along `y`, for the chart `(k[x, y]_{(x, y)}; x; y; )`, corresponds to the translation `g(Y) ↦ g(Y + T)` of `k(x)(Y)`: `α(g(y)) = g(y + T)`. Both sides are ring maps of `k(x)(Y)` that fix `k`, fix `x` and send `Y` to `y + T`. -/
theorem comp_evL {α : IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} →ₐ[k]
      PowerSeries (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y})}
    (hα : IsCoordinateTranslation _ (chart k y) (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    α.toRingHom.comp (evL hy) = (PowerSeries.map (evL hy)).comp translate := by
  have hxL : single (1 : ℝ) (1 : κ) ∈ IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hyL : y ∈ IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y} :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hcst (c : k) :
      evL hy (algebraMap _ _ (Polynomial.C (algebraMap k[X] (RatFunc k) (Polynomial.C c)))) =
        algebraMap k _ c :=
    Subtype.ext (ev_algebraMap_C_C hy c)
  have hx : evL hy (algebraMap _ _ (Polynomial.C (algebraMap k[X] (RatFunc k) X))) =
      ofAmbient _ (single (1 : ℝ) (1 : κ)) := by
    rw [ofAmbient_of_mem hxL]
    refine Subtype.ext ?_
    change ev (embed κ) y hy _ = _
    rw [ev_algebraMap, eval₂_C, embed_algebraMap, eval₂_X]
  have hY : evL hy (algebraMap _ _ (X : (RatFunc k)[X])) = ofAmbient _ y := by
    rw [ofAmbient_of_mem hyL]
    refine Subtype.ext ?_
    change ev (embed κ) y hy _ = _
    rw [ev_algebraMap, eval₂_X]
  have hself : α (ofAmbient _ y) =
      PowerSeries.C (ofAmbient _ y) + PowerSeries.C (ofAmbient _ 1) * PowerSeries.X :=
    hα.map_self
  have h1 : ofAmbient (IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y}) (1 : HahnSeries ℝ κ) =
      1 :=
    ofAmbient_of_mem (one_mem _)
  rw [h1, map_one PowerSeries.C, one_mul] at hself
  have hK : (α.toRingHom.comp (evL hy)).comp ((algebraMap (RatFunc k)[X] _).comp Polynomial.C) =
      (PowerSeries.C.comp (evL hy)).comp ((algebraMap (RatFunc k)[X] _).comp Polynomial.C) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors k[X])
      (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · simp only [RingHom.comp_apply]
      rw [hcst]
      exact (α.commutes c).trans PowerSeries.algebraMap_apply
    · simp only [RingHom.comp_apply]
      rw [hx]
      exact hα.map_other (Sum.inl (0 : Fin 1)) Sum.inl_ne_inr
  refine IsLocalization.ringHom_ext (nonZeroDivisors (RatFunc k)[X])
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · have := RingHom.congr_fun hK a
    simp only [RingHom.comp_apply] at this ⊢
    rw [this, translate_algebraMap_C, PowerSeries.map_C]
  · simp only [RingHom.comp_apply]
    rw [translate_algebraMap_X, map_add, PowerSeries.map_C, PowerSeries.map_X, hY]
    exact hself

/-- The radius of the coordinate translation `α` of `L = k(x, y)` along `y`, for the chart `(k[x, y]_{(x, y)}; x; y; )`, is the radius of the translation `g(Y) ↦ g(Y + T)` of `k(x)(Y)` for the absolute value `g ↦ |g(y)|`. -/
theorem radius_eq_translation_radius {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : L = IntermediateField.adjoin k {single (1 : ℝ) (1 : κ), y})
    {α : L →ₐ[k] PowerSeries L}
    (hα : IsCoordinateTranslation L (chart k y) (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    hα.radius = translation.radius (absVal.comap (ev (embed κ) y hy)) := by
  subst hL
  refine HasseSchmidtMap.radius_eq_of_ringEquiv
    (RingEquiv.ofBijective (evL hy) ⟨(evL hy).injective, ev_surjective hy⟩) (fun _ => rfl)
    fun m g => ?_
  rw [HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply]
  exact (congrArg (PowerSeries.coeff m) (RingHom.congr_fun (comp_evL hy hα) g)).trans
    (PowerSeries.coeff_map (evL hy) m (translate g))

/-- **Example 20.1.10(2).** At the corank one point `y = ∑_m t^{q_m}` of Example 18.3.9, with `κ` algebraically closed and no `ℓ_m` zero in `k`, the coordinate translation `α` of `L = k(x, y)` along `y` for the chart `(k[x, y]_{(x, y)}; x; y; )` has radius `r(α) = |x|`. -/
theorem radius_eq_absVal_x [IsAlgClosed κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
    (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0)
    {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : L = IntermediateField.adjoin k
      {single (1 : ℝ) (1 : κ), tail κ (expo_strictMono hℓ hprime) 0})
    {α : L →ₐ[k] PowerSeries L}
    (hα : IsCoordinateTranslation L (chart k (tail κ (expo_strictMono hℓ hprime) 0))
      (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    hα.radius = absVal (single (1 : ℝ) (1 : κ)) :=
  (radius_eq_translation_radius (fun _ hP => eval₂_ne_zero hℓ hprime hP) hL hα).trans
    (translation_radius hℓ hprime hchar)

/-- **Example 20.1.10(3).** At the corank one point, the coordinate translation `α` of `L = k(x, y)` along `y` is tight at no `ρ`. By Lemma 20.1.9(a) it could be tight only at `r(α) = |x|`, and there `|coeff_e α(f)| |x|^e < |f|` for `f ≠ 0` and `e ≥ 1` (Example 18.3.9(3), condition (F1)). -/
theorem not_isTightAt [IsAlgClosed κ] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
    (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0)
    {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : L = IntermediateField.adjoin k
      {single (1 : ℝ) (1 : κ), tail κ (expo_strictMono hℓ hprime) 0})
    {α : L →ₐ[k] PowerSeries L}
    (hα : IsCoordinateTranslation L (chart k (tail κ (expo_strictMono hℓ hprime) 0))
      (Sum.inr (Sum.inl (0 : Fin 1))) α) (ρ : ℝ≥0) : ¬ IsTightAt L α ρ := by
  subst hL
  intro ht
  have hρ := hα.radius_eq_of_isTightAt ht
  rw [radius_eq_absVal_x hℓ hprime hchar rfl hα, ENNReal.coe_inj] at hρ
  obtain ⟨-, f, hf, e, he, heq⟩ := ht
  have hy : ∀ P : (RatFunc k)[X], P ≠ 0 →
      eval₂ (embed κ) (tail κ (expo_strictMono hℓ hprime) 0) P ≠ 0 :=
    fun _ hP => eval₂_ne_zero hℓ hprime hP
  obtain ⟨g, rfl⟩ := ev_surjective hy f
  have hg : g ≠ 0 := by
    rintro rfl
    exact hf (map_zero _)
  have hlt := translation_lt hy (fun _ hP _ hβ => absVal_x_lt hℓ hprime hP hβ) hg he
  have hc : seriesCoeff _ α e (evL hy g : HahnSeries ℝ κ) =
      ev (embed κ) _ hy (translation.coeff e g) := by
    rw [seriesCoeff, ofAmbient_coe]
    change ((PowerSeries.coeff e (α.toRingHom (evL hy g)) : _) : HahnSeries ℝ κ) = _
    rw [show α.toRingHom (evL hy g) = _ from RingHom.congr_fun (comp_evL hy hα) g,
      RingHom.comp_apply, PowerSeries.coeff_map]
    rfl
  rw [hc, ← hρ] at heq
  exact hlt.ne heq

end Singularity.Charts.CorankOnePoint
