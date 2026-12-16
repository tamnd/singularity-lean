/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Valuation.Integral
import Singularity.Monomialization.Chart.RootFlat
import Singularity.Monomialization.Wild.HenselDatumOut

/-!
# Étale ascent of normality in one variable

Item 1 of the Lean plan for the descent datum of the inside case (item W9b of Statement M), used
in the proof of `IsInsideDescentDatum` (`Wild/ChartUpDownIn.lean`). Let `A ⊆ Ω` be an integrally
closed ring with `|a| ≤ 1` on `A` and field of fractions `L`, and let `θ` be a root of a monic `G`
over `A` with `|G'(θ)| = 1`. Then the local ring `R` at the centre of `A[θ]` is integrally closed.

The proof:
* The minimal polynomial `m` of `θ` over `A` divides `G`, since `A` is integrally closed. So
  `G'(θ) = m'(θ) n(θ)` with `|n(θ)| ≤ 1`, and `|m'(θ)| = 1`. In particular `m` is separable.
* An element `z` of `L(θ)` integral over `A` lies in the trace dual of `A[θ]`, which is
  `m'(θ)^{-1} A[θ]`. So `m'(θ) z ∈ A[θ]`.
* If `y ∈ L(θ)` is integral over `R`, then `s y` is integral over `A[θ]`, hence over `A`, for some
  `s ∈ A[θ]` with `|s| = 1`. So `y = m'(θ) s y / (m'(θ) s)` lies in `R`.

## Main results

* `absVal_le_one_of_eval_eq_zero`: a root of a monic polynomial with coefficients of absolute
  value at most `1` has absolute value at most `1`.
* `exists_monic_eval_mul_eq_zero_of_isIntegral_localRing`: an element integral over `R_T` has a
  multiple `s y`, `s ∈ T` with `|s| = 1`, that is a root of a monic polynomial over `T`.
* `isIntegrallyClosed_of_forall_div_mem`: a subalgebra of `Ω` is integrally closed when it
  contains every quotient of its elements that is integral over it.
* `mem_adjoin_simple_of_mem_algebraAdjoin_insert`: `A[θ] ⊆ L(θ)`.
* `absVal_aeval_derivative_minpoly_eq_one`: `|m'(θ)| = 1`.
* `aeval_derivative_minpoly_mul_mem_adjoin_insert`: `m'(θ) z ∈ A[θ]` for `z ∈ L(θ)` integral
  over `A`.
* `mem_localRing_adjoin_insert_of_isIntegral`: an element of `L(θ)` integral over `R` lies in `R`.
* `isIntegrallyClosed_localRing_adjoin_insert`: `R` is integrally closed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A root of a monic polynomial whose coefficients have absolute value at most `1` has absolute
value at most `1`, since the valuation ring of `Ω` is integrally closed. -/
theorem absVal_le_one_of_eval_eq_zero {G : (HahnSeries ℝ κ)[X]} (hGm : G.Monic)
    (hG : ∀ n, absVal (G.coeff n) ≤ 1) {θ : HahnSeries ℝ κ} (hGθ : G.eval θ = 0) :
    absVal θ ≤ 1 :=
  (Valuation.integer.integers (v := absVal (κ := κ))).isIntegral_iff_v_le_one.1
    (isIntegral_of_monic_of_coeff_mem_range hGm (fun n => ⟨⟨G.coeff n, hG n⟩, rfl⟩) hGθ)

/-- If `y` is integral over the local ring `R_T`, then `s y` is a root of a monic polynomial with
coefficients in `T` for some `s ∈ T` with `|s| = 1`: clear the denominators of the coefficients
of an equation of `y`. -/
theorem exists_monic_eval_mul_eq_zero_of_isIntegral_localRing
    {T : Subalgebra k (HahnSeries ℝ κ)} {y : HahnSeries ℝ κ} (hy : IsIntegral (localRing T) y) :
    ∃ s ∈ T, absVal s = 1 ∧ ∃ q : (HahnSeries ℝ κ)[X], q.Monic ∧ (∀ n, q.coeff n ∈ T) ∧
      q.eval (s * y) = 0 := by
  classical
  obtain ⟨p, hpm, hp⟩ := hy
  choose a ha t ht ht1 hpt using fun n => mem_localRing.1 (p.coeff n).2
  have ht0 : ∀ n, t n ≠ 0 := fun n h => by
    have := ht1 n
    rw [h, map_zero] at this
    exact zero_ne_one this
  set N := p.natDegree
  set s := ∏ n ∈ Finset.range N, t n with hs
  have hsT : s ∈ T := prod_mem fun n _ => ht n
  have hs1 : absVal s = 1 := by
    rw [hs, map_prod]
    exact Finset.prod_eq_one fun n _ => ht1 n
  set s' : localRing T := ⟨s, mem_localRing_of_mem hsT⟩
  refine ⟨s, hsT, hs1, (p.scaleRoots s').map (algebraMap (localRing T) (HahnSeries ℝ κ)),
    ((monic_scaleRoots_iff s').2 hpm).map _, fun n => ?_, ?_⟩
  · rw [coeff_map, coeff_scaleRoots, map_mul, map_pow]
    change ((p.coeff n : localRing T) : HahnSeries ℝ κ) * s ^ (N - n) ∈ T
    rcases lt_trichotomy n N with hn | rfl | hn
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.sub_pos_of_lt hn)
      have hsn : s = t n * ∏ j ∈ (Finset.range N).erase n, t j :=
        (Finset.mul_prod_erase _ _ (Finset.mem_range.2 hn)).symm
      have hc : a n / t n * s = a n * ∏ j ∈ (Finset.range N).erase n, t j := by
        rw [hsn, ← mul_assoc, div_mul_cancel₀ _ (ht0 n)]
      rw [hm, zero_add, pow_succ', ← mul_assoc, hpt n, hc]
      exact mul_mem (mul_mem (ha n) (prod_mem fun j _ => ht j)) (pow_mem hsT m)
    · rw [hpm.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt hn, ZeroMemClass.coe_zero, zero_mul]
      exact zero_mem _
  · rw [eval_map, show s * y = algebraMap (localRing T) (HahnSeries ℝ κ) s' * y from rfl,
      scaleRoots_eval₂_mul, hp, mul_zero]

/-- A subalgebra `R` of `Ω` is integrally closed when every quotient `a / b` of elements of `R`
that is integral over `R` lies in `R`. -/
theorem isIntegrallyClosed_of_forall_div_mem {R : Subalgebra k (HahnSeries ℝ κ)}
    (h : ∀ a ∈ R, ∀ b ∈ R, IsIntegral R (a / b) → a / b ∈ R) : IsIntegrallyClosed R := by
  set K := IntermediateField.adjoin k (R : Set (HahnSeries ℝ κ))
  have hRK : R ≤ K.toSubalgebra := fun x hx => IntermediateField.subset_adjoin k _ hx
  let : Algebra R K := (Subalgebra.inclusion hRK).toRingHom.toAlgebra
  have : IsScalarTower R K (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective R K).2 (Subalgebra.inclusion_injective hRK)
  have hdiv : ∀ z : K, ∃ a ∈ R, ∃ b ∈ R, (z : HahnSeries ℝ κ) = a / b := fun z => by
    obtain ⟨a, ha, b, hb, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_eq] at ha hb
    exact ⟨a, ha, b, hb, hz⟩
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨a, ha, b, hb, hz⟩ := hdiv z
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz
  refine (isIntegrallyClosed_iff K).2 fun {z} hz => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := hdiv z
  have hz' : IsIntegral R (z : HahnSeries ℝ κ) :=
    hz.map (IsScalarTower.toAlgHom R K (HahnSeries ℝ κ))
  rw [hab] at hz'
  exact ⟨⟨a / b, h a ha b hb hz'⟩, Subtype.ext hab.symm⟩

section Ascent

variable {L : IntermediateField k (HahnSeries ℝ κ)} {A : Subalgebra k (HahnSeries ℝ κ)}
  {G : (HahnSeries ℝ κ)[X]} {θ : HahnSeries ℝ κ}

/-- `A[θ] ⊆ L(θ)` when `A ⊆ L`. -/
theorem mem_adjoin_simple_of_mem_algebraAdjoin_insert (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L)
    {t : HahnSeries ℝ κ} (ht : t ∈ Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ)))) :
    t ∈ IntermediateField.adjoin L {θ} :=
  Algebra.adjoin_le (S := ((IntermediateField.adjoin L {θ}).restrictScalars k).toSubalgebra)
    (Set.insert_subset_iff.2 ⟨IntermediateField.mem_adjoin_simple_self L θ, fun a ha =>
      (IntermediateField.adjoin L {θ}).algebraMap_mem (⟨a, hAL ha⟩ : L)⟩) ht

/-- The derivative of the minimal polynomial: let `A` be integrally closed with `|a| ≤ 1` on `A`,
and `θ` a root of a monic `G` over `A` with `|G'(θ)| = 1`. Then the minimal polynomial `m` of `θ`
over `A` divides `G`, so `|m'(θ)| = 1`. -/
theorem absVal_aeval_derivative_minpoly_eq_one [IsIntegrallyClosed A]
    (hA : ∀ a ∈ A, absVal a ≤ 1) (hGm : G.Monic) (hG : ∀ n, G.coeff n ∈ A)
    (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1) :
    absVal (aeval θ (derivative (minpoly A θ))) = 1 := by
  have hθ1 : absVal θ ≤ 1 := absVal_le_one_of_eval_eq_zero hGm (fun n => hA _ (hG n)) hGθ
  have hθ : IsIntegral A θ :=
    isIntegral_of_monic_of_coeff_mem_range hGm (fun n => ⟨⟨_, hG n⟩, rfl⟩) hGθ
  obtain ⟨GA, hGA⟩ := (lifts_iff_coeff_lifts (f := algebraMap A (HahnSeries ℝ κ)) G).2
    fun n => ⟨⟨_, hG n⟩, rfl⟩
  have hGA0 : aeval θ GA = 0 := by
    rw [aeval_def, ← eval_map, ← coe_mapRingHom, hGA, hGθ]
  obtain ⟨n, hn⟩ := minpoly.isIntegrallyClosed_dvd hθ hGA0
  have hval : ∀ p : A[X], absVal (aeval θ p) ≤ 1 := fun p =>
    absVal_le_one_of_mem_adjoin_insert hA hθ1 (mem_adjoin_insert_iff.2 ⟨p, rfl⟩)
  have hG'eq : G.derivative.eval θ = aeval θ (derivative (minpoly A θ)) * aeval θ n := by
    rw [← hGA, coe_mapRingHom, derivative_map, eval_map, ← aeval_def, hn, derivative_mul,
      map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  refine le_antisymm (hval _) ?_
  calc (1 : NNReal) = absVal (G.derivative.eval θ) := hG'.symm
    _ = absVal (aeval θ (derivative (minpoly A θ))) * absVal (aeval θ n) := by
      rw [hG'eq, map_mul]
    _ ≤ absVal (aeval θ (derivative (minpoly A θ))) := mul_le_of_le_one_right zero_le (hval n)

/-- **The trace dual bound.** Let `A` be integrally closed with field of fractions `L`, `θ`
integral over `A` with `m'(θ) ≠ 0` for its minimal polynomial `m` over `A`, and `z ∈ L(θ)`
integral over `A`. Then `m'(θ) z ∈ A[θ]`: `z` lies in the trace dual of `A[θ]`, which is
`m'(θ)^{-1} A[θ]`. -/
theorem aeval_derivative_minpoly_mul_mem_adjoin_insert [IsIntegrallyClosed A]
    (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L) (hLA : ∀ f ∈ L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b)
    (hθ : IsIntegral A θ) (hsep : aeval θ (derivative (minpoly A θ)) ≠ 0) {z : HahnSeries ℝ κ}
    (hz : z ∈ IntermediateField.adjoin L {θ}) (hzA : IsIntegral A z) :
    aeval θ (derivative (minpoly A θ)) * z ∈
      Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ))) := by
  classical
  let i : A →+* L :=
    { toFun := fun a => ⟨a, hAL a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra A L := i.toAlgebra
  have : IsScalarTower A L (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b h => Subtype.ext (congrArg (fun z : L => (z : HahnSeries ℝ κ)) h)
  have : IsFractionRing A L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hLA z z.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [hz]; rfl)⟩
  set M := IntermediateField.adjoin L {θ}
  let : Algebra A M := ((algebraMap L M).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A M (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (IsScalarTower.toAlgHom A M (HahnSeries ℝ κ)) :=
    (algebraMap M (HahnSeries ℝ κ)).injective
  set x := IntermediateField.AdjoinSimple.gen L θ
  have hxθ : IsScalarTower.toAlgHom A M (HahnSeries ℝ κ) x = θ :=
    IntermediateField.AdjoinSimple.algebraMap_gen L θ
  have hAx : IsIntegral A x := (isIntegral_algHom_iff _ hinj).1 (by rw [hxθ]; exact hθ)
  have hLθ : IsIntegral L θ := hθ.tower_top
  have hx : Algebra.adjoin L {x} = ⊤ := by
    have h := (IntermediateField.adjoin.powerBasis hLθ).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at h
  have : FiniteDimensional L M := IntermediateField.adjoin.finiteDimensional hLθ
  have hmin : minpoly L θ = (minpoly A θ).map (algebraMap A L) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' L hθ
  have hd : aeval θ (derivative (minpoly L θ)) = aeval θ (derivative (minpoly A θ)) := by
    rw [hmin, derivative_map, aeval_map_algebraMap]
  have : Algebra.IsSeparable L M := by
    refine (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L _).2 ?_
    refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hLθ)).2 fun h => ?_
    rw [h, map_zero] at hd
    exact hsep hd.symm
  set zM : M := ⟨z, hz⟩
  have hzM : IsIntegral A zM := (isIntegral_algHom_iff _ hinj).1 hzA
  have hmem : zM ∈ (Algebra.traceForm L M).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (hzM.mul (adjoin_le_integralClosure hAx hy)))
  rw [traceForm_dualSubmodule_adjoin A L hx hAx] at hmem
  obtain ⟨w, hw, hzw⟩ := Submodule.mem_map.1 hmem
  set c := aeval x (derivative (minpoly L x))
  have hc : (c : HahnSeries ℝ κ) = aeval θ (derivative (minpoly A θ)) := by
    rw [← hd, ← IntermediateField.minpoly_gen L θ]
    exact IntermediateField.AdjoinSimple.coe_aeval_gen_apply L θ _
  have hc0 : c ≠ 0 := fun h => hsep (by rw [← hc, h, ZeroMemClass.coe_zero])
  have hcz : c * zM = w := by
    rw [← hzw]
    change c * (c⁻¹ * w) = w
    rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  obtain ⟨q, rfl⟩ : ∃ q : A[X], aeval x q = w := by
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hw
    exact hw
  have hq : ((aeval x q : M) : HahnSeries ℝ κ) = aeval θ q := by
    have h := aeval_algHom_apply (IsScalarTower.toAlgHom A M (HahnSeries ℝ κ)) x q
    rw [hxθ] at h
    exact h.symm
  have hcz' : (c : HahnSeries ℝ κ) * z = ((c * zM : M) : HahnSeries ℝ κ) := rfl
  rw [← hc, hcz', hcz, hq]
  exact mem_adjoin_insert_iff.2 ⟨q, rfl⟩

/-- **Étale ascent of normality, the quotient form.** Let `A` be integrally closed with
`|a| ≤ 1` on `A` and field of fractions `L`, and let `θ` be a root of a monic `G` over `A` with
`|G'(θ)| = 1`. Then every `y ∈ L(θ)` integral over the local ring `R` at the centre of `A[θ]`
lies in `R`. -/
theorem mem_localRing_adjoin_insert_of_isIntegral [IsIntegrallyClosed A]
    (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L) (hLA : ∀ f ∈ L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b)
    (hA : ∀ a ∈ A, absVal a ≤ 1) (hGm : G.Monic) (hG : ∀ n, G.coeff n ∈ A)
    (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1) {y : HahnSeries ℝ κ}
    (hyL : y ∈ IntermediateField.adjoin L {θ})
    (hy : IsIntegral (localRing (Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ))))) y) :
    y ∈ localRing (Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ)))) := by
  set T := Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ)))
  have hθ : IsIntegral A θ :=
    isIntegral_of_monic_of_coeff_mem_range hGm (fun n => ⟨⟨_, hG n⟩, rfl⟩) hGθ
  have hd1 := absVal_aeval_derivative_minpoly_eq_one hA hGm hG hGθ hG'
  set d := aeval θ (derivative (minpoly A θ))
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd1
  have hdT : d ∈ T := mem_adjoin_insert_iff.2 ⟨_, rfl⟩
  obtain ⟨s, hsT, hs1, q, hqm, hqT, hq0⟩ := exists_monic_eval_mul_eq_zero_of_isIntegral_localRing hy
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  -- `s y` is integral over `A`, since `T = A[θ]` is
  have hTI : ∀ t ∈ T, t ∈ integralClosure A (HahnSeries ℝ κ) := fun t ht =>
    Algebra.adjoin_le (S := (integralClosure A (HahnSeries ℝ κ)).restrictScalars k)
      (Set.insert_subset_iff.2 ⟨hθ, fun a ha => isIntegral_algebraMap (x := (⟨a, ha⟩ : A))⟩) ht
  have hsyI : IsIntegral (integralClosure A (HahnSeries ℝ κ)) (s * y) :=
    isIntegral_of_monic_of_coeff_mem_range hqm (fun n => ⟨⟨_, hTI _ (hqT n)⟩, rfl⟩) hq0
  have hsyA : IsIntegral A (s * y) := isIntegral_trans _ hsyI
  -- `s y ∈ L(θ)`
  have hsyM : s * y ∈ IntermediateField.adjoin L {θ} :=
    mul_mem (mem_adjoin_simple_of_mem_algebraAdjoin_insert hAL hsT) hyL
  have hkey := aeval_derivative_minpoly_mul_mem_adjoin_insert hAL hLA hθ hd0 hsyM hsyA
  refine ⟨d * (s * y), hkey, d * s, mul_mem hdT hsT, by rw [map_mul, hd1, hs1, one_mul], ?_⟩
  field_simp

/-- **Étale ascent of normality** (item 1 of the Lean plan for W9b). Let `A ⊆ Ω` be integrally
closed with `|a| ≤ 1` on `A` and field of fractions `L`, and let `θ` be a root of a monic `G`
over `A` with `|G'(θ)| = 1`. Then the local ring at the centre of `A[θ]` is integrally closed. -/
theorem isIntegrallyClosed_localRing_adjoin_insert [IsIntegrallyClosed A]
    (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L) (hLA : ∀ f ∈ L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b)
    (hA : ∀ a ∈ A, absVal a ≤ 1) (hGm : G.Monic) (hG : ∀ n, G.coeff n ∈ A)
    (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1) :
    IsIntegrallyClosed (localRing (Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ))))) := by
  refine isIntegrallyClosed_of_forall_div_mem fun a ha b hb hab =>
    mem_localRing_adjoin_insert_of_isIntegral hAL hLA hA hGm hG hGθ hG' ?_ hab
  have hRM : ∀ t ∈ localRing (Algebra.adjoin k (insert θ (A : Set (HahnSeries ℝ κ)))),
      t ∈ IntermediateField.adjoin L {θ} := by
    rintro _ ⟨t, ht, u, hu, -, rfl⟩
    exact div_mem (mem_adjoin_simple_of_mem_algebraAdjoin_insert hAL ht)
      (mem_adjoin_simple_of_mem_algebraAdjoin_insert hAL hu)
  exact div_mem (hRM a ha) (hRM b hb)

end Ascent

end Singularity.Monomialization
