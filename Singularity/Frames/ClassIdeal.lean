/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallDimension
import Mathlib.RingTheory.Filtration

/-!
# Class ideals and their local form

This file proves (DS.2) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), the local form of the class ideals of a graded subring `D` of `F[t, t⁻¹]`.

For `j ∈ ℤ / N`, the class ideal `I^{(j)}` is spanned by the homogeneous elements of `D` of degree
`≡ j` mod `N`, and the class product is `𝓘 = ∏_{j ≠ 0} I^{(j)}`. Let `y` be a prime of `D` such that
`D_y` has a homogeneous chart, with monomials `e^p = κ_p t^{deg p}` and parameters
`y_k = ζ_k t^{d_k}`, and such that the weights of homogeneous units at `y` form `H_y = eℤ` with
`e ∣ N`. Then `I^{(j)} D_y` is spanned by the chart monomials `e^p y^n` whose weight
`deg p + ∑ n_k d_k` is `≡ j` mod `e`.

The proof has two halves.

* A fraction `κ t^d` with `d ≡ j` mod `e` lies in `I^{(j)} D_y`: its denominator has weight in
  `H_y = eℤ`, and multiplying numerator and denominator by a homogeneous element outside `y` moves
  the weight of the numerator to any class mod `N` above `d` mod `e`.
* A fraction `κ t^d` lies in the span of the chart monomials of class `d` mod `e`. If it is a unit,
  then `d ∈ H_y`. Otherwise it expands as `∑ g_i μ_i` over the generators `g_i` of the maximal
  ideal, with fractions `μ_i` of weight `d - deg g_i`. By induction it lies in that span plus
  `m^k` for every `k`, and Krull's intersection theorem ends the proof.

## Main results

* `Singularity.WallQuotient.classIdeal` and `Singularity.WallQuotient.classProduct`: `I^{(j)}`
  and `𝓘`.
* `Singularity.WallQuotient.HomChart.classSpan`: the span of the chart monomials of class `c`.
* `Singularity.WallQuotient.HomChart.map_classIdeal_eq`: `I^{(j)} D_y` is the span of the chart
  monomials of class `j` mod `e`.
* `Singularity.WallQuotient.HomChart.map_classProduct_eq`: the same for `𝓘`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open LaurentPolynomial IsLocalRing

namespace Singularity.WallQuotient

variable {F : Type*} [Field F]

/-- Krull's intersection theorem for an ideal: in a Noetherian local ring, an element of
`J + m^k` for every `k` lies in `J`. -/
theorem mem_of_forall_mem_sup_pow {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {J : Ideal R} {x : R} (h : ∀ k : ℕ, x ∈ J ⊔ maximalIdeal R ^ k) : x ∈ J := by
  have hbot := (maximalIdeal R).iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J)
    (maximalIdeal.isMaximal R).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← hbot, Submodule.mem_iInf]
  intro k
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h k)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add,
    show Ideal.Quotient.mk J b = b • (1 : R ⧸ J) by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one]]
  exact Submodule.smul_mem_smul hb Submodule.mem_top

variable (D : Subring F[T;T⁻¹])

/-- The class ideal `I^{(j)}`: spanned by the homogeneous elements of `D` of degree `≡ j` mod
`N`. -/
noncomputable def classIdeal (N : ℕ) (j : ZMod N) : Ideal D :=
  Ideal.span {f | ∃ (κ : F) (d : ℤ), (f : F[T;T⁻¹]) = C κ * T d ∧ (d : ZMod N) = j}

/-- The class product `𝓘 = ∏_{j ≠ 0} I^{(j)}`. -/
noncomputable def classProduct (N : ℕ) [NeZero N] : Ideal D :=
  ∏ j ∈ Finset.univ.erase (0 : ZMod N), classIdeal D N j

variable {D} {y : Ideal D} [y.IsPrime]

theorem frac_sum {ι : Type*} (S : Finset ι) {κ : ι → F} {d : ℤ}
    (h : ∀ i, IsFrac D y (κ i) d) : frac D y (∑ i ∈ S, κ i) d = ∑ i ∈ S, frac D y (κ i) d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frac_zero]
  | insert i S hi ih =>
    have hS : IsFrac D y (∑ i ∈ S, κ i) d :=
      Finset.sum_induction _ (fun κ ↦ IsFrac D y κ d) (fun _ _ ↦ IsFrac.add)
        (isFrac_zero d) fun i _ ↦ h i
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← frac_add (h i) hS, ih]

/-- A homogeneous element of `D` outside `y` has weight in `H_y`. -/
theorem mem_unitDegrees_of_notMem {s : D} (hs : s ∉ y) {c : F} {a : ℤ}
    (hsc : (s : F[T;T⁻¹]) = C c * T a) : a ∈ unitDegrees D y := by
  have hc : c ≠ 0 := fun hc ↦ hs (by
    rw [show s = 0 from Subtype.ext (by simp [hsc, hc])]
    exact y.zero_mem)
  refine ⟨c, hc, isFrac_of_mem (hsc ▸ s.2), s, hs, c, a, hsc, ?_⟩
  rw [mul_inv_cancel₀ hc, add_neg_cancel, T_zero, mul_one, map_one]
  exact D.one_mem

/-- A fraction `κ t^d` with `d ≡ j` mod `e` lies in `I^{(j)} D_y`, when `H_y ⊆ eℤ`, `e ∣ N` and
`υ t^e` is a homogeneous unit. -/
theorem frac_mem_map_classIdeal {e N : ℕ} [NeZero N] (heN : e ∣ N)
    (hH : ∀ d ∈ unitDegrees D y, (e : ℤ) ∣ d) {υ : F} (hυ0 : υ ≠ 0) (hυ : IsFrac D y υ e)
    (hυ' : IsFrac D y υ⁻¹ (-e)) {κ : F} {d : ℤ} (h : IsFrac D y κ d) {j : ZMod N}
    (hj : (d : ZMod e) = ZMod.castHom heN (ZMod e) j) :
    frac D y κ d ∈ (classIdeal D N j).map (algebraMap D (Localization.AtPrime y)) := by
  obtain ⟨⟨n₁, s₁⟩, c₁, a₁, hs₁, hn₁⟩ := isFrac_iff_exists_fracRep.mp hυ
  have hn₁y : n₁ ∉ y := by
    have hu : frac D y υ e ∉ maximalIdeal (Localization.AtPrime y) := fun hm ↦
      (mem_maximalIdeal _).mp hm (IsUnit.of_mul_eq_one _ (frac_mul_frac_inv hυ0 hυ hυ'))
    rwa [frac_eq ⟨c₁, a₁, hs₁, hn₁⟩,
      IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime y) y] at hu
  obtain ⟨⟨n₀, s₀⟩, c₀, a₀, hs₀, hn₀⟩ := isFrac_iff_exists_fracRep.mp h
  obtain ⟨q₀, hq₀⟩ := hH a₀ (mem_unitDegrees_of_notMem s₀.2 hs₀)
  have hjc : ((ZMod.cast j : ℤ) : ZMod e) = (d : ZMod e) := by
    rw [hj, ← map_intCast (ZMod.castHom heN (ZMod e)), ZMod.intCast_zmod_cast]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hjc.symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ZMod N) = ((q - q₀ : ℤ) : ZMod N) :=
    ⟨_, ZMod.natCast_zmod_val _⟩
  obtain ⟨h₁, κ', D₁, hh₁, hx, hD₁⟩ : ∃ (h₁ : D) (κ' : F) (D₁ : ℤ), h₁ ∉ y ∧
      ((n₀ * h₁ : D) : F[T;T⁻¹]) = C κ' * T D₁ ∧ (D₁ : ZMod N) = j := by
    have hN : 1 ≤ N := NeZero.one_le
    refine ⟨n₁ ^ m * (s₁ : D) ^ (m * (N - 1)), c₀ * κ * ((c₁ * υ) ^ m * c₁ ^ (m * (N - 1))),
      a₀ + d + (m * (a₁ + e) + ((m * (N - 1) : ℕ) : ℤ) * a₁), fun hm ↦ ?_, ?_, ?_⟩
    · rcases (inferInstance : y.IsPrime).mem_or_mem hm with hm | hm
      · exact hn₁y ((inferInstance : y.IsPrime).mem_of_pow_mem _ hm)
      · exact s₁.2 ((inferInstance : y.IsPrime).mem_of_pow_mem _ hm)
    · simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rw [hn₀, hn₁, hs₁, C_mul_T_pow, C_mul_T_pow, C_mul_T_mul_C_mul_T, C_mul_T_mul_C_mul_T]
    · have hq' : (ZMod.cast j : ℤ) = a₀ + d + e * (q - q₀) := by
        rw [hq₀]
        linear_combination hq
      have h1 : ((a₀ + d + (m * (a₁ + e) + ((m * (N - 1) : ℕ) : ℤ) * a₁) : ℤ) : ZMod N) =
          ((ZMod.cast j : ℤ) : ZMod N) + e * ((m : ZMod N) - ((q - q₀ : ℤ) : ZMod N)) +
            m * (N : ZMod N) * a₁ := by
        rw [hq']
        push_cast [Nat.cast_sub hN]
        ring
      rw [h1, hm, sub_self, ZMod.natCast_self, ZMod.intCast_zmod_cast]
      ring
  rw [frac_eq ⟨c₀, a₀, hs₀, hn₀⟩, ← IsLocalization.mk'_cancel _ _ ⟨h₁, hh₁⟩,
    IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨κ', D₁, hx, hD₁⟩))

namespace HomChart

variable {π : Ideal (Localization.AtPrime y)} (Ch : HomChart D y π)

/-- The chart monomial `e^p y^n`. -/
noncomputable def monoParam (p : Ch.chart.monoid) (n : Fin Ch.chart.dim → ℕ) :
    Localization.AtPrime y :=
  Ch.chart.mono p * ∏ k, Ch.chart.param k ^ n k

/-- The weight `deg p + ∑ n_k d_k` of the chart monomial `e^p y^n`. -/
def monoParamDeg (p : Ch.chart.monoid) (n : Fin Ch.chart.dim → ℕ) : ℤ :=
  Ch.deg p + ∑ k, (n k : ℤ) * Ch.dz k

/-- The ideal of `D_y` spanned by the chart monomials of class `c` mod `e`. -/
noncomputable def classSpan (e : ℕ) (c : ZMod e) : Ideal (Localization.AtPrime y) :=
  Ideal.span {f | ∃ p n, f = Ch.monoParam p n ∧ (Ch.monoParamDeg p n : ZMod e) = c}

theorem monoParam_mul (p p' : Ch.chart.monoid) (n n' : Fin Ch.chart.dim → ℕ) :
    Ch.monoParam p n * Ch.monoParam p' n' = Ch.monoParam (p + p') (n + n') := by
  simp only [monoParam, Ch.chart.mono_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem monoParamDeg_add (p p' : Ch.chart.monoid) (n n' : Fin Ch.chart.dim → ℕ) :
    Ch.monoParamDeg (p + p') (n + n') = Ch.monoParamDeg p n + Ch.monoParamDeg p' n' := by
  simp only [monoParamDeg, Ch.deg_add, Pi.add_apply, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem monoParam_mem_classSpan (e : ℕ) (p : Ch.chart.monoid) (n : Fin Ch.chart.dim → ℕ) :
    Ch.monoParam p n ∈ Ch.classSpan e (Ch.monoParamDeg p n) :=
  Ideal.subset_span ⟨p, n, rfl, rfl⟩

theorem classSpan_zero_eq_top (e : ℕ) : Ch.classSpan e 0 = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨0, 0, ?_, ?_⟩)
  · simp [monoParam, Ch.chart.mono_zero]
  · simp [monoParamDeg]

theorem mul_mem_classSpan {e : ℕ} {c c' : ZMod e} {x x' : Localization.AtPrime y}
    (hx : x ∈ Ch.classSpan e c) (hx' : x' ∈ Ch.classSpan e c') :
    x * x' ∈ Ch.classSpan e (c + c') := by
  have h := Ideal.mul_mem_mul hx hx'
  rw [classSpan, classSpan, Ideal.span_mul_span] at h
  refine Ideal.span_le.mpr ?_ h
  rintro _ ⟨_, ⟨p, n, rfl, rfl⟩, _, ⟨p', n', rfl, rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨p + p', n + n', Ch.monoParam_mul p p' n n', ?_⟩
  rw [Ch.monoParamDeg_add, Int.cast_add]

/-- A chart monomial `e^p y^n` is the fraction `κ t^{deg p + ∑ n_k d_k}`. -/
theorem exists_monoParam_eq (p : Ch.chart.monoid) (n : Fin Ch.chart.dim → ℕ) :
    ∃ κ, IsFrac D y κ (Ch.monoParamDeg p n) ∧
      Ch.monoParam p n = frac D y κ (Ch.monoParamDeg p n) := by
  classical
  have hprod : ∀ S : Finset (Fin Ch.chart.dim), ∃ κ, IsFrac D y κ (∑ k ∈ S, (n k : ℤ) * Ch.dz k) ∧
      ∏ k ∈ S, Ch.chart.param k ^ n k = frac D y κ (∑ k ∈ S, (n k : ℤ) * Ch.dz k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, isFrac_of_mem (by simp [T_zero]), by simp [frac_one]⟩
    | insert k S hk ih =>
      obtain ⟨κ, hκ, hκe⟩ := ih
      have hk' := (Ch.isFrac_free k).pow (n k)
      refine ⟨Ch.freeCoef k ^ n k * κ, (hk'.mul hκ).of_eq rfl
        (Finset.sum_insert hk (f := fun k ↦ (n k : ℤ) * Ch.dz k)).symm, ?_⟩
      rw [Finset.prod_insert hk, Finset.sum_insert hk, hκe, Ch.param_eq,
        frac_pow (Ch.isFrac_free k), frac_mul hk' hκ]
  obtain ⟨κ, hκ, hκe⟩ := hprod Finset.univ
  exact ⟨Ch.coef p * κ, (Ch.isFrac_coef p).mul hκ, by
    rw [monoParam, hκe, Ch.mono_eq, frac_mul (Ch.isFrac_coef p) hκ, monoParamDeg]⟩

/-- A generator of the maximal ideal of `D_y` is a chart monomial of its weight. -/
theorem gen_mem_classSpan (e : ℕ) (i : {a : Ch.chart.monoid // a ≠ 0} ⊕ Fin Ch.chart.dim) :
    frac D y (Ch.genCoef i) (Ch.genDeg i) ∈ Ch.classSpan e (Ch.genDeg i) := by
  classical
  rcases i with a | k
  · have h := Ch.monoParam_mem_classSpan e a 0
    simp only [monoParam, monoParamDeg, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
      Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
    rwa [genCoef, genDeg, Sum.elim_inl, Sum.elim_inl, ← Ch.mono_eq]
  · have h := Ch.monoParam_mem_classSpan e 0 (Pi.single k 1)
    simp only [monoParam, monoParamDeg, Ch.chart.mono_zero, one_mul, map_zero, zero_add,
      Pi.single_apply, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', ZeroMemClass.coe_zero] at h
    rwa [genCoef, genDeg, Sum.elim_inr, Sum.elim_inr, ← Ch.param_eq]

/-- A fraction `κ t^d` lies in the span of the chart monomials of class `d` mod `e`, when
`H_y ⊆ eℤ`. -/
theorem frac_mem_classSpan [IsNoetherianRing D] (hD : IsGraded D) {e : ℕ}
    (hH : ∀ d ∈ unitDegrees D y, (e : ℤ) ∣ d) {κ : F} {d : ℤ} (h : IsFrac D y κ d) :
    frac D y κ d ∈ Ch.classSpan e d := by
  refine mem_of_forall_mem_sup_pow fun k ↦ ?_
  induction k generalizing κ d with
  | zero => simp
  | succ k ih =>
    by_cases hm : frac D y κ d ∈ maximalIdeal (Localization.AtPrime y)
    · rw [← Ch.span_gen] at hm
      obtain ⟨S, μ, hμ, rfl⟩ := exists_expansion hD _ _ Ch.isFrac_gen h hm
      have hi : ∀ i, IsFrac D y (Ch.genCoef i * μ i) d := fun i ↦
        ((Ch.isFrac_gen i).mul (hμ i)).of_eq rfl (by ring)
      rw [frac_sum S hi]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      rw [frac_mul_of_eq (Ch.isFrac_gen i) (hμ i) (by ring)]
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (ih (hμ i))
      rw [← hab, mul_add]
      refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
      · have := Ch.mul_mem_classSpan (Ch.gen_mem_classSpan e i) ha
        rwa [← Int.cast_add, add_sub_cancel] at this
      · rw [pow_succ']
        refine Ideal.mul_mem_mul ?_ hb
        rw [← Ch.span_gen]
        exact Ideal.subset_span ⟨i, rfl⟩
    · obtain ⟨hκ, hκ'⟩ := h.inv_of_notMem hm
      obtain ⟨q, rfl⟩ := hH d ⟨κ, hκ, h, hκ'⟩
      refine Ideal.mem_sup_left ?_
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, Ch.classSpan_zero_eq_top]
      exact Submodule.mem_top

/-- (DS.2): when `H_y = eℤ` with `e ∣ N`, the class ideal `I^{(j)} D_y` is spanned by the chart
monomials `e^p y^n` with `deg p + ∑ n_k d_k ≡ j` mod `e`. -/
theorem map_classIdeal_eq [IsNoetherianRing D] (hD : IsGraded D) {e N : ℕ} [NeZero N]
    (he : unitDegrees D y = AddSubgroup.zmultiples (e : ℤ)) (heN : e ∣ N) (j : ZMod N) :
    (classIdeal D N j).map (algebraMap D (Localization.AtPrime y)) =
      Ch.classSpan e (ZMod.castHom heN (ZMod e) j) := by
  have hH : ∀ d ∈ unitDegrees D y, (e : ℤ) ∣ d := fun d hd ↦ by
    rw [he] at hd
    exact Int.mem_zmultiples_iff.mp hd
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_))
    (Ideal.span_le.mpr ?_)
  · rintro f ⟨κ, d, hf, rfl⟩
    have hfD : C κ * T d ∈ D := hf ▸ f.2
    rw [SetLike.mem_coe, Ideal.mem_comap, show f = ⟨_, hfD⟩ from Subtype.ext hf,
      ← frac_of_mem hfD, map_intCast]
    exact Ch.frac_mem_classSpan hD hH (isFrac_of_mem hfD)
  · rintro _ ⟨p, n, rfl, hpn⟩
    have hυ : (e : ℤ) ∈ unitDegrees D y := by
      rw [he]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨υ, hυ0, hυ, hυ'⟩ := mem_unitDegrees.mp hυ
    obtain ⟨κ, hκ, hκe⟩ := Ch.exists_monoParam_eq p n
    rw [SetLike.mem_coe, hκe]
    exact frac_mem_map_classIdeal heN hH hυ0 hυ hυ' hκ hpn

/-- (DS.2) for the class product: `𝓘 D_y` is the product of the spans of the chart monomials of
the classes `j ≠ 0` mod `N`, read mod `e`. -/
theorem map_classProduct_eq [IsNoetherianRing D] (hD : IsGraded D) {e N : ℕ} [NeZero N]
    (he : unitDegrees D y = AddSubgroup.zmultiples (e : ℤ)) (heN : e ∣ N) :
    (classProduct D N).map (algebraMap D (Localization.AtPrime y)) =
      ∏ j ∈ Finset.univ.erase (0 : ZMod N), Ch.classSpan e (ZMod.castHom heN (ZMod e) j) := by
  rw [classProduct, ← Ideal.mapHom_apply, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ Ch.map_classIdeal_eq hD he heN j

end HomChart

end Singularity.WallQuotient
