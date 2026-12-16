/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Henselization
import Singularity.Charts.Letter.Equivariant.SimpleRoot
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.Chart.HenselUpDown

/-!
# From a Hensel root to a simple unit root

Let `θ` be the Hensel root of a monic `G` near `θ₀` over a subalgebra `A ⊆ F` of the closed unit
ball, with `θ` in the henselization of `F`. Then `F(θ) ⊆ F(Z)` for an element `Z` of the
henselization with `|Z + 1| < 1` whose minimal polynomial `M` over `F` has coefficients of absolute
value at most `1` and `|M'(Z)| = 1`. This is the form that
`Singularity.Charts.Letter.exists_eq_eval_div_eval_of_minpoly` takes, at `θ₀ = -1`.

## Main results

* `Singularity.Charts.Letter.eq_of_eval_eq_zero_of_absVal_lt_one`: a polynomial with coefficients
  of absolute value at most `1` and linear coefficient of absolute value `1` has at most one root
  in the open unit disc.
* `Singularity.Charts.Letter.exists_simpleUnitRoot_of_isHenselRoot`: the simple unit root above.

## The proof

The unit Hensel datum of the Hensel root (`IsHenselRootNear.exists_isUnitHenselDatumRoot`) is a
polynomial `H` over `F` with `|H(0)| < 1`, `|H'(0)| = 1` and coefficients of absolute value at most
`1`, with root `y` in the open unit disc and `F(y) = F(θ)`. If `y = 0`, then `θ ∈ F` and `Z = -1`
works. Otherwise put `a = H(0) / H'(0)` and `Z = a / y`. Then `Z + 1` is `-y D(y) / H'(0)` for a
polynomial `D` with coefficients of absolute value at most `1`, so `|Z + 1| ≤ |y| < 1`. The
minimal polynomial `M` of `Z` divides the reverse `Q` of `H(aX)`, so each root `w ≠ Z` of `M`
gives a root `a / w ≠ y` of `H`. That root lies outside the open unit disc, so `|w| ≤ |a| < 1`.
Hence all roots of `M` lie in the closed unit disc, which bounds its coefficients, and
`|M'(Z)|` is the product of the `|Z - w| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **One root in the open unit disc.** A polynomial with coefficients of absolute value at most
`1` and linear coefficient of absolute value `1` has at most one root `r` with `|r| < 1`. -/
theorem eq_of_eval_eq_zero_of_absVal_lt_one {H : Polynomial (HahnSeries ℝ κ)}
    (hH : CoeffsAbsLeOne H) (hu : absVal (H.coeff 1) = 1) {r y : HahnSeries ℝ κ}
    (hr : absVal r < 1) (hy : absVal y < 1) (hHr : H.eval r = 0) (hHy : H.eval y = 0) : r = y := by
  have hdx : ∀ (p : Polynomial (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ),
      p.eval x = p.coeff 0 + x * p.divX.eval x := fun p x => by
    conv_lhs => rw [← divX_mul_X_add p]
    rw [eval_add, eval_mul, eval_X, eval_C]
    ring
  have hT : CoeffsAbsLeOne H.divX := fun i => by
    rw [coeff_divX]
    exact hH _
  have hD : CoeffsAbsLeOne H.divX.divX := fun i => by
    rw [coeff_divX]
    exact hT _
  have hTr : absVal (H.divX.eval r) = 1 := by
    have hs : absVal (-(r * H.divX.divX.eval r)) < absVal (H.coeff 1) := by
      rw [Valuation.map_neg, map_mul, hu]
      exact mul_lt_one_of_lt_of_le hr (absVal_eval_le hD hr.le)
    rw [hdx, coeff_divX, zero_add, ← sub_neg_eq_add,
      Valuation.map_sub_eq_of_lt_left (v := absVal) hs, hu]
  by_contra hne
  have h0 : 0 < absVal (r - y) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hne))
  have e : (r - y) * H.divX.eval r = -(y * (H.divX.eval r - H.divX.eval y)) := by
    linear_combination -(hdx H r) + hdx H y + hHr - hHy
  have key : absVal (r - y) ≤ absVal y * absVal (r - y) := by
    have h := congrArg absVal e
    rw [map_mul, hTr, mul_one, Valuation.map_neg, map_mul] at h
    exact h.trans_le (mul_le_mul_of_nonneg_left
      (absVal_eval_sub_eval_le _ (fun i => hT i) hr.le hy.le) zero_le)
  exact absurd key (not_le.2 (lt_of_lt_of_eq (mul_lt_mul_of_pos_right hy h0) (one_mul _)))

/-- **A simple unit root generating a Hensel root.** Let `θ` be the Hensel root of `G` near `θ₀`
over a subalgebra `A ⊆ F` of the closed unit ball, with `θ` in the henselization of `F`. Then
there is `Z` in the henselization with `F(θ) ⊆ F(Z)` and `|Z + 1| < 1`, whose minimal polynomial
`M` over `F` has coefficients of absolute value at most `1` and `|M'(Z)| = 1`. -/
theorem exists_simpleUnitRoot_of_isHenselRoot [IsAlgClosed (HahnSeries ℝ κ)]
    {F : IntermediateField k (HahnSeries ℝ κ)} {A : Subalgebra k (HahnSeries ℝ κ)}
    (hAF : A ≤ F.toSubalgebra) (hA1 : ∀ f ∈ A, absVal f ≤ 1) {G : Polynomial (HahnSeries ℝ κ)}
    {θ₀ θ : HahnSeries ℝ κ} (hR : Bridge.IsHenselRoot A G θ₀ θ) (hθ : θ ∈ henselization F) :
    ∃ Z : HahnSeries ℝ κ, Z ∈ henselization F ∧
      F ⊔ IntermediateField.adjoin k {θ} ≤ F ⊔ IntermediateField.adjoin k {Z} ∧
      CoeffsAbsLeOne ((minpoly F Z).map (algebraMap F (HahnSeries ℝ κ))) ∧
      absVal (((minpoly F Z).map (algebraMap F (HahnSeries ℝ κ))).derivative.eval Z) = 1 ∧
      absVal (Z + 1) < 1 := by
  classical
  -- A finitely generated base inside `A`, and the unit Hensel datum.
  set s : Finset (HahnSeries ℝ κ) := insert θ₀ (G.support.image G.coeff)
  have hsA : Algebra.adjoin k (s : Set (HahnSeries ℝ κ)) ≤ A := Algebra.adjoin_le fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hR.start_mem
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hR.coeff_mem i
  have hnear : IsHenselRootNear (Algebra.adjoin k (s : Set (HahnSeries ℝ κ))) G θ₀ θ := by
    refine ⟨fun i => ?_, hR.monic, Algebra.subset_adjoin (Finset.mem_insert_self _ _),
      hR.absVal_eval_start, hR.eval_eq_zero, hR.absVal_sub_lt⟩
    by_cases hi : G.coeff i = 0
    · rw [hi]
      exact zero_mem _
    · exact Algebra.subset_adjoin
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_support_iff.2 hi)))
  obtain ⟨A₁, H, y, hA₁, -, ⟨⟨hHA, hH0, hH1⟩, hHy, hy1⟩, -, hFy⟩ :=
    hnear.exists_isUnitHenselDatumRoot ⟨hsA.trans hAF, ⟨s, rfl⟩, fun a ha => hA1 a (hsA ha)⟩
  have hHF : ∀ i, H.coeff i ∈ F := fun i => hA₁.1 (hHA i)
  have hH : CoeffsAbsLeOne H := fun i => hA₁.2.2 _ (hHA i)
  rw [← coeff_zero_eq_eval_zero] at hH0
  have hu : absVal (H.coeff 1) = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative] at hH1
    simpa using hH1
  have hθh : θ ∈ henselizationField F := mem_henselizationField.2 hθ
  have hθy : θ ∈ adjoinOne F y := by
    rw [hFy]
    exact mem_adjoinOne_self
  rcases eq_or_ne y 0 with hy0 | hy0
  · -- `θ ∈ F`, and `Z = -1` works.
    have hθF : θ ∈ F := adjoinOne_le le_rfl (by rw [hy0]; exact zero_mem F) hθy
    have hm : minpoly F (-1 : HahnSeries ℝ κ) = X - C (-1) := by
      simpa using minpoly.eq_X_sub_C (B := HahnSeries ℝ κ) (-1 : F)
    refine ⟨-1, mem_henselizationField.1 (le_henselizationField F (neg_mem (one_mem F))),
      sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 (le_sup_left (a := F) hθF)),
      fun i => ?_, ?_, by simp⟩ <;> rw [hm]
    · simp only [Polynomial.map_sub, map_X, map_C, coeff_sub, coeff_X, coeff_C]
      split_ifs <;> (try omega) <;> simp
    · simp
  -- The main case: `Z = a / y` with `a = H(0) / H'(0)`.
  have hδ0 : H.coeff 0 ≠ 0 := fun h => hy0
    (eq_of_eval_eq_zero_of_absVal_lt_one hH hu (by simp) hy1
      (by rw [← coeff_zero_eq_eval_zero]; exact h) hHy).symm
  have hu0 : H.coeff 1 ≠ 0 := fun h => by simp [h] at hu
  set a := H.coeff 0 / H.coeff 1 with ha
  set Z := a / y with hZ
  have ha0 : a ≠ 0 := div_ne_zero hδ0 hu0
  have hZ0 : Z ≠ 0 := div_ne_zero ha0 hy0
  have haF : a ∈ F := div_mem (hHF 0) (hHF 1)
  have haZ : a * Z⁻¹ = y := by
    rw [hZ]
    field_simp
  have ha1 : absVal a < 1 := by
    rw [ha, map_div₀, hu, div_one]
    exact hH0
  -- `|Z + 1| < 1`.
  have hZ1 : absVal (Z + 1) < 1 := by
    have hdx : ∀ (p : Polynomial (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ),
        p.eval x = p.coeff 0 + x * p.divX.eval x := fun p x => by
      conv_lhs => rw [← divX_mul_X_add p]
      rw [eval_add, eval_mul, eval_X, eval_C]
      ring
    have e₁ : H.coeff 1 * y * Z = H.coeff 0 := by
      rw [hZ, ha]
      field_simp
    have e₂ := hdx H.divX y
    rw [coeff_divX, zero_add] at e₂
    have e : H.coeff 1 * y * (Z + 1) = -(y * (y * H.divX.divX.eval y)) := by
      linear_combination e₁ + hHy - hdx H y - y * e₂
    have h := congrArg absVal e
    rw [map_mul, map_mul, hu, one_mul, Valuation.map_neg, map_mul] at h
    have hy : 0 < absVal y := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0)
    rw [mul_left_cancel₀ hy.ne' h, map_mul]
    have hD : CoeffsAbsLeOne H.divX.divX := fun i => by
      rw [coeff_divX, coeff_divX]
      exact hH _
    exact mul_lt_one_of_lt_of_le hy1 (absVal_eval_le hD hy1.le)
  have habsZ : absVal Z = 1 := by
    rw [show Z = (Z + 1) - 1 by ring,
      Valuation.map_sub_eq_of_lt_right (v := absVal) (by rw [map_one]; exact hZ1), map_one]
  -- The reverse `Q` of `H(aX)`, with coefficients in `F`.
  set Hc := H.comp (C a * X) with hHc
  set Q := Hc.reverse with hQ
  have hHc0 : Hc ≠ 0 := fun h => by
    have := congrArg (coeff · 1) h
    simp only [hHc, coeff_comp_C_mul_X, pow_one, coeff_zero] at this
    exact mul_ne_zero ha0 hu0 this
  have hQ0 : Q.coeff 0 ≠ 0 := by
    rw [hQ, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hHc0
  have hQne : Q ≠ 0 := fun h => hQ0 (by rw [h, coeff_zero])
  have hQroot : ∀ w ≠ 0, Q.eval w = 0 ↔ H.eval (a * w⁻¹) = 0 := fun w hw => by
    let _ : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
    have h := eval₂_reverse_eq_zero_iff (RingHom.id _) w⁻¹ Hc
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h
    rw [hQ, h, hHc, eval_comp, eval_mul, eval_C, eval_X]
  obtain ⟨Q₀, hQ₀⟩ := (mem_lifts (f := algebraMap F (HahnSeries ℝ κ)) Q).1
    ((lifts_iff_coeff_lifts Q).2 fun n => by
      rw [hQ, coeff_reverse, hHc, coeff_comp_C_mul_X]
      exact ⟨⟨_, mul_mem (pow_mem haF _) (hHF _)⟩, rfl⟩)
  -- The minimal polynomial `M` of `Z`.
  have hZh : Z ∈ henselizationField F :=
    div_mem (le_henselizationField F haF) (adjoinOne_le (le_henselizationField F) hθh
      (by rw [← hFy]; exact mem_adjoinOne_self))
  have hZsep : IsSeparable F Z := (mem_henselizationField.1 hZh).1
  set M := (minpoly F Z).map (algebraMap F (HahnSeries ℝ κ)) with hMdef
  have hm : M.Monic := (minpoly.monic hZsep.isIntegral).map _
  have hMQ : M ∣ Q := by
    rw [← hQ₀]
    refine Polynomial.map_dvd _ (minpoly.dvd F Z ?_)
    rw [aeval_def, eval₂_eq_eval_map, hQ₀]
    exact (hQroot Z hZ0).2 (by rw [haZ]; exact hHy)
  have hspl : M.Splits := IsAlgClosed.splits M
  have hn : M.roots.Nodup := nodup_roots (Polynomial.Separable.map hZsep)
  have hZM : Z ∈ M.roots := (mem_roots hm.ne_zero).2 (by
    rw [IsRoot.def, hMdef, eval_map, ← aeval_def, minpoly.aeval])
  have hw : ∀ w ∈ M.roots, w ≠ Z → absVal w < 1 := by
    intro w hw hwZ
    have hwQ : Q.eval w = 0 :=
      ((mem_roots hQne).1 (Multiset.subset_of_le (roots.le_of_dvd hQne hMQ) hw)).eq_zero
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [← coeff_zero_eq_eval_zero] at hwQ
      exact hQ0 hwQ
    rcases lt_or_ge (absVal (a * w⁻¹)) 1 with h | h
    · refine absurd ?_ hwZ
      rw [hZ, ← eq_of_eval_eq_zero_of_absVal_lt_one hH hu h hy1 ((hQroot w hw0).1 hwQ) hHy]
      field_simp
    · rw [map_mul, map_inv₀, ← div_eq_mul_inv,
        one_le_div₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hw0))] at h
      exact h.trans_lt ha1
  refine ⟨Z, mem_henselizationField.1 hZh, sup_le le_sup_left
    (IntermediateField.adjoin_simple_le_iff.2 (adjoinOne_le le_sup_left ?_ hθy)), ?_, ?_, hZ1⟩
  · rw [← haZ]
    exact mul_mem (le_sup_left (a := F) haF) (inv_mem (le_sup_right (a := F)
      (IntermediateField.mem_adjoin_simple_self k Z)))
  · rw [← hMdef, hspl.eq_prod_roots_of_monic hm]
    refine fun i => coeff_prod_X_sub_C_mem_integer M.roots (fun w => w) (fun w hw' => ?_) i
    rcases eq_or_ne w Z with rfl | hwZ
    · exact habsZ.le
    · exact (hw w hw' hwZ).le
  · rw [← hMdef, hspl.eq_prod_roots_of_monic hm, eval_multiset_prod_X_sub_C_derivative hZM,
      map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨w, hw', rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hwZ, hwM⟩ := hn.mem_erase_iff.1 hw'
    rw [Function.comp_apply, Valuation.map_sub_eq_of_lt_left (v := absVal)
      (by rw [habsZ]; exact hw w hwM hwZ), habsZ]

end Singularity.Charts.Letter
