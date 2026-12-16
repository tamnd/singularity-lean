/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallAxisCommute

/-!
# The denominators of the change of variables of a ball and an axis

Let `q` be a coordinate ball on the coordinates `ξ` of a chart (item PC.9 of #1432) and `θ : L → L⟦T⟧` an axis with `θ(ξ_i) = ξ_i + λ_i w_i`. A ball and an axis commute up to the change of variables `X_i ↦ Y_i` of `Singularity.Charts.Proof.BallAxisCommute`. Here `R` is a subring of `L` whose denominators along `q` are cleared by `h` (`Charts.IsBallDenominator`). When `θ` keeps `R`, moves the coordinates by series over `R` and moves `h` by a unit over `R`, the coefficient of `X^x T^l` in every monomial in `T` and the `Y_i`, times `h^|x|`, lies in `R`.

## Main definitions and results

* `Charts.axisSubring`: the series in `X ⊕ T` whose coefficient at `X^x T^l`, times `h^|x|`, lies in `R`.
* `Charts.IsKeptAxis`: an axis that keeps `R`.
* `Charts.IsKeptAxis.coeff_prod_axisVars_mem`: `h^|x|` clears the coefficients of the monomials in the new variables.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finsupp

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {d : ℕ}
  {L : IntermediateField k (HahnSeries ℝ κ)} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L} {θ : L →ₐ[k] MvPowerSeries Unit L}
  {w : Fin d → MvPowerSeries Unit L}

section Integral

variable {R : Subalgebra k (HahnSeries ℝ κ)} {hRL : R ≤ L.toSubalgebra}

variable (R) in
/-- The series in `X ⊕ T` whose coefficient at `X^x T^l`, times `h^|x|`, lies in `R`. -/
def axisSubring (h : R) : Subring (MvPowerSeries (Fin d ⊕ Unit) L) where
  carrier := {F | ∀ E, (h : HahnSeries ℝ κ) ^ (sumFinsuppEquivProdFinsupp E).1.degree *
    ((coeff E F : L) : HahnSeries ℝ κ) ∈ R}
  mul_mem' {F G} hF hG E := by
    rw [coeff_mul]
    push_cast
    rw [Finset.mul_sum]
    refine sum_mem fun p hp => ?_
    have hdeg : (sumFinsuppEquivProdFinsupp E).1.degree =
        (sumFinsuppEquivProdFinsupp p.1).1.degree + (sumFinsuppEquivProdFinsupp p.2).1.degree := by
      rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hp), Algebra.sumFinsuppEquivProdFinsupp_add,
        Prod.fst_add, map_add]
    rw [hdeg, pow_add]
    convert mul_mem (hF p.1) (hG p.2) using 1
    ring
  one_mem' E := by
    classical
    rw [coeff_one]
    split_ifs with hE
    · subst hE
      simp
    · simp
  add_mem' {F G} hF hG E := by
    rw [map_add, IntermediateField.coe_add, mul_add]
    exact add_mem (hF E) (hG E)
  zero_mem' E := by simp
  neg_mem' {F} hF E := by
    rw [map_neg, IntermediateField.coe_neg, mul_neg]
    exact neg_mem (hF E)

variable (R hRL ξ ε) in
/-- An axis `θ` that keeps `R`: constant coefficient the identity, coefficients of `θ(f)` in `R` for `f ∈ R`, `θ(ξ_i) = ξ_i + λ_i w_i` with `w_i(0) = 0` and the coefficients of `w_i` in `R`, and `θ(h) = h v` with `v(0) = 1` and the coefficients of `v` in `R`. -/
structure IsKeptAxis (h : R) (θ : L →ₐ[k] MvPowerSeries Unit L)
    (w : Fin d → MvPowerSeries Unit L) : Prop where
  constantCoeff_eq : ∀ f, constantCoeff (θ f) = f
  coeff_mem : ∀ f : R, ∀ l, ((coeff l (θ ⟨f, hRL f.2⟩) : L) : HahnSeries ℝ κ) ∈ R
  coord_eq : ∀ i, θ (ξ i) = C (ξ i) + C (coordScale ξ ε i) * w i
  constantCoeff_coord : ∀ i, constantCoeff (w i) = 0
  coeff_coord_mem : ∀ i l, ((coeff l (w i) : L) : HahnSeries ℝ κ) ∈ R
  den : ∃ v : MvPowerSeries Unit L, constantCoeff v = 1 ∧
    (∀ l, ((coeff l v : L) : HahnSeries ℝ κ) ∈ R) ∧ θ ⟨h, hRL h.2⟩ = C ⟨h, hRL h.2⟩ * v

variable {h : R}

theorem rename_inr_mem_axisSubring {p : MvPowerSeries Unit L}
    (hp : ∀ l, ((coeff l p : L) : HahnSeries ℝ κ) ∈ R) :
    rename Sum.inr p ∈ axisSubring (d := d) R h := by
  intro E
  obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
  rw [Equiv.apply_symm_apply]
  classical
  have hc := coeff_rename_inr (σ := Fin d) p x y
  by_cases hx : x = 0
  · subst hx
    rw [show coeff (sumFinsuppEquivProdFinsupp.symm (0, y)) (rename Sum.inr p) = coeff y p from
      hc.trans (ite_eq_left rfl), map_zero, pow_zero, one_mul]
    exact hp y
  · rw [show coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) (rename Sum.inr p) = 0 from
      hc.trans (ite_eq_right hx)]
    simp

theorem inv_axisUnit_coeff_mem (hw0 : ∀ i, constantCoeff (w i) = 0)
    (hwR : ∀ i l, ((coeff l (w i) : L) : HahnSeries ℝ κ) ∈ R) (i : Fin d) (l : Unit →₀ ℕ) :
    ((coeff l (axisUnit ε w i)⁻¹ : L) : HahnSeries ℝ κ) ∈ R := by
  have hconv : ∀ F : MvPowerSeries Unit L, (F : PowerSeries L) ∈ seriesSubring L R →
      ∀ l, ((coeff l F : L) : HahnSeries ℝ κ) ∈ R := fun F hF l => by
    have hl : l = single () (l ()) := by
      ext
      rw [single_eq_same]
    rw [hl]
    exact hF (l ())
  have hc : constantCoeff (axisUnit ε w i) = 1 := by
    simp only [axisUnit, map_add, map_one]
    split_ifs <;> simp [hw0]
  refine hconv _ (mem_seriesSubring_of_mul_eq (F := axisUnit ε w i) (H := 1)
    (MvPowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero)) ?_ (one_mem _)
    (by change constantCoeff (axisUnit ε w i) ≠ 0; rw [hc]; exact one_ne_zero)
    (by change ((constantCoeff (axisUnit ε w i) : L) : HahnSeries ℝ κ)⁻¹ ∈ R; simp [hc])) l
  unfold axisUnit
  refine add_mem (one_mem _) ?_
  split_ifs
  · intro n
    exact hwR i _
  · exact zero_mem _

theorem IsKeptAxis.axisVars_mem (hθ : IsKeptAxis ξ ε R hRL h θ w)
    (hh : IsBallDenominator R hRL q h) (s : Unit ⊕ Fin d) : axisVars ε q w s ∈ axisSubring R h := by
  have hX : ∀ i, X (Sum.inl i) ∈ axisSubring (d := d) R h := fun i => by
    rw [← Algebra.joinAlgHom_C_X (τ := Unit) (R := L) i]
    intro E
    obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
    classical
    rw [Equiv.apply_symm_apply, Algebra.coeff_joinAlgHom, coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs with hx
      · rw [hx, degree_single, pow_one, IntermediateField.coe_one, mul_one]
        exact h.2
      · simp
    · simp
  rcases s with t | i
  · rw [show axisVars ε q w (Sum.inl t) = rename Sum.inr (X t) by rw [rename_X]; rfl]
    exact rename_inr_mem_axisSubring fun l => by
      classical
      rw [coeff_X]
      split_ifs <;> simp
  · rw [axisVars_inr, axisBallVars]
    refine mul_mem (sub_mem (add_mem (hX i) (mul_mem (add_mem (one_mem _) ?_) ?_))
      (rename_inr_mem_axisSubring (hθ.coeff_coord_mem i)))
      (rename_inr_mem_axisSubring (inv_axisUnit_coeff_mem hθ.constantCoeff_coord
        hθ.coeff_coord_mem i))
    · split_ifs
      · exact hX i
      · exact zero_mem _
    · intro E
      obtain ⟨⟨x, y⟩, rfl⟩ := sumFinsuppEquivProdFinsupp.symm.surjective E
      rw [Equiv.apply_symm_apply, Algebra.coeff_joinAlgHom, mapAlgHom_apply, coeff_map]
      exact hh ⟨_, hθ.coeff_coord_mem i y⟩ x

/-- **The denominators of the new variables.** For a kept axis, the coefficient of `X^x T^l` in every monomial in `T` and the `Y_i`, times `h^|x|`, lies in `R`. -/
theorem IsKeptAxis.coeff_prod_axisVars_mem (hθ : IsKeptAxis ξ ε R hRL h θ w)
    (hh : IsBallDenominator R hRL q h) (D : Unit ⊕ Fin d →₀ ℕ) (E : Fin d ⊕ Unit →₀ ℕ) :
    (h : HahnSeries ℝ κ) ^ (sumFinsuppEquivProdFinsupp E).1.degree *
      ((coeff E (D.prod fun s n => axisVars ε q w s ^ n) : L) : HahnSeries ℝ κ) ∈ R := by
  have hm : (D.prod fun s n => axisVars ε q w s ^ n) ∈ axisSubring R h :=
    Subring.prod_mem _ fun s _ => Subring.pow_mem _ (hθ.axisVars_mem hh s) _
  exact hm E

end Integral

end Singularity.Charts
