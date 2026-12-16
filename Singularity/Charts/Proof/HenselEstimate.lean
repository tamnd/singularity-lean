/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselExtend
import Singularity.Charts.Proof.HenselSystemValues

/-!
# Estimates for polynomials along a point and the Hensel estimate

Estimates on the closed unit polydisc for polynomials over a ring `B`, evaluated along a ring hom
`φ : B →+* Ω` with `|φ| ≤ 1`, used for the series of a Henselian function (Statement C, R1 row 4
series).

## Main statements

* `Charts.absVal_eval₂_sub_le`: polynomials are `1`-Lipschitz on the closed unit polydisc.
* `Charts.absVal_eval₂_le_of_coeff`: a polynomial with coefficients in the closed ball of radius `r`
  takes values in it on the closed unit polydisc.
* `Charts.absVal_sub_le_of_eval₂_le`: the Hensel estimate `|y - x| ≤ max_i |G_i(x)|` for a solution
  `y` and a point `x` near `φ(y₀)`, when the Jacobian matrix at `y₀` is the identity modulo `J` and
  `φ` is admissible for `J`. It is proved with first order divided differences in `𝒪`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ] {B : Type u} [CommRing B] {m : ℕ}

/-- Polynomials are `1`-Lipschitz on the closed unit polydisc over a point `φ` with `|φ| ≤ 1`.
This generalises `HenselRootLift.absVal_aeval_sub_aeval_le` to `eval₂` along `φ`. -/
theorem absVal_eval₂_sub_le {φ : B →+* HahnSeries ℝ κ} (hφ : ∀ b, absVal (φ b) ≤ 1)
    {x x' : Fin m → HahnSeries ℝ κ} (hx : ∀ k, absVal (x k) ≤ 1) (hx' : ∀ k, absVal (x' k) ≤ 1)
    {r : ℝ≥0} (h : ∀ k, absVal (x k - x' k) ≤ r) (g : MvPolynomial (Fin m) B) :
    absVal (eval₂ φ x g - eval₂ φ x' g) ≤ r := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, sub_self, map_zero]; exact zero_le
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X,
      show eval₂ φ x p * x i - eval₂ φ x' p * x' i =
        (eval₂ φ x p - eval₂ φ x' p) * x i + eval₂ φ x' p * (x i - x' i) by ring]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_right' (hx i)).trans hp
    · exact (mul_le_of_le_one_left' (absVal_eval₂_le_one hφ hx' p)).trans (h i)

/-- A polynomial whose coefficients go into the closed ball of radius `r` goes into it at every
point of the closed unit polydisc. This generalises `HenselRootLift.absVal_eval_le_of_coeff_le` to
`eval₂` along `π`. -/
theorem absVal_eval₂_le_of_coeff {A : Type u} [CommRing A] {e : ℕ}
    {π : A →+* HahnSeries ℝ κ} {σ : Fin e → HahnSeries ℝ κ} (hσ : ∀ i, absVal (σ i) ≤ 1)
    {r : ℝ≥0} {b : MvPolynomial (Fin e) A} (hb : ∀ d, absVal (π (b.coeff d)) ≤ r) :
    absVal (eval₂ π σ b) ≤ r := by
  rw [eval₂_eq']
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right' ?_).trans (hb d)
  rw [map_prod]
  exact Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hσ i) _

/-- **The Hensel estimate.** Let `G` be a square system over `B` whose Jacobian matrix at `y₀` is the
identity modulo `J`, `φ` admissible for `J` and `y` a solution over `φ` near `φ(y₀)`. A point `x`
near `φ(y₀)` with `|G_i(x)| ≤ r` for all `i` is within `r` of `y`. -/
theorem absVal_sub_le_of_eval₂_le {J : Ideal B} {φ : B →+* HahnSeries ℝ κ}
    (hφ : IsAdmissiblePoint J φ) (G : Fin m → MvPolynomial (Fin m) B) {y₀ : Fin m → B}
    (hD : ∀ i j, aeval y₀ (pderiv j (G i)) - (if i = j then 1 else 0) ∈ J)
    {y x : Fin m → HahnSeries ℝ κ} (hy : ∀ i, eval₂ φ y (G i) = 0)
    (hy₀ : ∀ k, absVal (y k - φ (y₀ k)) < 1) (hx : ∀ k, absVal (x k - φ (y₀ k)) < 1)
    {r : ℝ≥0} (hr : ∀ i, absVal (eval₂ φ x (G i)) ≤ r) (k : Fin m) :
    absVal (y k - x k) ≤ r := by
  classical
  have hb : ∀ z : Fin m → HahnSeries ℝ κ, (∀ k, absVal (z k - φ (y₀ k)) < 1) →
      ∀ k, absVal (z k) ≤ 1 := fun z hz k => by
    rw [show z k = (z k - φ (y₀ k)) + φ (y₀ k) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (hz k).le (hφ.1 _))
  have hyx : ∀ k, absVal (y k - x k) < 1 := fun k => by
    rw [show y k - x k = (y k - φ (y₀ k)) - (x k - φ (y₀ k)) by ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt (hy₀ k) (hx k))
  -- Divided differences in the closed unit ball `𝒪`.
  let φO : B →+* (absVal (κ := κ)).integer := φ.codRestrict _ hφ.1
  let yO : Fin m → (absVal (κ := κ)).integer := fun k => ⟨y k, hb y hy₀ k⟩
  let xO : Fin m → (absVal (κ := κ)).integer := fun k => ⟨x k, hb x hx k⟩
  have hcoe : ∀ (z : Fin m → (absVal (κ := κ)).integer) (g : MvPolynomial (Fin m) B),
      ((eval₂ φO z g : (absVal (κ := κ)).integer) : HahnSeries ℝ κ) =
        eval₂ φ (fun i => (z i : HahnSeries ℝ κ)) g := fun z g =>
    eval₂_comp_left (absVal (κ := κ)).integer.subtype φO z g
  choose h hh1 hh2 using fun i => exists_eval₂_sub_eval₂_eq_sum φO yO xO (G i)
  have hspan : Ideal.span (Set.range fun k => yO k - xO k) ≤ openUnitBall :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun k => mem_openUnitBall.2 (hyx k))
  -- The matrix `h` is the identity up to `< 1`.
  have hδ : ∀ i j, absVal ((h i j : HahnSeries ℝ κ) - if i = j then 1 else 0) < 1 := by
    intro i j
    have h1 : absVal ((h i j : HahnSeries ℝ κ) - eval₂ φ x (pderiv j (G i))) < 1 := by
      have h0 := mem_openUnitBall.1 (hspan (hh2 i j))
      push_cast at h0
      rwa [hcoe] at h0
    have h2 : absVal (eval₂ φ x (pderiv j (G i)) - φ (aeval y₀ (pderiv j (G i)))) < 1 := by
      rw [HenselSystem.apply_aeval_eq_eval₂]
      exact absVal_eval₂_sub_lt hφ.1 (hb x hx) (fun k => hφ.1 _) hx _
    have h3 : absVal (φ (aeval y₀ (pderiv j (G i))) - if i = j then 1 else 0) < 1 := by
      have h0 := hφ.2 _ (hD i j)
      rwa [map_sub, apply_ite φ, map_one, map_zero] at h0
    rw [show (h i j : HahnSeries ℝ κ) - (if i = j then 1 else 0) =
      ((h i j : HahnSeries ℝ κ) - eval₂ φ x (pderiv j (G i))) +
        ((eval₂ φ x (pderiv j (G i)) - φ (aeval y₀ (pderiv j (G i)))) +
          (φ (aeval y₀ (pderiv j (G i))) - if i = j then 1 else 0)) by ring]
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt h1 ((Valuation.map_add _ _ _).trans_lt (max_lt h2 h3)))
  -- `y - x = -G(x) - (h - 1)(y - x)`.
  have hlin : ∀ i, y i - x i = -eval₂ φ x (G i) -
      ∑ j, ((h i j : HahnSeries ℝ κ) - if i = j then 1 else 0) * (y j - x j) := by
    intro i
    have e1 := congrArg (fun t : (absVal (κ := κ)).integer => (t : HahnSeries ℝ κ)) (hh1 i)
    push_cast at e1
    simp only [hcoe] at e1
    change eval₂ φ y (G i) - eval₂ φ x (G i) = ∑ j, (h i j : HahnSeries ℝ κ) * (y j - x j) at e1
    rw [show ∑ j, ((h i j : HahnSeries ℝ κ) - if i = j then 1 else 0) * (y j - x j) =
      ∑ j, (h i j : HahnSeries ℝ κ) * (y j - x j) - (y i - x i) by
        simp [sub_mul, Finset.sum_sub_distrib], ← e1, hy i]
    ring
  -- A coordinate where `|y - x|` is largest.
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => absVal (y k - x k))
    ⟨k, Finset.mem_univ k⟩
  refine (hk₀ k (Finset.mem_univ k)).trans (not_lt.1 fun hlt => ?_)
  have hpos : 0 < absVal (y k₀ - x k₀) := lt_of_le_of_lt zero_le hlt
  have hsum : absVal (∑ j, ((h k₀ j : HahnSeries ℝ κ) - if k₀ = j then 1 else 0) * (y j - x j)) <
      absVal (y k₀ - x k₀) := Valuation.map_sum_lt _ hpos.ne' fun j _ => by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (hk₀ j (Finset.mem_univ j))).trans_lt
      (mul_lt_of_lt_one_left hpos (hδ k₀ j))
  have hG : absVal (-eval₂ φ x (G k₀)) < absVal (y k₀ - x k₀) := by
    rw [Valuation.map_neg]
    exact (hr k₀).trans_lt hlt
  have h1 := (Valuation.map_sub _ _ _).trans_lt (max_lt hG hsum)
  rw [← hlin k₀] at h1
  exact lt_irrefl _ h1

end Singularity.Charts
