/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFun
import Singularity.Charts.Proof.ThetaCommAxis

/-!
# Hensel solutions move by at most the move of the point

Let `p` be a Hensel system over `A` modulo `I`, and let `π`, `π'` be admissible points with
`|π' a - π a| ≤ c` for every `a`, where `c < 1`. The solutions `y` over `π` and `y'` over `π'`
then satisfy `|y' i - y i| ≤ c`. Hence every Henselian function is `1`-Lipschitz in the point.

## Main results

* `HenselSystem.absVal_eval₂_jacobianDet_eq_one`: at a solution over an admissible point, the
  Jacobian determinant has absolute value `1`.
* `HenselSystem.absVal_sub_le_of_isSolution`: solutions move by at most the move of the point.
* `HenselFun.IsHenselFun.absVal_sub_le`: Henselian functions are `1`-Lipschitz in the point.

## The proof

Everything happens in the closed unit ball `𝒪`. Divided differences
(`exists_eval₂_sub_eval₂_eq_sum`) give a matrix `H` over `𝒪` with `H (y' - y) = G^π(y') - G^π(y)`.
The right side is `G^π(y') - G^π'(y')`, of absolute value at most `c`. Since `|y' - y| < 1`, the
matrix `H` agrees with the Jacobian matrix at `y` modulo the open unit ball, so `det H` has
absolute value `1`. Multiplying by the adjugate gives `det H · (y' - y) = adj H · H (y' - y)`, whose
entries have absolute value at most `c`.

This is item B3.5 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal (κ := κ))

variable {A : Type u} [CommRing A] {I : Ideal A}

namespace HenselSystem

variable (p : HenselSystem A I)

/-- **The Jacobian at a solution is a unit.** At a solution `y` over an admissible `π`,
`|J^π(y)| = 1`: the residue `J(y₀)` is invertible modulo `I`, and `y` is within `1` of `π y₀`. -/
theorem absVal_eval₂_jacobianDet_eq_one {π : A →+* Ω} (hπ : IsAdmissiblePoint I π)
    {y : Fin p.m → Ω} (hy : p.IsSolution π y) : absVal (eval₂ π y (jacobianDet p.G)) = 1 := by
  obtain ⟨w, hw⟩ := p.hJ
  set j₀ := π (aeval p.y₀ (jacobianDet p.G))
  have hw' : absVal (j₀ * π w - 1) < 1 := by
    have := hπ.2 _ hw
    rwa [map_sub, map_mul, map_one] at this
  have h1 : absVal (j₀ * π w) = 1 := by
    rw [show j₀ * π w = (j₀ * π w - 1) + 1 by ring,
      Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hj₀ : absVal j₀ = 1 := by
    refine le_antisymm (hπ.1 _) ?_
    calc (1 : ℝ≥0) = absVal j₀ * absVal (π w) := by rw [← map_mul, h1]
      _ ≤ absVal j₀ * 1 := mul_le_mul' le_rfl (hπ.1 w)
      _ = absVal j₀ := mul_one _
  refine (absVal.map_eq_of_sub_lt ?_).trans hj₀
  rw [hj₀, show j₀ = eval₂ π (π ∘ p.y₀) (jacobianDet p.G) from apply_aeval_eq_eval₂ π _ _]
  exact absVal_eval₂_sub_lt hπ.1 (p.absVal_le_one_of_isSolution hπ hy) (fun _ => hπ.1 _) hy.2 _

/-- **Solutions move by at most the move of the point.** If `π`, `π'` are admissible with
`|π' a - π a| ≤ c < 1` for all `a`, then the solutions over `π` and `π'` are within `c`. -/
theorem absVal_sub_le_of_isSolution {π π' : A →+* Ω} (hπ : IsAdmissiblePoint I π)
    (hπ' : IsAdmissiblePoint I π') {c : ℝ≥0} (hc : c < 1) (h : ∀ a, absVal (π' a - π a) ≤ c)
    {y y' : Fin p.m → Ω} (hy : p.IsSolution π y) (hy' : p.IsSolution π' y') (i : Fin p.m) :
    absVal (y' i - y i) ≤ c := by
  classical
  let πO : A →+* 𝒪 := π.codRestrict _ fun a => hπ.1 a
  have hy1 := p.absVal_le_one_of_isSolution hπ hy
  have hy1' := p.absVal_le_one_of_isSolution hπ' hy'
  let yO : Fin p.m → 𝒪 := fun i => ⟨y i, hy1 i⟩
  let yO' : Fin p.m → 𝒪 := fun i => ⟨y' i, hy1' i⟩
  have hcoe : ∀ (z : Fin p.m → 𝒪) q,
      ((eval₂ πO z q : 𝒪) : Ω) = eval₂ π (fun i => (z i : Ω)) q := fun z q =>
    eval₂_comp_left (absVal (κ := κ)).integer.subtype πO z q
  choose D hD1 hD2 using fun i => exists_eval₂_sub_eval₂_eq_sum πO yO' yO (p.G i)
  let H : Matrix (Fin p.m) (Fin p.m) 𝒪 := Matrix.of D
  let d : Fin p.m → 𝒪 := fun j => yO' j - yO j
  -- `H d` is the defect of `y'` over `π`, of absolute value at most `c`.
  have hHd : ∀ k, absVal (((H.mulVec d) k : 𝒪) : Ω) ≤ c := by
    intro k
    have e : H.mulVec d k = eval₂ πO yO' (p.G k) - eval₂ πO yO (p.G k) := (hD1 k).symm
    rw [e, AddSubgroupClass.coe_sub, hcoe, hcoe]
    show absVal (eval₂ π y' (p.G k) - eval₂ π y (p.G k)) ≤ c
    have := (absVal_eval₂_sub_eval₂_le (x := y') (x' := y') hc.le hπ.1 h hy1'
      (fun _ => by simp) (p.G k)).1
    rw [hy.1 k, sub_zero]
    rwa [hy'.1 k, zero_sub, Valuation.map_neg] at this
  -- The differences lie in the open unit ball, so `det H ≡ J^π(y)`.
  have hdm : Ideal.span (Set.range d) ≤ openUnitBall := by
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)
    show absVal (y' j - y j) < 1
    rw [show y' j - y j = (y' j - π' (p.y₀ j)) + (π' (p.y₀ j) - π (p.y₀ j)) -
      (y j - π (p.y₀ j)) by ring]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt
      (max_lt (hy'.2 j) ((h _).trans_lt hc))) (hy.2 j))
  let Jy : Matrix (Fin p.m) (Fin p.m) 𝒪 := Matrix.of fun i j => eval₂ πO yO (pderiv j (p.G i))
  have hJy : Jy.det = eval₂ πO yO (jacobianDet p.G) := by
    rw [jacobianDet, ← coe_eval₂Hom, RingHom.map_det]
    rfl
  have hdet : absVal ((H.det : 𝒪) : Ω) = 1 := by
    have hmap : (Ideal.Quotient.mk openUnitBall).mapMatrix H =
        (Ideal.Quotient.mk openUnitBall).mapMatrix Jy := by
      ext i j
      exact Ideal.Quotient.eq.2 (hdm (hD2 i j))
    have hq : H.det - Jy.det ∈ openUnitBall := by
      rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det, hmap]
    have hJ1 : absVal ((Jy.det : 𝒪) : Ω) = 1 := by
      rw [hJy, hcoe]
      exact p.absVal_eval₂_jacobianDet_eq_one hπ hy
    refine (absVal.map_eq_of_sub_lt (x := ((Jy.det : 𝒪) : Ω)) ?_).trans hJ1
    rw [hJ1]
    exact mem_openUnitBall.1 hq
  -- The adjugate: `det H · d = adj H · (H d)`.
  have hadj : H.det • d = H.adjugate.mulVec (H.mulVec d) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun hadj i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
  have e : absVal (y' i - y i) = absVal (((H.det * d i : 𝒪) : Ω)) := by
    rw [MulMemClass.coe_mul, map_mul, hdet, one_mul]
    rfl
  rw [e, hi, AddSubmonoidClass.coe_finsetSum]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [MulMemClass.coe_mul, map_mul]
  exact (mul_le_mul' (H.adjugate i k).2 (hHd k)).trans_eq (one_mul c)

end HenselSystem

/-- **Henselian functions are `1`-Lipschitz in the point.** If `π`, `π'` are admissible with
`|π' b - π b| ≤ c < 1` for all `b`, then `|f π' - f π| ≤ c`. -/
theorem HenselFun.IsHenselFun.absVal_sub_le {f : (A →+* Ω) → Ω} {a : A}
    (hf : HenselFun.IsHenselFun I f a) {π π' : A →+* Ω} (hπ : IsAdmissiblePoint I π)
    (hπ' : IsAdmissiblePoint I π') {c : ℝ≥0} (hc : c < 1) (h : ∀ b, absVal (π' b - π b) ≤ c) :
    absVal (f π' - f π) ≤ c := by
  obtain ⟨p, z, -, hfz⟩ := hf
  obtain ⟨y, hy⟩ := p.exists_isSolution hπ
  obtain ⟨y', hy'⟩ := p.exists_isSolution hπ'
  rw [hfz π hπ y hy, hfz π' hπ' y' hy']
  exact (absVal_eval₂_sub_eval₂_le hc.le hπ.1 h (p.absVal_le_one_of_isSolution hπ hy)
    (p.absVal_sub_le_of_isSolution hπ hπ' hc h hy hy') z).1

end Singularity.Charts
