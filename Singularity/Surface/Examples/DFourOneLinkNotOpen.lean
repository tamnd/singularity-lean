/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingInterior
import Singularity.Surface.Examples.DFourOneLinkTopology

/-!
# The closed set `C` in the link of `z^2 + x^3 + y^3 = 0` is not open

Handbook: Volume 10, Example 2.5.1, Remark 2.5.3.

Let `k` be a field of characteristic 2 with `ω ∈ k`, `ω^2 + ω + 1 = 0`, and `A = k[x, y, z]/(z^2 + x^3 + y^3)`. Remark 2.5.3 shows that the closed set `C = {w | |z|_w = e^{-3/2}}` of the link (`Singularity.DFourOneIdeal.linkC_eq`) is not open, through a family of points `w_β` that are monomial in the parameters `u, z''` at the crossing point of `Ẽ` and `F_0` on the resolution.

Here the family is written through a ring map `A → k[u, v]`. Put `ε = 1 + u + u^2` and

* `x ↦ u ε v^2`, `y ↦ (1 + u) x` and `z ↦ u^2 ε^2 v^3`.

In characteristic 2, `x^3 + y^3 = x^3 (u + u^2 + u^3) = u^4 ε^4 v^6 = z^2`, so this is a ring map, and `y + x ↦ u x`. For `0 ≤ β ≤ 1`, let `w_β` be the Gauss point of `k[u, v]` over the trivial absolute value with `|u| = e^{-β}` and `|v| = e^{-(1 - β)/2}`. Since `ε` and `1 + u` have constant term `1`, their values are `1`, so

* `|x|_{w_β} = |y|_{w_β} = e^{-β - (1 - β)} = e^{-1}` and `|z|_{w_β} = e^{-3/2 - β/2}`, so `w_β` is a point of the link;
* `|z|_{w_0} = e^{-3/2}`, so `w_0 ∈ C`;
* `|y + x|_{w_β} = e^{-1 - β} < e^{-1}` for `β > 0`, so `w_β ∈ U_0`.

Every value `|f|_{w_β}` is the largest value of the monomials of a polynomial, so it is continuous in `β`, and the map `β ↦ w_β` into the link is continuous (Proposition 7.3.4(1)). So `w_0 ∈ C` is a limit of points of `U_0`, outside `C`, and `C` is not open.

## Main definitions

* `Singularity.DFourOneIdeal.curveMap`: the ring map `A → k[u, v]`.
* `Singularity.DFourOneIdeal.curvePoint`: the point `w_β` of the link, for `β` clamped to `[0, 1]`.

## Main results

* `Singularity.DFourOneIdeal.continuous_curvePoint`: the map `β ↦ w_β` into the link is continuous.
* `Singularity.DFourOneIdeal.curvePoint_zero_mem_linkC`: `w_0` lies in `C`.
* `Singularity.DFourOneIdeal.curvePoint_mem_linkU`: for `β > 0`, `w_β` lies in `U_0`.
* `Singularity.DFourOneIdeal.curvePoint_zero_notMem_interior_linkC`: `w_0` is not an interior point of `C`.
* `Singularity.DFourOneIdeal.not_isOpen_linkC`: Remark 2.5.3, `C` is not open.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial Filter Topology

universe u

namespace Singularity.DFourOneIdeal

variable (k : Type u) [Field k]

/-- The parameter `β` clamped to `[0, 1]`. -/
noncomputable def curveParam (β : ℝ) : ℝ :=
  min (max β 0) 1

theorem curveParam_nonneg (β : ℝ) : 0 ≤ curveParam β :=
  le_min (le_max_right β 0) zero_le_one

theorem curveParam_le_one (β : ℝ) : curveParam β ≤ 1 :=
  min_le_right _ _

theorem continuous_curveParam : Continuous curveParam :=
  (continuous_id.max continuous_const).min continuous_const

theorem curveParam_zero : curveParam 0 = 0 := by
  simp [curveParam]

theorem curveParam_pos {β : ℝ} (hβ : 0 < β) : 0 < curveParam β :=
  lt_min (lt_max_of_lt_left hβ) zero_lt_one

/-- The radii `(e^{-b}, e^{-(1 - b)/2})` of the monomial point `w_b` in `(u, v)`. -/
noncomputable def curveRadii (b : ℝ) : Fin 2 → ℝ :=
  ![Real.exp (-b), Real.exp (-((1 - b) / 2))]

theorem curveRadii_pos (b : ℝ) (i : Fin 2) : 0 < curveRadii b i := by
  fin_cases i <;> simp [curveRadii, Real.exp_pos]

theorem curveRadii_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (i : Fin 2) : curveRadii b i ≤ 1 := by
  fin_cases i
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by linarith)

theorem continuous_curveRadii (i : Fin 2) : Continuous fun b => curveRadii b i := by
  fin_cases i
  · exact Real.continuous_exp.comp (by fun_prop)
  · exact Real.continuous_exp.comp (by fun_prop)

/-- The monomial seminorm of `k[u, v]` with `|u| = e^{-b}` and `|v| = e^{-(1 - b)/2}`: the Gauss seminorm with these radii over the trivial absolute value of `k`. -/
noncomputable def curveGauss (b : ℝ) : MulRingSeminorm (MvPolynomial (Fin 2) k) :=
  open scoped Classical in
  gaussSeminorm 1 (isNonarchimedean_one_mulRingSeminorm k) (curveRadii b) (curveRadii_pos b)

theorem curveGauss_X (b : ℝ) (i : Fin 2) : curveGauss k b (X i) = curveRadii b i :=
  gaussSeminorm_X _ _ _ _ i

theorem curveGauss_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (q : MvPolynomial (Fin 2) k) :
    curveGauss k b q ≤ 1 := by
  classical
  refine gaussSeminorm_le_one _ _ _ _ (fun a => ?_) (curveRadii_le_one hb0 hb1) q
  simp only [MulRingSeminorm.apply_one]
  split_ifs <;> norm_num

/-- For `0 ≤ b ≤ 1`, a polynomial with nonzero constant term has value `1`. -/
theorem curveGauss_eq_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {q : MvPolynomial (Fin 2) k}
    (hq : q.coeff 0 ≠ 0) : curveGauss k b q = 1 := by
  classical
  refine le_antisymm (curveGauss_le_one k hb0 hb1 q) ?_
  have h := le_gaussSeminorm_one (curveRadii b) (curveRadii_pos b) (curveRadii_le_one hb0 hb1) _ hq
  rw [Finsupp.prod_zero_index] at h
  exact h

/-- For every polynomial `q`, the value `|q|_{w_b}` is continuous in `b`. -/
theorem continuous_curveGauss (q : MvPolynomial (Fin 2) k) :
    Continuous fun b => curveGauss k b q := by
  classical
  rcases q.support.eq_empty_or_nonempty with hq | hq
  · have : q = 0 := support_eq_empty.mp hq
    subst this
    simp only [map_zero]
    exact continuous_const
  · simp only [curveGauss, gaussSeminorm_one_eq_sup' _ _ hq]
    refine Continuous.finset_sup'_apply hq fun t _ => ?_
    exact continuous_finsetProd _ fun i _ => (continuous_curveRadii i).pow _

/-- The unit `ε = 1 + u + u^2` of the parametrization. -/
noncomputable def curveUnit : MvPolynomial (Fin 2) k :=
  1 + X 0 + X 0 ^ 2

/-- The image `u ε v^2` of `x`. -/
noncomputable def curveX : MvPolynomial (Fin 2) k :=
  X 0 * curveUnit k * X 1 ^ 2

/-- The image `(1 + u) x` of `y`. -/
noncomputable def curveY : MvPolynomial (Fin 2) k :=
  (1 + X 0) * curveX k

/-- The image `u^2 ε^2 v^3` of `z`. -/
noncomputable def curveZ : MvPolynomial (Fin 2) k :=
  X 0 ^ 2 * curveUnit k ^ 2 * X 1 ^ 3

theorem two_eq_zero_curve [CharP k 2] : (2 : MvPolynomial (Fin 2) k) = 0 := by
  have h : (2 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 2
  rw [← map_ofNat (algebraMap k (MvPolynomial (Fin 2) k)) 2, h, map_zero]

/-- The equation `z^2 + x^3 + y^3 = 0` holds for the images, in characteristic 2. -/
theorem curve_equation [CharP k 2] : curveZ k ^ 2 + curveX k ^ 3 + curveY k ^ 3 = 0 := by
  simp only [curveZ, curveY, curveX, curveUnit]
  linear_combination (X 0 ^ 3 * (1 + X 0 + X 0 ^ 2) ^ 3 * X 1 ^ 6 *
    (1 + 2 * X 0 + 2 * X 0 ^ 2 + X 0 ^ 3) : MvPolynomial (Fin 2) k) * two_eq_zero_curve k

/-- The ring map `A → k[u, v]` with `x ↦ u ε v^2`, `y ↦ (1 + u) x` and `z ↦ u^2 ε^2 v^3`. -/
noncomputable def curveMap [CharP k 2] : coordRing k →+* MvPolynomial (Fin 2) k :=
  liftCoord MvPolynomial.C (curveX k) (curveY k) (curveZ k) (curve_equation k)

/-- The seminorm `f ↦ |f|_{w_b}` on `A`. -/
noncomputable def curveSeminorm [CharP k 2] (b : ℝ) : MulRingSeminorm (coordRing k) :=
  comapSeminorm (curveGauss k b) (curveMap k)

section Values

variable {k} [CharP k 2] {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
include hb0 hb1

omit [CharP k 2] in
theorem curveGauss_unit : curveGauss k b (curveUnit k) = 1 :=
  curveGauss_eq_one k hb0 hb1 (by simp [curveUnit, coeff_X_pow])

omit [CharP k 2] in
theorem curveGauss_one_add : curveGauss k b (1 + X 0) = 1 :=
  curveGauss_eq_one k hb0 hb1 (by simp)

/-- `|x|_{w_b} = e^{-1}`. -/
theorem curveSeminorm_x : curveSeminorm k b (xA k) = Real.exp (-1) := by
  rw [curveSeminorm, comapSeminorm_apply, curveMap, liftCoord_xA, curveX, map_mul, map_mul,
    map_pow, curveGauss_unit hb0 hb1, curveGauss_X, curveGauss_X, mul_one]
  simp only [curveRadii, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `|y|_{w_b} = e^{-1}`. -/
theorem curveSeminorm_y : curveSeminorm k b (yA k) = Real.exp (-1) := by
  have hx := curveSeminorm_x hb0 hb1 (k := k)
  rw [curveSeminorm, comapSeminorm_apply, curveMap, liftCoord_xA] at hx
  rw [curveSeminorm, comapSeminorm_apply, curveMap, liftCoord_yA, curveY, map_mul,
    curveGauss_one_add hb0 hb1, one_mul, hx]

/-- `|z|_{w_b} = e^{-3/2 - b/2}`. -/
theorem curveSeminorm_z : curveSeminorm k b (zA k) = Real.exp (-3 / 2 - b / 2) := by
  rw [curveSeminorm, comapSeminorm_apply, curveMap, liftCoord_zA, curveZ, map_mul, map_mul,
    map_pow, map_pow, map_pow, curveGauss_unit hb0 hb1, curveGauss_X, curveGauss_X, one_pow,
    mul_one]
  simp only [curveRadii, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- `|y + x|_{w_b} = |u x|_{w_b} = e^{-1 - b}`. -/
theorem curveSeminorm_linear (ω : k) :
    curveSeminorm k b (yA k + algebraMap k (coordRing k) ω ^ ((0 : Fin 3) : ℕ) * xA k) =
      Real.exp (-1 - b) := by
  have hx := curveSeminorm_x hb0 hb1 (k := k)
  rw [curveSeminorm, comapSeminorm_apply, curveMap, liftCoord_xA] at hx
  rw [curveSeminorm, comapSeminorm_apply, curveMap, liftCoord_linear]
  have he : curveY k + MvPolynomial.C ω ^ ((0 : Fin 3) : ℕ) * curveX k = X 0 * curveX k := by
    simp only [curveY, Fin.val_zero, pow_zero, one_mul]
    linear_combination curveX k * two_eq_zero_curve k
  rw [he, map_mul, hx, curveGauss_X]
  simp only [curveRadii, Matrix.cons_val_zero]
  rw [← Real.exp_add]
  congr 1
  ring

end Values

variable {k}

theorem exists_curvePoint [CharP k 2] (b : ℝ) :
    ∃ w : LinkPoint (surface k) (idealM k),
      ∀ f, linkValue w f = curveSeminorm k (curveParam b) f := by
  have hb0 := curveParam_nonneg b
  have hb1 := curveParam_le_one b
  refine exists_linkValue_eq _ (fun f => ?_) ?_
  · rw [curveSeminorm, comapSeminorm_apply]
    exact curveGauss_le_one k hb0 hb1 _
  rw [curveSeminorm_x hb0 hb1, curveSeminorm_y hb0 hb1, curveSeminorm_z hb0 hb1, max_self]
  exact max_eq_left (Real.exp_le_exp.mpr (by linarith))

variable (k)

/-- Remark 2.5.3: the point `w_β` of the link of `z^2 + x^3 + y^3 = 0`, the monomial point with `|u| = e^{-β}` and `|v| = e^{-(1 - β)/2}` under `curveMap`, for `β` clamped to `[0, 1]`. -/
noncomputable def curvePoint [CharP k 2] (β : ℝ) : LinkPoint (surface k) (idealM k) :=
  (exists_curvePoint β).choose

theorem linkValue_curvePoint [CharP k 2] (β : ℝ) (f : coordRing k) :
    linkValue (curvePoint k β) f = curveSeminorm k (curveParam β) f :=
  (exists_curvePoint β).choose_spec f

/-- Remark 2.5.3: the map `β ↦ w_β` into the link is continuous. The topology of the link of an affine scheme is that of pointwise convergence on the ring of sections (Proposition 7.3.4(1)), and every value `|f|_{w_β}` is continuous in `β`. -/
theorem continuous_curvePoint [CharP k 2] : Continuous (curvePoint k) := by
  refine LinkPoint.isEmbedding_sectionValue_top.continuous_iff.mpr (continuous_pi fun g => ?_)
  simp only [Function.comp_def]
  have h : ∀ β, BethPoint.sectionValue ⊤ (curvePoint k β).toBethPoint g =
      curveSeminorm k (curveParam β) ((Scheme.ΓSpecIso _).hom.hom g) := fun β => by
    have := linkValue_curvePoint k β ((Scheme.ΓSpecIso _).hom.hom g)
    rwa [linkValue, toSection, Iso.hom_inv_id_apply] at this
  simp only [h, curveSeminorm, comapSeminorm_apply]
  exact (continuous_curveGauss k _).comp continuous_curveParam

variable {k}

/-- Remark 2.5.3: `w_0` lies in `C`, since `|z|_{w_0} = e^{-3/2}`. -/
theorem curvePoint_zero_mem_linkC [CharP k 2] {ω : k} (hω : ω ^ 2 + ω + 1 = 0) :
    curvePoint k 0 ∈ linkC ω := by
  rw [linkC_eq hω]
  change linkValue (curvePoint k 0) (zA k) = _
  rw [linkValue_curvePoint, curveParam_zero, curveSeminorm_z le_rfl zero_le_one]
  norm_num

/-- Remark 2.5.3: for `β > 0`, `w_β` lies in `U_0`, since `|y + x|_{w_β} = e^{-1 - β'} < e^{-1}` with `β' = min(β, 1)`. -/
theorem curvePoint_mem_linkU [CharP k 2] (ω : k) {β : ℝ} (hβ : 0 < β) :
    curvePoint k β ∈ linkU ω 0 := by
  change linkValue (curvePoint k β) _ < _
  rw [linkValue_curvePoint, curveSeminorm_linear (curveParam_nonneg β) (curveParam_le_one β)]
  exact Real.exp_lt_exp.mpr (by linarith [curveParam_pos hβ])

/-- Remark 2.5.3: `w_0` is not an interior point of `C`. It is the limit of the points `w_β`, `β → 0⁺` (`continuous_curvePoint`), which lie in `U_0` and so not in `C`. -/
theorem curvePoint_zero_notMem_interior_linkC [CharP k 2] (ω : k) :
    curvePoint k 0 ∉ interior (linkC ω) := by
  intro h
  have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), curvePoint k β ∈ interior (linkC ω) :=
    nhdsWithin_le_nhds ((continuous_curvePoint k).continuousAt (isOpen_interior.mem_nhds h))
  obtain ⟨β, hβ, hβ0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  exact interior_subset hβ 0 (curvePoint_mem_linkU ω hβ0)

/-- **Remark 2.5.3**: the closed set `C` of the link of `z^2 + x^3 + y^3 = 0` is not open. -/
theorem not_isOpen_linkC [CharP k 2] {ω : k} (hω : ω ^ 2 + ω + 1 = 0) :
    ¬ IsOpen (linkC ω) := fun h =>
  curvePoint_zero_notMem_interior_linkC ω (h.interior_eq.symm ▸ curvePoint_zero_mem_linkC hω)

end Singularity.DFourOneIdeal
