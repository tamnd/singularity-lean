/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CrossingBlowupTube
import Singularity.Control.CrossingFibreCover

/-!
# The tubes of the closed points of the exceptional line of E6

This file completes Example 7.6.7(1) of Volume 10. Let `p : W = Bl_0 𝔸² → 𝔸²` be the blowup of
the origin with `π = (xy)`, and let `q` be a closed point of the exceptional line `E` other than
the two chart origins. In the chart `y = x y₁`, with coordinates `(x, y₁)`, the line `E` is
`x = 0` with coordinate `v = y₁`, and `q` is `{x = 0, g(y₁) = 0}` for a monic irreducible
`g ∈ k[v]` with `g ≠ v`. The tube of `q`, the set of points of the link centred at `q`, is the open
set `B_q = {w : |x|_w = e^{-1/2}, |G_g|_w < e^{-N/2}}` of Example 7.5.6(6) for `a = 1/2`, where
`G_g = x^N g(y/x)` and `N = deg g` (`Singularity.CrossingBlowup.tube_closedPoint_blowup`).

The proof reads off values on the chart. If the centre of `w` is the point `y` of the chart
`U_τ`, then `h ↦ |h|_w` is a multiplicative function on `k[S_τ]`, with value `< 1` exactly on the
prime `y`, and it extends the values of `w` on the functions of `𝔸²`
(`Singularity.Fan.exists_chartValue`). On the chart, `x y = x² y₁` and `G_g = x^N g(y₁)`
(`Singularity.CrossingBlowup.faceHom_fibreForm`). If the centre is `q`, then `|y₁|_w = 1` since
`g(0) ≠ 0`, so `|x|² = |x y| = e^{-1}` and `|G_g| = e^{-N/2} |g(y₁)| < e^{-N/2}`. Conversely,
`|x| = e^{-1/2}` puts the centre on the orbit of the ray through `(1, 1)`
(`Singularity.CrossingBlowup.tube_blowup`), inside the chart, and then `|x| < 1` and
`|g(y₁)| < 1` put `x` and `g(y₁)` in the prime of the centre.

## Main results

* `Singularity.Fan.exists_chartValue`: the values of a point of the link on a chart containing its
  centre.
* `Singularity.CrossingBlowup.tube_closedPoint_blowup`: Example 7.6.7(1), the tube of a closed
  point `q` of `E` other than the chart origins is `B_q`.
-/

open AlgebraicGeometry CategoryTheory
open scoped Matrix

universe u

namespace Singularity

open Toric

attribute [local instance] isPrime_asIdeal_spec

namespace Fan

variable {r : ℕ} {F : Fan r} {k : Type u} [Field k] {σ : PointedCone ℝ (Fin r → ℝ)}

/-- If the centre of a point `w` of the link of `(X_Σ, p^* π)` is the point `y` of the chart
`U_τ`, then `h ↦ |h|_w` is a multiplicative function on `k[S_τ]` with values in `[0, 1]`,
`< 1` exactly on the prime `y`, and its values on the pullbacks of the functions `f` of `U_σ` are
the values `|f|_{p(w)}`. -/
theorem exists_chartValue (hF : ∀ τ ∈ F.cones, τ ≤ σ) (m₀ : monoid σ)
    (w : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)))
    {τ' : F.cones} {y : toricScheme k (τ' : PointedCone ℝ (Fin r → ℝ))}
    (hy : w.centre = F.ι k τ' y) :
    ∃ v : toricRing k (τ' : PointedCone ℝ (Fin r → ℝ)) →* ℝ, (∀ h, 0 ≤ v h) ∧ (∀ h, v h ≤ 1) ∧
      (∀ h, v h < 1 ↔ h ∈ y.asIdeal) ∧
      ∀ f : toricRing k σ, BethPoint.sectionValue ⊤
        (LinkPoint.comap (F.toricMorphism k σ hF) w).toBethPoint (toricSection k σ f) =
          v (faceHom k (hF τ' τ'.2) f) := by
  have e : Inseparable (F.ι k τ' y) w.centre := Inseparable.of_eq hy.symm
  let φ : toricRing k (τ' : PointedCone ℝ (Fin r → ℝ)) →+*
      (F.toricVariety k).presheaf.stalk w.centre :=
    ((F.toricVariety k).presheaf.stalkSpecializes e.ge).hom.comp
      ((F.chartStalkEquiv k τ' y).symm.toRingHom.comp
        (algebraMap _ (Localization.AtPrime y.asIdeal)))
  refine ⟨⟨⟨fun h => w.seminorm (φ h), by simp⟩, fun a b => by simp⟩, fun h => apply_nonneg w.seminorm (φ h),
    fun h => w.le_one _, fun h => ?_, fun f => ?_⟩
  · have hu : IsUnit (φ h) ↔ IsUnit (algebraMap _ (Localization.AtPrime y.asIdeal) h) := by
      change IsUnit (((F.toricVariety k).presheaf.stalkCongr e).commRingCatIsoToRingEquiv
        ((F.chartStalkEquiv k τ' y).symm (algebraMap _ (Localization.AtPrime y.asIdeal) h))) ↔ _
      rw [isUnit_map_iff, isUnit_map_iff]
    change w.seminorm (φ h) < 1 ↔ _
    rw [BethPoint.seminorm_lt_one_iff w.toBethPoint, hu,
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime y.asIdeal) y.asIdeal h]
    simp [Ideal.primeCompl]
  · rw [sectionValue_comap_toricSection hF m₀ w e.ge f]
    change w.seminorm _ = w.seminorm (φ _)
    congr 1
    simp only [φ, RingHom.comp_apply]
    congr 1
    rw [← chartStalkEquiv_germ_toricSection hF τ' y f]
    simp

end Fan

namespace CrossingBlowup

variable {k : Type u} [Field k]

/-- A character `m` with `m₁ + m₂ ≥ 0` and `m₂ ≥ 0` lies in `S_τ` for the cone
`τ = ⟨(0, 1), (1, 1)⟩` of the chart `(x, y₁)`. -/
theorem mem_monoid_coneLeft {m : Fin 2 → ℤ} (h0 : 0 ≤ m 0 + m 1) (h1 : 0 ≤ m 1) :
    m ∈ monoid coneLeft := by
  change ∀ u ∈ coneLeft, 0 ≤ toReal m ⬝ᵥ u
  intro u hu
  rw [coneLeft, mem_hull_sup_hull_iff] at hu
  obtain ⟨s, t, hs, ht, rfl⟩ := hu
  rw [toReal_zero_one, toReal_one_one, dotProduct_fin_two]
  have h0' : (0 : ℝ) ≤ m 0 + m 1 := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ m 1 := by exact_mod_cast h1
  simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [mul_nonneg ht h0', mul_nonneg hs h1']

/-- The coordinate `x = χ^{(1, 0)}` of the chart `(x, y₁)`. -/
def chartX : monoid coneLeft :=
  ⟨![1, 0], mem_monoid_coneLeft (by simp) (by simp)⟩

/-- The coordinate `y₁ = y/x = χ^{(-1, 1)}` of the chart `(x, y₁)`. -/
def chartY : monoid coneLeft :=
  ⟨![-1, 1], mem_monoid_coneLeft (by simp) (by simp)⟩

/-- The character `y = χ^{(0, 1)}` of `𝔸²`. -/
def charY : monoid quadrant :=
  ⟨![0, 1], (SetLike.ext_iff.1 (monoid_cone_basisVec Finset.univ) _).2 fun i _ => by
    fin_cases i <;> simp⟩

theorem coneLeft_le_quadrant : coneLeft ≤ quadrant :=
  fan.le_of_support_eq support_fan _ coneLeft_mem

theorem faceHom_charX :
    faceHom k coneLeft_le_quadrant (AddMonoidAlgebra.single charX (1 : k)) =
      AddMonoidAlgebra.single chartX 1 := by
  rw [faceHom_single]
  rfl

theorem faceHom_charY :
    faceHom k coneLeft_le_quadrant (AddMonoidAlgebra.single charY (1 : k)) =
      AddMonoidAlgebra.single chartX 1 * AddMonoidAlgebra.single chartY 1 := by
  rw [faceHom_single, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [chartX, chartY, charY]

theorem faceHom_charXY :
    faceHom k coneLeft_le_quadrant (AddMonoidAlgebra.single charXY (1 : k)) =
      AddMonoidAlgebra.single chartX 1 *
        (AddMonoidAlgebra.single chartX 1 * AddMonoidAlgebra.single chartY 1) := by
  rw [faceHom_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    mul_one, mul_one]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [chartX, chartY, charXY]

theorem orthantAlgEquiv_charX :
    orthantAlgEquiv k (AddMonoidAlgebra.single charX 1) = MvPolynomial.X 0 := by
  rw [orthantAlgEquiv_eq, AddMonoidAlgebra.domCongr_single]
  refine congrArg (fun t => MvPolynomial.monomial t (1 : k)) (Finsupp.ext fun i => ?_)
  have h := cast_orthantEquiv_apply charX i
  fin_cases i <;> simp [charX] at h ⊢ <;> exact_mod_cast h

theorem orthantAlgEquiv_charY :
    orthantAlgEquiv k (AddMonoidAlgebra.single charY 1) = MvPolynomial.X 1 := by
  rw [orthantAlgEquiv_eq, AddMonoidAlgebra.domCongr_single]
  refine congrArg (fun t => MvPolynomial.monomial t (1 : k)) (Finsupp.ext fun i => ?_)
  have h := cast_orthantEquiv_apply charY i
  fin_cases i <;> simp [charY] at h ⊢ <;> exact_mod_cast h

/-- `t^N h(s) = H(t s, t)` for the homogenization `H` of `h` in degree `N ≥ deg h`. -/
theorem aeval_homogenize_mul {A : Type*} [CommRing A] [Algebra k A] (s t : A) {h : Polynomial k}
    {N : ℕ} (hN : h.natDegree ≤ N) :
    MvPolynomial.aeval ![t * s, t] (h.homogenize N) = t ^ N * Polynomial.aeval s h := by
  refine Polynomial.induction_with_natDegree_le (fun h => MvPolynomial.aeval ![t * s, t]
    (h.homogenize N) = t ^ N * Polynomial.aeval s h) N (by simp) (fun n c _ hn => ?_)
    (fun f g _ _ hf hg => ?_) h hN
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Polynomial.homogenize_C_mul, Polynomial.homogenize_X_pow hn, Nat.add_sub_cancel_left]
    simp only [map_mul, MvPolynomial.aeval_C, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.aeval_C,
      Polynomial.aeval_X]
    ring
  · rw [Polynomial.homogenize_add, map_add, hf, hg, map_add, mul_add]

/-- On the chart `(x, y₁)` the form `G_g = x^N g(y/x)` of Example 7.5.6(6) at `a = 1/2` is
`x^N g(y₁)`. -/
theorem faceHom_fibreForm (g : Polynomial k) {N : ℕ} (hN : g.natDegree ≤ N) :
    faceHom k coneLeft_le_quadrant ((orthantAlgEquiv k).symm (fibreForm k 1 1 g N)) =
      AddMonoidAlgebra.single chartX 1 ^ N *
        Polynomial.aeval (AddMonoidAlgebra.single chartY (1 : k)) g := by
  have hX : (orthantAlgEquiv k).symm (MvPolynomial.X 0) = AddMonoidAlgebra.single charX 1 := by
    rw [← orthantAlgEquiv_charX, AlgEquiv.symm_apply_apply]
  have hY : (orthantAlgEquiv k).symm (MvPolynomial.X 1) = AddMonoidAlgebra.single charY 1 := by
    rw [← orthantAlgEquiv_charY, AlgEquiv.symm_apply_apply]
  have e := MvPolynomial.comp_aeval_apply (R := k)
    ![(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ 1, MvPolynomial.X 0 ^ 1]
    (orthantAlgEquiv (r := 2) k).symm.toAlgHom (g.homogenize N)
  simp only [AlgEquiv.coe_toAlgHom] at e
  rw [fibreForm, e, MvPolynomial.comp_aeval_apply]
  refine (congrArg (fun v => MvPolynomial.aeval v (g.homogenize N)) (funext fun i => ?_)).trans
    (aeval_homogenize_mul (AddMonoidAlgebra.single chartY (1 : k))
      (AddMonoidAlgebra.single chartX 1) hN)
  fin_cases i
  · simp [hY, faceHom_charY]
  · simp [hX, faceHom_charX]

/-- A monic irreducible `g ≠ v` has `g(0) ≠ 0`. -/
theorem coeff_zero_ne_zero {g : Polynomial k} (hgm : g.Monic) (hgi : Irreducible g)
    (hgX : g ≠ Polynomial.X) : g.coeff 0 ≠ 0 := fun h0 => hgX <| by
  have hX : Polynomial.X ∣ g := Polynomial.X_dvd_iff.2 h0
  exact Polynomial.eq_of_monic_of_associated hgm Polynomial.monic_X
    (associated_of_dvd_dvd (Polynomial.irreducible_X.dvd_symm hgi hX) hX)

/-- **Example 7.6.7(1)** of Volume 10, the closed points of `E`. Let `p : W = Bl_0 𝔸² → 𝔸²` be
the blowup of the origin with `π = (xy)`, and `q = {x = 0, g(y₁) = 0}` a closed point of the
exceptional line `E` in the chart `y = x y₁`, for `g ∈ k[v]` monic irreducible with `g ≠ v`, so
that `q` is not a chart origin. A point `w` of the link is centred at `q` exactly when it lies on
the open set `B_q = {|x| = e^{-1/2}, |G_g| < e^{-N/2}}` of Example 7.5.6(6) for `a = 1/2`, with
`G_g = x^N g(y/x)` and `N = deg g`. -/
theorem tube_closedPoint_blowup {g : Polynomial k} (hgm : g.Monic) (hgi : Irreducible g)
    (hgX : g ≠ Polynomial.X) :
    let p := fan.toricMorphism k quadrant (fan.le_of_support_eq support_fan)
    let π := (toricBoundary k quadrant charXY).comap p
    ∀ w : LinkPoint (fan.toricVariety k) π,
      (∃ y, w.centre = fan.ι k ⟨coneLeft, coneLeft_mem⟩ y ∧
        AddMonoidAlgebra.single chartX 1 ∈ y.asIdeal ∧
        Polynomial.aeval (AddMonoidAlgebra.single chartY (1 : k)) g ∈ y.asIdeal) ↔
      BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
          (toricSection k quadrant (AddMonoidAlgebra.single charX 1)) = Real.exp (-(1 / 2)) ∧
        BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
          (toricSection k quadrant ((orthantAlgEquiv k).symm (fibreForm k 1 1 g g.natDegree))) <
          fibreScale 1 1 g.natDegree := by
  intro p π w
  have hF := fan.le_of_support_eq support_fan
  have hscale : fibreScale 1 1 g.natDegree = Real.exp (-(1 / 2)) ^ g.natDegree := by
    rw [fibreScale, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hval : ∀ {y : toricScheme k coneLeft}, w.centre = fan.ι k ⟨coneLeft, coneLeft_mem⟩ y →
      ∃ v : toricRing k coneLeft →* ℝ, (∀ h, 0 ≤ v h) ∧ (∀ h, v h ≤ 1) ∧
        (∀ h, v h < 1 ↔ h ∈ y.asIdeal) ∧
        BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
          (toricSection k quadrant (AddMonoidAlgebra.single charX 1)) =
            v (AddMonoidAlgebra.single chartX 1) ∧
        v (AddMonoidAlgebra.single chartX 1) *
          (v (AddMonoidAlgebra.single chartX 1) * v (AddMonoidAlgebra.single chartY 1)) =
            Real.exp (-1) ∧
        BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
          (toricSection k quadrant ((orthantAlgEquiv k).symm (fibreForm k 1 1 g g.natDegree))) =
            v (AddMonoidAlgebra.single chartX 1) ^ g.natDegree *
              v (Polynomial.aeval (AddMonoidAlgebra.single chartY (1 : k)) g) := by
    intro y hy
    obtain ⟨v, hv0, hvle, hv1, hv⟩ := Fan.exists_chartValue hF charXY w hy
    refine ⟨v, hv0, hvle, hv1, (hv _).trans (congrArg v faceHom_charX), ?_, ?_⟩
    · have h := (hv (AddMonoidAlgebra.single charXY 1)).symm.trans
        (toricValue_boundary (LinkPoint.comap p w))
      rw [show (⟨coneLeft, coneLeft_mem⟩ : fan.cones).2 = coneLeft_mem from rfl] at h
      rw [← map_mul, ← map_mul]
      exact (congrArg v faceHom_charXY).symm.trans h
    · rw [hv, show hF _ (⟨coneLeft, coneLeft_mem⟩ : fan.cones).2 = coneLeft_le_quadrant from rfl,
        faceHom_fibreForm g le_rfl, map_mul, map_pow]
  constructor
  · rintro ⟨y, hy, hx, hg⟩
    obtain ⟨v, hv0, hvle, hv1, hvx, hxy, hvg⟩ := hval hy
    -- `y₁` is a unit at the centre, since `g(0) ≠ 0`.
    have hy1 : v (AddMonoidAlgebra.single chartY 1) = 1 := by
      refine le_antisymm (hvle _) (not_lt.1 fun h => ?_)
      have hY := (hv1 _).1 h
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := g)
      have e := congrArg (Polynomial.aeval (AddMonoidAlgebra.single chartY (1 : k))) hq
      rw [map_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at e
      have hmem : algebraMap k (toricRing k coneLeft) (g.coeff 0) ∈ y.asIdeal := by
        rw [show algebraMap k (toricRing k coneLeft) (g.coeff 0) =
          Polynomial.aeval (AddMonoidAlgebra.single chartY (1 : k)) g -
            AddMonoidAlgebra.single chartY 1 *
              Polynomial.aeval (AddMonoidAlgebra.single chartY (1 : k)) q by rw [← e]; ring]
        exact sub_mem hg (Ideal.mul_mem_right _ _ hY)
      exact (isPrime_asIdeal_spec y).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        ((isUnit_iff_ne_zero.2 (coeff_zero_ne_zero hgm hgi hgX)).map _))
    have hx2 : v (AddMonoidAlgebra.single chartX 1) = Real.exp (-(1 / 2)) := by
      rw [hy1, mul_one] at hxy
      have e : Real.exp (-1) = Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) := by
        rw [← Real.exp_add]
        norm_num
      rw [e] at hxy
      exact (mul_self_inj (hv0 _) (Real.exp_pos _).le).1 hxy
    refine ⟨hvx.trans hx2, ?_⟩
    rw [hvg, hx2, hscale]
    exact mul_lt_of_lt_one_right (pow_pos (Real.exp_pos _) _) ((hv1 _).2 hg)
  · rintro ⟨hx, hG⟩
    have ha : -Real.log (BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint
        (toricSection k quadrant (AddMonoidAlgebra.single charX 1))) = 1 / 2 := by
      rw [hx, Real.log_exp, neg_neg]
    -- The centre lies on the orbit of the ray through `(1, 1)`, inside the chart `(x, y₁)`.
    have hc := ((tube_blowup k w).2.2.1).2 ha
    have hle : (⟨_, hull_one_one_mem⟩ : fan.cones) ≤ ⟨coneLeft, coneLeft_mem⟩ :=
      Subtype.mk_le_mk.2 (by unfold coneLeft; exact le_sup_right)
    obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.1 (fan.opensRange_ι_mono k hle hc.1)
    obtain ⟨v, -, -, hv1, hvx, -, hvg⟩ := hval hy.symm
    have hX : v (AddMonoidAlgebra.single chartX 1) = Real.exp (-(1 / 2)) := hvx.symm.trans hx
    refine ⟨y, hy.symm, (hv1 _).1 ?_, (hv1 _).1 ?_⟩
    · rw [hX, Real.exp_lt_one_iff]
      norm_num
    · rw [hvg, hscale, hX] at hG
      exact lt_of_mul_lt_mul_left (a := Real.exp (-(1 / 2)) ^ g.natDegree)
        (by rw [mul_one]; exact hG) (pow_nonneg (Real.exp_pos _).le _)

end CrossingBlowup

end Singularity
