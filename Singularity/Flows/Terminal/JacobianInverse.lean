/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Terminal.DetBound

/-!
# The inverse of the Jacobian of a flow near its radius

A step of the route from Statement F to Statement T (Question 25.2.2 of Volume 10 of the handbook, Section 19.3), part 3c-2b of item T4. Let `θ` be an approximate additive flow of radius `Λ` whose defect is bounded by `c₀ |g|`, and let `τ` be a `κ`-near-orthogonal `p`-basis of `K` with `n` members, where `κ^{2n + 2} c₀ < 1`. Let `J` be the Jacobian of `θ` along `τ` and `d = det J`.

Conjugating by the diagonal matrix of the `τ_i` gives the normalized Jacobian `N_{ij} = τ_i⁻¹ τ_j ∂_j θ(τ_i)`, which has determinant `d`. By the Hasse bound its entries are bounded by `κ^2` at `Λ`. The same holds for the double flow `Θ` and for `θ(s + t)`, and the two normalized Jacobians differ by at most `κ^2 c₀`, since `θ` is almost additive. So their determinants differ by at most `κ^{2n + 2} c₀ < 1`. Since `det J_Θ = θ^{(t)}(d) d(t)`, the coefficients of `s^M t^M` give the hypothesis of the dominance lemma, and so `|d_m| Λ^m < 1` for every `m > 0`.

If the `θ(τ_i)` are overconvergent, this persists slightly above `Λ`: for every radius `ρ > Λ` close enough to `Λ`, the series `d⁻¹` is bounded by `1` at `ρ`, and `J` has an inverse `G` with `|G_{ij}|_ρ ≤ κ^{2n} |τ_i| / |τ_j|`.

## Main definitions

* `Singularity.IsRingPBasis.normJacobian`: the normalized Jacobian.
* `Singularity.IsRingPBasis.flowDet`: the determinant of the Jacobian of a flow.
* `Singularity.addSubst`: the substitution `u ↦ s + t` as a ring map.

## Main results

* `Singularity.IsRingPBasis.det_normJacobian`: the normalized Jacobian has the determinant of the Jacobian.
* `Singularity.IsNearOrthogonalPBasis.valuation_coeff_flowDet_lt_one`: `|d_m| Λ^m < 1` for `m > 0`.
* `Singularity.IsNearOrthogonalPBasis.eventually_seriesBdd_inv_flowDet`: `d⁻¹` is bounded by `1` near `Λ`.
* `Singularity.IsNearOrthogonalPBasis.eventually_exists_inverse`: the inverse of the Jacobian near `Λ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Finset Filter Topology

noncomputable section

namespace Singularity

open scoped NNReal

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0}

/-- A series in one variable bounded by `B` at a radius `ρ₁ > Λ` has `|f_m| Λ^m → 0`. -/
theorem tendsto_coeff_mul_pow_of_seriesBdd {Λ ρ₁ B : ℝ≥0} (hρ₁ : Λ < ρ₁) {f : PowerSeries K}
    (hf : SeriesBdd (σ := Unit) v ρ₁ B f) :
    Tendsto (fun m => v (PowerSeries.coeff m f) * Λ ^ m) atTop (𝓝 0) := by
  rw [seriesBdd_powerSeries_iff] at hf
  have hρ0 : 0 < ρ₁ := (show (0 : ℝ≥0) ≤ Λ from zero_le).trans_lt hρ₁
  have h := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ((div_lt_one hρ0).2 hρ₁)).const_mul B
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => ?_
  calc v (PowerSeries.coeff m f) * Λ ^ m = v (PowerSeries.coeff m f) * ρ₁ ^ m * (Λ / ρ₁) ^ m := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ Λ hρ0.ne']
    _ ≤ B * (Λ / ρ₁) ^ m := mul_le_mul_of_nonneg_right (hf m) zero_le

section AddSubst

theorem hasSubst_inl_add_inr : HasSubst (fun _ : Unit =>
    (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

/-- The substitution `u ↦ s + t` as a ring map `K[[u]] → K[[s, t]]`, where `s = X (inl ())` and `t = X (inr ())`. -/
def addSubst : MvPowerSeries Unit K →+* MvPowerSeries (Unit ⊕ Unit) K :=
  (substAlgHom (R := K) (hasSubst_inl_add_inr (K := K))).toRingHom

theorem addSubst_apply (f : MvPowerSeries Unit K) :
    addSubst f =
      subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K)) f := by
  rw [addSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

/-- The coefficient of `s^a t^b` in `f(s + t)` is `C(a + b, b) f_{a + b}`. -/
theorem coeff_addSubst (f : MvPowerSeries Unit K) (n : Unit ⊕ Unit →₀ ℕ) :
    coeff n (addSubst f) = ((n (Sum.inl ()) + n (Sum.inr ())).choose (n (Sum.inr ())) : K) *
      PowerSeries.coeff (n (Sum.inl ()) + n (Sum.inr ())) f := by
  conv_lhs => rw [eq_sumSplit_symm n]
  rw [addSubst_apply, coeff_subst_inl_add_inr, coeff_powerSeries, Finsupp.single_eq_same]

/-- The substitution `u ↦ s + t` keeps a bound at the radius `ρ`. -/
theorem SeriesBdd.addSubst {ρ B : ℝ≥0} {f : MvPowerSeries Unit K} (hf : SeriesBdd v ρ B f) :
    SeriesBdd v ρ B (addSubst f) := by
  have hv : ∀ m : ℕ, v (m : K) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (v.map_add _ _).trans (max_le ih v.map_one.le)
  intro n
  have h := hf (Finsupp.single () (n (Sum.inl ()) + n (Sum.inr ())))
  rw [coeff_powerSeries, degree_unit, Finsupp.single_eq_same] at h
  rw [coeff_addSubst, degree_unit_sum, v.map_mul, mul_assoc]
  calc _ ≤ 1 * B := mul_le_mul' (hv _) h
    _ = B := one_mul B

end AddSubst

section Normalized

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP K p]
  {τ : ι → K} {σ : Type*}

/-- The normalized Jacobian `τ_i⁻¹ τ_j ∂_j φ(τ_i)` of a ring map `φ : K → K[[X]]` along the `p`-basis `τ`. -/
def IsRingPBasis.normJacobian (hτ : IsRingPBasis p τ) (φ : K →+* MvPowerSeries σ K) :
    Matrix ι ι (MvPowerSeries σ K) :=
  fun i j => C (τ i)⁻¹ * (C (τ j) * hτ.flowJacobian φ i j)

/-- The determinant of the Jacobian of a flow `θ : K → K⟦X⟧` along the `p`-basis `τ`. -/
def IsRingPBasis.flowDet (hτ : IsRingPBasis p τ) (θ : K →+* PowerSeries K) : PowerSeries K :=
  (hτ.flowJacobian θ).det

theorem IsRingPBasis.normJacobian_eq (hτ : IsRingPBasis p τ) (φ : K →+* MvPowerSeries σ K) :
    hτ.normJacobian φ = Matrix.diagonal (fun i => C (τ i)⁻¹) * hτ.flowJacobian φ *
      Matrix.diagonal (fun j => C (τ j)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, IsRingPBasis.normJacobian]
  ring

theorem diagonal_C_mul_diagonal_C_inv (hτ0 : ∀ i, τ i ≠ 0) :
    Matrix.diagonal (fun i => (C (τ i) : MvPowerSeries σ K)) *
      Matrix.diagonal (fun i => C (τ i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← map_mul, mul_inv_cancel₀ (hτ0 i), map_one]

theorem diagonal_C_inv_mul_diagonal_C (hτ0 : ∀ i, τ i ≠ 0) :
    Matrix.diagonal (fun i => (C (τ i)⁻¹ : MvPowerSeries σ K)) *
      Matrix.diagonal (fun i => C (τ i)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← map_mul, inv_mul_cancel₀ (hτ0 i), map_one]

/-- The normalized Jacobian has the determinant of the Jacobian. -/
theorem IsRingPBasis.det_normJacobian (hτ : IsRingPBasis p τ) (hτ0 : ∀ i, τ i ≠ 0)
    (φ : K →+* MvPowerSeries σ K) : (hτ.normJacobian φ).det = (hτ.flowJacobian φ).det := by
  rw [hτ.normJacobian_eq, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    diagonal_C_inv_mul_diagonal_C hτ0, Matrix.det_one, one_mul]

variable {v : Valuation K ℝ≥0} {κ : ℝ≥0}

/-- **The Hasse bound for the normalized Jacobian**: if `|F|_ρ ≤ B |τ_i|`, then `|τ_i⁻¹ τ_j ∂_j F|_ρ ≤ κ^2 B`. -/
theorem IsNearOrthogonalPBasis.seriesBdd_normDeriv (hτ : IsNearOrthogonalPBasis p v κ τ)
    (hκ : 1 ≤ κ) {ρ B : ℝ≥0} {F : MvPowerSeries σ K} (i j : ι)
    (hF : SeriesBdd v ρ (B * v (τ i)) F) :
    SeriesBdd v ρ (κ ^ 2 * B)
      (C (τ i)⁻¹ * (C (τ j) * coeffDeriv (hτ.1.isRingPBasis.pderiv j) F)) := by
  have hv : v (τ i) ≠ 0 := (Valuation.ne_zero_iff v).2 (hτ.1.ne_zero i)
  refine ((seriesBdd_C ρ (τ i)⁻¹).mul (hτ.seriesBdd_coeffDeriv hκ hF j)).mono (le_of_eq ?_)
  rw [map_inv₀]
  calc (v (τ i))⁻¹ * (κ ^ 2 * (B * v (τ i))) = κ ^ 2 * B * ((v (τ i))⁻¹ * v (τ i)) := by ring
    _ = κ ^ 2 * B := by rw [inv_mul_cancel₀ hv, mul_one]

theorem IsNearOrthogonalPBasis.seriesBdd_normJacobian (hτ : IsNearOrthogonalPBasis p v κ τ)
    (hκ : 1 ≤ κ) {φ : K →+* MvPowerSeries σ K} {ρ B : ℝ≥0}
    (hφ : ∀ i, SeriesBdd v ρ (B * v (τ i)) (φ (τ i))) (i j : ι) :
    SeriesBdd v ρ (κ ^ 2 * B) (hτ.1.isRingPBasis.normJacobian φ i j) :=
  hτ.seriesBdd_normDeriv hκ i j (hφ i)

/-- If every `φ(τ_i)` is bounded at `ρ`, the normalized Jacobian has entries bounded by a single `β ≥ 1`. -/
theorem IsNearOrthogonalPBasis.exists_seriesBdd_normJacobian (hτ : IsNearOrthogonalPBasis p v κ τ)
    (hκ : 1 ≤ κ) {φ : K →+* MvPowerSeries σ K} {ρ B : ℝ≥0}
    (hφ : ∀ i, SeriesBdd v ρ B (φ (τ i))) :
    ∃ β : ℝ≥0, 1 ≤ β ∧ ∀ i j, SeriesBdd v ρ β (hτ.1.isRingPBasis.normJacobian φ i j) := by
  have hφ' : ∀ i, SeriesBdd v ρ ((∑ k, B / v (τ k)) * v (τ i)) (φ (τ i)) := by
    intro i
    have hv : v (τ i) ≠ 0 := (Valuation.ne_zero_iff v).2 (hτ.1.ne_zero i)
    refine (hφ i).mono ?_
    calc B = B / v (τ i) * v (τ i) := (div_mul_cancel₀ B hv).symm
      _ ≤ (∑ k, B / v (τ k)) * v (τ i) := mul_le_mul_of_nonneg_right
          (single_le_sum (f := fun k => B / v (τ k)) (fun _ _ => zero_le) (mem_univ i)) zero_le
  exact ⟨max 1 (κ ^ 2 * ∑ k, B / v (τ k)), le_max_left _ _,
    fun i j => (hτ.seriesBdd_normJacobian hκ hφ' i j).mono (le_max_right _ _)⟩

end Normalized

section Flow

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [CharP K p]
  {τ : ι → K} {κ Λ : ℝ≥0} {θ : K →+* PowerSeries K}

/-- The normalized Jacobian of `θ(s + t)` is the normalized Jacobian of `θ` evaluated at `s + t`. -/
theorem IsRingPBasis.map_addSubst_normJacobian (hτ : IsRingPBasis p τ) :
    addSubst.mapMatrix (hτ.normJacobian θ) = hτ.normJacobian (addSubst.comp θ) := by
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, IsRingPBasis.normJacobian,
    IsRingPBasis.flowJacobian, map_mul,
    RingHom.comp_apply, addSubst_apply, subst_C, coeffDeriv_subst_add]

/-- The double flow minus `θ(s + t)` is bounded by `c₀ |g|` at `Λ`, if the defect is. -/
theorem seriesBdd_doubleFlow_sub_addSubst {c₀ : ℝ≥0}
    (hc₀ : ∀ (g : K) (l m : ℕ), v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c₀ * v g)
    (g : K) : SeriesBdd v Λ (c₀ * v g) (doubleFlow θ g - addSubst (θ g)) := by
  intro n
  rw [map_sub, coeff_doubleFlow, coeff_addSubst, degree_unit_sum,
    add_comm (n (Sum.inl ())) (n (Sum.inr ())), Nat.choose_symm_add]
  exact hc₀ g _ _

omit [DecidableEq ι] in
/-- Near its radius, an approximate additive flow keeps the bound `|θ(g)|_ρ ≤ |g|` for an element `g` with `θ(g)` overconvergent. -/
theorem IsApproximateAdditiveFlow.eventually_seriesBdd_flow (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {g : K} (hg : IsOverconvergent (σ := Unit) v Λ (θ g)) :
    ∀ᶠ ρ in 𝓝[>] Λ, SeriesBdd (σ := Unit) v ρ (v g) (θ g) := by
  rcases eq_or_ne g 0 with rfl | hg0
  · refine Eventually.of_forall fun ρ => ?_
    simpa using (SeriesBdd.zero (v := v) (ρ := ρ) (B := 0) (σ := Unit))
  obtain ⟨ρ₁, hρ₁, B, hB⟩ := hg
  obtain ⟨s, hs, h⟩ := hθ.isSeriesContraction.strict g hg0
  filter_upwards [eventually_seriesBdd (σ := Unit) (v := v) (max B (v g)) hθ.pos hρ₁ hs]
    with ρ hρ
  have h1 := (hρ _ h (hB.sub (seriesBdd_C ρ₁ g))).add (seriesBdd_C ρ g)
  rw [sub_add_cancel, max_self] at h1
  exact h1

variable {v : Valuation K ℝ≥0}

/-- **The determinant of the Jacobian is dominated by its constant term** at the radius `Λ`. Let `θ` be an approximate additive flow of radius `Λ` whose defect is bounded by `c₀ |g|`, and `τ` a `κ`-near-orthogonal `p`-basis with `n` members and `κ^{2n + 2} c₀ < 1`, such that the `θ(τ_i)` are overconvergent. Then `|d_m| Λ^m < 1` for every `m > 0`, where `d` is the determinant of the Jacobian. -/
theorem IsNearOrthogonalPBasis.valuation_coeff_flowDet_lt_one
    (hτ : IsNearOrthogonalPBasis p v κ τ) (hκ : 1 ≤ κ) (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {c₀ : ℝ≥0}
    (hc₀ : ∀ (g : K) (l m : ℕ), v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c₀ * v g)
    (hκc : κ ^ (2 * Fintype.card ι + 2) * c₀ < 1)
    (hover : ∀ i, IsOverconvergent (σ := Unit) v Λ (θ (τ i))) :
    ∀ m, 0 < m → v (PowerSeries.coeff m (hτ.1.isRingPBasis.flowDet θ)) * Λ ^ m < 1 := by
  set hR := hτ.1.isRingPBasis
  have hτ0 : ∀ i, τ i ≠ 0 := hτ.1.ne_zero
  have hd : PowerSeries.constantCoeff (hR.flowDet θ) = 1 :=
    hR.constantCoeff_det_flowJacobian hθ.constantCoeff_eq
  -- the terms of `d` tend to `0` at `Λ`
  obtain ⟨ρ₁, hρ₁, B, hB⟩ := IsOverconvergent.exists_finset univ fun i _ => hover i
  obtain ⟨β, -, hβ⟩ := hτ.exists_seriesBdd_normJacobian hκ (φ := θ) fun i => hB i (mem_univ i)
  have htends : Tendsto (fun m => v (PowerSeries.coeff m (hR.flowDet θ)) * Λ ^ m) atTop (𝓝 0) := by
    refine tendsto_coeff_mul_pow_of_seriesBdd hρ₁ (B := β ^ Fintype.card ι) ?_
    have := SeriesBdd.det hβ
    rwa [hR.det_normJacobian hτ0] at this
  -- the determinants of `J_Θ` and of `J(s + t)` are close at `Λ`
  have hΘ : ∀ i, SeriesBdd v Λ (1 * v (τ i)) (doubleFlow θ (τ i)) := fun i => by
    rw [one_mul]
    exact hθ.isSeriesContraction_doubleFlow.seriesBdd (τ i)
  have h0 : ∀ i, SeriesBdd v Λ (1 * v (τ i)) ((addSubst.comp θ) (τ i)) := fun i => by
    rw [one_mul, RingHom.comp_apply]
    exact (hθ.isSeriesContraction.seriesBdd (τ i)).addSubst
  have hdiff := SeriesBdd.det_sub_det (one_le_pow₀ hκ)
    (fun i j => (hτ.seriesBdd_normJacobian hκ hΘ i j).mono (mul_one _).le)
    (fun i j => (hτ.seriesBdd_normJacobian hκ h0 i j).mono (mul_one _).le)
    (ε := κ ^ 2 * c₀) fun i j => by
      have h := hτ.seriesBdd_normDeriv hκ i j (seriesBdd_doubleFlow_sub_addSubst hc₀ (τ i))
      rw [map_sub, mul_sub, mul_sub] at h
      exact h
  rw [hR.det_normJacobian hτ0 (doubleFlow θ), ← hR.map_addSubst_normJacobian, ← RingHom.map_det,
    hR.det_normJacobian hτ0 θ, hR.det_flowJacobian_doubleFlow] at hdiff
  have hX : ∀ M : ℕ, v (PowerSeries.coeff M (θ (PowerSeries.coeff M (hR.flowDet θ)) *
      hR.flowDet θ) - ((2 * M).choose M : K) * PowerSeries.coeff (2 * M) (hR.flowDet θ)) *
        Λ ^ (2 * M) < 1 := by
    intro M
    have h := hdiff ((sumSplit Unit Unit).symm (Finsupp.single () M, Finsupp.single () M))
    rw [map_sub, coeff_extendCoeffwise_mul_sumFlatten_C, AddEquiv.apply_symm_apply, addSubst_apply,
      coeff_subst_inl_add_inr, sumSplit_symm_single, degree_unit_sum] at h
    simp only [coeff_powerSeries, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      reduceCtorEq, ite_false, add_zero, zero_add, ← two_mul] at h
    change v (PowerSeries.coeff M (θ (PowerSeries.coeff M (hR.flowJacobian θ).det) *
      (hR.flowJacobian θ).det) - ((2 * M).choose M : K) *
        PowerSeries.coeff (2 * M) (hR.flowJacobian θ).det) * Λ ^ (2 * M) < 1
    refine h.trans_lt (lt_of_eq_of_lt ?_ hκc)
    rw [← pow_mul, pow_add, mul_assoc]
  exact valuation_coeff_mul_pow_lt_one hθ.constantCoeff_eq hθ.lt hd htends hX

/-- **The inverse determinant is bounded near the radius.** Under the hypotheses of `valuation_coeff_flowDet_lt_one`, for every radius `ρ > Λ` close enough to `Λ` the series `d⁻¹` is bounded by `1` at `ρ`. -/
theorem IsNearOrthogonalPBasis.eventually_seriesBdd_inv_flowDet
    (hτ : IsNearOrthogonalPBasis p v κ τ) (hκ : 1 ≤ κ) (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {c₀ : ℝ≥0}
    (hc₀ : ∀ (g : K) (l m : ℕ), v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c₀ * v g)
    (hκc : κ ^ (2 * Fintype.card ι + 2) * c₀ < 1)
    (hover : ∀ i, IsOverconvergent (σ := Unit) v Λ (θ (τ i))) :
    ∀ᶠ ρ in 𝓝[>] Λ, SeriesBdd (σ := Unit) v ρ 1 (hτ.1.isRingPBasis.flowDet θ)⁻¹ := by
  set hR := hτ.1.isRingPBasis
  have hτ0 : ∀ i, τ i ≠ 0 := hτ.1.ne_zero
  have hd : PowerSeries.constantCoeff (hR.flowDet θ) = 1 :=
    hR.constantCoeff_det_flowJacobian hθ.constantCoeff_eq
  obtain ⟨ρ₁, hρ₁, B, hB⟩ := IsOverconvergent.exists_finset univ fun i _ => hover i
  obtain ⟨β, -, hβ⟩ := hτ.exists_seriesBdd_normJacobian hκ (φ := θ) fun i => hB i (mem_univ i)
  have hd₁ : SeriesBdd (σ := Unit) v ρ₁ (β ^ Fintype.card ι) (hR.flowDet θ) := by
    have := SeriesBdd.det hβ
    rwa [hR.det_normJacobian hτ0] at this
  have hlt := hτ.valuation_coeff_flowDet_lt_one hκ hθ hc₀ hκc hover
  obtain ⟨s, hs, hsle⟩ :=
    exists_lt_of_tendsto one_pos hlt (tendsto_coeff_mul_pow_of_seriesBdd hρ₁ hd₁)
  have hsub : SeriesBdd (σ := Unit) v Λ s (hR.flowDet θ - 1) := by
    rw [seriesBdd_powerSeries_iff]
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, hd, map_one, sub_self,
        v.map_zero, zero_mul]
      exact zero_le
    · simp only [map_sub, PowerSeries.coeff_one, hm.ne', ite_false, sub_zero]
      exact hsle m hm
  filter_upwards [eventually_seriesBdd (σ := Unit) (v := v) (max (β ^ Fintype.card ι) 1) hθ.pos hρ₁
    hs] with ρ hρ
  exact seriesBdd_inv hd (hρ _ hsub (hd₁.sub SeriesBdd.one))

/-- **The inverse of the Jacobian near the radius.** Under the hypotheses of `valuation_coeff_flowDet_lt_one`, for every radius `ρ > Λ` close enough to `Λ` the Jacobian `J` of `θ` along `τ` has a two-sided inverse `G` with `|G_{ij}|_ρ ≤ κ^{2n} |τ_i| / |τ_j|`. -/
theorem IsNearOrthogonalPBasis.eventually_exists_inverse
    (hτ : IsNearOrthogonalPBasis p v κ τ) (hκ : 1 ≤ κ) (hθ : IsApproximateAdditiveFlow p v θ Λ)
    {c₀ : ℝ≥0}
    (hc₀ : ∀ (g : K) (l m : ℕ), v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c₀ * v g)
    (hκc : κ ^ (2 * Fintype.card ι + 2) * c₀ < 1)
    (hover : ∀ i, IsOverconvergent (σ := Unit) v Λ (θ (τ i))) :
    ∀ᶠ ρ in 𝓝[>] Λ, ∃ G : Matrix ι ι (MvPowerSeries Unit K),
      hτ.1.isRingPBasis.flowJacobian θ * G = 1 ∧ G * hτ.1.isRingPBasis.flowJacobian θ = 1 ∧
      ∀ i j, SeriesBdd v ρ (κ ^ (2 * Fintype.card ι) * v (τ i) / v (τ j)) (G i j) := by
  set hR := hτ.1.isRingPBasis
  have hτ0 : ∀ i, τ i ≠ 0 := hτ.1.ne_zero
  have hd : PowerSeries.constantCoeff (hR.flowDet θ) = 1 :=
    hR.constantCoeff_det_flowJacobian hθ.constantCoeff_eq
  filter_upwards [hτ.eventually_seriesBdd_inv_flowDet hκ hθ hc₀ hκc hover,
    (eventually_all (ι := ι)).2 fun i => hθ.eventually_seriesBdd_flow (hover i)] with ρ he hθρ
  set J := hR.flowJacobian θ
  set N := hR.normJacobian θ
  set D : Matrix ι ι (MvPowerSeries Unit K) := Matrix.diagonal fun i => C (τ i)
  set E : Matrix ι ι (MvPowerSeries Unit K) := Matrix.diagonal fun i => C (τ i)⁻¹
  set e : MvPowerSeries Unit K := (hR.flowDet θ)⁻¹
  have hDE : D * E = 1 := diagonal_C_mul_diagonal_C_inv hτ0
  have hED : E * D = 1 := diagonal_C_inv_mul_diagonal_C hτ0
  have hN : N = E * J * D := hR.normJacobian_eq θ
  have hJ : J = D * N * E := by
    rw [hN]
    simp only [← Matrix.mul_assoc]
    rw [hDE, Matrix.one_mul, Matrix.mul_assoc, hDE, Matrix.mul_one]
  have hed : e * N.det = 1 := by
    rw [show N.det = J.det from hR.det_normJacobian hτ0 θ]
    exact PowerSeries.inv_mul_cancel _ (by rw [hd]; exact one_ne_zero)
  have hNA : N * (e • N.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hed, one_smul]
  have hAN : (e • N.adjugate) * N = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hed, one_smul]
  refine ⟨D * (e • N.adjugate) * E, ?_, ?_, fun i j => ?_⟩
  · rw [hJ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E D, hED, Matrix.one_mul, ← Matrix.mul_assoc N, hNA, Matrix.one_mul,
      hDE]
  · rw [hJ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc E D, hED, Matrix.one_mul, ← Matrix.mul_assoc _ N, hAN, Matrix.one_mul,
      hDE]
  · have hN : ∀ k l, SeriesBdd v ρ (κ ^ 2) (N k l) := fun k l =>
      (hτ.seriesBdd_normJacobian hκ (φ := θ) (B := 1) (fun k => by rw [one_mul]; exact hθρ k)
        k l).mono (mul_one _).le
    have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
    have h := ((seriesBdd_C ρ (τ i)).mul (he.mul (SeriesBdd.adjugate hκ2 hN i j))).mul
      (seriesBdd_C ρ (τ j)⁻¹)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    refine h.mono (le_of_eq ?_)
    rw [map_inv₀, one_mul, ← pow_mul, div_eq_mul_inv, mul_comm (v (τ i))]

end Flow

end Singularity
