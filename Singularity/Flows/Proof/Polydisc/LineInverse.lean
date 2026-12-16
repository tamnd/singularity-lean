/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Substitution
import Singularity.Flows.Proof.Polydisc.Reduction
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# The maximal line through an inverse series

A step of the proof of (LF), item F36 of the plan for Statement F (issue #1434). Let `Q` be a field with a valuation `w : Q → ℝ≥0`, and let `F_m` be power series over `Q` in the variables `X_0, …, X_(J-1)` with zero constant terms, coefficients of norm at most `1` and a linear part `A` with `det A ≠ 0`. Let `S ⊆ Q` take every value of `w`. Then for every variable `i₀` there are `λ ∈ S`, `λ ≠ 0`, and one variable series `Y_i` with zero constant terms and coefficients of norm at most `1`, such that `F_m(Y) = [m = i₀] λT` and `Y` does not converge on a disc of radius larger than `1`.

## Main results

* `Singularity.Polydisc.lineSubst`: the substitution `X_l ↦ [l = i₀] λT`.
* `Singularity.Polydisc.coeff_subst_lineSubst`: the coefficient of `T^d` in `f(lineSubst i₀ λ)` is `λ^d` times the coefficient of `X_(i₀)^d` in `f`.
* `Singularity.Polydisc.exists_inverse_bounded`: the inverse `G` of `F` has `|coeff_u G_i| s^|u| ≤ 1` for some `s > 0`.
* `Singularity.Polydisc.exists_lineInverse_maximal`: the line `λ` and the series `Y`.

## The proof

Let `N = A⁻¹`, so that `|N_ij| ≤ δ⁻¹` with `δ = |det A| ≤ 1`, and let `G` be the inverse of `F` (`Singularity.Polydisc.inverseLinear_spec`). At radius `δ²` the linear substitution of `N` has norm at most `δ`, so `e = F(NX) - X` has norm at most `δ²` there, since the part of `F` of order at least `2` has norm at most `δ²` at radius `δ`. The inverse of `X + e` then has norm at most `δ²` (`Singularity.Polydisc.gaussNorm_inverse_le`), and `G` has norm at most `δ` at radius `δ²`.

Put `c_(i,d)` for the coefficient of `X_(i₀)^d` in `G_i`. The radii `s` with `|c_(i,d)| s^d ≤ 1` for all `i` and `d` form a closed set, which contains `δ² > 0` and is bounded since some `c_(i,1)` is nonzero (the linear part of `F(G) = X`). Its largest element `R` is the value `|λ|` of some `λ ∈ S`, and `Y_i = G_i(lineSubst i₀ λ)` has the coefficients `λ^d c_(i,d)`. If the `Y_i` converged with `|coeff_d Y_i| r^d ≤ ρ < 1` for some `r > 1`, the radius `Rr > R` would be admissible.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries
open scoped NNReal

namespace Singularity.Polydisc

section Line

variable {Q σ : Type*} [CommRing Q] [DecidableEq σ]

/-- The substitution `X_l ↦ [l = i₀] λT` of the variables `σ` by one variable series. -/
noncomputable def lineSubst (i₀ : σ) (lam : Q) (l : σ) : PowerSeries Q :=
  if l = i₀ then PowerSeries.C lam * PowerSeries.X else 0

theorem constantCoeff_lineSubst (i₀ : σ) (lam : Q) (l : σ) :
    constantCoeff (lineSubst i₀ lam l) = 0 := by
  unfold lineSubst
  split_ifs
  · exact (by simp : PowerSeries.constantCoeff (PowerSeries.C lam * PowerSeries.X) = 0)
  · exact map_zero _

theorem hasSubst_lineSubst [Finite σ] (i₀ : σ) (lam : Q) : HasSubst (lineSubst i₀ lam) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_lineSubst i₀ lam)

/-- The coefficient of `T^d` in `f(lineSubst i₀ λ)` is `λ^d` times the coefficient of `X_(i₀)^d`
in `f`. -/
theorem coeff_subst_lineSubst [Finite σ] (i₀ : σ) (lam : Q) (f : MvPowerSeries σ Q) (d : ℕ) :
    PowerSeries.coeff d (subst (lineSubst i₀ lam) f) =
      lam ^ d * coeff (Finsupp.single i₀ d) f := by
  have key : ∀ n, MvPowerSeries.coeff (Finsupp.single () d)
      ((PowerSeries.C lam * PowerSeries.X) ^ n : PowerSeries Q) = if d = n then lam ^ n else 0 :=
    fun n => by
      rw [mul_pow, ← map_pow]
      exact PowerSeries.coeff_C_mul_X_pow _ _ _
  have hline : lineSubst i₀ lam i₀ = PowerSeries.C lam * PowerSeries.X := ite_eq_left rfl
  change MvPowerSeries.coeff (Finsupp.single () d) _ = _
  rw [coeff_subst (hasSubst_lineSubst i₀ lam), finsum_eq_single _ (Finsupp.single i₀ d)]
  · rw [Finsupp.prod_single_index (h := fun s e => lineSubst i₀ lam s ^ e) (by simp), hline, key, ite_eq_left rfl, smul_eq_mul, mul_comm]
  · intro x hx
    rw [smul_eq_mul]
    by_cases hs : ∃ s ∈ x.support, s ≠ i₀
    · obtain ⟨s, hs, hne⟩ := hs
      rw [Finsupp.prod, Finset.prod_eq_zero hs (by
        rw [lineSubst, ite_eq_right hne, zero_pow (Finsupp.mem_support_iff.1 hs)]), map_zero,
        mul_zero]
    · push Not at hs
      have hx' : x = Finsupp.single i₀ (x i₀) := by
        ext s
        by_cases hsi : s = i₀
        · rw [hsi, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne hsi]
          by_contra h
          exact hsi (hs s (Finsupp.mem_support_iff.2 h))
      rw [hx', Finsupp.prod_single_index (h := fun s e => lineSubst i₀ lam s ^ e) (by simp),
        hline, key, ite_eq_right, mul_zero]
      rintro rfl
      exact hx hx'

end Line

section Bounds

variable {Q : Type*} [Field Q] (w : Valuation Q ℝ≥0)

omit [Field Q] in
theorem prod_const_radius {σ : Type*} (s : ℝ) (t : σ →₀ ℕ) :
    t.prod (fun _ e => s ^ e) = s ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

omit [Field Q] in
theorem gaussNorm_sum_le {A σ : Type*} [CommRing A] {v : MulRingSeminorm A} {r : σ → ℝ}
    (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i) {ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries σ A} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, IsGaussBounded v r (f i) ∧ gaussNorm v r (f i) ≤ M) :
    IsGaussBounded v r (∑ i ∈ s, f i) ∧ gaussNorm v r (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨⟨0, fun t => by simp [gaussTerm]⟩,
      gaussNorm_le_of_forall_le hM fun t => by simp [gaussTerm, hM]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ⟨h1.1.add hv hr h2.1, (gaussNorm_add_le_of_isGaussBounded hv hr h1.1 h2.1).trans
      (max_le h1.2 h2.2)⟩

/-- The inverse of a series with integral coefficients and invertible linear part is bounded on
a polydisc of positive radius `s`, with norm at most `1`. -/
theorem exists_inverse_bounded {J : ℕ} (F : Fin J → MvPowerSeries (Fin J) Q)
    (h0 : ∀ m, constantCoeff (F m) = 0) (h1 : ∀ m u, w (coeff u (F m)) ≤ 1)
    (hA : (Matrix.of fun m i => coeff (Finsupp.single i 1) (F m)).det ≠ 0) :
    ∃ G : Fin J → MvPowerSeries (Fin J) Q, (∀ i, constantCoeff (G i) = 0) ∧
      (∀ m, subst G (F m) = X m) ∧
      ∃ s : ℝ≥0, 0 < s ∧ ∀ i u, w (coeff u (G i)) * s ^ u.degree ≤ 1 := by
  classical
  set A : Matrix (Fin J) (Fin J) Q := Matrix.of fun m i => coeff (Finsupp.single i 1) (F m)
    with hAdef
  set N := A⁻¹
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hAN : A * N = 1 := Matrix.mul_nonsing_inv A hu
  have hNA : N * A = 1 := Matrix.nonsing_inv_mul A hu
  have hlin : ∀ m, 2 ≤ (F m - linearSubst A m).order := fun m => by
    have h := two_le_order_sub_linear (F m)
    have e : linearSubst A m = ∑ k, coeff (Finsupp.single k 1) (F m) • X k := rfl
    rwa [h0 m, map_zero, sub_zero, ← e] at h
  obtain ⟨hG0, hGF, -⟩ := inverseLinear_spec hAN hNA hlin
  refine ⟨inverseLinear N F, hG0, hGF, ?_⟩
  -- the norms of `det A` and of the entries of `N`
  set δ : ℝ≥0 := w A.det with hδdef
  have hδ0 : 0 < δ := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff w).2 hA))
  have hint : ∀ m i, A m i ∈ w.integer := fun m i => (Valuation.mem_integer_iff _ _).2 (h1 _ _)
  set A' : Matrix (Fin J) (Fin J) w.integer := Matrix.of fun m i => ⟨A m i, hint m i⟩
  have hA' : w.integer.subtype.mapMatrix A' = A := by
    ext m i
    rfl
  have hδ1 : δ ≤ 1 := by
    have e : A.det = (A'.det : Q) := by
      rw [← hA', ← RingHom.map_det]
      rfl
    rw [hδdef, e]
    exact (Valuation.mem_integer_iff _ _).1 A'.det.2
  have hN : ∀ i j, w (N i j) ≤ δ⁻¹ := fun i j => by
    have hadj : A.adjugate = w.integer.subtype.mapMatrix A'.adjugate := by
      rw [RingHom.map_adjugate, hA']
    have hle : w (A.adjugate i j) ≤ 1 := by
      rw [hadj]
      exact (Valuation.mem_integer_iff _ _).1 (A'.adjugate i j).2
    simp only [N, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', map_mul,
      map_inv₀]
    exact (mul_le_mul_right hle _).trans (mul_one _).le
  -- the polydiscs of radii `δ²` and `δ`
  set v := seminormOfValuation w (RingHom.id Q)
  have hv : IsNonarchimedean v := isNonarchimedean_seminormOfValuation w
  have hvw : ∀ a, v a = w a := fun a => rfl
  have hδ0' : (0 : ℝ) < δ := hδ0
  have hδ1' : (δ : ℝ) ≤ 1 := hδ1
  set ρ : Fin J → ℝ := fun _ => (δ : ℝ) ^ 2
  set r : Fin J → ℝ := fun _ => (δ : ℝ)
  have hρ : ∀ j, 0 < ρ j := fun _ => pow_pos hδ0' 2
  have hr : ∀ j, 0 < r j := fun _ => hδ0'
  have hterm : ∀ (s : ℝ) (f : MvPowerSeries (Fin J) Q) (t : Fin J →₀ ℕ),
      gaussTerm v (fun _ => s) f t = w (coeff t f) * s ^ t.degree := fun s f t => by
    rw [gaussTerm, hvw]
    exact congrArg _ (prod_const_radius s t)
  -- the linear substitution of `N` has norm at most `δ` at radius `δ²`
  set ℓ := linearSubst N
  have hℓ : HasSubst ℓ := hasSubst_linearSubst N
  have hℓb : ∀ i, IsGaussBounded v ρ (ℓ i) ∧ gaussNorm v ρ (ℓ i) ≤ δ := fun i => by
    refine gaussNorm_sum_le hv hρ _ hδ0'.le fun j _ => ?_
    rw [smul_eq_C_mul]
    refine ⟨(isGaussBounded_X hρ j).C_mul _, ?_⟩
    rw [gaussNorm_C_mul, gaussNorm_X hρ, hvw]
    calc (w (N i j) : ℝ) * (δ : ℝ) ^ 2 ≤ (δ : ℝ)⁻¹ * (δ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN i j) (by positivity)
      _ = δ := by field_simp
  -- the part of `F` of order at least `2` has norm at most `δ²` at radius `δ`
  have hhi : ∀ m, ∀ t, gaussTerm v r (F m - linearSubst A m) t ≤ (δ : ℝ) ^ 2 := fun m t => by
    rw [hterm]
    by_cases ht : t.degree < 2
    · rw [coeff_eq_zero_of_le_order (by exact_mod_cast hlin m) ht, map_zero, NNReal.coe_zero,
        zero_mul]
      positivity
    · have hc : w (coeff t (F m - linearSubst A m)) ≤ 1 := by
        rw [map_sub]
        refine (Valuation.map_sub _ _ _).trans (max_le (h1 m t) ?_)
        rw [linearSubst, map_sum]
        refine Valuation.map_sum_le _ fun k _ => ?_
        rw [map_smul, smul_eq_mul, map_mul, coeff_X]
        split_ifs
        · rw [map_one, mul_one]
          exact h1 m _
        · rw [map_zero, mul_zero]
          exact zero_le
      calc (w (coeff t (F m - linearSubst A m)) : ℝ) * (δ : ℝ) ^ t.degree
          ≤ 1 * (δ : ℝ) ^ 2 :=
            mul_le_mul (by exact_mod_cast hc) (pow_le_pow_of_le_one hδ0'.le hδ1' (by omega))
              (by positivity) zero_le_one
        _ = (δ : ℝ) ^ 2 := one_mul _
  have hhib : ∀ m, IsGaussBounded v r (F m - linearSubst A m) := fun m => ⟨_, hhi m⟩
  -- the series `e = F(NX) - X`
  set e : Fin J → MvPowerSeries (Fin J) Q := fun j => subst ℓ (F j) - X j
  have he_eq : ∀ j, e j = subst ℓ (F j - linearSubst A j) := fun j => by
    rw [subst_sub hℓ, subst_linearSubst_linearSubst, hAN, linearSubst_one]
  have he : ∀ j, 2 ≤ (e j).order := fun j => by
    rw [he_eq]
    exact two_le_order_subst (constantCoeff_linearSubst N) (hlin j)
  have heb : ∀ j, IsGaussBounded v ρ (e j) := fun j => by
    rw [he_eq]
    exact IsGaussBounded.subst hv hρ hℓ (fun i => (hℓb i).1) (fun i => (hℓb i).2) (hhib j)
  have hen : ∀ j, gaussNorm v ρ (e j) ≤ ρ j := fun j => by
    rw [he_eq]
    exact (gaussNorm_subst_le hv hρ hℓ (fun i => (hℓb i).1) (fun i => (hℓb i).2) (hhib j)).trans
      (gaussNorm_le_of_forall_le (by positivity) (hhi j))
  -- the inverse of `X + e`, and then `G`
  have hH := gaussNorm_inverse_le hv hρ he heb hen
  have hG : ∀ i, gaussNorm v ρ (inverseLinear N F i) ≤ δ ∧
      IsGaussBounded v ρ (inverseLinear N F i) := fun i =>
    ⟨(gaussNorm_subst_le hv hρ (hasSubst_inverse he) (fun j => (hH j).1) (fun j => (hH j).2)
      (hℓb i).1).trans (hℓb i).2,
      IsGaussBounded.subst hv hρ (hasSubst_inverse he) (fun j => (hH j).1) (fun j => (hH j).2)
        (hℓb i).1⟩
  refine ⟨δ ^ 2, pow_pos hδ0 2, fun i u => ?_⟩
  have h := ((hG i).2.gaussTerm_le u).trans ((hG i).1.trans hδ1')
  rw [hterm] at h
  rw [← pow_mul]
  rw [← pow_mul] at h
  exact_mod_cast h

/-- **The maximal line.** Let `F_m` be series with zero constant terms, coefficients of norm at
most `1` and a linear part with nonzero determinant, and let `S` take every value of `w`. Then
there are `λ ∈ S`, `λ ≠ 0`, and one variable series `Y_i` with zero constant terms and
coefficients of norm at most `1`, with `F_m(Y) = [m = i₀] λT`, which do not converge with norm
less than `1` on a disc of radius larger than `1`. -/
theorem exists_lineInverse_maximal {J : ℕ} (F : Fin J → MvPowerSeries (Fin J) Q)
    (h0 : ∀ m, constantCoeff (F m) = 0) (h1 : ∀ m u, w (coeff u (F m)) ≤ 1)
    (hA : (Matrix.of fun m i => coeff (Finsupp.single i 1) (F m)).det ≠ 0) (i₀ : Fin J)
    (S : Set Q) (hS : ∀ r : ℝ≥0, ∃ x ∈ S, w x = r) :
    ∃ lam ∈ S, lam ≠ 0 ∧ ∃ Y : Fin J → PowerSeries Q,
      (∀ i, PowerSeries.constantCoeff (Y i) = 0) ∧
      (∀ i d, w (PowerSeries.coeff d (Y i)) ≤ 1) ∧
      (∀ m, subst Y (F m) = if m = i₀ then PowerSeries.C lam * PowerSeries.X else 0) ∧
      ¬ ∃ r ρ : ℝ≥0, 1 < r ∧ ρ < 1 ∧
        ∀ i d, 0 < d → w (PowerSeries.coeff d (Y i)) * r ^ d ≤ ρ := by
  classical
  obtain ⟨G, hG0, hGF, s, hs, hGs⟩ := exists_inverse_bounded w F h0 h1 hA
  set c : Fin J → ℕ → Q := fun i d => coeff (Finsupp.single i₀ d) (G i)
  have hc0 : ∀ i, c i 0 = 0 := fun i => by
    simp only [c, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, hG0]
  set adm : Set ℝ≥0 := {x | ∀ i d, w (c i d) * x ^ d ≤ 1}
  have hsadm : s ∈ adm := fun i d => by
    simpa [Finsupp.degree_single] using hGs i (Finsupp.single i₀ d)
  -- some `c_(i,1)` is nonzero, from the linear part of `F(G) = X`
  obtain ⟨i₁, hi₁⟩ : ∃ i, c i 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h := coeff_single_subst hG0 (F i₀) i₀
    rw [hGF, coeff_X, ite_eq_left rfl] at h
    simp only [c] at hall
    simp [hall] at h
  have hbdd : BddAbove adm := ⟨(w (c i₁ 1))⁻¹, fun x hx => by
    have ha : w (c i₁ 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hi₁
    have h := hx i₁ 1
    rw [pow_one] at h
    calc x = (w (c i₁ 1))⁻¹ * (w (c i₁ 1) * x) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      _ ≤ (w (c i₁ 1))⁻¹ * 1 := mul_le_mul_right h _
      _ = (w (c i₁ 1))⁻¹ := mul_one _⟩
  have hclosed : IsClosed adm := by
    simp only [adm, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun d =>
      isClosed_le (continuous_const.mul (continuous_pow d)) continuous_const
  set R := sSup adm
  have hR : R ∈ adm := hclosed.csSup_mem ⟨s, hsadm⟩ hbdd
  have hR0 : 0 < R := hs.trans_le (le_csSup hbdd hsadm)
  obtain ⟨lam, hlamS, hlam⟩ := hS R
  have hlam0 : lam ≠ 0 := (Valuation.ne_zero_iff w).1 (hlam ▸ hR0.ne')
  have hY : ∀ i d, PowerSeries.coeff d (subst (lineSubst i₀ lam) (G i)) = lam ^ d * c i d :=
    fun i d => coeff_subst_lineSubst i₀ lam (G i) d
  have hYw : ∀ i d, w (PowerSeries.coeff d (subst (lineSubst i₀ lam) (G i))) =
      w (c i d) * R ^ d := fun i d => by
    rw [hY, map_mul, map_pow, hlam, mul_comm]
  refine ⟨lam, hlamS, hlam0, fun i => subst (lineSubst i₀ lam) (G i), fun i => ?_,
    fun i d => ?_, fun m => ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hY, hc0, mul_zero]
  · rw [hYw]
    exact hR i d
  · rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hG0)
      (hasSubst_lineSubst i₀ lam), hGF, subst_X (hasSubst_lineSubst i₀ lam)]
    rfl
  · rintro ⟨r, ρ, hr, hρ, h⟩
    have hRr : R * r ∈ adm := fun i d => by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [hc0, map_zero, zero_mul]
        exact zero_le
      · have h' := h i d hd
        rw [hYw] at h'
        calc w (c i d) * (R * r) ^ d = w (c i d) * R ^ d * r ^ d := by rw [mul_pow, mul_assoc]
          _ ≤ ρ := h'
          _ ≤ 1 := hρ.le
    exact (lt_mul_of_one_lt_right hR0 hr).not_ge (le_csSup hbdd hRr)

end Bounds

end Singularity.Polydisc
