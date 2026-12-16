/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Polydisc.RescaleUnique
import Singularity.Flows.Proof.Polydisc.SmoothZeroSeparable

/-!
# Zeros of integral families are separable

Part of item F25 of the plan for Statement F (issue #1434), item (ii) of the first-break lemma.
Let `F` be a closed subfield of a spherically complete field `P` whose absolute value is onto
`ℝ≥0`, and let `f` be an integral family of `j` series in `j` variables with coefficients in `F`
and a Jacobian of constant absolute value `|J₀|`. A zero `z` of `f` in the open unit polydisc
generates a finite, separable and closed extension of `F`.

1. `exists_smooth_zero_truncTotal`: truncating `f` at a total degree that does not depend on `z`
   gives a polynomial family `g` with a zero `a'` near `z` and a nonzero Jacobian determinant
   (Newton's method for `X ↦ g(πX)`). So `K = F(a')` is finite, separable and closed over `F`.
2. Newton's method for `f` in `K`, started at `a'`, gives a zero `b ∈ K^j` near `a'`.
3. The zeros `z` and `b` are closer than `|J₀|`, so `z = b` (`eq_of_valueAt_eq_zero_of_lt`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The constant term of the Jacobian of a family with coefficients in a subfield `F` lies in
`F`: it is the determinant of the matrix of linear coefficients. -/
theorem constantCoeff_jacobian_mem {F : Subfield P} {f : Fin j → MvPowerSeries (Fin j) P}
    (hfF : ∀ m u, coeff u (f m) ∈ F) : constantCoeff (jacobian f) ∈ F := by
  have hM : ∀ a b, constantCoeff (pderiv b (f a)) ∈ F := fun a b => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    exact F.mul_mem (hfF a _) (F.add_mem (natCast_mem F _) F.one_mem)
  have e : constantCoeff (jacobian f) =
      F.subtype (Matrix.of fun a b => (⟨_, hM a b⟩ : F)).det := by
    rw [RingHom.map_det, jacobian, RingHom.map_det]
    rfl
  rw [e]
  exact SetLike.coe_mem _

/-- **Partial derivatives of a rescaled polynomial.** For a polynomial `g` with integral
coefficients and `c x` in the open unit polydisc, the value of `∂_b (g(cX))` at `x` is
`c (∂_b g)(c x)`. -/
theorem valueAt_pderiv_rescale_coe (hsc : IsSphericallyComplete w)
    {g : MvPolynomial (Fin j) P} (hg : ∀ u, w (g.coeff u) ≤ 1) {c : P}
    {x : Fin j → P} (hx : InOpenUnitPolydisc w (c • x)) (b : Fin j) :
    valueAt w x (pderiv b (rescale (fun _ => c) (g : MvPowerSeries (Fin j) P))) =
      c * MvPolynomial.eval (c • x) (MvPolynomial.pderiv b g) := by
  have hb := valuation_coeff_pderiv_le (w := w) (f := (g : MvPowerSeries (Fin j) P))
    (fun u => by rw [MvPolynomial.coeff_coe]; exact hg u) b
  have h := hasValueAt_valueAt hsc hb hx
  rw [pderiv_coe, valueAt_coe] at h
  rw [pderiv_rescale, pderiv_coe]
  exact ((hasValueAt_rescale_iff.2 h).C_mul c).valueAt_eq

/-- **The Newton exponent.** For `0 < s < 1` and `δ > 0` there is `n` with `s^(n+1) ≤ δ` such
that `ε = s^(2(n+2))` and `A = (s^j δ)⁻¹` satisfy `A ε ≤ s`, `A ε < δ` and `2 A^2 ε ≤ 1`. -/
theorem exists_newton_exponent {s δ : ℝ≥0} (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (j : ℕ) :
    ∃ n : ℕ, s ^ (n + 1) ≤ δ ∧ (s ^ j * δ)⁻¹ * (s ^ 2) ^ (n + 2) ≤ s ∧
      (s ^ j * δ)⁻¹ * (s ^ 2) ^ (n + 2) < δ ∧
      2 * 1 * ((s ^ j * δ)⁻¹) ^ 2 * (s ^ 2) ^ (n + 2) ≤ 1 := by
  set A : ℝ≥0 := (s ^ j * δ)⁻¹
  have hA0 : 0 < A := inv_pos.2 (mul_pos (pow_pos hs0 j) hδ0)
  set κ : ℝ≥0 := min (min s δ) (2 * A)⁻¹
  have hκ0 : 0 < κ := lt_min (lt_min hs0 hδ0) (inv_pos.2 (mul_pos two_pos hA0))
  obtain ⟨n₁, hn₁⟩ := NNReal.exists_pow_lt_of_lt_one hδ0 hs1
  obtain ⟨n₂, hn₂⟩ := NNReal.exists_pow_lt_of_lt_one (mul_pos (inv_pos.2 hA0) hκ0) hs1
  have hAε : A * (s ^ 2) ^ (max n₁ n₂ + 2) < κ := by
    calc A * (s ^ 2) ^ (max n₁ n₂ + 2) ≤ A * s ^ n₂ := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← pow_mul]
          exact pow_le_pow_of_le_one zero_le hs1.le (by omega)
      _ < A * (A⁻¹ * κ) := mul_lt_mul_of_pos_left hn₂ hA0
      _ = κ := mul_inv_cancel_left₀ hA0.ne' κ
  refine ⟨max n₁ n₂, (pow_le_pow_of_le_one zero_le hs1.le (by omega)).trans hn₁.le,
    hAε.le.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hAε.trans_le ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
  calc 2 * 1 * A ^ 2 * (s ^ 2) ^ (max n₁ n₂ + 2) = 2 * A * (A * (s ^ 2) ^ (max n₁ n₂ + 2)) := by
        ring
    _ ≤ 2 * A * (2 * A)⁻¹ := mul_le_mul_of_nonneg_left (hAε.le.trans (min_le_right _ _)) zero_le
    _ = 1 := mul_inv_cancel₀ (mul_pos two_pos hA0).ne'

/-- **The polynomial partner of a zero** (step 1 of item (ii) of F25). Let `f` be an integral
family with a Jacobian of constant absolute value `δ`, let `|π| = s` with `0 < s < 1`, and let `n`
satisfy the bounds of `exists_newton_exponent`. A zero `z` of `f` with `|z_i| ≤ s^2` has a partner
`a` with `|a_i| ≤ s^2`: a zero of the truncation `g` of `f` below total degree `n + 2` with a
nonzero Jacobian determinant, at distance at most `A ε` from `z`, with `|f(a)| ≤ ε`, where
`ε = s^(2(n+2))` and `A = (s^j δ)⁻¹`. The degree `n + 2` does not depend on `z`. -/
theorem exists_smooth_zero_truncTotal (hsc : IsSphericallyComplete w)
    {f : Fin j → MvPowerSeries (Fin j) P} (hf : ∀ m, HasIntegralCoeffs w (f m))
    (hJ : HasConstantNorm w (jacobian f)) {π : P} {s δ : ℝ≥0} (hπ : w π = s) (hs0 : 0 < s)
    (hs1 : s < 1) (hδ : w (constantCoeff (jacobian f)) = δ) {n : ℕ} (hn : s ^ (n + 1) ≤ δ)
    (hAs : (s ^ j * δ)⁻¹ * (s ^ 2) ^ (n + 2) ≤ s)
    (hA2 : 2 * 1 * ((s ^ j * δ)⁻¹) ^ 2 * (s ^ 2) ^ (n + 2) ≤ 1)
    {z : Fin j → P} (hzs : ∀ i, w (z i) ≤ s ^ 2) (h0 : ∀ m, valueAt w z (f m) = 0) :
    ∃ a : Fin j → P, (∀ m, MvPolynomial.eval a (truncTotal (n + 2) (f m)) = 0) ∧
      (Matrix.of fun i m =>
        MvPolynomial.eval a (MvPolynomial.pderiv m (truncTotal (n + 2) (f i)))).det ≠ 0 ∧
      (∀ i, w (a i) ≤ s ^ 2) ∧ (∀ i, w (a i - z i) ≤ (s ^ j * δ)⁻¹ * (s ^ 2) ^ (n + 2)) ∧
      ∀ m, w (valueAt w a (f m)) ≤ (s ^ 2) ^ (n + 2) := by
  classical
  set A : ℝ≥0 := (s ^ j * δ)⁻¹ with hA
  set ε : ℝ≥0 := (s ^ 2) ^ (n + 2) with hε
  have hπ0 : π ≠ 0 := fun h => by
    rw [h, map_zero] at hπ
    exact hs0.ne hπ
  have hsj : 0 < s ^ j * δ :=
    mul_pos (pow_pos hs0 j) (hδ ▸ pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1))
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ zero_le hs1.le
  -- The truncation `g` of `f` below total degree `n + 2`.
  let g : Fin j → MvPolynomial (Fin j) P := fun m => truncTotal (n + 2) (f m)
  have hgc : ∀ m u, (g m).coeff u = if u.degree < n + 2 then coeff u (f m) else 0 :=
    fun m u => by simp only [g, coeff_truncTotal_eq_ite]
  have hgP : ∀ m u, w ((g m).coeff u) ≤ 1 := fun m u => by
    rw [hgc]
    split_ifs
    · exact hf m u
    · rw [map_zero]
      exact zero_le
  have hg : ∀ m, HasIntegralCoeffs w (g m : MvPowerSeries (Fin j) P) := fun m u => by
    rw [MvPolynomial.coeff_coe]
    exact hgP m u
  have hgf : ∀ m, (g m : MvPowerSeries (Fin j) P) - f m ∈ lowIdeal (Fin j) P (n + 2) :=
    fun m u hu => by rw [map_sub, MvPolynomial.coeff_coe, hgc, ite_eq_left hu, sub_self]
  have hres : ∀ x : Fin j → P, (∀ i, w (x i) ≤ s ^ 2) → ∀ m,
      w (valueAt w x (g m : MvPowerSeries (Fin j) P) - valueAt w x (f m)) ≤ ε := fun x hx m => by
    have hxo : InOpenUnitPolydisc w x := fun i =>
      (hx i).trans_lt (pow_lt_one₀ zero_le hs1 two_ne_zero)
    exact valuation_sub_le_of_sub_mem_lowIdeal (hg m) (hf m) (hgf m) hs2 hx
      (hasValueAt_valueAt hsc (hg m) hxo) (hasValueAt_valueAt hsc (hf m) hxo)
  -- Newton's method for `X ↦ g(πX)` over `P`, started at `z / π`.
  have hJh := hasConstantNorm_jacobian_rescale (f := f) (g := fun m => (g m : MvPowerSeries _ P))
    hg hJ (n := n) (jacobian_sub_mem_lowIdeal hgf) hπ0 (hπ ▸ hs1.le) (by rw [hπ, hδ]; exact hn)
  have hwJh : w (constantCoeff (jacobian fun m =>
      rescale (fun _ => π) (g m : MvPowerSeries (Fin j) P))) = s ^ j * δ := by
    rw [hJh.2, map_mul, map_pow, hπ, hδ]
  have hhB : ∀ m u, w (coeff u (rescale (fun _ => π) (g m : MvPowerSeries (Fin j) P))) ≤ 1 :=
    fun m u => by
      rw [coeff_rescale, prod_const_pow, map_mul, map_pow, hπ]
      exact (mul_le_mul' (pow_le_one₀ zero_le hs1.le) (hg m u)).trans_eq (one_mul 1)
  set x₀ : Fin j → P := π⁻¹ • z with hx₀
  have hπx₀ : π • x₀ = z := by rw [hx₀, smul_smul, mul_inv_cancel₀ hπ0, one_smul]
  have hx₀s : ∀ m, w (x₀ m) ≤ s := fun m => by
    rw [hx₀, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hπ]
    calc s⁻¹ * w (z m) ≤ s⁻¹ * s ^ 2 := mul_le_mul_of_nonneg_left (hzs m) zero_le
      _ = s := by rw [sq, inv_mul_cancel_left₀ hs0.ne']
  obtain ⟨a'', -, ha''s, ha''0, ha''x⟩ := exists_root_of_subring_newton hsc (S := ⊤)
    (fun x _ => Subring.mem_top x) (fun _ _ => Subring.mem_top _) le_rfl hhB hJh.1
    (Subring.mem_top _) (L := A) (by rw [one_pow, hwJh, hA, inv_mul_cancel₀ hsj.ne']) hs1 hAs
    hA2 (x := x₀) (fun _ => Subring.mem_top _) hx₀s (y := 0) (fun _ => Subring.mem_top _)
    fun m => by
      rw [Pi.zero_apply, sub_zero, valueAt_rescale, hπx₀, ← sub_zero (valueAt w z _), ← h0 m]
      exact hres z hzs m
  -- The partner `a = π a''`.
  have has : ∀ m, w ((π • a'') m) ≤ s ^ 2 := fun m => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, hπ, sq]
    exact mul_le_mul_of_nonneg_left (ha''s m) zero_le
  have hao : InOpenUnitPolydisc w (π • a'') := fun m =>
    (has m).trans_lt (pow_lt_one₀ zero_le hs1 two_ne_zero)
  have ha0 : ∀ m, valueAt w (π • a'') (g m : MvPowerSeries (Fin j) P) = 0 := fun m => by
    rw [← valueAt_rescale]
    exact ha''0 m
  refine ⟨π • a'', fun m => by rw [← valueAt_coe]; exact ha0 m, fun hd => ?_, has,
    fun m => ?_, fun m => ?_⟩
  · have hv := valuation_valueAt_jacobian hsc hhB hJh.1 (fun m => (ha''s m).trans_lt hs1)
    have hM : (Matrix.of fun a b => valueAt w a'' (pderiv b
        (rescale (fun _ => π) (g a : MvPowerSeries (Fin j) P)))) =
        π • Matrix.of fun i m => MvPolynomial.eval (π • a'') (MvPolynomial.pderiv m (g i)) := by
      ext a b
      rw [Matrix.of_apply, valueAt_pderiv_rescale_coe hsc (hgP a) hao b, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
    beta_reduce at hv
    rw [hM, Matrix.det_smul, hd, mul_zero, map_zero, hwJh] at hv
    exact hsj.ne' hv.symm
  · have e : (π • a'') m - z m = π * (a'' m - x₀ m) := by
      rw [← hπx₀]
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [e, map_mul, hπ]
    exact (mul_le_mul' hs1.le (ha''x m)).trans_eq (one_mul _)
  · have h := hres _ has m
    rwa [ha0, zero_sub, Valuation.map_neg] at h

/-- **The uniform polynomial partner.** Let `f` be an integral family with a Jacobian of
constant absolute value `|J₀|` and let `ρ < 1`. There is one total degree `N`, depending only on
`ρ` and `|J₀|`, such that every zero `z` of `f` with `|z_i| ≤ ρ` is at distance less than `|J₀|`
from a zero of the truncation of `f` below total degree `N` with a nonzero Jacobian determinant. -/
theorem exists_smooth_zero_truncTotal_uniform (hsc : IsSphericallyComplete w)
    (hsurj : Function.Surjective w) {f : Fin j → MvPowerSeries (Fin j) P}
    (hf : ∀ m, HasIntegralCoeffs w (f m)) (hJ : HasConstantNorm w (jacobian f))
    {ρ : ℝ≥0} (hρ : ρ < 1) :
    ∃ N : ℕ, ∀ z : Fin j → P, (∀ i, w (z i) ≤ ρ) → (∀ m, valueAt w z (f m) = 0) →
      ∃ a : Fin j → P, (∀ m, MvPolynomial.eval a (truncTotal N (f m)) = 0) ∧
        (Matrix.of fun i m =>
          MvPolynomial.eval a (MvPolynomial.pderiv m (truncTotal N (f i)))).det ≠ 0 ∧
        ∀ i, w (a i - z i) < w (constantCoeff (jacobian f)) := by
  obtain ⟨π, hπ⟩ := hsurj (NNReal.sqrt (max ρ 2⁻¹))
  have hs0 : 0 < NNReal.sqrt (max ρ 2⁻¹) :=
    NNReal.sqrt_pos.2 (lt_max_of_lt_right (inv_pos.2 two_pos))
  have hs1 : NNReal.sqrt (max ρ 2⁻¹) < 1 :=
    (NNReal.sqrt_lt_sqrt.2 (max_lt hρ (inv_lt_one_of_one_lt₀ one_lt_two))).trans_eq NNReal.sqrt_one
  obtain ⟨n, hn, hAs, hAδ, hA2⟩ := exists_newton_exponent hs0 hs1
    (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1)) j
  refine ⟨n + 2, fun z hz h0 => ?_⟩
  obtain ⟨a, ha0, hd, -, haz, -⟩ := exists_smooth_zero_truncTotal hsc hf hJ hπ hs0 hs1 rfl hn hAs
    hA2 (fun i => (hz i).trans (by rw [NNReal.sq_sqrt]; exact le_max_left _ _)) h0
  exact ⟨a, ha0, hd, fun i => (haz i).trans_lt hAδ⟩

/-- **Zeros of integral families are separable** (item (ii) of F25). Let `P` be spherically
complete with an absolute value onto `ℝ≥0`, and let `F` be a closed subfield of `P` with an
absolute value that is not trivial. A zero in the open unit polydisc of a family of `j` series in
`j` variables with coefficients in `F`, integral coefficients and a Jacobian of constant absolute
value generates a finite, separable and closed extension of `F`. -/
theorem separable_adjoin_of_valueAt_eq_zero (hsc : IsSphericallyComplete w) {F : Subfield P}
    (hsurj : Function.Surjective w)
    (hF : IsValuedClosed w (F : Set P)) (hFv : ∃ x ∈ F, w x ≠ 0 ∧ w x ≠ 1)
    {f : Fin j → MvPowerSeries (Fin j) P} (hfF : ∀ m u, coeff u (f m) ∈ F)
    (hf : ∀ m, HasIntegralCoeffs w (f m)) (hJ : HasConstantNorm w (jacobian f))
    {z : Fin j → P} (hz : InOpenUnitPolydisc w z) (h0 : ∀ m, valueAt w z (f m) = 0) :
    FiniteDimensional F (IntermediateField.adjoin F (Set.range z)) ∧
      Algebra.IsSeparable F (IntermediateField.adjoin F (Set.range z)) ∧
      IsValuedClosed w ((IntermediateField.adjoin F (Set.range z) : IntermediateField F P) :
        Set P) := by
  classical
  obtain ⟨s, hs0, hs1, hzs⟩ := hz.exists_le_sq
  obtain ⟨π, hπ⟩ := hsurj s
  have hδ0 : 0 < w (constantCoeff (jacobian f)) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1)
  obtain ⟨n, hn, hAs, hAδ, hA2⟩ := exists_newton_exponent hs0 hs1 hδ0 j
  -- Step 1: the partner `a'` of `z`, and `K = F(a')` is finite, separable and closed over `F`.
  obtain ⟨a', ha'0, hd, ha's, ha'z, ha'f⟩ :=
    exists_smooth_zero_truncTotal hsc hf hJ hπ hs0 hs1 rfl hn hAs hA2 hzs h0
  let fF : Fin j → MvPowerSeries (Fin j) F := fun m u => ⟨coeff u (f m), hfF m u⟩
  let gF : Fin j → MvPolynomial (Fin j) F := fun m => truncTotal (n + 2) (fF m)
  have hpoly : ∀ (x : Fin j → P) (q : MvPolynomial (Fin j) F),
      MvPolynomial.aeval x q = MvPolynomial.eval x (MvPolynomial.map (algebraMap F P) q) :=
    fun x q => by rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hmap : ∀ m, MvPolynomial.map (algebraMap F P) (gF m) = truncTotal (n + 2) (f m) :=
    fun m => by
      ext u
      simp only [gF, MvPolynomial.coeff_map, coeff_truncTotal_eq_ite]
      split_ifs
      · rfl
      · exact map_zero _
  have hdet : (Matrix.of fun i m =>
      MvPolynomial.aeval a' (MvPolynomial.pderiv m (gF i))).det ≠ 0 := by
    convert hd using 3
    ext i m
    rw [hpoly, ← MvPolynomial.pderiv_map, hmap]
  obtain ⟨hKfin, hKsep⟩ := finiteDimensional_isSeparable_of_jacobian (g := gF) (a := a')
    (fun i => by rw [hpoly, hmap]; exact ha'0 i) hdet
  set K := IntermediateField.adjoin F (Set.range a') with hK
  have hKint : ∀ x ∈ Set.range a', IsIntegral F x := by
    rintro _ ⟨m, rfl⟩
    exact IntermediateField.isIntegral_iff.1
      (IsIntegral.of_finite F (⟨a' m, IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩⟩ : K))
  have hKc := isValuedClosed_adjoin_of_isIntegral hsc hF hFv (Set.finite_range a') hKint
  have hFK : ∀ x ∈ F, x ∈ K := fun x hx => K.algebraMap_mem ⟨x, hx⟩
  -- Step 2: a zero `b ∈ K^j` of `f` near `a'`, by Newton's method in `K`.
  obtain ⟨b, hbK, hbs, hb0, hba⟩ := exists_root_of_subring_newton hsc
    (S := K.toSubalgebra.toSubring) hKc (β := f) (fun m u => hFK _ (hfF m u)) le_rfl
    (fun m u => hf m u) hJ (hFK _ (F.inv_mem (constantCoeff_jacobian_mem hfF)))
    (L := (s ^ j * w (constantCoeff (jacobian f)))⁻¹)
    (by
      rw [one_pow, mul_inv, mul_assoc, inv_mul_cancel₀ hδ0.ne', mul_one]
      exact (one_le_inv₀ (pow_pos hs0 j)).2 (pow_le_one₀ zero_le hs1.le))
    hs1 hAs hA2 (x := a') (fun m => IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩)
    (fun m => (ha's m).trans (pow_le_of_le_one zero_le hs1.le two_ne_zero)) (y := 0)
    (fun _ => K.zero_mem) fun m => by
      rw [Pi.zero_apply, sub_zero]
      exact ha'f m
  -- Step 3: `z = b`, by local uniqueness.
  have hzb : z = b := eq_of_valueAt_eq_zero_of_lt hsc hf hJ hz (fun m => (hbs m).trans_lt hs1) h0
    (fun m => hb0 m) fun i => by
      have e : z i - b i = -((a' i - z i) + (b i - a' i)) := by ring
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add _ _ _).trans_lt
        (max_lt ((ha'z i).trans_lt hAδ) ((hba i).trans_lt hAδ))
  have hzK : ∀ m, z m ∈ K := fun m => hzb ▸ hbK m
  have hzi : ∀ x ∈ Set.range z, IsIntegral F x := by
    rintro _ ⟨m, rfl⟩
    exact IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite F (⟨z m, hzK m⟩ : K))
  refine ⟨IntermediateField.finiteDimensional_adjoin hzi,
    (IntermediateField.isSeparable_adjoin_iff_isSeparable F P).2 ?_,
    isValuedClosed_adjoin_of_isIntegral hsc hF hFv (Set.finite_range z) hzi⟩
  rintro _ ⟨m, rfl⟩
  have h := Algebra.IsSeparable.isSeparable F (⟨z m, hzK m⟩ : K)
  rwa [IsSeparable, IntermediateField.minpoly_eq] at h

end Singularity.Polydisc
