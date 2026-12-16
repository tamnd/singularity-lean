/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.LargeMinor
import Singularity.Flows.Proof.Level.Isometric.PerfectCore
import Singularity.Flows.Proof.Level.Isometric.TaylorHasse

/-!
# Orthonormality over the base for constant coefficients

This file is item F26-7c of the plan for Statement F (issue #1434), the constant case of the
orthonormality step over the base `Singularity.Model.TaylorDataOrthonormalPreserved`. Let `Y` be
Taylor data of a level tower, with Taylor map `T` on `KK`, and let `y_0, ..., y_(r-1)` in `KK` have
absolute value at most `1` and be orthonormal over `K'`. For every big isometric extension `E'` and
constants `λ_b` in `E'`, every coefficient of `∑_b λ_b T(y_b)` is at most some `δ` only if every
`|λ_b| ≤ δ`. So the sup norm of `∑_b λ_b T(y_b)` is at least each `|λ_b|`, which is the conclusion
of `Singularity.Hull.TangentSetting.OrthonormalPreserved` for constant series.

## Main results

* `Singularity.Model.LevelTower.TaylorData.valuation_le_of_coeff_sum_C_mul_le`: the bound
  `|λ_s| ≤ δ`.
* `Singularity.Model.LevelTower.TaylorData.orthonormalPreserved_C`: the conclusion of
  `OrthonormalPreserved` for constant series, in the tangent setting of the Taylor data.

## Proof

By induction on `r`, following Section 19.3, subsection "The descent on levels". Suppose some
`|λ_s| > δ`. Dividing by an entry `λ_s` of largest absolute value and renumbering, `λ_0 = 1`,
`|λ_b| ≤ 1` and every coefficient of `G = ∑_b λ_b T(y_b)` is at most some `δ < 1`. By induction,
the family `y_1, ..., y_(r-1)` satisfies the claim, so for every `c ≠ 0` and every `θ < 1` some
coefficient `I` has `|∑_(b ≥ 1) c_b ∂^I y_b| > θ max_b |c_b|`, where `∂^I y` is the coefficient
of `T(y)` at `X^I`. Choose `θ < 1` with `θ^(r-1) > δ`. The large minor
(`Singularity.Polydisc.exists_pow_le_valuation_det`) gives indices `I_1, ..., I_(r-1)` such that
the matrix `B = (∂^(I_k) y_b)` over `KK` has `ρ = |det B| > δ`.

Put `a_k = ∂^(I_k) y_0`, `D = det B` and `g = -D^(-1) adj(B) a`, a vector over `KK`. The Taylor
coefficients are Hasse derivatives (`Isometric/TaylorHasse.lean`), so the series
`H_k = T(a_k) + ∑_(b ≥ 1) λ_b T(B_(k b))` has every coefficient at most `δ`. Multiplying by the
adjugate, `T(D) (λ_b - T(g_b)) = ∑_k T(adj(B)_(b k)) H_k`, and the entries of `adj(B)` and the
coefficients of `T(D^(-1))` are at most `1` and `1/ρ`. So every coefficient of `λ_b - T(g_b)` is at
most `δ/ρ < 1`. The constant term gives `|λ_b - g_b| ≤ δ/ρ`, so `|g_b| ≤ 1`, and then every
coefficient of `T(g_b) - g_b` is at most `δ/ρ`.

The box lemma (`Singularity.Model.LevelTower.TaylorData.valuation_sum_pow_le`) for the pair
`(g_b, 1)` with coefficients `(1, -g_b)` shows that `g_b` is within `δ/ρ` of `z^(p^N)` for some
`z ∈ KK` with `|z| ≤ 1`, for every `N`. By `Singularity.Model.LevelTower.exists_sub_K'_lt_one`
there is `c_b ∈ K'` with `|g_b - c_b| < 1`. With `c_0 = 1`, the constant terms give
`|∑_b c_b y_b - G(0)| < 1`, so `|∑_b c_b y_b| < 1`, while orthonormality over `K'` gives
`|∑_b c_b y_b| ≥ |c_0| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Minor

variable {F : Type*} [Field F] (v : Valuation F ℝ≥0)

/-- A determinant with entries of absolute value at most `1` has absolute value at most `1`. -/
theorem valuation_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F)
    (h : ∀ i j, v (A i j) ≤ 1) : v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  have hs : v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [map_mul, hs, one_mul, map_prod]
  exact Finset.prod_le_one fun i _ => h _ _

/-- The adjugate of a matrix with entries of absolute value at most `1` has entries of absolute
value at most `1`. -/
theorem valuation_adjugate_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F)
    (h : ∀ i j, v (A i j) ≤ 1) (i j : ι) : v (A.adjugate i j) ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine valuation_det_le_one v _ fun a b => ?_
  rcases eq_or_ne a j with rfl | ha
  · rw [Matrix.updateRow_self]
    rcases eq_or_ne b i with rfl | hb
    · simp
    · simp [hb]
  · rw [Matrix.updateRow_ne ha]
    exact h a b

end Minor

/-- For `δ < 1` and every `m` there is `θ < 1` with `δ < θ^m`. -/
theorem exists_lt_one_lt_pow {δ : ℝ≥0} (hδ : δ < 1) (m : ℕ) : ∃ θ : ℝ≥0, θ < 1 ∧ δ < θ ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, zero_lt_one, by rwa [pow_zero]⟩
  obtain ⟨a, hδa, ha1⟩ := exists_between hδ
  refine ⟨a ^ ((m : ℝ)⁻¹), NNReal.rpow_lt_one ha1 (inv_pos.2 (Nat.cast_pos.2
    (Nat.pos_of_ne_zero hm))), ?_⟩
  rwa [NNReal.rpow_inv_natCast_pow a hm]

section Series

variable {σ F : Type*} [Field F] {v : Valuation F ℝ≥0}

/-- If the coefficients of `f` and `g` are at most `a` and `b`, those of `fg` are at most `ab`. -/
theorem valuation_coeff_mul_le_mul {f g : MvPowerSeries σ F} {a b : ℝ≥0}
    (hf : ∀ m, v (coeff m f) ≤ a) (hg : ∀ m, v (coeff m g) ≤ b) (m : σ →₀ ℕ) :
    v (coeff m (f * g)) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine v.map_sum_le fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul' (hf _) (hg _)

/-- If the coefficients of each `f_i` are at most `a`, so are those of `∑_i f_i`. -/
theorem valuation_coeff_sum_le {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ F} {a : ℝ≥0}
    (h : ∀ i ∈ s, ∀ m, v (coeff m (f i)) ≤ a) (m : σ →₀ ℕ) :
    v (coeff m (∑ i ∈ s, f i)) ≤ a := by
  rw [map_sum]
  exact v.map_sum_le fun i hi => h i hi m

end Series

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace LevelTower.TaylorData

variable (Y : L.TaylorData) [hp : Fact p.Prime]

/-- **The uniform perfect core from the Taylor series.** If every coefficient of `T(g) - g` is at
most `δ < 1` and `|g| ≤ 1`, then `g` is within less than `1` of an element of `K'`. -/
theorem exists_sub_K'_lt_one_of_coeff_le (g : L.KK) (hg : E.val (g : E.Q) ≤ 1) {δ : ℝ≥0}
    (hδ : δ < 1) (h : ∀ J, E.val (coeff J (Y.taylor g - C (g : E.Q))) ≤ δ) :
    ∃ c ∈ L.K', E.val ((g : E.Q) - c) < 1 := by
  classical
  refine L.exists_sub_K'_lt_one hδ fun N => ?_
  have hq : p ^ N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  obtain ⟨zg, hzg⟩ := IsAbsolutePBasis.exists_eq_sum_pow_mul_prod Y.isOrthonormalPBasis_ε.1.1 N g
  let f0 : Fin n ⊕ Fin 0 → Fin (p ^ N) := fun _ => ⟨0, Nat.pos_of_ne_zero hq⟩
  have he0 : ∏ i, Y.ε i ^ ((f0 i : Fin (p ^ N)) : ℕ) = 1 := by simp [f0]
  let z : Fin 2 → (Fin n ⊕ Fin 0 → Fin (p ^ N)) → L.KK := ![zg, fun f => if f = f0 then 1 else 0]
  have hz : ∀ b, (![g, 1] : Fin 2 → L.KK) b = ∑ f, z b f ^ p ^ N * ∏ i, Y.ε i ^ (f i : ℕ) := by
    refine Fin.forall_fin_two.2 ⟨hzg, ?_⟩
    rw [Fintype.sum_eq_single f0 fun f hf => by simp [z, hf, zero_pow hq]]
    simp [z, he0]
  have h2 : ∀ J, E.val (coeff J (∑ b, C ((![1, -(g : E.Q)] : Fin 2 → E.Q) b) *
      map (RingHom.id E.Q) (Y.taylor ((![g, 1] : Fin 2 → L.KK) b)))) ≤ δ := fun J => by
    convert h J using 3
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  have hbox := Y.valuation_sum_pow_le E.val (RingHom.id E.Q) (fun _ => le_rfl) ![g, 1] z hz
    ![1, -(g : E.Q)] h2
  have hf : ∀ f, f ≠ f0 → E.val ((zg f : E.Q) ^ p ^ N) ≤ δ := fun f hf => by
    have := hbox f
    simpa [Fin.sum_univ_two, z, hf, zero_pow hq] using this
  let z' : (Fin n ⊕ Fin 0 → Fin (p ^ N)) → L.KK := fun f => if f = f0 then 0 else zg f
  have hdiff : g - zg f0 ^ p ^ N = ∑ f, z' f ^ p ^ N * ∏ i, Y.ε i ^ (f i : ℕ) := by
    have : ∀ f, z' f ^ p ^ N * ∏ i, Y.ε i ^ (f i : ℕ) =
        zg f ^ p ^ N * ∏ i, Y.ε i ^ (f i : ℕ) - if f = f0 then zg f0 ^ p ^ N else 0 := fun f => by
      by_cases hf : f = f0
      · subst hf
        simp [z', he0, zero_pow hq]
      · simp [z', hf]
    rw [Finset.sum_congr rfl fun f _ => this f, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      ← hzg]
    simp only [Finset.mem_univ, ite_true]
  have hnorm := Y.isOrthonormalPBasis_ε.valuation_sum_pow N
  refine ⟨zg f0, (zg f0).2, ?_, ?_⟩
  · have h1 := hnorm zg
    rw [← hzg] at h1
    have h0 : (E.val.comap L.KK.subtype) (zg f0) ^ p ^ N ≤ 1 := by
      refine le_trans ?_ (le_of_eq_of_le h1.symm hg)
      exact Finset.le_sup (f := fun f => (E.val.comap L.KK.subtype) (zg f) ^ p ^ N)
        (Finset.mem_univ f0)
    by_contra hlt
    exact absurd h0 (not_le.2 (one_lt_pow₀ (not_le.1 hlt) hq))
  · have h1 := hnorm z'
    rw [← hdiff] at h1
    have h1' : E.val (((g - zg f0 ^ p ^ N : L.KK)) : E.Q) =
        Finset.univ.sup fun f => (E.val.comap L.KK.subtype) (z' f) ^ p ^ N := h1
    push_cast at h1'
    rw [h1']
    refine Finset.sup_le fun f _ => ?_
    by_cases hf0 : f = f0
    · simp [z', hf0, zero_pow hq]
    · simpa [z', hf0, Valuation.comap_apply, map_pow] using hf f hf0

variable (E' : BigIsometricExtension k E.val)

/-- **The normalized relation** (item F26-7c). Let `y_0, ..., y_m` in `KK` have absolute value at
most `1` and be orthonormal over `K'`, and suppose the claim holds for `y_1, ..., y_m`. Then no
constants `λ_0 = 1`, `|λ_b| ≤ 1` make every coefficient of `∑_b λ_b T(y_b)` at most some
`δ < 1`. -/
theorem false_of_coeff_sum_C_mul_le {m : ℕ} (y : Fin (m + 1) → L.KK)
    (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin (m + 1) → E.Q, (∀ s, c s ∈ L.K') →
      ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (hsub : ∀ (l : Fin m → E'.Q) (δ : ℝ≥0),
      (∀ J, E'.val (coeff J (∑ b, C (l b) *
        map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b.succ)))) ≤ δ) → ∀ s, E'.val (l s) ≤ δ)
    (l : Fin (m + 1) → E'.Q) (hl0 : l 0 = 1) (hl : ∀ b, E'.val (l b) ≤ 1) {δ : ℝ≥0}
    (hδ : δ < 1)
    (h : ∀ J, E'.val (coeff J (∑ b, C (l b) *
      map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b)))) ≤ δ) : False := by
  classical
  set φ : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q) with hφdef
  have hφ : ∀ x, E'.val (φ x) = E.val x := E'.val_i
  set Ψ : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := (MvPowerSeries.map φ).comp Y.taylor
    with hΨdef
  have hΨ : ∀ x J, E'.val (coeff J (Ψ x)) ≤ E.val (x : E.Q) := fun x J => by
    rw [hΨdef, RingHom.comp_apply, coeff_map, hφ]
    exact Y.valuation_coeff_taylor_le x J
  have hΨ0 : ∀ x, coeff 0 (Ψ x) = φ x := fun x => by
    rw [hΨdef, RingHom.comp_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      Y.constantCoeff_taylor]
  have hnat : ∀ q : ℕ, E'.val (q : E'.Q) ≤ 1 := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.cast_succ]; exact (E'.val.map_add _ _).trans (max_le ih (by simp))
  -- Step 2: a large minor.
  obtain ⟨θ, hθ1, hθδ⟩ := exists_lt_one_lt_pow hδ m
  let u : Fin m → (Fin n ⊕ Fin 0 →₀ ℕ) → E'.Q := fun b I => φ (coeff I (Y.taylor (y b.succ)))
  have hu : ∀ c : Fin m → E'.Q, ∃ I, θ * Finset.univ.sup (fun b => E'.val (c b)) ≤
      E'.val (∑ b, c b * u b I) := by
    intro c
    by_contra! hc
    have hle := hsub c (θ * Finset.univ.sup fun b => E'.val (c b)) fun J => by
      simp only [map_sum, coeff_C_mul, coeff_map]
      exact (hc J).le
    have hsup : Finset.univ.sup (fun b => E'.val (c b)) = 0 := by
      by_contra h0
      have := Finset.sup_le (s := Finset.univ) (f := fun b => E'.val (c b)) fun b _ => hle b
      exact absurd this (not_le.2 (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hθ1))
    have := hc 0
    rw [hsup, mul_zero] at this
    exact absurd this (not_lt.2 zero_le)
  obtain ⟨I, hI⟩ := Polydisc.exists_pow_le_valuation_det E'.val u hu
  let B : Matrix (Fin m) (Fin m) L.KK := Matrix.of fun k b => Y.coeffKK (I k) (y b.succ)
  set D := B.det with hDdef
  have hdet : (Matrix.of fun k b => u b (I k)).det = φ (D : E.Q) := by
    rw [show (D : E.Q) = L.KK.subtype D from rfl, ← RingHom.comp_apply, RingHom.map_det]
    congr 1
  have hρ : δ < E.val (D : E.Q) := hθδ.trans_le (by rwa [hdet, hφ] at hI)
  have hρ0 : 0 < E.val (D : E.Q) := lt_of_le_of_lt zero_le hρ
  have hD : D ≠ 0 := fun h0 => by rw [h0, Subfield.coe_zero, map_zero] at hρ0; exact hρ0.false
  -- Step 3: the coefficients are near `KK`.
  have hB : ∀ k b, (E.val.comap L.KK.subtype) (B k b) ≤ 1 := fun k b =>
    (Y.valuation_coeffKK_le (I k) (y b.succ)).trans (hy _)
  set A := B.adjugate with hAdef
  let a : Fin m → L.KK := fun k => Y.coeffKK (I k) (y 0)
  let g : Fin m → L.KK := fun b => -(D⁻¹ * ∑ k, A b k * a k)
  have hg : ∀ b, D * g b = -∑ k, A b k * a k := fun b => by
    simp only [g, mul_neg, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]
  have hadj : ∀ b b', ∑ k, A b k * B k b' = if b = b' then D else 0 := fun b b' => by
    have := congrFun (congrFun (Matrix.adjugate_mul B) b) b'
    simpa [Matrix.mul_apply, Matrix.one_apply, hAdef] using this
  let H : Fin m → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q := fun k =>
    ∑ b, C (l b) * map φ (Y.taylor (Y.coeffKK (I k) (y b)))
  have hH : ∀ k J, E'.val (coeff J (H k)) ≤ δ := fun k J => by
    simp only [H]
    rw [Y.coeff_sum_C_mul_taylor_coeffKK φ l y (I k) J, map_mul]
    exact (mul_le_mul' (hnat _) (h _)).trans_eq (one_mul δ)
  have hHΨ : ∀ k, H k = Ψ (a k) + ∑ b, C (l b.succ) * Ψ (B k b) := fun k => by
    simp only [H, Fin.sum_univ_succ, hl0, map_one, one_mul]
    rfl
  have hkey : ∀ b0, Ψ D * (C (l b0.succ) - Ψ (g b0)) = ∑ k, Ψ (A b0 k) * H k := fun b0 => by
    have e1 : ∑ k, Ψ (A b0 k) * H k = Ψ (∑ k, A b0 k * a k) +
        ∑ b, C (l b.succ) * Ψ (∑ k, A b0 k * B k b) := by
      simp only [hHΨ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum, map_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1]
    simp only [hadj, apply_ite Ψ, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [mul_sub, ← map_mul, hg, map_neg]
    ring
  set δ₁ : ℝ≥0 := (E.val (D : E.Q))⁻¹ * δ with hδ₁
  have hδ₁1 : δ₁ < 1 := (inv_mul_lt_one₀ hρ0).2 hρ
  have hS : ∀ b0 J, E'.val (coeff J (C (l b0.succ) - Ψ (g b0))) ≤ δ₁ := fun b0 J => by
    have hinv : C (l b0.succ) - Ψ (g b0) = Ψ D⁻¹ * (Ψ D * (C (l b0.succ) - Ψ (g b0))) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hD, map_one, one_mul]
    rw [hinv, hkey]
    refine valuation_coeff_mul_le_mul (fun J => (hΨ _ J).trans_eq ?_) (fun J => ?_) J
    · rw [Subfield.coe_inv, map_inv₀]
    · refine (valuation_coeff_sum_le Finset.univ (a := 1 * δ) (fun k _ J =>
        valuation_coeff_mul_le_mul (fun J => (hΨ _ J).trans ?_) (hH k) J) J).trans_eq (one_mul δ)
      exact valuation_adjugate_le_one _ B hB b0 k
  have hQ : ∀ b0, E'.val (l b0.succ - φ (g b0)) ≤ δ₁ := fun b0 => by
    have := hS b0 0
    rwa [map_sub, coeff_zero_C, hΨ0] at this
  have hg1 : ∀ b0, E.val (g b0 : E.Q) ≤ 1 := fun b0 => by
    rw [← hφ, show φ (g b0) = l b0.succ - (l b0.succ - φ (g b0)) by ring]
    exact E'.val.map_sub_le (hl _) ((hQ b0).trans hδ₁1.le)
  have hTg : ∀ b0 J, E.val (coeff J (Y.taylor (g b0) - C (g b0 : E.Q))) ≤ δ₁ := fun b0 J => by
    have h1 : φ (coeff J (Y.taylor (g b0) - C (g b0 : E.Q))) =
        coeff J (C (l b0.succ - φ (g b0))) - coeff J (C (l b0.succ) - Ψ (g b0)) := by
      simp only [hΨdef, RingHom.comp_apply, coeff_map, map_sub, coeff_C]
      split_ifs <;> (try simp only [map_zero]) <;> ring
    rw [← hφ, h1]
    refine E'.val.map_sub_le ?_ (hS b0 J)
    rw [coeff_C]
    split_ifs
    · exact hQ b0
    · rw [map_zero]
      exact zero_le
  -- Step 4: the coefficients are near `K'`.
  choose c' hc'K hc' using fun b0 =>
    Y.exists_sub_K'_lt_one_of_coeff_le (g b0) (hg1 b0) hδ₁1 (hTg b0)
  -- Step 5: the contradiction.
  let c : Fin (m + 1) → E.Q := Fin.cons 1 c'
  have hcK : ∀ s, c s ∈ L.K' := fun s => by
    refine Fin.cases ?_ (fun b => ?_) s
    · simp only [c, Fin.cons_zero]
      exact L.K'.one_mem
    · simp only [c, Fin.cons_succ]
      exact hc'K b
  have h1 := horth c hcK 0
  simp only [c, Fin.cons_zero, map_one] at h1
  have hd : ∀ b, E'.val (φ (c b) - l b) < 1 := fun b => by
    refine Fin.cases ?_ (fun b0 => ?_) b
    · simp [c, hl0]
    · have he : φ (c b0.succ) - l b0.succ =
          (φ (c' b0) - φ (g b0)) - (l b0.succ - φ (g b0)) := by
        simp only [c, Fin.cons_succ]
        ring
      rw [he]
      refine lt_of_le_of_lt (E'.val.map_sub _ _) (max_lt ?_ ((hQ b0).trans_lt hδ₁1))
      rw [← map_sub, hφ, ← Valuation.map_neg, neg_sub]
      exact hc' b0
  have hsum : φ (∑ b, c b * y b) = coeff 0 (∑ b, C (l b) * map φ (Y.taylor (y b))) +
      ∑ b, (φ (c b) - l b) * φ (y b) := by
    simp only [map_sum, map_mul, coeff_C_mul, coeff_map, coeff_zero_eq_constantCoeff_apply,
      Y.constantCoeff_taylor, sub_mul, Finset.sum_sub_distrib]
    ring
  have hlt : E'.val (φ (∑ b, c b * y b)) < 1 := by
    rw [hsum]
    refine E'.val.map_add_lt ((h 0).trans_lt hδ) (E'.val.map_sum_lt one_ne_zero fun b _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ((hφ _).trans_le (hy b))).trans_lt (hd b)
  rw [hφ] at hlt
  exact absurd h1 (not_le.2 hlt)

/-- **Orthonormality over the base for constants** (item F26-7c). Let `y_0, ..., y_(r-1)` in `KK`
have absolute value at most `1` and be orthonormal over `K'`. For every big isometric extension
`E'` and constants `λ_b` in `E'`, if every coefficient of `∑_b λ_b T(y_b)` is at most `δ`, then
`|λ_s| ≤ δ` for every `s`. -/
theorem valuation_le_of_coeff_sum_C_mul_le {r : ℕ} (y : Fin r → L.KK)
    (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ L.K') → ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (l : Fin r → E'.Q) {δ : ℝ≥0}
    (h : ∀ m, E'.val (coeff m (∑ b, C (l b) *
      map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b)))) ≤ δ)
    (s : Fin r) : E'.val (l s) ≤ δ := by
  classical
  induction r generalizing δ with
  | zero => exact s.elim0
  | succ m ih =>
    by_contra! hs
    obtain ⟨s0, -, hs0⟩ := Finset.exists_max_image Finset.univ (fun b => E'.val (l b))
      Finset.univ_nonempty
    have hμ : δ < E'.val (l s0) := hs.trans_le (hs0 s (Finset.mem_univ _))
    have hμ0 : 0 < E'.val (l s0) := lt_of_le_of_lt zero_le hμ
    have hl0 : l s0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hμ0; exact hμ0.false
    let e := Equiv.swap (0 : Fin (m + 1)) s0
    let y' : Fin (m + 1) → L.KK := fun b => y (e b)
    let l' : Fin (m + 1) → E'.Q := fun b => l (e b) / l s0
    have hG : ∑ b, C (l' b) * map (E'.i : E.Q →+* E'.Q) (Y.taylor (y' b)) =
        C (l s0)⁻¹ * ∑ b, C (l b) * map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b)) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [l', y', e, Equiv.swap_apply_self, div_eq_inv_mul, map_mul, mul_assoc]
    have h' : ∀ J, E'.val (coeff J (∑ b, C (l' b) *
        map (E'.i : E.Q →+* E'.Q) (Y.taylor (y' b)))) ≤ (E'.val (l s0))⁻¹ * δ := fun J => by
      rw [hG, coeff_C_mul, map_mul, map_inv₀]
      exact mul_le_mul_of_nonneg_left (h J) zero_le
    have horth' : ∀ c : Fin (m + 1) → E.Q, (∀ s, c s ∈ L.K') →
        ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y' b) := by
      intro c hc s'
      have := horth (fun b => c (e.symm b)) (fun b => hc _) (e s')
      rw [← Equiv.sum_comp e] at this
      simpa only [Equiv.symm_apply_apply] using this
    have hl'0 : l' 0 = 1 := by
      simp only [l', e, Equiv.swap_apply_left]
      exact div_self hl0
    have hl' : ∀ b, E'.val (l' b) ≤ 1 := fun b => by
      simp only [l']
      rw [map_div₀]
      exact div_le_one_of_le₀ (hs0 _ (Finset.mem_univ _)) zero_le
    refine Y.false_of_coeff_sum_C_mul_le E' y' (fun b => hy _) horth' (fun l'' δ'' h'' s'' => ?_)
      l' hl'0 hl' ((inv_mul_lt_one₀ hμ0).2 hμ) h'
    refine ih (y := fun b => y' b.succ) (hy := fun b => hy _) (l := l'') (δ := δ'') (h := h'')
      (s := s'') (horth := fun c hc s' => ?_)
    have := horth' (Fin.cons 0 c) (fun s => by
      refine Fin.cases ?_ (fun b => ?_) s
      · simp only [Fin.cons_zero]
        exact L.K'.zero_mem
      · simp only [Fin.cons_succ]
        exact hc b) s'.succ
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add] using this

/-- The sup norm of `∑_b λ_b T(y_b)` is at least each `|λ_s|`, for `y_b` as in
`valuation_le_of_coeff_sum_C_mul_le`. -/
theorem valuation_le_unitNorm_sum_C_mul {r : ℕ} (y : Fin r → L.KK)
    (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ L.K') → ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (l : Fin r → E'.Q) (s : Fin r) :
    (E'.val (l s) : ℝ) ≤
      unitNorm E'.val (∑ b, C (l b) * map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b))) := by
  set f := ∑ b, C (l b) * map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b)) with hf
  have hbd : ∀ J, E'.val (coeff J f) ≤ Finset.univ.sup fun b => E'.val (l b) := fun J => by
    refine valuation_coeff_sum_le _ (fun b _ J => ?_) J
    rw [coeff_C_mul, coeff_map, map_mul,
      show ∀ x, E'.val ((E'.i : E.Q →+* E'.Q) x) = E.val x from E'.val_i]
    exact (mul_le_mul' (Finset.le_sup (f := fun b => E'.val (l b)) (Finset.mem_univ b))
      ((Y.valuation_coeff_taylor_le _ _).trans (hy b))).trans_eq (mul_one _)
  have hF : IsUnitBounded E'.val f :=
    isUnitBounded_of_forall fun J => NNReal.coe_le_coe.2 (hbd J)
  have hmain := Y.valuation_le_of_coeff_sum_C_mul_le E' y hy horth l
    (δ := (unitNorm E'.val f).toNNReal) (fun J => by
      rw [← Real.toNNReal_coe (r := E'.val (coeff J f))]
      exact Real.toNNReal_le_toNNReal (hF.coeff_le J)) s
  exact (NNReal.coe_le_coe.2 hmain).trans_eq (Real.coe_toNNReal _ (unitNorm_nonneg f))

/-- **Orthonormality over the base for constant series** (item F26-7c). In the tangent setting of
the Taylor data, the conclusion of `Singularity.Hull.TangentSetting.OrthonormalPreserved` holds for
constant series `c_b = λ_b`: the sup norm of `∑_b c_b(base) T(y_b)` is at least each `|λ_s|`. -/
theorem orthonormalPreserved_C (hP : IsLargeValuedField k w) (hs : Y.ProjectionSurjective)
    (ha : Y.AutomorphismLift) (hg : L.HenselApproximation) {r : ℕ}
    (y : Fin r → (toTangentSetting hP hs ha hg).KK) (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ (toTangentSetting hP hs ha hg).K') →
      ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
    (l : Fin r → E'.Q) (s : Fin r) :
    unitNorm E'.val (C (l s) : MvPowerSeries (Fin j) E'.Q) ≤
      unitNorm E'.val (∑ b, subst (fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q)
        ((toTangentSetting hP hs ha hg).base i)) (C (l b) : MvPowerSeries (Fin j) E'.Q) *
          MvPowerSeries.map (E'.i : E.Q →+* E'.Q)
            ((toTangentSetting hP hs ha hg).taylor (y b))) := by
  simp only [MvPowerSeries.subst_C]
  rw [Hull.unitNorm_C]
  exact Y.valuation_le_unitNorm_sum_C_mul E' y hy horth l s

end LevelTower.TaylorData

end Model

end Singularity
