/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OrthonormalConst

/-!
# Orthonormality over a subfield of the base

This file is groundwork for item F26-7d of the plan for Statement F (issue #1434), the
orthonormality step over the base (`TangentSetting.OrthonormalPreserved`) for polynomial
coefficients. It generalises the constant case (`Isometric/OrthonormalConst.lean`, item F26-7c)
from the field `K'` of the base to a subfield `K₀` of `E` with a perfect core, and it proves that
the fields `K'^(p^N)` have such a core. Following Section 19.3, subsection "The descent on levels".

Let `Y` be Taylor data of a level tower, with Taylor map `T` on `KK`, and let `K₀` be a subfield
of `E` such that every `g ∈ KK` with `|g| ≤ 1`, all of whose coefficients of `T(g) - g` are at most
some `δ < 1`, is within less than `1` of `K₀`. If `y_0, ..., y_(r-1)` in `KK` have absolute value at
most `1` and are orthonormal over `K₀`, then for every big isometric extension `E'` and constants
`λ_b` in `E'`, every coefficient of `∑_b λ_b T(y_b)` is at most some `δ` only if every
`|λ_b| ≤ δ`. For `K₀ = K'` the core is `exists_sub_K'_lt_one_of_coeff_le`, and the result is
`valuation_le_of_coeff_sum_C_mul_le`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.valuation_le_of_coeff_sum_C_mul_le_of_core`: the bound
  `|λ_s| ≤ δ` over a subfield `K₀` with a perfect core.
* `Singularity.Model.LevelTower.TaylorData.valuation_sum_pow_le_tay'`: the box lemma for the
  Taylor map `tay'` of `K'` in the base variables.
* `Singularity.Model.LevelTower.TaylorData.exists_sub_pow_lt_one_of_coeff_le`: if `|g| ≤ 1` and
  every coefficient of `T(g) - g` is at most `δ < 1`, then for every `N` there is `z ∈ K'` with
  `|g - z^(p^N)| < 1`.

## Proof

The proof of `valuation_le_of_coeff_sum_C_mul_le` uses the field `K'` at two places only: the
perfect core `exists_sub_K'_lt_one_of_coeff_le`, which puts the solutions `g_b` near `K'`, and the
orthonormality of the `y_b` over `K'`, which gives the contradiction. Both are hypotheses here, so
the proof is the same with `K₀` in place of `K'`.

For the core of `K'^(p^N)`, the constant case gives `c ∈ K'` with `|g - c| < 1`. Put
`δ₂ = max(δ, |g - c|) < 1`. The coefficients of `T(g - c)` are at most `|g - c|`, so every
coefficient of `T(c) - c` is at most `δ₂`. Since `T(c) - c` is the substitution of the base series
into `tay'(c) - c`, and the base series keep sup norms, every coefficient of `tay'(c) - c` is at
most `δ₂`. Write `c = ∑_f z_f^(p^N) u^f` along the orthonormal `p`-basis `u` of `K'`. The box lemma
for `tay'`, which has `tay'(u_i) = u_i + X_i`, gives `|z_f|^(p^N) ≤ δ₂` for `f ≠ 0`, and so
`|c - z_0^(p^N)| ≤ δ₂` and `|g - z_0^(p^N)| < 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace LevelTower.TaylorData

variable (Y : L.TaylorData) (E' : BigIsometricExtension k E.val)

/-- **The normalized relation over a subfield.** Let `K₀` be a subfield of `E` such that every
`g ∈ KK` with `|g| ≤ 1`, all of whose coefficients of `T(g) - g` are at most some `δ < 1`, is
within less than `1` of `K₀`. Let `y_0, ..., y_m` in `KK` have absolute value at most `1` and be
orthonormal over `K₀`, and suppose the claim holds for `y_1, ..., y_m`. Then no constants
`λ_0 = 1`, `|λ_b| ≤ 1` make every coefficient of `∑_b λ_b T(y_b)` at most some `δ < 1`. -/
theorem false_of_coeff_sum_C_mul_le_of_core [Fact p.Prime] (K₀ : Subfield E.Q)
    (hcore : ∀ (g : L.KK) {δ : ℝ≥0}, E.val (g : E.Q) ≤ 1 → δ < 1 →
      (∀ J, E.val (coeff J (Y.taylor g - C (g : E.Q))) ≤ δ) → ∃ c ∈ K₀, E.val ((g : E.Q) - c) < 1)
    {m : ℕ} (y : Fin (m + 1) → L.KK) (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin (m + 1) → E.Q, (∀ s, c s ∈ K₀) →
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
  -- A large minor.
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
  -- The coefficients are near `KK`.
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
  -- The coefficients are near `K₀`.
  choose c' hc'K hc' using fun b0 => hcore (g b0) (hg1 b0) hδ₁1 (hTg b0)
  -- The contradiction.
  let c : Fin (m + 1) → E.Q := Fin.cons 1 c'
  have hcK : ∀ s, c s ∈ K₀ := fun s => by
    refine Fin.cases ?_ (fun b => ?_) s
    · simp only [c, Fin.cons_zero]
      exact K₀.one_mem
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

/-- **Orthonormality over a subfield with a perfect core.** Let `K₀` be a subfield of `E` such that
every `g ∈ KK` with `|g| ≤ 1`, all of whose coefficients of `T(g) - g` are at most some `δ < 1`, is
within less than `1` of `K₀`. Let `y_0, ..., y_(r-1)` in `KK` have absolute value at most `1` and
be orthonormal over `K₀`. For every big isometric extension `E'` and constants `λ_b` in `E'`, if
every coefficient of `∑_b λ_b T(y_b)` is at most `δ`, then `|λ_s| ≤ δ` for every `s`. For
`K₀ = K'` this is `valuation_le_of_coeff_sum_C_mul_le`, with the core
`exists_sub_K'_lt_one_of_coeff_le`. -/
theorem valuation_le_of_coeff_sum_C_mul_le_of_core [Fact p.Prime] (K₀ : Subfield E.Q)
    (hcore : ∀ (g : L.KK) {δ : ℝ≥0}, E.val (g : E.Q) ≤ 1 → δ < 1 →
      (∀ J, E.val (coeff J (Y.taylor g - C (g : E.Q))) ≤ δ) → ∃ c ∈ K₀, E.val ((g : E.Q) - c) < 1)
    {r : ℕ} (y : Fin r → L.KK) (hy : ∀ s, E.val (y s : E.Q) ≤ 1)
    (horth : ∀ c : Fin r → E.Q, (∀ s, c s ∈ K₀) → ∀ s, E.val (c s) ≤ E.val (∑ b, c b * y b))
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
    have horth' : ∀ c : Fin (m + 1) → E.Q, (∀ s, c s ∈ K₀) →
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
    refine Y.false_of_coeff_sum_C_mul_le_of_core E' K₀ hcore y' (fun b => hy _) horth'
      (fun l'' δ'' h'' s'' => ?_) l' hl'0 hl' ((inv_mul_lt_one₀ hμ0).2 hμ) h'
    refine ih (y := fun b => y' b.succ) (hy := fun b => hy _) (l := l'') (δ := δ'') (h := h'')
      (s := s'') (horth := fun c hc s' => ?_)
    have := horth' (Fin.cons 0 c) (fun s => by
      refine Fin.cases ?_ (fun b => ?_) s
      · simp only [Fin.cons_zero]
        exact K₀.zero_mem
      · simp only [Fin.cons_succ]
        exact hc b) s'.succ
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add] using this

section Box

variable {F : Type*} [Field F] [ExpChar F p] (v : Valuation F ℝ≥0) (φ : E.Q →+* F)

/-- **The box lemma for the Taylor map of the base.** Let `y_b = ∑_f z_(b,f)^(p^N) u^f` in `K'`,
over the exponents `f` with entries below `p^N`, and let `φ : E → F` not increase absolute values.
If every coefficient of `∑_b λ_b φ(tay'(y_b))` is at most `δ`, then
`|∑_b λ_b φ(z_(b,f))^(p^N)| ≤ δ` for every `f`. -/
theorem valuation_sum_pow_le_tay' (hφ : ∀ x, v (φ x) ≤ E.val x) {r N : ℕ} (y : Fin r → L.K')
    (z : Fin r → (Fin j → Fin (p ^ N)) → L.K')
    (hz : ∀ b, y b = ∑ f, z b f ^ p ^ N * ∏ i, L.u i ^ (f i : ℕ)) (l : Fin r → F) {δ : ℝ≥0}
    (h : ∀ m, v (coeff m (∑ b, C (l b) * map φ (Y.tay' (y b)))) ≤ δ)
    (f : Fin j → Fin (p ^ N)) : v (∑ b, l b * φ (z b f) ^ p ^ N) ≤ δ := by
  have hε : ∀ i, v (φ (L.u i)) ≤ 1 := fun i => (hφ _).trans (L.isOrthonormalPBasis_u.2 i).le
  have hT : ∀ b, map φ (Y.tay' (y b)) = ∑ f, map φ (Y.tay' (z b f)) ^ p ^ N *
      ∏ i, (C (φ (L.u i)) + X i) ^ (f i : ℕ) := fun b => by
    rw [hz b]
    simp only [map_sum, map_mul, map_pow, map_prod, Y.tay'_u, map_add, map_C, map_X]
  have hsum : ∑ b, C (l b) * map φ (Y.tay' (y b)) =
      ∑ f, (∑ b, C (l b) * map φ (Y.tay' (z b f)) ^ p ^ N) *
        ∏ i, (C (φ (L.u i)) + X i) ^ (f i : ℕ) := by
    simp only [hT, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hG : ∀ f (m : Fin j →₀ ℕ) (s : Fin j), ¬p ^ N ∣ m s →
      coeff m (∑ b, C (l b) * map φ (Y.tay' (z b f)) ^ p ^ N) = 0 := fun f m s hs => by
    simp only [map_sum, coeff_C_mul, coeff_pow_eq_zero _ N hs, mul_zero, Finset.sum_const_zero]
  have := valuation_constantCoeff_le_of_coeff_le (v := v) (fun i => φ (L.u i)) hε
    (fun f => ∑ b, C (l b) * map φ (Y.tay' (z b f)) ^ p ^ N) hG
    (fun m => by rw [← hsum]; exact h m) f
  simpa only [map_sum, map_mul, constantCoeff_C, map_pow, constantCoeff_map,
    Y.constantCoeff_tay'] using this

end Box

/-- **The perfect core of `K'^(p^N)`** (Lemma A of item F26-7d). If `g ∈ KK` has `|g| ≤ 1` and
every coefficient of `T(g) - g` is at most `δ < 1`, then for every `N` there is `z ∈ K'` with
`|g - z^(p^N)| < 1`. -/
theorem exists_sub_pow_lt_one_of_coeff_le [hp : Fact p.Prime] (hs : Y.ProjectionSurjective)
    (g : L.KK) (hg : E.val (g : E.Q) ≤ 1) {δ : ℝ≥0} (hδ : δ < 1)
    (h : ∀ J, E.val (coeff J (Y.taylor g - C (g : E.Q))) ≤ δ) (N : ℕ) :
    ∃ z ∈ L.K', E.val ((g : E.Q) - z ^ p ^ N) < 1 := by
  classical
  have hq : p ^ N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  obtain ⟨c, hcK, hgc⟩ := Y.exists_sub_K'_lt_one_of_coeff_le g hg hδ h
  set δ₂ : ℝ≥0 := max δ (E.val ((g : E.Q) - c)) with hδ₂
  have hδ₂1 : δ₂ < 1 := max_lt hδ hgc
  have hc1 : E.val c ≤ 1 := by
    rw [show c = (g : E.Q) - ((g : E.Q) - c) by ring]
    exact E.val.map_sub_le hg hgc.le
  let c₀ : L.K' := ⟨c, hcK⟩
  let c₁ : L.KK := ⟨c, L.K'_le hcK⟩
  -- The coefficients of `T(c) - c` are at most `δ₂`.
  have hTc : ∀ J, E.val (coeff J (Y.taylor c₁ - C c)) ≤ δ₂ := fun J => by
    have hsplit : Y.taylor c₁ - C c = (Y.taylor g - C (g : E.Q)) -
        (Y.taylor (g - c₁) - C ((g : E.Q) - c)) := by
      rw [map_sub, map_sub]
      ring
    rw [hsplit, map_sub]
    refine E.val.map_sub_le ((h J).trans (le_max_left _ _)) ?_
    rw [map_sub]
    refine E.val.map_sub_le ((Y.valuation_coeff_taylor_le _ J).trans (le_max_right _ _)) ?_
    rw [coeff_C]
    split_ifs
    · exact le_max_right _ _
    · rw [map_zero]
      exact zero_le
  -- The coefficients of `tay'(c) - c` are at most `δ₂`.
  have hbase : ∀ i, constantCoeff (Y.base i) = 0 := fun i => by
    simp [Y.base_eq i, Y.constantCoeff_taylor]
  have hsubst : Y.taylor c₁ - C c = subst Y.base (Y.tay' c₀ - C c) := by
    rw [subst_sub (hasSubst_of_constantCoeff_zero hbase), subst_C, ← Y.taylor_eq_subst_base c₀]
  have hbd : IsUnitBounded E.val (Y.tay' c₀ - C c) := isUnitBounded_of_forall (M := 1) fun J => by
    rw [← NNReal.coe_one]
    refine NNReal.coe_le_coe.2 ?_
    rw [map_sub]
    refine E.val.map_sub_le ((Y.valuation_coeff_tay'_le c₀ J).trans hc1) ?_
    rw [coeff_C]
    split_ifs
    · exact hc1
    · rw [map_zero]
      exact zero_le
  have hnorm := hs.unitNorm_subst_base _ hbd
  rw [← hsubst] at hnorm
  have hcoef : ∀ J, E.val (coeff J (Y.tay' c₀ - C c)) ≤ δ₂ := fun J => by
    have h1 := hbd.coeff_le J
    rw [← hnorm] at h1
    exact NNReal.coe_le_coe.1 (h1.trans (unitNorm_le_of_forall (NNReal.coe_nonneg δ₂)
      fun J => NNReal.coe_le_coe.2 (hTc J)))
  -- The box lemma for `tay'` at the exponent `0`.
  obtain ⟨zc, hzc⟩ := IsAbsolutePBasis.exists_eq_sum_pow_mul_prod L.isOrthonormalPBasis_u.1.1 N c₀
  let f0 : Fin j → Fin (p ^ N) := fun _ => ⟨0, Nat.pos_of_ne_zero hq⟩
  have he0 : ∏ i, L.u i ^ ((f0 i : Fin (p ^ N)) : ℕ) = 1 := by simp [f0]
  let z : Fin 2 → (Fin j → Fin (p ^ N)) → L.K' := ![zc, fun f => if f = f0 then 1 else 0]
  have hz : ∀ b, (![c₀, 1] : Fin 2 → L.K') b = ∑ f, z b f ^ p ^ N * ∏ i, L.u i ^ (f i : ℕ) := by
    refine Fin.forall_fin_two.2 ⟨hzc, ?_⟩
    rw [Fintype.sum_eq_single f0 fun f hf => by simp [z, hf, zero_pow hq]]
    simp [z, he0]
  have h2 : ∀ J, E.val (coeff J (∑ b, C ((![1, -c] : Fin 2 → E.Q) b) *
      map (RingHom.id E.Q) (Y.tay' ((![c₀, 1] : Fin 2 → L.K') b)))) ≤ δ₂ := fun J => by
    convert hcoef J using 3
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  have hbox := Y.valuation_sum_pow_le_tay' E.val (RingHom.id E.Q) (fun _ => le_rfl) ![c₀, 1] z hz
    ![1, -c] h2 f0
  have hzc0 : E.val ((zc f0 : E.Q) ^ p ^ N - c) ≤ δ₂ := by
    simpa [Fin.sum_univ_two, z, sub_eq_add_neg] using hbox
  refine ⟨zc f0, (zc f0).2, ?_⟩
  rw [show (g : E.Q) - (zc f0 : E.Q) ^ p ^ N = ((g : E.Q) - c) - ((zc f0 : E.Q) ^ p ^ N - c) by
    ring]
  exact lt_of_le_of_lt (E.val.map_sub _ _) (max_lt hgc (hzc0.trans_lt hδ₂1))

end LevelTower.TaylorData

end Model

end Singularity
