/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LevelApprox
import Singularity.Flows.Proof.Action.TaylorCurve

/-!
# Theorem G: Taylor curves that are small on the model

This file is part of item F41 of the plan for the proof of Statement F (issue #1434), step P7-2b.
Let `Y` be a level, with the subfield `M` of its model `S`, the exponent `a` of the model, the
closed fields `KKj ⊆ KK` and the Taylor curves `ψ_γ = subst γ ∘ taylor : KK → P[[T]]` of the
tangent setting of `Y`, for series `γ_b` without constant terms and with coefficients of absolute
value at most `1`.

**Theorem G.** If `|coeff_m ψ_γ(η h)| ≤ c |η h|` for every `h ∈ M` and every `m > 0`, then
`|coeff_m ψ_γ(x)|^(p^a) ≤ c |x|^(p^a)` for every `x ∈ KK` and every `m > 0`. So a Taylor curve, and
by the uniqueness of Taylor curves every ring map `KK → P[[T]]` with constant terms the identity
and bounded coefficients, that is not uniformly small on `KK` is not uniformly small on `η(M)`.

## The proof

Write `c_l(γ) = subst γ (c_l)` for the coordinate change `c` from the Taylor map `tayj` of `KKj` to
that of `KK`, so that `ψ_γ(x) = subst c(γ) (tayj x)` for `x ∈ KKj`.

1. *From `M` to the curve `c(γ)`.* For `h ∈ M` the series of the model is `Φ(h) = tayj(η h)`, so
   `ψ_γ(η h) = subst c(γ) (Φ h)`. Given `m > 0`, take `N` with `p^N > m`. The virtual coordinates
   give `h_s ∈ M` and `a_s` with `|a_s| |η h_s| ≤ c'` such that `∑_s a_s Φ(h_s)` and `X_l` agree
   below `p^N` in every variable. A coefficient of index `m` of a substitution of series without
   constant terms only sees the coefficients of degree at most `m`, so
   `coeff_m c_l(γ) = ∑_s a_s coeff_m ψ_γ(η h_s)`, which is at most `c c'`. Letting `c'` tend to
   `1` gives `|coeff_m c_l(γ)| ≤ c`.
2. *To `KKj`.* For `x ∈ KKj`, `ψ_γ(x) - x` is the difference of the substitutions of `c(γ)` and of
   `0` into `tayj x`, whose coefficients are at most `|x|`, so its coefficients are at most `c |x|`
   (`Singularity.Polydisc.valuation_coeff_subst_sub_le`).
3. *To `KK` by Frobenius.* `x^(p^a) ∈ KKj` for `x ∈ KK`, since `KK = KKj ⊔ η(K)` and
   `η(g)^(p^a) = η(g^(p^a))` with `g^(p^a) ∈ M`. The coefficient of index `p^a m` of
   `ψ_γ(x^(p^a)) = ψ_γ(x)^(p^a)` is `(coeff_m ψ_γ(x))^(p^a)`.

## Main results

* `Singularity.Model.LevelData.pow_mem_KKj`: `x^(p^a) ∈ KKj` for `x ∈ KK`.
* `Singularity.Model.LevelData.valuation_coeff_pow_le_of_taylorCurve`: Theorem G.
* `Singularity.Model.LevelData.exists_lt_coeff_of_taylorCurve`: a Taylor curve that is not
  uniformly small on `KK` is not uniformly small on `η(M)`.
* `Singularity.Model.LevelData.exists_lt_coeff_of_ringHom`: the same for every ring map
  `KK → P[[T]]` with constant terms the identity and coefficients at most `|x|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull Arc

section Truncation

variable {σ P : Type*} [Finite σ] [CommRing P]

/-- The coefficient of index `m` of a substitution of series without constant terms into a series
in one variable only depends on the coefficients of degree at most `m`. -/
private theorem coeff_subst_eq_of_coeff_eq {a : σ → PowerSeries P}
    (ha : ∀ s, PowerSeries.constantCoeff (a s) = 0) {f g : MvPowerSeries σ P} {m : ℕ}
    (h : ∀ u : σ →₀ ℕ, u.degree ≤ m → coeff u f = coeff u g) :
    PowerSeries.coeff m (subst a f) = PowerSeries.coeff m (subst a g) := by
  have hs := hasSubst_of_constantCoeff_zero (a := a) ha
  change coeff (Finsupp.single () m) (subst a f) = coeff (Finsupp.single () m) (subst a g)
  rw [coeff_subst hs, coeff_subst hs]
  refine finsum_congr fun u => ?_
  by_cases hu : u.degree ≤ m
  · rw [h u hu]
  · have hX : (PowerSeries.X : PowerSeries P) ^ u.degree ∣ u.prod fun s e => a s ^ e := by
      rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun s _ =>
        pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 (ha s)) _
    have h0 : coeff (Finsupp.single () m) (u.prod fun s e => a s ^ e) = 0 :=
      PowerSeries.X_pow_dvd_iff.1 hX m (lt_of_not_ge hu)
    rw [h0, smul_zero, smul_zero]

end Truncation

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ)

/-- The Frobenius power `x^(p^a)` of a member of `KK` lies in `KKj`: `KK = KKj ⊔ η(K)` and
`η(g)^(p^a) = η(g^(p^a))` with `g^(p^a)` in the subfield of the model. -/
theorem pow_mem_KKj (x : Y.T.KK) : (x : P) ^ p ^ Y.S.a ∈ Y.KKj := by
  have hle : Y.T.KK ≤ Y.KKj.comap (iterateFrobenius P p Y.S.a) := by
    rw [Y.KK_eq]
    refine sup_le (fun y hy => ?_) fun y hy => ?_
    · rw [Subfield.mem_comap, iterateFrobenius_def]
      exact pow_mem hy _
    · obtain ⟨g, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      rw [Subfield.mem_comap, iterateFrobenius_def, ← map_pow η]
      exact Y.map_mem_KKj ⟨_, Y.S.pow_mem g⟩
  exact hle x.2

variable {γ : Fin n ⊕ Fin 0 → PowerSeries P}

/-- On `KKj` a Taylor curve is the substitution of the curve `c(γ)` into the Taylor map `tayj`. -/
private theorem taylorCurve_eq_subst (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0) {x : P}
    (hxj : x ∈ Y.KKj) (hx : x ∈ Y.T.KK) :
    Y.T.taylorCurve γ hγ0 ⟨x, hx⟩ = subst (fun l => subst γ (Y.c l)) (Y.tayj ⟨x, hxj⟩) := by
  rw [TangentSetting.taylorCurve_apply, Y.taylor_eq ⟨x, hxj⟩ hx,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero Y.constantCoeff_c)
      (hasSubst_of_constantCoeff_zero (a := γ) hγ0)]

private theorem constantCoeff_curve (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0)
    (l : Fin n) : PowerSeries.constantCoeff (subst γ (Y.c l)) = 0 := by
  change MvPowerSeries.constantCoeff (subst γ (Y.c l)) = 0
  rw [constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero (a := γ) hγ0) hγ0,
    Y.constantCoeff_c]

private theorem hasIntegralCoeffs_curve (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0)
    (hγ1 : ∀ b m, w (PowerSeries.coeff m (γ b)) ≤ 1) (l : Fin n) :
    HasIntegralCoeffs w (subst γ (Y.c l)) := fun u => by
  have h1 : ∀ b (u : Unit →₀ ℕ), w (MvPowerSeries.coeff u (γ b)) ≤ 1 := fun b u => by
    rw [Finsupp.unique_single u]; exact hγ1 b (u ())
  exact LineFlows.coeff_subst_le w hγ0 h1 (Y.valuation_coeff_c_le l) u

variable [Fact p.Prime] [CharP P p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]

omit [CharP P p] in
/-- Step 1 of Theorem G: the positive-order coefficients of the curve `c(γ)` are at most `c`. -/
private theorem valuation_coeff_curve_le (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0)
    {c : ℝ≥0} (hsmall : ∀ (h : Y.S.M) (m : ℕ), 0 < m →
      w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 ⟨η h, Y.T.map_mem_KK h⟩)) ≤ c * w (η h))
    (l : Fin n) (m : ℕ) (hm : 0 < m) :
    w (PowerSeries.coeff m (subst γ (Y.c l))) ≤ c := by
  classical
  have hcs : HasSubst fun l => subst γ (Y.c l) :=
    hasSubst_of_constantCoeff_zero (Y.constantCoeff_curve hγ0)
  have key : ∀ c' : ℝ≥0, 1 < c' → w (PowerSeries.coeff m (subst γ (Y.c l))) ≤ c * c' := by
    intro c' hc'
    obtain ⟨r, hs, a, hle, hsum⟩ :=
      Y.S.isVirtualCoordinates.exists_sum m l c' hc'
    have hlt : m < p ^ m := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have e := coeff_subst_eq_of_coeff_eq (Y.constantCoeff_curve hγ0)
      (f := ∑ s, a s • Y.S.Φ (hs s)) (g := X l) (m := m)
      fun u hu => hsum u fun i => lt_of_le_of_lt ((Finsupp.le_degree i u).trans hu) hlt
    rw [subst_X hcs, ← coe_substAlgHom hcs, map_sum] at e
    rw [← e, map_sum]
    refine Valuation.map_sum_le w fun s _ => ?_
    have hle' : w (a s) * w (η (hs s)) ≤ c' := hle s
    have hΦ : substAlgHom hcs (a s • Y.S.Φ (hs s)) =
        a s • Y.T.taylorCurve γ hγ0 ⟨η (hs s), Y.T.map_mem_KK _⟩ := by
      rw [map_smul, coe_substAlgHom, Y.Φ_eq_tayj,
        ← Y.taylorCurve_eq_subst hγ0 (Y.map_mem_KKj (hs s)) (Y.T.map_mem_KK _)]
    simp only [hΦ, PowerSeries.coeff_smul, smul_eq_mul, map_mul]
    calc w (a s) * w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 ⟨η (hs s), _⟩))
        ≤ w (a s) * (c * w (η (hs s))) := _root_.mul_le_mul_right (hsmall _ m hm) _
      _ = c * (w (a s) * w (η (hs s))) := by ring
      _ ≤ c * c' := _root_.mul_le_mul_right hle' c
  refine NNReal.le_of_forall_lt_one_mul_le fun b hb => ?_
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have h := key b⁻¹ ((one_lt_inv₀ (pos_iff_ne_zero.2 hb0)).2 hb)
  calc b * w (PowerSeries.coeff m (subst γ (Y.c l))) ≤ b * (c * b⁻¹) :=
        _root_.mul_le_mul_right h b
    _ = c := by rw [mul_comm c, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]

/-- Step 2 of Theorem G: on `KKj` the positive-order coefficients of `ψ_γ(x)` are at most
`c |x|`. -/
private theorem valuation_coeff_taylorCurve_le_of_mem_KKj
    (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0)
    (hγ1 : ∀ b m, w (PowerSeries.coeff m (γ b)) ≤ 1) {c : ℝ≥0}
    (hsmall : ∀ (h : Y.S.M) (m : ℕ), 0 < m →
      w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 ⟨η h, Y.T.map_mem_KK h⟩)) ≤ c * w (η h))
    {x : P} (hxj : x ∈ Y.KKj) (hx : x ∈ Y.T.KK) (m : ℕ) (hm : 0 < m) :
    w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 ⟨x, hx⟩)) ≤ c * w x := by
  have hUV : ∀ l (u : Unit →₀ ℕ), w (coeff u (subst γ (Y.c l) - 0)) ≤ c := fun l u => by
    rw [sub_zero]
    obtain ⟨e, rfl⟩ : ∃ e, u = Finsupp.single () e := ⟨u (), Finsupp.unique_single u⟩
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
      change w (PowerSeries.constantCoeff (subst γ (Y.c l))) ≤ c
      rw [Y.constantCoeff_curve hγ0, map_zero]
      exact zero_le
    · exact Y.valuation_coeff_curve_le hγ0 hsmall l e he
  have hd := valuation_coeff_subst_sub_le (U := fun l => subst γ (Y.c l)) (V := 0)
    (Y.constantCoeff_curve hγ0) (fun _ => map_zero _)
    (Y.hasIntegralCoeffs_curve hγ0 hγ1) (fun _ _ => by simp) hUV
    (Y.valuation_coeff_tayj_le ⟨x, hxj⟩) (Finsupp.single () m)
  rw [subst_zero_eq_C_constantCoeff, map_sub, coeff_map, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 hm.ne'), map_zero, sub_zero, mul_comm] at hd
  rw [Y.taylorCurve_eq_subst hγ0 hxj hx]
  exact hd

/-- **Theorem G.** If a Taylor curve `ψ_γ` of the level, with `γ` integral and without constant
terms, satisfies `|coeff_m ψ_γ(η h)| ≤ c |η h|` for every `h` in the subfield `M` of the model and
every `m > 0`, then `|coeff_m ψ_γ(x)|^(p^a) ≤ c |x|^(p^a)` for every `x ∈ KK` and every `m > 0`. -/
theorem valuation_coeff_pow_le_of_taylorCurve (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0)
    (hγ1 : ∀ b m, w (PowerSeries.coeff m (γ b)) ≤ 1) {c : ℝ≥0}
    (hsmall : ∀ (h : Y.S.M) (m : ℕ), 0 < m →
      w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 ⟨η h, Y.T.map_mem_KK h⟩)) ≤ c * w (η h))
    (x : Y.T.KK) (m : ℕ) (hm : 0 < m) :
    w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 x)) ^ p ^ Y.S.a ≤
      c * w (x : P) ^ p ^ Y.S.a := by
  have hq : 0 < p ^ Y.S.a := pow_pos (Fact.out : p.Prime).pos _
  have h := Y.valuation_coeff_taylorCurve_le_of_mem_KKj hγ0 hγ1 hsmall (Y.pow_mem_KKj x)
    (x ^ p ^ Y.S.a).2 (p ^ Y.S.a * m) (Nat.mul_pos hq hm)
  have e : (⟨(x : P) ^ p ^ Y.S.a, (x ^ p ^ Y.S.a).2⟩ : Y.T.KK) = x ^ p ^ Y.S.a := rfl
  rw [e, map_pow (Y.T.taylorCurve γ hγ0), coeff_pow_char_pow_mul p, map_pow w, map_pow w] at h
  exact h

/-- A Taylor curve that is not uniformly small on `KK` is not uniformly small on the image `η(M)`
of the subfield of the model: for every `c < 1` some `h ∈ M` and `m > 0` have
`|coeff_m ψ_γ(η h)| > c |η h|`. -/
theorem exists_lt_coeff_of_taylorCurve (hγ0 : ∀ b, PowerSeries.constantCoeff (γ b) = 0)
    (hγ1 : ∀ b m, w (PowerSeries.coeff m (γ b)) ≤ 1)
    (hnot : ∀ c : ℝ≥0, c < 1 → ∃ (x : Y.T.KK) (m : ℕ), 0 < m ∧
      c * w (x : P) < w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 x))) (c : ℝ≥0) (hc : c < 1) :
    ∃ (h : Y.S.M) (m : ℕ), 0 < m ∧
      c * w (η h) < w (PowerSeries.coeff m (Y.T.taylorCurve γ hγ0 ⟨η h, Y.T.map_mem_KK h⟩)) := by
  by_contra hcon
  push Not at hcon
  have hq : p ^ Y.S.a ≠ 0 := (pow_pos (Fact.out : p.Prime).pos _).ne'
  have hc' : c ^ ((p ^ Y.S.a : ℕ) : ℝ)⁻¹ < 1 :=
    NNReal.rpow_lt_one hc (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hq))
  obtain ⟨x, m, hm, hlt⟩ := hnot _ hc'
  have hG := Y.valuation_coeff_pow_le_of_taylorCurve hγ0 hγ1 hcon x m hm
  rw [← NNReal.rpow_inv_natCast_pow c hq, ← mul_pow] at hG
  exact (not_le.2 hlt) ((pow_le_pow_iff_left₀ zero_le zero_le hq).1 hG)

/-- A ring map `Ψ : KK → P[[T]]` with constant terms the identity and coefficients at most `|x|`
that is not uniformly small on `KK` is not uniformly small on `η(M)`: it is the Taylor curve of
`γ_b = Ψ(ε_b) - ε_b` (`Singularity.Hull.TangentSetting.eq_taylorCurve`). -/
theorem exists_lt_coeff_of_ringHom (Ψ : Y.T.KK →+* PowerSeries P)
    (hΨ0 : ∀ x, PowerSeries.constantCoeff (Ψ x) = x)
    (hΨ1 : ∀ x m, w (PowerSeries.coeff m (Ψ x)) ≤ w (x : P))
    (hnot : ∀ c : ℝ≥0, c < 1 → ∃ (x : Y.T.KK) (m : ℕ), 0 < m ∧
      c * w (x : P) < w (PowerSeries.coeff m (Ψ x))) (c : ℝ≥0) (hc : c < 1) :
    ∃ (h : Y.S.M) (m : ℕ), 0 < m ∧
      c * w (η h) < w (PowerSeries.coeff m (Ψ ⟨η h, Y.T.map_mem_KK h⟩)) := by
  have hγ0 : ∀ b, PowerSeries.constantCoeff (Ψ (Y.T.ε b) - PowerSeries.C (Y.T.ε b : P)) = 0 :=
    fun b => by rw [map_sub, hΨ0, PowerSeries.constantCoeff_C, sub_self]
  have hγ1 : ∀ b m, w (PowerSeries.coeff m (Ψ (Y.T.ε b) - PowerSeries.C (Y.T.ε b : P))) ≤ 1 :=
    fun b m => by
      have hε : w (Y.T.ε b : P) = 1 := Y.T.isOrthonormalPBasis_ε.2 b
      rw [map_sub]
      refine (Valuation.map_sub w _ _).trans (max_le ((hΨ1 _ m).trans hε.le) ?_)
      rw [PowerSeries.coeff_C]
      split_ifs
      · exact hε.le
      · rw [map_zero]; exact zero_le_one
  have e := RingHom.congr_fun (TangentSetting.eq_taylorCurve Ψ hΨ0)
  obtain ⟨h, m, hm, hlt⟩ := Y.exists_lt_coeff_of_taylorCurve hγ0 hγ1 (fun c hc => by
    obtain ⟨x, m, hm, hlt⟩ := hnot c hc
    exact ⟨x, m, hm, by rwa [e x] at hlt⟩) c hc
  exact ⟨h, m, hm, by rwa [e]⟩

end LevelData

end Model

end Singularity
