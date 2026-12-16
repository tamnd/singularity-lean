/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Taylor
import Singularity.Flows.Proof.Level.GenericBase
import Singularity.Flows.Proof.Polydisc.LineInverse
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# Line flows at a flat level

This file proves (LF), item F36 of the plan for Statement F (issue #1434): every level data `Y` of the kind `flat` at level `j + 1` has a line flow (`Singularity.Model.existsLineFlow`). It is the first of the three parts of the wound dichotomy in Section 19.3, subsection "The descent on levels".

## Main results

* `Singularity.LineFlows.optionEquivLeft_subst_spaceVars`: a series in the space variables is constant in time.
* `Singularity.LineFlows.subst_zeroTime_eq`: setting the time to zero takes the constant term in time.
* `Singularity.Model.LevelData.map_eq_C_of_mem_P₀`: a ring map from `K'` to power series with constant terms `i` sends every `x ∈ P₀` to `i(x)`.
* `Singularity.Model.LevelData.exists_flow`: the flow `ψ` of `K'` along the last base member.
* `Singularity.Model.LevelData.exists_baseFlow`: the flow `φ` that `ψ` induces on the base polydisc.
* `Singularity.Model.LevelData.nonempty_lineFlow`: the line flow.
* `Singularity.Model.existsLineFlow`: (LF).

## The proof

Write `v_m = η(t_m)` for `m ≤ j` and `τ` for the Taylor map of the orthonormal `p`-basis `u` of `K'`. The `v_m` form a `p`-basis of `K'` and the matrix `A` of the linear Taylor coefficients of the `v_m` is invertible (`Singularity.Model.LevelData.isRingPBasis_baseK'`). Choose `c_m ∈ P₀` with `|c_m| = max(1, |v_m|)⁻¹` and put `F_m = c_m (τ(v_m) - v_m)`. These series have zero constant terms, coefficients of norm at most `1` and the linear part `diag(c) A`, whose determinant is not zero.

The maximal line through the inverse of `F` (`Singularity.Polydisc.exists_lineInverse_maximal`) gives `λ' ∈ P₀` and series `Y_i` in one variable, and `ψ = Y ∘ τ` moves `v_j` along `v_j + λ X` with `λ = λ' / c_j` and fixes the other `v_m`. It is iterative since it fixes `λ ∈ P₀` (`Singularity.HasseSchmidtMap.isIterative_of_isRingPBasis`), it fixes the field generated over `k` by the `t_m` with `m < j`, and its coefficients are bounded since the `Y_i` are integral and `τ` is contractive. Since `ψ(u_i) = u_i + Y_i`, the maximality of the line says that `ψ` does not overconverge.

On the base polydisc, `Θ(x) = Σ_m T^m tay'(ψ_m(x))` is a ring map with constant terms the inclusion, so it is the substitution of `φ_i = Θ(u_i) - u_i` into `tay'`, and `φ` is a line flow of the `tay'(v_m)` with speed `λ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace LineFlows

section Time

variable {P σ : Type*} [Field P]

/-- A series in the space variables is constant in time: as a series in the time over
`P⟦X_σ⟧` it is the constant series. -/
theorem optionEquivLeft_subst_spaceVars (f : MvPowerSeries σ P) :
    optionEquivLeft σ P (subst (spaceVars (P := P)) f) = PowerSeries.C f := by
  have h : subst (spaceVars (P := P)) f = rename (Function.Embedding.some : σ ↪ Option σ) f := by
    rw [rename_eq_subst]
    rfl
  have hnone {g : σ → Option σ} (hg : ∀ a, g a = some a) : none ∉ Set.range g :=
    fun ⟨a, ha⟩ => Option.some_ne_none a ((hg a).symm.trans ha)
  rw [h]
  refine PowerSeries.ext fun n => MvPowerSeries.ext fun x => ?_
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ite_eq_left rfl]
    have hx : x.optionElim 0 = Finsupp.embDomain Function.Embedding.some x := by
      ext o
      cases o with
      | none =>
        rw [Finsupp.optionElim_apply_none,
          Finsupp.embDomain_of_notMem_range _ _ _
            (hnone (g := ⇑Function.Embedding.some) fun _ => rfl)]
      | some a =>
        rw [Finsupp.optionElim_apply_some]
        exact (Finsupp.embDomain_apply_self Function.Embedding.some x a).symm
    rw [hx, coeff_embDomain_rename]
  · rw [ite_eq_right hn, coeff_rename_eq_zero, map_zero]
    rintro ⟨y, hy⟩
    apply hn
    have h := DFunLike.congr_fun hy none
    rwa [Finsupp.mapDomain_of_notMem_range _ _ (hnone (g := ⇑Function.Embedding.some) fun _ => rfl),
      Finsupp.optionElim_apply_none, eq_comm] at h

variable [Finite σ]

/-- Setting the time to zero takes the constant term in the time. -/
theorem subst_zeroTime_eq (f : MvPowerSeries (Option σ) P) :
    subst (zeroTime (P := P)) f = PowerSeries.constantCoeff (optionEquivLeft σ P f) := by
  have ha := hasSubst_zeroTime (P := P) (σ := σ)
  obtain ⟨g, hg⟩ : ∃ g, f = X none * g +
      subst (spaceVars (P := P)) (PowerSeries.constantCoeff (optionEquivLeft σ P f)) := by
    refine ⟨(optionEquivLeft σ P).symm (PowerSeries.mk fun n =>
      PowerSeries.coeff (n + 1) (optionEquivLeft σ P f)), (optionEquivLeft σ P).injective ?_⟩
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, optionEquivLeft_X_none,
      optionEquivLeft_subst_spaceVars]
    exact PowerSeries.eq_X_mul_shift_add_const _
  conv_lhs => rw [hg]
  rw [subst_add ha, subst_mul ha, subst_X ha, subst_zeroTime_subst_spaceVars,
    show (zeroTime none : MvPowerSeries σ P) = 0 from rfl, zero_mul, zero_add]

end Time

end LineFlows

namespace Model

open Polydisc Hull

namespace LevelData

section P₀

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)

/-- The members of the subfield `P₀` of `P` are the images of `i₀`. -/
theorem exists_i₀_eq {x : P} (hx : x ∈ Y.T.P₀) : ∃ c, Y.i₀ c = x := by
  have h : x ∈ (Y.T.P₀ : Set P) := hx
  rw [Y.coe_P₀] at h
  exact h

variable [Fact p.Prime] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]

/-- A ring map `θ` from `K'` to power series with constant terms `i` sends every `x ∈ P₀` to the
constant `i(x)`, since `P₀` is perfect. -/
theorem map_eq_C_of_mem_P₀ {σ D : Type*} [CommRing D] [CharP D p] (i : Y.T.K' →+* D)
    (θ : Y.T.K' →+* MvPowerSeries σ D) (hθ : ∀ f, constantCoeff (θ f) = i f) {x : Y.T.K'}
    (hx : (x : P) ∈ Y.T.P₀) : θ x = C (i x) := by
  have hmem : ∀ c, Y.i₀.toRingHom c ∈ Y.T.K' := fun c => Y.T.P₀_le (by
    have h : Y.i₀ c ∈ (Y.T.P₀ : Set P) := by
      rw [Y.coe_P₀]
      exact ⟨c, rfl⟩
    exact h)
  obtain ⟨c, hc⟩ := Y.exists_i₀_eq hx
  have hxc : x = Y.i₀.toRingHom.codRestrict Y.T.K' hmem c := Subtype.ext hc.symm
  rw [hxc]
  exact map_eq_C_of_perfectRing i θ hθ _ c

end P₀

section Flow

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} (Y : LevelData p w η t (j + 1) hj .flat) [Fact p.Prime] [CharP K p]
  [CharP P p] [CharP Y.T.K' p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]

/-- **The flow of `K'`.** Over a state frame there are `λ ∈ P₀`, `λ ≠ 0`, and a ring map
`ψ : K' → K'⟦X⟧` with constant terms the identity and coefficients bounded by the absolute value,
which moves `v_j = η(t_j)` along `v_j + λ X`, fixes the other `v_m = η(t_m)` and does not
overconverge at the `u_i`. -/
theorem exists_flow {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) :
    ∃ (lam : Y.T.K') (ψ : Y.T.K' →+* PowerSeries Y.T.K'), (lam : P) ∈ Y.T.P₀ ∧ lam ≠ 0 ∧
      (∀ x, PowerSeries.constantCoeff (ψ x) = x) ∧
      (∀ x m, w ((PowerSeries.coeff m (ψ x) : Y.T.K') : P) ≤ w x) ∧
      ψ (Y.baseK' (Fin.last j)) =
        PowerSeries.C (Y.baseK' (Fin.last j)) + PowerSeries.C lam * PowerSeries.X ∧
      (∀ m, m ≠ Fin.last j → ψ (Y.baseK' m) = PowerSeries.C (Y.baseK' m)) ∧
      ¬ ∃ r ρ : ℝ≥0, 1 < r ∧ ρ < 1 ∧
        ∀ i m, 0 < m → w ((PowerSeries.coeff m (ψ (Y.T.u i)) : Y.T.K') : P) * r ^ m ≤ ρ := by
  classical
  have hu := Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis
  set wK := w.comap Y.T.K'.subtype
  have hθ0 : ∀ g, constantCoeff (hu.taylor g) = g := hu.taylor_constantCoeff
  have hθle : ∀ g e, wK (coeff e (hu.taylor g)) ≤ wK g := fun g e => by
    have h := hu.valuation_coeff_taylorMap_le Y.T.K'.subtype Y.T.isOrthonormalPBasis_u g e
    rw [IsRingPBasis.coeff_taylorMap] at h
    exact h
  -- the scaling `c_m ∈ P₀` with `|c_m| = max(1, |v_m|)⁻¹`
  have hc : ∀ m, ∃ x : Y.T.K', (x : P) ∈ Y.T.P₀ ∧ wK x = (max 1 (wK (Y.baseK' m)))⁻¹ :=
    fun m => by
      obtain ⟨x, hx, hxw⟩ := Y.T.exists_valuation_eq (max 1 (wK (Y.baseK' m)))⁻¹
      exact ⟨⟨x, Y.T.P₀_le hx⟩, hx, hxw⟩
  choose cK hcP hcw using hc
  have hpos : ∀ m, 0 < max 1 (wK (Y.baseK' m)) := fun m =>
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hcK0 : ∀ m, cK m ≠ 0 := fun m h => by
    have h' := hcw m
    rw [h, map_zero] at h'
    exact inv_ne_zero (hpos m).ne' h'.symm
  have hcle : ∀ m, wK (cK m) * wK (Y.baseK' m) ≤ 1 := fun m => by
    rw [hcw, inv_mul_le_iff₀ (hpos m), mul_one]
    exact le_max_right _ _
  -- the map `F_m = c_m (τ(v_m) - v_m)`
  obtain ⟨F, hF⟩ : ∃ F : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) Y.T.K',
      ∀ m, F m = C (cK m) * (hu.taylor (Y.baseK' m) - C (Y.baseK' m)) := ⟨_, fun _ => rfl⟩
  have h0 : ∀ m, constantCoeff (F m) = 0 := fun m => by
    simp only [hF, map_mul, map_sub, hθ0, constantCoeff_C, sub_self, mul_zero]
  have h1 : ∀ m e, wK (coeff e (F m)) ≤ 1 := fun m e => by
    rw [hF, coeff_C_mul, map_sub, coeff_C]
    split_ifs with he
    · rw [he, coeff_zero_eq_constantCoeff_apply, hθ0, sub_self, mul_zero, map_zero]
      exact zero_le_one
    · rw [sub_zero, map_mul]
      exact (mul_le_mul_of_nonneg_left (hθle _ _) zero_le).trans (hcle m)
  have hA : (Matrix.of fun m i => coeff (Finsupp.single i 1) (F m)).det ≠ 0 := by
    have hM : (Matrix.of fun m i => coeff (Finsupp.single i 1) (F m)) = Matrix.of fun m i =>
        cK m * coeff (Finsupp.single i 1) (hu.taylor (Y.baseK' m)) := by
      ext m i
      rw [Matrix.of_apply, Matrix.of_apply, hF, coeff_C_mul, map_sub, coeff_C,
        ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero]
    have hdet := Matrix.det_mul_column cK
      (Matrix.of fun m i => coeff (Finsupp.single i 1) (hu.taylor (Y.baseK' m)))
    simp only [Matrix.of_apply] at hdet
    rw [hM, hdet]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => hcK0 m)
      (Y.det_coeff_taylor_base_ne_zero hS)
  have hS' : ∀ r : ℝ≥0, ∃ x ∈ {x : Y.T.K' | (x : P) ∈ Y.T.P₀}, wK x = r := fun r => by
    obtain ⟨x, hx, hxw⟩ := Y.T.exists_valuation_eq r
    exact ⟨⟨x, Y.T.P₀_le hx⟩, hx, hxw⟩
  -- the maximal line through the inverse of `F`
  obtain ⟨lam', hlamS, hlam0, Ys, hY0, hY1, hYF, hmax⟩ :=
    Polydisc.exists_lineInverse_maximal wK F h0 h1 hA (Fin.last j) _ hS'
  have hY0' : ∀ i, constantCoeff (Ys i) = 0 := hY0
  have hY1' : ∀ i (e : Unit →₀ ℕ), wK (coeff e (Ys i)) ≤ 1 := fun i e => by
    have he : e = Finsupp.single () (e ()) := by
      ext
      simp
    rw [he]
    exact hY1 i (e ())
  have hYs : HasSubst Ys := hasSubst_of_constantCoeff_zero hY0'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Y.T.K' →+* PowerSeries Y.T.K', ∀ g, ψ g = subst Ys (hu.taylor g) :=
    ⟨(substAlgHom hYs).toRingHom.comp hu.taylor, fun g => substAlgHom_apply hYs _⟩
  have hψ0 : ∀ x, PowerSeries.constantCoeff (ψ x) = x := fun x => by
    rw [hψ]
    exact (constantCoeff_subst_of_constantCoeff_zero hYs hY0' _).trans (hθ0 x)
  have hψle : ∀ x m, w ((PowerSeries.coeff m (ψ x) : Y.T.K') : P) ≤ w x := fun x m => by
    rw [hψ]
    exact LineFlows.coeff_subst_le wK hY0' hY1' (hθle x) (Finsupp.single () m)
  have hψu : ∀ i, ψ (Y.T.u i) = PowerSeries.C (Y.T.u i) + Ys i := fun i => by
    rw [hψ, hu.taylor_coord, subst_add hYs, subst_C, subst_X hYs]
    rfl
  have hψv : ∀ m, PowerSeries.C (cK m) * (ψ (Y.baseK' m) - PowerSeries.C (Y.baseK' m)) =
      if m = Fin.last j then PowerSeries.C lam' * PowerSeries.X else 0 := fun m => by
    rw [← hYF m, hF, subst_mul hYs, subst_C, subst_sub hYs, subst_C, ← hψ]
    rfl
  have hsolve : ∀ m (a : PowerSeries Y.T.K'),
      PowerSeries.C (cK m) * (ψ (Y.baseK' m) - PowerSeries.C (Y.baseK' m)) =
        PowerSeries.C (cK m) * a → ψ (Y.baseK' m) = PowerSeries.C (Y.baseK' m) + a :=
    fun m a h => by
      have h' := congrArg (PowerSeries.C (cK m)⁻¹ * ·) h
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcK0 m), map_one, one_mul] at h'
      rw [← h', add_sub_cancel]
  refine ⟨(cK (Fin.last j))⁻¹ * lam', ψ, ?_, mul_ne_zero (inv_ne_zero (hcK0 _)) hlam0, hψ0,
    hψle, hsolve _ _ ?_, fun m hm => ?_, ?_⟩
  · rw [Subfield.coe_mul, Subfield.coe_inv]
    exact Y.T.P₀.mul_mem (Y.T.P₀.inv_mem (hcP _)) hlamS
  · rw [hψv, ite_eq_left rfl, ← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel₀ (hcK0 _),
      one_mul]
  · rw [← add_zero (PowerSeries.C (Y.baseK' m))]
    exact hsolve m 0 (by rw [hψv, ite_eq_right hm, mul_zero])
  · rintro ⟨r, ρ, hr, hρ, h⟩
    refine hmax ⟨r, ρ, hr, hρ, fun i d hd => ?_⟩
    have h' := h i d hd
    rw [hψu, map_add, PowerSeries.coeff_C, ite_eq_right hd.ne', zero_add] at h'
    exact h'

omit [CharP K p] in
/-- **The flow on the base polydisc.** A flow `ψ` of `K'` as in `exists_flow` induces a line flow
`φ` of the Taylor series `tay'(v_m)` in the last direction with speed `λ`, whose coefficients of
positive order in the time are the Taylor series of the coefficients of `ψ(u_i)`. -/
theorem exists_baseFlow (lam : Y.T.K') (hlam : (lam : P) ∈ Y.T.P₀)
    (ψ : Y.T.K' →+* PowerSeries Y.T.K') (hψ0 : ∀ x, PowerSeries.constantCoeff (ψ x) = x)
    (hψle : ∀ x m, w ((PowerSeries.coeff m (ψ x) : Y.T.K') : P) ≤ w x)
    (hlast : ψ (Y.baseK' (Fin.last j)) =
      PowerSeries.C (Y.baseK' (Fin.last j)) + PowerSeries.C lam * PowerSeries.X)
    (hbase : ∀ m, m ≠ Fin.last j → ψ (Y.baseK' m) = PowerSeries.C (Y.baseK' m)) :
    ∃ φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) P,
      LineFlows.IsLineFlow w (baseSeries Y) (Fin.last j) (lam : P) φ ∧
      ∀ i m (u : Fin (j + 1) →₀ ℕ), 0 < m →
        coeff (Finsupp.single none m + Finsupp.mapDomain some u) (φ i) =
          coeff u (Y.tay' (PowerSeries.coeff m (ψ (Y.T.u i)))) := by
  classical
  -- the ring map `Θ(x) = Σ_m T^m tay'(ψ_m(x))`
  obtain ⟨Θ, hΘe⟩ : ∃ Θ : Y.T.K' →+* MvPowerSeries (Option (Fin (j + 1))) P,
      ∀ x, optionEquivLeft (Fin (j + 1)) P (Θ x) = PowerSeries.map Y.tay' (ψ x) :=
    ⟨(optionEquivLeft (Fin (j + 1)) P).symm.toRingEquiv.toRingHom.comp
      ((PowerSeries.map Y.tay').comp ψ), fun x => AlgEquiv.apply_symm_apply _ _⟩
  have hcΘ : ∀ x (d : Option (Fin (j + 1)) →₀ ℕ),
      coeff d (Θ x) = coeff d.some (Y.tay' (PowerSeries.coeff (d none) (ψ x))) := fun x d => by
    have h := coeff_coeff_optionEquivLeft (Θ x) (d none) d.some
    rw [hΘe, PowerSeries.coeff_map, Finsupp.optionElim_some] at h
    exact h.symm
  have hΘ0 : ∀ x, constantCoeff (Θ x) = (x : P) := fun x => by
    rw [← coeff_zero_eq_constantCoeff_apply, hcΘ, Finsupp.some_zero, Finsupp.coe_zero,
      Pi.zero_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ0,
      coeff_zero_eq_constantCoeff_apply, Y.constantCoeff_tay']
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) P,
      ∀ i, φ i = Θ (Y.T.u i) - C (Y.T.u i : P) := ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ i, constantCoeff (φ i) = 0 := fun i => by
    rw [hφ, map_sub, hΘ0, constantCoeff_C, sub_self]
  have hΘu : ∀ i, Θ (Y.T.u i) = C (Y.T.K'.subtype (Y.T.u i)) + φ i := fun i => by
    rw [hφ]
    exact (add_sub_cancel _ _).symm
  have hΘsubst : ∀ g, Θ g = subst φ (Y.tay' g) := fun g => by
    rw [Y.tay'_eq_taylorMap_u]
    exact (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis).eq_subst_taylorMap Y.T.K'.subtype hφ0
      hΘ0 hΘu g
  have hlamC : Y.tay' lam = C (lam : P) :=
    Y.map_eq_C_of_mem_P₀ Y.T.K'.subtype Y.tay' Y.constantCoeff_tay' hlam
  refine ⟨φ, ⟨fun m d => ?_, hφ0, fun m => ?_, fun m => ?_⟩, fun i m d hm => ?_⟩
  · rw [hφ, map_sub, coeff_C]
    split_ifs with hd
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hΘ0, sub_self, map_zero]
      exact zero_le_one
    · rw [sub_zero, hcΘ]
      exact (Y.valuation_coeff_tay'_le _ _).trans
        ((hψle _ _).trans (Y.T.isOrthonormalPBasis_u.2 m).le)
  · rw [LineFlows.subst_zeroTime_eq, hφ, map_sub, hΘe, optionEquivLeft_C, map_sub,
      PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ0, Y.tay'_u,
      add_sub_cancel_left]
  · show subst φ (Y.tay' (Y.baseK' m)) =
      subst (LineFlows.spaceVars (P := P)) (Y.tay' (Y.baseK' m)) + _
    rw [← hΘsubst]
    apply (optionEquivLeft (Fin (j + 1)) P).injective
    rw [hΘe, map_add, LineFlows.optionEquivLeft_subst_spaceVars]
    split_ifs with hm
    · subst hm
      rw [hlast, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hlamC,
        map_mul, optionEquivLeft_C, optionEquivLeft_X_none]
    · rw [hbase m hm, PowerSeries.map_C, map_zero, add_zero]
  · have hnone : (Finsupp.single none m + Finsupp.mapDomain some d : Option (Fin (j + 1)) →₀ ℕ)
        none = m := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨a, ha⟩ => Option.some_ne_none a ha, add_zero]
    have hsome : (Finsupp.single none m + Finsupp.mapDomain some d).some = d := by
      ext a
      simp [Finsupp.mapDomain_apply_of_injective (Option.some_injective _)]
    have hne : Finsupp.single none m + Finsupp.mapDomain some d ≠ 0 := fun h =>
      hm.ne' (by rw [← hnone, h, Finsupp.coe_zero, Pi.zero_apply])
    rw [hφ, map_sub, coeff_C, ite_eq_right hne, sub_zero, hcΘ, hnone, hsome]

/-- **The line flow.** Over a state frame, level data of the kind `flat` at level `j + 1` have a
line flow. -/
theorem nonempty_lineFlow {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) :
    Nonempty (LineFlow Y) := by
  classical
  obtain ⟨lam, ψ, hlam, hlam0, hψ0, hψle, hlast, hbase, hmax⟩ := Y.exists_flow hS
  obtain ⟨φ, hφ, hcφ⟩ := Y.exists_baseFlow lam hlam ψ hψ0 hψle hlast hbase
  have hψP₀ : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → ψ x = PowerSeries.C x := fun x hx =>
    Y.map_eq_C_of_mem_P₀ (σ := Unit) (RingHom.id _) ψ hψ0 hx
  -- the subfield of `K'` fixed by `ψ`
  let Fix : Subfield Y.T.K' :=
    { toSubring := ψ.eqLocus PowerSeries.C
      inv_mem' := fun x hx => by
        change ψ x⁻¹ = PowerSeries.C x⁻¹
        have hx' : ψ x = PowerSeries.C x := hx
        rcases eq_or_ne x 0 with rfl | hx0
        · rw [inv_zero, map_zero, map_zero]
        · calc ψ x⁻¹ = ψ x⁻¹ * ψ x * PowerSeries.C x⁻¹ := by
                rw [hx', mul_assoc, ← map_mul, mul_inv_cancel₀ hx0, map_one, mul_one]
            _ = PowerSeries.C x⁻¹ := by
                rw [← map_mul, inv_mul_cancel₀ hx0, map_one, one_mul] }
  have hFix : ∀ x, x ∈ Fix ↔ ψ x = PowerSeries.C x := fun _ => Iff.rfl
  have halg : ∀ c : k, algebraMap k K c ∈ (Fix.map Y.T.K'.subtype).comap (η : K →+* P) :=
    fun c => by
      have hc : η (algebraMap k K c) ∈ Y.T.P₀ := by
        rw [AlgHom.commutes]
        exact Y.T.algebraMap_mem c
      rw [Subfield.mem_comap, Subfield.mem_map]
      exact ⟨⟨_, Y.T.P₀_le hc⟩, (hFix _).mpr (hψP₀ _ hc), rfl⟩
  have hbaseL : baseField k t j ≤ ((Fix.map Y.T.K'.subtype).comap (η : K →+* P)).toIntermediateField
      halg := by
    rw [baseField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    have ha' : (a : ℕ) < j := ha
    have hm : (⟨a, by omega⟩ : Fin (j + 1)) ≠ Fin.last j := fun h => by
      have h' := congrArg Fin.val h
      simp only [Fin.val_last] at h'
      omega
    show t a ∈ (Fix.map Y.T.K'.subtype).comap (η : K →+* P)
    rw [Subfield.mem_comap, Subfield.mem_map]
    exact ⟨Y.baseK' ⟨a, by omega⟩, (hFix _).mpr (hbase _ hm), rfl⟩
  have hψbase : ∀ h ∈ baseField k t j, ∀ x : Y.T.K', (x : P) = η h →
      ψ x = PowerSeries.C x := by
    intro h hh x hx
    have hL : h ∈ (Fix.map Y.T.K'.subtype).comap (η : K →+* P) := hbaseL hh
    rw [Subfield.mem_comap, Subfield.mem_map] at hL
    obtain ⟨x', hx'F, hx'⟩ := hL
    have hxx : x' = x := Subtype.ext (hx'.trans hx.symm)
    exact (hFix x).mp (hxx ▸ hx'F)
  have hit : HasseSchmidtMap.IsIterative { toRingHom := ψ, constantCoeff_apply' := hψ0 } :=
    HasseSchmidtMap.isIterative_of_isRingPBasis (Y.isRingPBasis_baseK' hS) _ (Fin.last j) lam
      hlast hbase (hψP₀ lam hlam)
  exact ⟨{
    lam := (lam : P)
    lam_mem := hlam
    lam_ne := fun h => hlam0 (Subtype.ext h)
    ψ := ψ
    constantCoeff_ψ := hψ0
    valuation_coeff_ψ_le := hψle
    ψ_P₀ := hψP₀
    ψ_base := hψbase
    ψ_last := fun x hx => by
      have hx' : x = Y.baseK' (Fin.last j) := Subtype.ext hx
      rw [hx']
      exact hlast
    iterate := fun x l m => by
      rw [Nat.choose_symm_add]
      exact hit l m x
    not_overconvergent := hmax
    φ := φ
    isLineFlow := hφ
    coeff_φ := hcφ }⟩

end Flow

end LevelData

variable (k : Type u) [Field k] (p : ℕ)

/-- **(LF) Line flows.** Every level data of the kind `flat` at level `j + 1` over a state frame
has a line flow. -/
theorem existsLineFlow : ExistsLineFlow k p := by
  intro _ K _ _ _ v n t s j hj hS _ P _ _ _ w η _ Y _
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one P p)⟩
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have : CharP Y.P₀ p := RingHom.charP Y.i₀.toRingHom Y.i₀.toRingHom.injective p
  have : PerfectRing Y.P₀ p := PerfectRing.ofSurjective Y.P₀ p fun c => by
    have hc : Y.i₀ c ∈ Y.T.P₀ := by
      have h : Y.i₀ c ∈ (Y.T.P₀ : Set P) := by
        rw [Y.coe_P₀]
        exact ⟨c, rfl⟩
      exact h
    obtain ⟨y, hy, hyc⟩ := Y.T.exists_pow_eq _ hc
    obtain ⟨d, rfl⟩ := Y.exists_i₀_eq hy
    refine ⟨d, Y.i₀.toRingHom.injective ?_⟩
    rw [frobenius_def, map_pow]
    exact hyc
  exact Y.nonempty_lineFlow hS

end Model

end Singularity
