/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LogJacPoint
import Singularity.Charts.Proof.PushJacobian
import Singularity.Charts.Tower.LogJacInf

/-!
# The chart constant bounds the log Jacobian of a pushed chart

Let `Q : K(u) → Ω` be a push with `Q u = u`, `C₁` a monomial chart of `K`, `Cu` the pushed chart of
`C₁` and `R₁` a monomial chart of `Q(K(u))`. The core of the Jacobian bound for a pushed embedding
is `logJacInf K C₁ ≤ |logJac(Cu, R₁)|`. Here it is proved from derivations near the push, which
are taken as a hypothesis.

* `Charts.logJacInf_eq_zero_of_not_isFull`: outside full fields the chart constant is `0`.
* `Charts.IsRegularLocalChart.absVal_det_derivation_mul_prod_le`: let `D_a : L → Ω` be
  derivations with `|D_a ξ'_m| c_a ≤ |ξ'_m|` at the coordinates of a regular local chart `R` of
  `L`. Then `|det (D_a ξ_l / n_l)| ∏ c_a ≤ |logJac(C, R)|` for every chart `C`.
* `Charts.Matrix.det_option_of_col_none`: a matrix over `Option ι` whose column `none` is the unit
  vector at `none` has the determinant of its block over `ι`.
* `Charts.logJacInf_le_absVal_det_push`: the bound above.

## The proofs

For the change of basis, the chain rule on `R` writes `D_a ξ_l / n_l` as `∑_m N a m M l m`, where
`M` is the log Jacobian of `C` against `R` and `N a m = D_a ξ'_{e m} / n'_{e m}`. Each entry of
`N` has absolute value at most `1 / c_a`, so the Leibniz formula and the ultrametric inequality
give `|det N| ∏ c_a ≤ 1`.

For the bound, assume `K` full. For `t < 1` take a monomial chart `C''` of `K` dominating `C₁`
with `max θ t < ε = logJacInf K C''`, and the derivations of the hypothesis at `C''`. The rows
`Dr_a` restricted to `Q(K(u))`, with the `u`-row `Du`, form a family over the coordinates of `Cu`,
each bounded with constant `ε` at the coordinates of `R₁`. Since `Dr_a u = 0` and `Du u = u`, the
block reduction leaves the matrix of `C₁`, whose determinant is at least `logJacInf K C₁` by the
bound at a near point and the comparison in the hypothesis. The change of basis gives
`logJacInf K C₁ · t^n ≤ |logJac(Cu, R₁)|` for all `t < 1`, so the bound holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Outside full fields the chart constant is `0`.** If `K` is not full, the log Jacobians of a
monomial chart `C` against the monomial charts dominating it have no positive lower bound. -/
theorem logJacInf_eq_zero_of_not_isFull {K : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsMonomialChart K C) (h : ¬ IsFull K) : Bridge.logJacInf K C = 0 := by
  by_contra h0
  exact h ⟨C, hC, _, pos_iff_ne_zero.2 h0, fun _ hC' hd _ _ hM =>
    Bridge.logJacInf_le_absVal_det hC' hd hM⟩

/-- **Change of basis for bounded derivations.** Let `R` be a regular local chart of `L`, `C` a
chart whose normalizers lie in `L`, `M` the log Jacobian of `C` against `R` and `D_a : L → Ω`
derivations with `|D_a ξ'_m| c_a ≤ |ξ'_m|` at the coordinates of `R`. Then
`|det (D_a ξ_l / n_l)| · ∏ c_a ≤ |det M|`. -/
theorem IsRegularLocalChart.absVal_det_derivation_mul_prod_le
    {L : IntermediateField k (HahnSeries ℝ κ)} {C R : Chart k κ} (hR : IsRegularLocalChart L R)
    (hNL : ∀ l, C.normalizer l ∈ L) {e : C.Idx ≃ R.Idx} {M : Matrix C.Idx C.Idx L}
    (hM : IsLogJacobianMatrix L C R e M) (D : C.Idx → Derivation k L (HahnSeries ℝ κ))
    (c : C.Idx → ℝ≥0)
    (hD : ∀ a m, absVal (D a (ofAmbient L (R.coord m))) * c a ≤ absVal (R.coord m)) :
    absVal (Matrix.of fun a l => D a (ofAmbient L (C.coord l)) / C.normalizer l).det *
      ∏ a, c a ≤ absVal ((M.det : L) : HahnSeries ℝ κ) := by
  classical
  simp only [ofAmbient_coord hR] at hD
  obtain rfl := hM.eq_logDual hR
  set N : Matrix C.Idx C.Idx (HahnSeries ℝ κ) := Matrix.of fun a m =>
    D a (coordIn hR (e m)) / R.normalizer (e m) with hN
  -- the chain rule on `R` factors the matrix as `N · Mᵀ`
  have hA : (Matrix.of fun a l => D a (ofAmbient L (C.coord l)) / C.normalizer l) =
      N * ((algebraMap L (HahnSeries ℝ κ)).mapMatrix (Matrix.of fun l m =>
        (ofAmbient L (C.normalizer l))⁻¹ * logDual hR (e m) (ofAmbient L (C.coord l)))).transpose := by
    refine Matrix.ext fun a l => ?_
    rw [Matrix.of_apply, Matrix.mul_apply, derivation_eq_sum_logDual hR (D a), ← Equiv.sum_comp e,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hn : ((ofAmbient L (C.normalizer l) : L) : HahnSeries ℝ κ) = C.normalizer l := by
      rw [ofAmbient_of_mem (hNL l)]
    rw [hN, Matrix.of_apply, Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Algebra.smul_def]
    simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      IntermediateField.coe_inv, hn, coe_normalizerIn hR]
    ring
  -- `|det N| ∏ c_a ≤ 1`
  have hN1 : absVal N.det * ∏ a, c a ≤ 1 := by
    by_cases hc : ∏ a, c a = 0
    · rw [hc, mul_zero]
      exact zero_le_one
    have hc' : ∀ a, c a ≠ 0 := fun a ha => hc (Finset.prod_eq_zero (Finset.mem_univ a) ha)
    rw [← le_div_iff₀ (pos_iff_ne_zero.2 hc), one_div, ← Finset.prod_inv_distrib, Matrix.det_apply]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp only [h, one_smul, Units.neg_smul, Valuation.map_neg] <;>
      rw [map_prod, ← Equiv.prod_comp σ (fun a => (c a)⁻¹)] <;>
      refine Finset.prod_le_prod fun i _ => ?_ <;>
      rw [hN, Matrix.of_apply, map_div₀, div_le_iff₀ (hR.absVal_normalizer_pos _), inv_mul_eq_div,
        le_div_iff₀ (pos_iff_ne_zero.2 (hc' _))] <;>
      exact (hD _ _).trans (hR.absVal_coord_le_normalizer _)
  rw [hA, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, map_mul, mul_right_comm]
  exact mul_le_of_le_one_left zero_le hN1

/-- **Block reduction over `Option`.** A matrix over `Option ι` with `A (some a) none = 0` and
`A none none = 1` has the determinant of its block over `ι`. -/
theorem Matrix.det_option_of_col_none {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix (Option ι) (Option ι) R) (h0 : ∀ a, A (some a) none = 0) (h1 : A none none = 1) :
    A.det = (A.submatrix some some).det := by
  set e : Option ι ≃ ι ⊕ Unit := Equiv.optionEquivSumPUnit ι
  rw [← Matrix.det_reindex_self e A, ← Matrix.fromBlocks_toBlocks (Matrix.reindex e e A)]
  have h12 : (Matrix.reindex e e A).toBlocks₁₂ = 0 := by
    ext a b
    simp [e, Matrix.toBlocks₁₂, h0]
  have h22 : (Matrix.reindex e e A).toBlocks₂₂.det = 1 := by
    rw [Matrix.det_unique]
    simp [e, Matrix.toBlocks₂₂, h1]
  rw [h12, Matrix.det_fromBlocks_zero₁₂, h22, mul_one]
  congr 1

/-- **The chart constant bounds the log Jacobian of a pushed chart.** Let `Q : K(u) → Ω` fix
`u ≠ 0`, `C₁` be a monomial chart of `K`, `Cu` the pushed chart and `R₁` a monomial chart of
`Q(K(u))`. Assume that for every monomial chart `C''` of `K` dominating `C₁` with
`θ < logJacInf K C''` there are a `k`-algebra map `P : K → E` that is `θ`-near the inclusion and
derivations `Dr_a : E → Ω` dual to the coordinates of `C''`, bounded with constant
`logJacInf K C''` at the moved coordinates of `C''` and at the coordinates of `R₁`, killing `u`,
together with a `u`-row `Du`, and with the log Jacobian of `C₁` at `P` bounded by that of `Cu`.
Then `logJacInf K C₁ ≤ |logJac(Cu, R₁)|`. -/
theorem logJacInf_le_absVal_det_push {K : IntermediateField k (HahnSeries ℝ κ)} {C₁ : Chart k κ}
    {u : HahnSeries ℝ κ} (Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ) (hLM : HasLM K)
    (hC₁ : IsMonomialChart K C₁) {R₁ : Chart k κ} (hR₁ : IsMonomialChart Q.fieldRange R₁)
    (Cu : Chart k κ) (eP : Option C₁.Idx ≃ Cu.Idx)
    (hnorm : ∀ l (f : adjoinTuple K ![u]), (f : HahnSeries ℝ κ) = C₁.normalizer l →
      Cu.normalizer (eP (some l)) = Q f)
    (hcu : Cu.coord (eP none) = u) (hnu : Cu.normalizer (eP none) = u) (hu0 : u ≠ 0)
    (hQu : Q (adjoinParam K u) = u) {θ : ℝ≥0} (hθ : θ < 1)
    (hDer : ∀ C'' : Chart k κ, IsMonomialChart K C'' → C''.Dominates C₁ →
      θ < Bridge.logJacInf K C'' →
      ∃ (E : IntermediateField k (HahnSeries ℝ κ)) (hKE : K ≤ E) (hQE : Q.fieldRange ≤ E)
        (P : K →ₐ[k] E) (Dr : C''.Idx → Derivation k E (HahnSeries ℝ κ)),
        (∀ f : K, absVal (((P f : E) : HahnSeries ℝ κ) - (f : HahnSeries ℝ κ)) ≤
          θ * absVal (f : HahnSeries ℝ κ)) ∧
        (∀ a b, Dr a (IntermediateField.inclusion hKE (ofAmbient K (C''.coord b))) =
          if a = b then C''.normalizer b else 0) ∧
        (∀ a b, absVal (Dr a (P (ofAmbient K (C''.coord b)) -
            IntermediateField.inclusion hKE (ofAmbient K (C''.coord b)))) *
              Bridge.logJacInf K C'' ≤
          absVal (((P (ofAmbient K (C''.coord b)) : E) : HahnSeries ℝ κ) - C''.coord b)) ∧
        (∀ a m, absVal (Dr a (IntermediateField.inclusion hQE
            (ofAmbient Q.fieldRange (R₁.coord m)))) * Bridge.logJacInf K C'' ≤
          absVal (R₁.coord m)) ∧
        (∀ a (g : E), (g : HahnSeries ℝ κ) = u → Dr a g = 0) ∧
        (∃ Du : Derivation k Q.fieldRange (HahnSeries ℝ κ),
          (∀ g : Q.fieldRange, (g : HahnSeries ℝ κ) = u → Du g = u) ∧
          ∀ m, absVal (Du (ofAmbient Q.fieldRange (R₁.coord m))) * Bridge.logJacInf K C'' ≤
            absVal (R₁.coord m)) ∧
        ∀ e : C₁.Idx ≃ C''.Idx,
          absVal (Matrix.of fun a l => Dr (e a) (P (ofAmbient K (C₁.coord l))) /
              ((P (ofAmbient K (C₁.normalizer l)) : E) : HahnSeries ℝ κ)).det ≤
            absVal (Matrix.of fun a l => Dr (e a)
              (IntermediateField.inclusion hQE (ofAmbient Q.fieldRange (Cu.coord (eP (some l)))))
                / Cu.normalizer (eP (some l))).det)
    (e : Cu.Idx ≃ R₁.Idx) {M : Matrix Cu.Idx Cu.Idx Q.fieldRange}
    (hM : IsLogJacobianMatrix Q.fieldRange Cu R₁ e M) :
    Bridge.logJacInf K C₁ ≤ absVal ((M.det : Q.fieldRange) : HahnSeries ℝ κ) := by
  classical
  by_cases hfull : IsFull K
  swap
  · rw [logJacInf_eq_zero_of_not_isFull hC₁ hfull]
    exact zero_le
  have hC₁R := hC₁.toIsRegularLocalChart
  have huQ : u ∈ Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, hQu⟩
  have hu' : ((ofAmbient Q.fieldRange u : Q.fieldRange) : HahnSeries ℝ κ) = u := by
    rw [ofAmbient_of_mem huQ]
  have hNL : ∀ j, Cu.normalizer j ∈ Q.fieldRange := fun j => by
    obtain ⟨_ | l, rfl⟩ := eP.surjective j
    · rw [hnu]
      exact huQ
    · rw [hnorm l (toAdjoinParam K u (normalizerIn hC₁R l)) rfl]
      exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have key : ∀ t : ℝ≥0, t < 1 → Bridge.logJacInf K C₁ * t ^ Fintype.card Cu.Idx ≤
      absVal ((M.det : Q.fieldRange) : HahnSeries ℝ κ) := by
    intro t ht
    obtain ⟨C'', hC'', hd, hlt⟩ := Bridge.exists_dominates_lt_logJacInf hLM hfull hC₁
      (max_lt hθ ht)
    have hθε := (le_max_left _ _).trans_lt hlt
    obtain ⟨E, hKE, hQE, P, Dr, hP, hDr, hDrε, hDrR, hDru, ⟨Du, hDuu, hDuR⟩, hJf⟩ :=
      hDer C'' hC'' hd hθε
    obtain ⟨e₀⟩ := hC₁R.nonempty_idx_equiv hC''.toIsRegularLocalChart
    -- the bound at the near point `P` and the comparison of the hypothesis
    have h1 := (IsMonomialChart.logJacInf_le_absVal_det_map hKE hC'' hd e₀ P hθ hθε hP Dr hDr
      hDrε).trans (hJf e₀)
    -- the rows `Dr_a` restricted to `Q(K(u))`, and the `u`-row
    let res : Derivation k E (HahnSeries ℝ κ) → Derivation k Q.fieldRange (HahnSeries ℝ κ) :=
      fun d => Derivation.mk' ((d : E →ₗ[k] HahnSeries ℝ κ) ∘ₗ
        (IntermediateField.inclusion hQE).toLinearMap) fun x y => by
        show d (IntermediateField.inclusion hQE (x * y)) =
          (x : HahnSeries ℝ κ) * d (IntermediateField.inclusion hQE y) +
            (y : HahnSeries ℝ κ) * d (IntermediateField.inclusion hQE x)
        rw [map_mul]
        exact d.leibniz _ _
    let D : Cu.Idx → Derivation k Q.fieldRange (HahnSeries ℝ κ) := fun j =>
      (eP.symm j).elim Du fun a => res (Dr (e₀ a))
    have h2 := IsRegularLocalChart.absVal_det_derivation_mul_prod_le hR₁.toIsRegularLocalChart
      hNL hM D (fun _ => Bridge.logJacInf K C'') fun j m => by
        obtain ⟨_ | a, rfl⟩ := eP.surjective j
        · simp only [D, Equiv.symm_apply_apply, Option.elim]
          exact hDuR m
        · simp only [D, Equiv.symm_apply_apply, Option.elim]
          exact hDrR (e₀ a) m
    rw [Finset.prod_const, Finset.card_univ] at h2
    -- the block reduction: `Dr_a u = 0` and `Du u = u`
    have hA : (Matrix.of fun j l => D j (ofAmbient Q.fieldRange (Cu.coord l)) /
        Cu.normalizer l).det = (Matrix.of fun a l => Dr (e₀ a) (IntermediateField.inclusion hQE
          (ofAmbient Q.fieldRange (Cu.coord (eP (some l))))) / Cu.normalizer (eP (some l))).det := by
      rw [← Matrix.det_submatrix_equiv_self eP, Matrix.det_option_of_col_none]
      · congr 1
        refine Matrix.ext fun a l => ?_
        simp only [Matrix.submatrix_apply, Matrix.of_apply, D, Equiv.symm_apply_apply, Option.elim]
        rfl
      · intro a
        simp only [Matrix.submatrix_apply, Matrix.of_apply, D, Equiv.symm_apply_apply, Option.elim,
          hcu, hnu]
        rw [show res (Dr (e₀ a)) (ofAmbient Q.fieldRange u) = 0 from
          hDru (e₀ a) (IntermediateField.inclusion hQE (ofAmbient Q.fieldRange u)) hu', zero_div]
      · simp only [Matrix.submatrix_apply, Matrix.of_apply, D, Equiv.symm_apply_apply,
          Option.elim, hcu, hnu]
        rw [hDuu _ hu', div_self hu0]
    calc Bridge.logJacInf K C₁ * t ^ Fintype.card Cu.Idx
        ≤ Bridge.logJacInf K C₁ * Bridge.logJacInf K C'' ^ Fintype.card Cu.Idx :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le
            ((le_max_right _ _).trans hlt.le) _) zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1.trans_eq (congrArg absVal hA.symm)) zero_le
      _ ≤ _ := h2
  -- let `t → 1`
  refine NNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card Cu.Idx) with hN | hN
  · have h := key 0 zero_lt_one
    rw [hN, pow_zero, mul_one] at h
    exact (mul_le_of_le_one_left zero_le ha.le).trans h
  · have h := key (a ^ ((Fintype.card Cu.Idx : ℝ)⁻¹))
      (NNReal.rpow_lt_one ha (inv_pos.2 (Nat.cast_pos.2 hN)))
    rwa [NNReal.rpow_inv_natCast_pow _ hN.ne', mul_comm] at h

end Singularity.Charts
