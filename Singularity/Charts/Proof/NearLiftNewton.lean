/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ChartPBasis
import Singularity.Charts.Proof.NearLiftPoint

/-!
# Newton lifting to a dominating chart

This file is the second half of part (b) of plan item SC-lift of Statement C. Let `C'` be a
regular local chart of `L` that dominates the regular local chart `C`, with log Jacobian matrix
`M` and `J = |det M|`. A point `Q` of the ring `R` of `C` that is near the inclusion, with
`|Q ξ_l - ξ_l| ≤ δ |n_l|` and `δ < J^2`, extends to a point `Q'` of the ring `R'` of `C'` with
`|Q' ξ'_m - ξ'_m| ≤ η |n'_m|` for some `η` with `η J ≤ δ` and `η < 1`.

* `Charts.shiftSubst`, `Charts.evalInt_shiftSubst`, `Charts.pderiv_shiftSubst`: the substitution
  `X_o ↦ a_o + b_o X_{e₀ o}` into polynomials over the integers `{|x| ≤ 1}` of `Ω`, its values and
  its partial derivatives.
* `Charts.det_option_eq`: the determinant of a matrix indexed by `Option ι` after eliminating the
  row and column of `none`.
* `Charts.monoX`, `Charts.aeval_monoX`, `Charts.monoX_zero`, `Charts.shiftSubst_monoX`: the
  monomials in the variables of the monomial coordinates `z'`.
* `Charts.absVal_det_base`: the Jacobian of the lifting equations at the base point has
  absolute value `J`.
* `Charts.IsRegularLocalChart.exists_coord_data`: each coordinate of `C` is a quotient of
  polynomials in `(ξ', θ')` times a monomial in `z'`, with a denominator of absolute value `1`.
* `Charts.IsRegularLocalChart.exists_lift_of_dominates`: **SC-lift (b)**, the lift of `Q` to
  `R'`.

## The proofs

The proof follows Section 21.3, Part 2 of Volume 10. By Lemma 13.3.3(c), `R'` is the local ring
of `k[ξ', θ']`, where every polynomial vanishing at `(ξ', θ')` is a multiple of a polynomial `G'`
with `|∂_Y G'(ξ', θ')| = 1` (`Charts.IsRegularLocalChart.exists_presentation`). The unknowns are
`x_o = ξ'_o + n'_o v_o`, with `ξ'_none = θ'` and `n'_none = 1`. The equations are `G'(x) = 0` and,
for each coordinate `ξ_l = A_l(ξ', θ') ∏ z'^{μ⁺} / (B_l(ξ', θ') ∏ z'^{μ⁻})` of `C`, the equation
`B_l(ξ', θ') A_l(x) ∏ (1 + v)^{μ⁺} = γ_l B_l(x) ∏ (1 + v)^{μ⁻}`, where `γ_l` is `Q ξ_l` divided by
the same monomial. At `v = 0` they have size at most `δ`, by `|Q ξ_l - ξ_l| ≤ δ |n_l|`.

Their Jacobian at `v = 0` has absolute value `J`. The chain rule for the log-dual derivations of
`C'` (Lemma 13.3.6, `Monomialization.IsRegularLocalChart.logDual`) eliminates the row and column
of `θ'`, using `G'(ξ', θ') = 0`, and leaves the log Jacobian matrix
(`Charts.IsLogJacobianMatrix.eq_logDual`) with rows scaled by units and `∂_Y G'` on the diagonal
(Definition 20.1.6). Replacing `ξ_l` by `γ_l` moves the Jacobian by at most `δ < J`, so its
determinant keeps the absolute value `J`. Newton's method (`Monomialization.exists_newton`) gives a
zero `v` with `J |v| ≤ δ`, and `η = |v| < J ≤ 1`. The zero `x` of `G'` gives the point `Q'` of `R'`
(`Charts.exists_algHom_of_root`). The equations at `x` say that `Q'` and `Q` agree on the
coordinates of `C`, so `Q'` extends `Q` by part (a3) (`Charts.IsRegularLocalChart.algHom_ext`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization MvPolynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Subst

variable {ι : Type*} {m : ℕ}

/-- The substitution `X_o ↦ a_o + b_o X_{e₀ o}` from polynomials over `k` in the variables `ι`
to polynomials over `𝒪 = {|c| ≤ 1}` in `m` variables, for a bijection `e₀ : ι ≃ Fin m`. -/
noncomputable def shiftSubst (e₀ : ι ≃ Fin m) (a b : ι → (absVal (κ := κ)).integer) :
    MvPolynomial ι k →+* MvPolynomial (Fin m) (absVal (κ := κ)).integer :=
  eval₂Hom (C.comp (toInteger (κ := κ))) fun o => C (a o) + C (b o) * X (e₀ o)

/-- The value of a substituted polynomial at `v` is the value at `a + b v`. -/
theorem evalInt_shiftSubst (e₀ : ι ≃ Fin m) (a b : ι → (absVal (κ := κ)).integer)
    (v : Fin m → HahnSeries ℝ κ) (f : MvPolynomial ι k) :
    evalInt v (shiftSubst e₀ a b f) =
      aeval (fun o => (a o : HahnSeries ℝ κ) + b o * v (e₀ o)) f := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp only [shiftSubst, evalInt, coe_eval₂Hom, eval₂_C, RingHom.comp_apply, aeval_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X]
    congr 1
    simp [shiftSubst, evalInt]

/-- The partial derivatives of a substituted polynomial: `∂_j` of the substitution is
`b_o` times the substitution of `∂_o`, with `o = e₀⁻¹ j`. -/
theorem pderiv_shiftSubst [DecidableEq ι] (e₀ : ι ≃ Fin m) (a b : ι → (absVal (κ := κ)).integer)
    (j : Fin m) (f : MvPolynomial ι k) :
    pderiv j (shiftSubst e₀ a b f) =
      C (b (e₀.symm j)) * shiftSubst e₀ a b (pderiv (e₀.symm j) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [shiftSubst]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p o hp =>
    have key : pderiv j (shiftSubst e₀ a b (X o : MvPolynomial ι k)) =
        C (b (e₀.symm j)) * shiftSubst e₀ a b (pderiv (e₀.symm j) (X o : MvPolynomial ι k)) := by
      by_cases h : o = e₀.symm j
      · subst h
        simp [shiftSubst, pderiv_X]
      · have h' : e₀ o ≠ j := fun h' => h (by rw [← h', Equiv.symm_apply_apply])
        simp [shiftSubst, pderiv_X, h, h']
    rw [map_mul, Derivation.leibniz, hp, key, smul_eq_mul, smul_eq_mul, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring

end Subst

section Det

open Matrix in
/-- Column operations on a matrix indexed by `Option ι`: if
`K_{none, m} + K_{none, none} t_m = 0` for all `m`, then
`det K = K_{none, none} det (K_{m', m} + K_{m', none} t_m)`. -/
theorem det_option_eq {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Option ι) (Option ι) R) (t : ι → R)
    (h : ∀ m, K none (some m) + K none none * t m = 0) :
    K.det = K none none *
      (Matrix.of fun m' m => K (some m') (some m) + K (some m') none * t m).det := by
  set e : Option ι ≃ ι ⊕ Unit := Equiv.optionEquivSumPUnit ι
  set U : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R := fromBlocks 1 0 (of fun _ m => t m) 1
  have hU : U.det = 1 := by simp [U]
  have hKU : K.submatrix e.symm e.symm * U =
      fromBlocks (of fun m' m => K (some m') (some m) + K (some m') none * t m)
        (of fun m' _ => K (some m') none) 0 (of fun _ _ => K none none) := by
    ext (a | a) (b | b) <;> simp [U, mul_apply, Fintype.sum_sum_type, e, h, one_apply]
  calc K.det = (K.submatrix e.symm e.symm).det * U.det := by
        rw [hU, mul_one, det_submatrix_equiv_self]
    _ = _ := by
        rw [← det_mul, hKU, det_fromBlocks_zero₂₁, det_unique (of fun _ _ => K none none),
          mul_comm]
        rfl

end Det

section Mono

/-- The monomial `∏_r X_{z_r}^{μ_r}` in the monomial coordinates of a chart. -/
noncomputable def monoX (C : Chart k κ) (μ : Fin C.r → ℕ) : MvPolynomial (Option C.Idx) k :=
  ∏ r, X (some (Sum.inl r : C.Idx)) ^ μ r

theorem aeval_monoX {A : Type*} [CommRing A] [Algebra k A] (C : Chart k κ) (μ : Fin C.r → ℕ)
    (y : Option C.Idx → A) : aeval y (monoX C μ) = ∏ r, y (some (Sum.inl r)) ^ μ r := by
  simp [monoX, map_prod]

theorem monoX_zero (C : Chart k κ) : monoX C 0 = 1 := by
  simp [monoX]

/-- The substitution of a monomial when `b = a` on the monomial coordinates:
`∏ (a_r + a_r X_r)^{μ_r} = (∏ a_r^{μ_r}) ∏ (1 + X_r)^{μ_r}`. -/
theorem shiftSubst_monoX {m : ℕ} (C : Chart k κ) (e₀ : Option C.Idx ≃ Fin m)
    {a b : Option C.Idx → (absVal (κ := κ)).integer}
    (hb : ∀ r, b (some (Sum.inl r)) = a (some (Sum.inl r))) (μ : Fin C.r → ℕ) :
    shiftSubst e₀ a b (monoX C μ) =
      MvPolynomial.C (∏ r, a (some (Sum.inl r)) ^ μ r) * shiftSubst e₀ 1 1 (monoX C μ) := by
  simp only [monoX, map_prod, map_pow, shiftSubst, coe_eval₂Hom, eval₂_X, hb,
    ← Finset.prod_mul_distrib, ← mul_pow, Pi.one_apply, map_one, one_mul]
  refine Finset.prod_congr rfl fun r _ => ?_
  ring

end Mono

section Base

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ}

open Matrix Monomialization.IsRegularLocalChart in
/-- **The Jacobian of the lifting system at the base point.** Let `C'` be a regular local chart
with `R' = R_{k[ξ', θ']}` and `G'(ξ', θ') = 0`, `|∂_Y G'(ξ', θ')| = 1`, and let `M` be the
logarithmic Jacobian matrix of `C` with respect to `C'`. Let `F⁺_l, F⁻_l, D_l` be polynomials
with `ξ_l F⁻_l = F⁺_l` and `|F⁻_l|^2 |n_l| = |D_l| ≠ 0` at `(ξ', θ')`. Then the matrix with the
row `n'_{o'} ∂_{o'} G'` and the rows `n'_{o'} (F⁻_l ∂_{o'} F⁺_l - F⁺_l ∂_{o'} F⁻_l) / D_l`, all at
`(ξ', θ')`, has determinant of absolute value `|det M|`. -/
theorem absVal_det_base (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C')
    {e : C.Idx ≃ C'.Idx} {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C C' e M)
    {θ' : HahnSeries ℝ κ} (hθ' : θ' ∈ C'.ring) {G' : MvPolynomial (Option C'.Idx) k}
    (hG' : aeval (etalePoint C' θ') G' = 0)
    (hGY : absVal (aeval (etalePoint C' θ') (pderiv none G')) = 1)
    (Fp Fm Dn : C.Idx → MvPolynomial (Option C'.Idx) k)
    (hrel : ∀ l, C.coord l * aeval (etalePoint C' θ') (Fm l) = aeval (etalePoint C' θ') (Fp l))
    (hDn : ∀ l, absVal (aeval (etalePoint C' θ') (Fm l)) ^ 2 * absVal (C.normalizer l) =
      absVal (aeval (etalePoint C' θ') (Dn l)))
    (hDn0 : ∀ l, aeval (etalePoint C' θ') (Dn l) ≠ 0) :
    absVal (Matrix.of fun o o' : Option C'.Idx => o'.elim 1 C'.normalizer *
      o.elim (aeval (etalePoint C' θ') (pderiv o' G')) fun m' =>
        (aeval (etalePoint C' θ') (Fm (e.symm m')) *
            aeval (etalePoint C' θ') (pderiv o' (Fp (e.symm m'))) -
          aeval (etalePoint C' θ') (Fp (e.symm m')) *
            aeval (etalePoint C' θ') (pderiv o' (Fm (e.symm m')))) /
          aeval (etalePoint C' θ') (Dn (e.symm m'))).det =
      absVal ((M.det : L) : HahnSeries ℝ κ) := by
  set pt := etalePoint C' θ'
  let xL : Option C'.Idx → L := fun o =>
    o.elim ⟨θ', hC'.model.localRing_subset hθ'⟩ (coordIn hC')
  have hval : L.val.comp (aeval xL) = aeval pt :=
    MvPolynomial.algHom_ext fun o => by
      cases o <;> simp [xL, pt, etalePoint, coe_coordIn]
  have hco : ∀ f, ((aeval xL f : L) : HahnSeries ℝ κ) = aeval pt f := fun f =>
    DFunLike.congr_fun hval f
  let nL : Option C'.Idx → L := fun o => o.elim 1 (normalizerIn hC')
  have hnL : ∀ o, ((nL o : L) : HahnSeries ℝ κ) = o.elim 1 C'.normalizer := by
    rintro (_ | m) <;> rfl
  let KL : Matrix (Option C'.Idx) (Option C'.Idx) L := Matrix.of fun o o' =>
    nL o' * o.elim (aeval xL (pderiv o' G')) fun m' =>
      (aeval xL (Fm (e.symm m')) * aeval xL (pderiv o' (Fp (e.symm m'))) -
        aeval xL (Fp (e.symm m')) * aeval xL (pderiv o' (Fm (e.symm m')))) /
        aeval xL (Dn (e.symm m'))
  have hdet : (Matrix.of fun o o' : Option C'.Idx => o'.elim 1 C'.normalizer *
      o.elim (aeval pt (pderiv o' G')) fun m' =>
        (aeval pt (Fm (e.symm m')) * aeval pt (pderiv o' (Fp (e.symm m'))) -
          aeval pt (Fp (e.symm m')) * aeval pt (pderiv o' (Fm (e.symm m')))) /
          aeval pt (Dn (e.symm m'))).det = ((KL.det : L) : HahnSeries ℝ κ) := by
    rw [show ((KL.det : L) : HahnSeries ℝ κ) = L.val KL.det from rfl, AlgHom.map_det]
    congr 1
    refine Matrix.ext fun o o' => ?_
    rcases o with _ | m' <;>
      simp only [KL, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Option.elim_none,
        Option.elim_some, IntermediateField.coe_val, IntermediateField.coe_mul,
        IntermediateField.coe_div, AddSubgroupClass.coe_sub, hco, hnL]
  -- the chain rule for the log-dual derivations of `C'`
  have hchain : ∀ m (f : MvPolynomial (Option C'.Idx) k), logDual hC' m (aeval xL f) =
      nL (some m) * aeval xL (pderiv (some m) f) +
        aeval xL (pderiv none f) * logDual hC' m (xL none) := by
    intro m f
    rw [derivation_aeval_eq_sum_of_fintype, Fintype.sum_option]
    simp only [xL, Option.elim, logDual_coord, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp only [nL, Option.elim]
    ring
  have hGL : aeval xL G' = 0 := by
    apply Subtype.ext
    rw [hco, hG']
    rfl
  have hopt : ∀ m, KL none (some m) + KL none none * logDual hC' m (xL none) = 0 := by
    intro m
    have h := hchain m G'
    rw [hGL, map_zero] at h
    simp only [nL, Option.elim] at h
    simp only [KL, Matrix.of_apply, Option.elim, nL, one_mul]
    linear_combination -h
  have hrelL : ∀ l, aeval xL (Fp l) = coordIn hC l * aeval xL (Fm l) := by
    intro l
    apply Subtype.ext
    rw [IntermediateField.coe_mul, hco, hco, coe_coordIn, hrel]
  have hDξ : ∀ l m, logDual hC' m (coordIn hC l) = normalizerIn hC l * M l (e.symm m) := by
    intro l m
    rw [hM.eq_logDual hC']
    simp only [Matrix.of_apply, Equiv.apply_symm_apply, ofAmbient_normalizer hC,
      ofAmbient_coord hC]
    rw [← mul_assoc, mul_inv_cancel₀ (normalizerIn_ne_zero hC l), one_mul]
  let cL : C.Idx → L := fun l => aeval xL (Fm l) ^ 2 * normalizerIn hC l / aeval xL (Dn l)
  have hK' : (Matrix.of fun m' m => KL (some m') (some m) +
      KL (some m') none * logDual hC' m (xL none)) =
      (Matrix.of fun l j => cL l * M l j).submatrix e.symm e.symm := by
    refine Matrix.ext fun m' m => ?_
    simp only [KL, cL, Matrix.of_apply, Matrix.submatrix_apply, Option.elim, nL, one_mul]
    have h2 := hchain m (Fp (e.symm m'))
    have h3 := hchain m (Fm (e.symm m'))
    rw [hrelL, Derivation.leibniz, hDξ, smul_eq_mul, smul_eq_mul] at h2
    simp only [nL, Option.elim] at h2 h3
    rw [hrelL]
    have h2' := congrArg (fun x => -(aeval xL (Fm (e.symm m'))) / aeval xL (Dn (e.symm m')) * x) h2
    have h3' := congrArg (fun x => coordIn hC (e.symm m') * aeval xL (Fm (e.symm m')) /
      aeval xL (Dn (e.symm m')) * x) h3
    linear_combination h2' + h3'
  have hcL : ∀ l, absVal ((cL l : L) : HahnSeries ℝ κ) = 1 := by
    intro l
    simp only [cL, IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_pow,
      hco, coe_normalizerIn, map_div₀, map_mul, map_pow]
    rw [hDn l, div_self ((Valuation.ne_zero_iff _).2 (hDn0 l))]
  have hKnn : absVal ((KL none none : L) : HahnSeries ℝ κ) = 1 := by
    simp only [KL, Matrix.of_apply, Option.elim, nL, one_mul, hco]
    exact hGY
  rw [hdet, det_option_eq KL _ hopt, hK', det_submatrix_equiv_self, det_mul_column,
    IntermediateField.coe_mul, IntermediateField.coe_mul, IntermediateField.coe_prod, map_mul,
    map_mul, map_prod, hKnn, one_mul]
  simp [hcL]

end Base

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ}

/-- **The coordinates of `C` on a dominating chart.** Let `C'` dominate `C`, with the ring
`R'` of `C'` the local ring of `k[ξ', θ']`. Each coordinate `ξ_l` of `C` satisfies
`ξ_l B(ξ', θ') ∏ z'^{μ⁻} = A(ξ', θ') ∏ z'^{μ⁺}` for polynomials `A, B` over `k` with
`|B(ξ', θ')| = 1`, where `|n_l| |∏ z'^{μ⁻}| = |∏ z'^{μ⁺}|`. -/
theorem exists_coord_data (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C')
    (hd : C'.Dominates C) {θ' : HahnSeries ℝ κ}
    (hR' : C'.ring = localRing (aeval (R := k) (etalePoint C' θ')).range) (l : C.Idx) :
    ∃ (A B : MvPolynomial (Option C'.Idx) k) (μp μm : Fin C'.r → ℕ),
      absVal (aeval (etalePoint C' θ') B) = 1 ∧
      C.coord l * aeval (etalePoint C' θ') (B * monoX C' μm) =
        aeval (etalePoint C' θ') (A * monoX C' μp) ∧
      absVal (C.normalizer l) * absVal (aeval (etalePoint C' θ') (monoX C' μm)) =
        absVal (aeval (etalePoint C' θ') (monoX C' μp)) := by
  set pt := etalePoint C' θ'
  have hrep : ∀ f ∈ C'.ring, ∃ A B : MvPolynomial (Option C'.Idx) k,
      absVal (aeval pt B) = 1 ∧ f * aeval pt B = aeval pt A := by
    intro f hf
    rw [hR', mem_localRing] at hf
    obtain ⟨a, ha, s, hs, hs1, rfl⟩ := hf
    obtain ⟨A, rfl⟩ := (AlgHom.mem_range _).1 ha
    obtain ⟨B, rfl⟩ := (AlgHom.mem_range _).1 hs
    refine ⟨A, B, hs1, div_mul_cancel₀ _ fun h => ?_⟩
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hmono : ∀ μ, aeval pt (monoX C' μ) = ∏ r, C'.z r ^ μ r := fun μ => by
    rw [aeval_monoX]
    rfl
  rcases l with i | l
  · obtain ⟨u, ⟨huR, hu0, huinv⟩, m, hzu⟩ := hd.2 i
    obtain ⟨A, B, hB1, huB⟩ := hrep u huR
    have hu1 : absVal u = 1 := by
      refine le_antisymm (hC'.absVal_le_one_of_mem_ring huR) ?_
      calc (1 : ℝ≥0) = absVal (u * u⁻¹) := by rw [mul_inv_cancel₀ hu0, map_one]
        _ = absVal u * absVal u⁻¹ := map_mul _ _ _
        _ ≤ absVal u * 1 := mul_le_mul' le_rfl (hC'.absVal_le_one_of_mem_ring huinv)
        _ = absVal u := mul_one _
    have hden : ∏ r, C'.z r ^ (-m r).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hC'.z_ne_zero r)
    have hz : C.z i * ∏ r, C'.z r ^ (-m r).toNat = u * ∏ r, C'.z r ^ (m r).toNat := by
      rw [hzu, prod_zpow_eq_div _ hC'.z_ne_zero, mul_assoc, div_mul_cancel₀ _ hden]
    refine ⟨A, B, fun r => (m r).toNat, fun r => (-m r).toNat, hB1, ?_, ?_⟩
    · rw [map_mul, map_mul, hmono, hmono, ← huB]
      change C.z i * _ = _
      linear_combination (aeval pt B) * hz
    · rw [hmono, hmono]
      change absVal (C.z i) * _ = _
      rw [← map_mul, hz, map_mul, hu1, one_mul]
  · obtain ⟨A, B, hB1, hAB⟩ :=
      hrep _ (hd.1.1 (Monomialization.IsRegularLocalChart.coord_mem hC (Sum.inr l)))
    refine ⟨A, B, 0, 0, hB1, ?_, ?_⟩
    · rw [monoX_zero, mul_one, mul_one, hAB]
    · rw [monoX_zero, map_one, map_one, mul_one]
      simp [Chart.normalizer]

/-- **SC-lift (b), lifting to a dominating chart.** Let `C'` be a regular local chart that
dominates the regular local chart `C`, with log Jacobian matrix `M` and `J = |det M|`. Let `Q` be
a point of the ring `R` of `C` near the inclusion, with `|Q ξ_l - ξ_l| ≤ δ |n_l|` on the
coordinates and `δ < J^2`. Then `Q` extends to a point `Q'` of the ring `R'` of `C'`, and there
is `η` with `η J ≤ δ` and `η < 1` such that `|Q' f - f| ≤ η` on `R'` and
`|Q' ξ'_m - ξ'_m| ≤ η |n'_m|` on the coordinates of `C'`. -/
theorem exists_lift_of_dominates (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C')
    (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx} {M : Matrix C.Idx C.Idx L}
    (hM : IsLogJacobianMatrix L C C' e M) {δ : ℝ≥0}
    (hδ : δ < absVal ((M.det : L) : HahnSeries ℝ κ) ^ 2) (Q : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ f : C.ring, absVal (Q f - (f : HahnSeries ℝ κ)) < 1)
    (hQξ : ∀ l (h : C.coord l ∈ C.ring),
      absVal (Q ⟨C.coord l, h⟩ - C.coord l) ≤ δ * absVal (C.normalizer l)) :
    ∃ Q' : C'.ring →ₐ[k] HahnSeries ℝ κ, (∀ f (h : f ∈ C.ring), Q' ⟨f, hd.1.1 h⟩ = Q ⟨f, h⟩) ∧
      ∃ η : ℝ≥0, η * absVal ((M.det : L) : HahnSeries ℝ κ) ≤ δ ∧ η < 1 ∧
        (∀ f : C'.ring, absVal (Q' f - (f : HahnSeries ℝ κ)) ≤ η) ∧
        ∀ m (h : C'.coord m ∈ C'.ring),
          absVal (Q' ⟨C'.coord m, h⟩ - C'.coord m) ≤ η * absVal (C'.normalizer m) := by
  set J := absVal ((M.det : L) : HahnSeries ℝ κ) with hJ
  have hJ0 : 0 < J := pos_iff_ne_zero.2 fun h => by
    rw [h] at hδ
    simp at hδ
  -- the presentation `R' = R_{k[ξ', θ']}` of `C'`
  obtain ⟨θ', hθ', G', hR', hG', hGY, hker⟩ := hC'.exists_presentation
  set pt := etalePoint C' θ' with hpt
  have hpt1 : ∀ o, absVal (pt o) ≤ 1 := by
    rintro (_ | m)
    · exact hC'.absVal_le_one_of_mem_ring hθ'
    · exact hC'.absVal_le_one_of_mem_ring (Monomialization.IsRegularLocalChart.coord_mem hC' m)
  have hmemR' : ∀ P, aeval pt P ∈ C'.ring := fun P => by
    rw [hR']
    exact mem_localRing_of_mem (AlgHom.mem_range_self _ P)
  -- the unknowns: `x_o = ξ'_o + n'_o v_o`, with `ξ'_none = θ'` and `n'_none = 1`
  obtain ⟨nrm, hnrm⟩ : ∃ nrm : Option C'.Idx → HahnSeries ℝ κ,
      ∀ o, nrm o = o.elim 1 C'.normalizer := ⟨_, fun _ => rfl⟩
  have hnrm1 : ∀ o, absVal (nrm o) ≤ 1 := by
    rintro (_ | m) <;> rw [hnrm]
    · simp
    · exact hC'.absVal_normalizer_le_one m
  obtain ⟨aI, haI⟩ : ∃ aI : Option C'.Idx → (absVal (κ := κ)).integer,
      ∀ o, (aI o : HahnSeries ℝ κ) = pt o :=
    ⟨fun o => ⟨pt o, (Valuation.mem_integer_iff _ _).2 (hpt1 o)⟩, fun _ => rfl⟩
  obtain ⟨bI, hbI⟩ : ∃ bI : Option C'.Idx → (absVal (κ := κ)).integer,
      ∀ o, (bI o : HahnSeries ℝ κ) = nrm o :=
    ⟨fun o => ⟨nrm o, (Valuation.mem_integer_iff _ _).2 (hnrm1 o)⟩, fun _ => rfl⟩
  have hb : ∀ r, bI (some (Sum.inl r)) = aI (some (Sum.inl r)) := fun r =>
    Subtype.ext (by rw [hbI, haI, hnrm]; rfl)
  obtain ⟨e₀⟩ : Nonempty (Option C'.Idx ≃ Fin (Fintype.card (Option C'.Idx))) :=
    ⟨Fintype.equivFin _⟩
  obtain ⟨xOf, hxOf⟩ : ∃ xOf : (Fin (Fintype.card (Option C'.Idx)) → HahnSeries ℝ κ) →
      Option C'.Idx → HahnSeries ℝ κ, ∀ v o, xOf v o = pt o + nrm o * v (e₀ o) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = shiftSubst (k := k) e₀ aI bI := ⟨_, rfl⟩
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = shiftSubst (k := k) (κ := κ) e₀ 1 1 := ⟨_, rfl⟩
  have hSv : ∀ v f, evalInt v (S f) = aeval (xOf v) f := by
    intro v f
    rw [hS, evalInt_shiftSubst]
    exact congrArg (fun x => aeval x f) (funext fun o => by rw [hxOf, haI, hbI])
  have hS₁v : ∀ v f, evalInt v (S₁ f) = aeval (fun o => 1 + v (e₀ o)) f := by
    intro v f
    rw [hS₁, evalInt_shiftSubst]
    exact congrArg (fun x => aeval x f) (funext fun o => by simp)
  have hSd : ∀ j f, pderiv j (S f) = MvPolynomial.C (bI (e₀.symm j)) * S (pderiv (e₀.symm j) f) := by
    intro j f
    rw [hS]
    exact pderiv_shiftSubst e₀ aI bI j f
  have hevC : ∀ (v : Fin (Fintype.card (Option C'.Idx)) → HahnSeries ℝ κ)
      (c : (absVal (κ := κ)).integer), evalInt v (MvPolynomial.C c) = c := fun v c =>
    eval₂_C _ _ _
  have hv0 : vecAbs (0 : Fin (Fintype.card (Option C'.Idx)) → HahnSeries ℝ κ) ≤ 1 :=
    vecAbs_le_iff.2 fun _ => by simp
  have hx0 : xOf 0 = pt := by
    funext o
    rw [hxOf]
    simp
  have hS₁0 : ∀ μ, evalInt 0 (S₁ (monoX C' μ)) = 1 := by
    intro μ
    rw [hS₁v, aeval_monoX]
    simp
  have hmono0 : ∀ μ, aeval pt (monoX C' μ) ≠ 0 := fun μ => by
    rw [aeval_monoX]
    exact Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hC'.z_ne_zero r)
  -- the coordinates of `C` on `C'`
  choose A B μp μm hB1 hrel hnorm using fun l => exists_coord_data hC hC' hd hR' l
  have hint : ∀ P : MvPolynomial (Option C'.Idx) k, absVal (aeval pt P) ≤ 1 := absVal_aeval_le_one_of_le hpt1
  obtain ⟨B₀I, hB₀⟩ : ∃ B₀I : C.Idx → (absVal (κ := κ)).integer,
      ∀ l, (B₀I l : HahnSeries ℝ κ) = aeval pt (B l) :=
    ⟨fun l => ⟨_, (Valuation.mem_integer_iff _ _).2 (hint (B l))⟩, fun _ => rfl⟩
  obtain ⟨A₀I, hA₀I⟩ : ∃ A₀I : C.Idx → (absVal (κ := κ)).integer,
      ∀ l, (A₀I l : HahnSeries ℝ κ) = aeval pt (A l) :=
    ⟨fun l => ⟨_, (Valuation.mem_integer_iff _ _).2 (hint (A l))⟩, fun _ => rfl⟩
  have hmonoI : ∀ μ, ∃ c : (absVal (κ := κ)).integer, (c : HahnSeries ℝ κ) =
      aeval pt (monoX C' μ) ∧ S (monoX C' μ) = MvPolynomial.C c * S₁ (monoX C' μ) := fun μ =>
    ⟨∏ r, aI (some (Sum.inl r)) ^ μ r, by rw [aeval_monoX]; push_cast; simp only [haI],
      by rw [hS, hS₁]; exact shiftSubst_monoX C' e₀ hb μ⟩
  choose PI hPI hSmono using hmonoI
  -- the system: `G'(x) = 0` and `B₀ A(x) (1 + v)^{μ⁺} = g B(x) (1 + v)^{μ⁻}`
  obtain ⟨sysOf, hsys⟩ : ∃ sysOf : (C.Idx → (absVal (κ := κ)).integer) →
      Option C'.Idx → MvPolynomial (Fin (Fintype.card (Option C'.Idx))) (absVal (κ := κ)).integer,
      ∀ g o, sysOf g o = o.elim (S G') fun m' =>
        MvPolynomial.C (B₀I (e.symm m')) * S (A (e.symm m')) * S₁ (monoX C' (μp (e.symm m'))) -
          MvPolynomial.C (g (e.symm m')) * S (B (e.symm m')) * S₁ (monoX C' (μm (e.symm m'))) :=
    ⟨_, fun _ _ => rfl⟩
  have hsys_none : ∀ g, sysOf g none = S G' := fun g => by rw [hsys, Option.elim_none]
  have hsys_some : ∀ g m', sysOf g (some m') =
      MvPolynomial.C (B₀I (e.symm m')) * S (A (e.symm m')) * S₁ (monoX C' (μp (e.symm m'))) -
        MvPolynomial.C (g (e.symm m')) * S (B (e.symm m')) * S₁ (monoX C' (μm (e.symm m'))) :=
    fun g m' => by rw [hsys, Option.elim_some]
  have hstarP : ∀ g l, MvPolynomial.C (PI (μp l) * PI (μm l)) * sysOf g (some (e l)) =
      MvPolynomial.C (B₀I l * PI (μm l)) * S (A l * monoX C' (μp l)) -
        MvPolynomial.C (g l * PI (μp l)) * S (B l * monoX C' (μm l)) := by
    intro g l
    rw [hsys_some, e.symm_apply_apply, map_mul S, map_mul S, hSmono, hSmono]
    simp only [map_mul]
    ring
  -- the Jacobian at the base point is the matrix of `absVal_det_base`
  have hjac0 : jacAt (fun j => sysOf A₀I (e₀.symm j)) 0 =
      (Matrix.of fun o o' : Option C'.Idx => o'.elim 1 C'.normalizer *
        o.elim (aeval pt (pderiv o' G')) fun m' =>
          (aeval pt (B (e.symm m') * monoX C' (μm (e.symm m'))) *
              aeval pt (pderiv o' (A (e.symm m') * monoX C' (μp (e.symm m')))) -
            aeval pt (A (e.symm m') * monoX C' (μp (e.symm m'))) *
              aeval pt (pderiv o' (B (e.symm m') * monoX C' (μm (e.symm m'))))) /
            aeval pt (monoX C' (μp (e.symm m')) * monoX C' (μm (e.symm m')))).submatrix
        e₀.symm e₀.symm := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨o, rfl⟩ := e₀.surjective i
    obtain ⟨o', rfl⟩ := e₀.surjective j
    simp only [jacAt, jacobian, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rcases o with _ | m'
    · rw [hsys_none, hSd, map_mul, hevC, hSv, hx0, hbI, hnrm, Equiv.symm_apply_apply]
      rfl
    · obtain ⟨l, rfl⟩ := e.surjective m'
      have hj := congrArg (fun P => evalInt 0 (pderiv (e₀ o') P)) (hstarP A₀I l)
      simp only [pderiv_C_mul, map_sub] at hj
      simp only [hSd] at hj
      simp only [map_mul, hevC, hSv, hx0, hPI, hB₀, hA₀I,
        Equiv.symm_apply_apply, hbI, hnrm, Option.elim] at hj
      simp only [Option.elim, e.symm_apply_apply]
      rw [mul_div_assoc', eq_div_iff (by rw [map_mul]; exact mul_ne_zero (hmono0 _) (hmono0 _))]
      simp only [map_mul]
      linear_combination hj
  have hbase := absVal_det_base hC hC' hM hθ' hG' hGY (fun l => A l * monoX C' (μp l))
    (fun l => B l * monoX C' (μm l)) (fun l => monoX C' (μp l) * monoX C' (μm l)) hrel
    (fun l => by
      simp only [map_mul, hB1 l, one_mul]
      rw [← hnorm l]
      ring)
    (fun l => by rw [map_mul]; exact mul_ne_zero (hmono0 _) (hmono0 _))
  have hdet0 : absVal (jacAt (fun j => sysOf A₀I (e₀.symm j)) 0).det = J := by
    rw [hjac0, Matrix.det_submatrix_equiv_self]
    exact hbase
  have hJ1 : J ≤ 1 := hdet0 ▸ absVal_det_le_one fun i j => absVal_jacAt_le_one hv0 i j
  have hδJ : δ < J := hδ.trans_le (by rw [sq]; exact mul_le_of_le_one_right' hJ1)
  have hδ1 : δ ≤ 1 := (hδJ.trans_le hJ1).le
  -- the target values `γ_l = B₀ ∏ z'^{μ⁻} Q(ξ_l) / ∏ z'^{μ⁺}`
  set Qξ : C.Idx → HahnSeries ℝ κ := fun l =>
    Q ⟨C.coord l, Monomialization.IsRegularLocalChart.coord_mem hC l⟩ with hQξdef
  obtain ⟨γ, hγ⟩ : ∃ γ : C.Idx → HahnSeries ℝ κ, ∀ l, γ l =
      aeval pt (B l) * aeval pt (monoX C' (μm l)) * Qξ l / aeval pt (monoX C' (μp l)) :=
    ⟨_, fun _ => rfl⟩
  have hγA : ∀ l, absVal (γ l - aeval pt (A l)) ≤ δ := by
    intro l
    have h := hrel l
    rw [map_mul, map_mul] at h
    have hdiff : γ l - aeval pt (A l) = aeval pt (B l) * aeval pt (monoX C' (μm l)) *
        (Qξ l - C.coord l) / aeval pt (monoX C' (μp l)) := by
      rw [hγ, eq_div_iff (hmono0 _), sub_mul, div_mul_cancel₀ _ (hmono0 _)]
      linear_combination h
    rw [hdiff, map_div₀, map_mul, map_mul, hB1, one_mul,
      div_le_iff₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hmono0 _)))]
    calc absVal (aeval pt (monoX C' (μm l))) * absVal (Qξ l - C.coord l)
        ≤ absVal (aeval pt (monoX C' (μm l))) * (δ * absVal (C.normalizer l)) :=
          mul_le_mul_right (hQξ l _) _
      _ = δ * absVal (aeval pt (monoX C' (μp l))) := by rw [← hnorm l]; ring
  have hγ1 : ∀ l, absVal (γ l) ≤ 1 := fun l => by
    rw [show γ l = aeval pt (A l) + (γ l - aeval pt (A l)) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (hint _) ((hγA l).trans hδ1))
  obtain ⟨γI, hγI⟩ : ∃ γI : C.Idx → (absVal (κ := κ)).integer,
      ∀ l, (γI l : HahnSeries ℝ κ) = γ l :=
    ⟨fun l => ⟨_, (Valuation.mem_integer_iff _ _).2 (hγ1 l)⟩, fun _ => rfl⟩
  -- the Jacobian at `γ` differs from the one at the base point by at most `δ`
  have hjacdiff : ∀ i j, absVal (jacAt (fun j => sysOf γI (e₀.symm j)) 0 i j -
      jacAt (fun j => sysOf A₀I (e₀.symm j)) 0 i j) ≤ δ := by
    intro i j
    obtain ⟨o, rfl⟩ := e₀.surjective i
    simp only [jacAt, jacobian, Matrix.map_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    rcases o with _ | m'
    · rw [hsys_none, hsys_none, sub_self, map_zero]
      exact zero_le
    · have hsplit : sysOf γI (some m') = sysOf A₀I (some m') +
          MvPolynomial.C (A₀I (e.symm m') - γI (e.symm m')) *
            (S (B (e.symm m')) * S₁ (monoX C' (μm (e.symm m')))) := by
        rw [hsys_some, hsys_some, map_sub]
        ring
      rw [hsplit, map_add, pderiv_C_mul, map_add, add_sub_cancel_left, map_mul, hevC,
        AddSubgroupClass.coe_sub, hA₀I, hγI, map_mul, Valuation.map_sub_swap]
      exact (mul_le_mul' (hγA _) (absVal_evalInt_le_one hv0 _)).trans_eq (mul_one δ)
  have hdetγ : absVal (jacAt (fun j => sysOf γI (e₀.symm j)) 0).det = J := by
    rw [← hdet0]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [hdet0]
    exact (absVal_det_sub_le (fun i j => absVal_jacAt_le_one hv0 i j)
      (fun i j => absVal_jacAt_le_one hv0 i j) hjacdiff).trans_lt hδJ
  have hval : vecAbs (evalVec (fun j => sysOf γI (e₀.symm j)) 0) ≤ δ := by
    rw [vecAbs_le_iff]
    intro i
    obtain ⟨o, rfl⟩ := e₀.surjective i
    simp only [evalVec, Equiv.symm_apply_apply]
    rcases o with _ | m'
    · rw [hsys_none, hSv, hx0, hG', map_zero]
      exact zero_le
    · obtain ⟨l, rfl⟩ := e.surjective m'
      rw [hsys_some, e.symm_apply_apply]
      simp only [map_sub, map_mul, hevC, hSv, hx0, hS₁0, hB₀, hγI, mul_one]
      rw [show aeval pt (B l) * aeval pt (A l) - γ l * aeval pt (B l) =
          aeval pt (B l) * (aeval pt (A l) - γ l) by ring, map_mul, hB1, one_mul,
        Valuation.map_sub_swap]
      exact hγA l
  -- Newton's method
  obtain ⟨θv, hθv0, hθvb⟩ := exists_newton (G := fun j => sysOf γI (e₀.symm j)) hv0
    (by rw [hdetγ]; exact hval.trans_lt hδ)
  rw [hdetγ, sub_zero] at hθvb
  set η := vecAbs θv with hηdef
  have hηJ : η * J ≤ δ := by
    rw [mul_comm]
    exact hθvb.trans hval
  have hηJ' : η < J := by
    by_contra h
    have : J ^ 2 ≤ δ := by
      rw [sq]
      exact (mul_le_mul_left (not_lt.1 h) J).trans hηJ
    exact absurd hδ (not_lt.2 this)
  have hη1 : η < 1 := hηJ'.trans_le hJ1
  have hθe : ∀ o, absVal (θv (e₀ o)) ≤ η := fun o => absVal_le_vecAbs θv _
  set xv := xOf θv with hxv
  have hxv1 : ∀ o, absVal (xv o) ≤ 1 := fun o => by
    rw [hxv, hxOf]
    refine (Valuation.map_add _ _ _).trans (max_le (hpt1 o) ?_)
    rw [map_mul]
    exact mul_le_one' (hnrm1 o) ((hθe o).trans hη1.le)
  have hxvη : ∀ o, absVal (xv o - pt o) ≤ η := fun o => by
    rw [hxv, hxOf, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (hnrm1 o)).trans (hθe o)
  have hGxv : aeval xv G' = 0 := by
    have h := congrFun hθv0 (e₀ none)
    simp only [evalVec, Equiv.symm_apply_apply, hsys_none, hSv, Pi.zero_apply] at h
    exact h
  -- the point `Q'` of `R'`
  obtain ⟨Q₁, hQ₁P, hQ₁b⟩ := exists_algHom_of_root hpt1 hker hxv1 hGxv hη1 hxvη
  let Q' : C'.ring →ₐ[k] HahnSeries ℝ κ :=
    Q₁.comp (Subalgebra.equivOfEq _ _ hR').toAlgHom
  have hQ'P : ∀ P (h : aeval pt P ∈ C'.ring), Q' ⟨aeval pt P, h⟩ = aeval xv P := fun P h =>
    hQ₁P P (hR' ▸ h)
  have hQ'b : ∀ f : C'.ring, absVal (Q' f - (f : HahnSeries ℝ κ)) ≤ η := fun f => hQ₁b _
  -- `Q'` extends `Q`
  have hxz : ∀ r, xv (some (Sum.inl r)) ≠ 0 := fun r => by
    rw [hxv, hxOf, hnrm]
    change C'.z r + C'.z r * θv _ ≠ 0
    rw [show C'.z r + C'.z r * θv (e₀ (some (Sum.inl r))) =
      C'.z r * (1 + θv (e₀ (some (Sum.inl r)))) by ring]
    refine mul_ne_zero (hC'.z_ne_zero r) fun h => ?_
    have h1 : θv (e₀ (some (Sum.inl r))) = -1 := by linear_combination h
    have := (hθe (some (Sum.inl r))).trans_lt hη1
    rw [h1, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hmxv : ∀ μ, aeval xv (monoX C' μ) ≠ 0 := fun μ => by
    rw [aeval_monoX]
    exact Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hxz r)
  have hBxv : ∀ l, aeval xv (B l) ≠ 0 := fun l h => by
    have h1 := Valuation.map_eq_of_sub_lt absVal
      (((absVal_aeval_sub_le_of_forall hxv1 hpt1 hxvη (B l)).trans_lt hη1).trans_eq (hB1 l).symm)
    rw [h, map_zero, hB1] at h1
    exact zero_ne_one h1
  have hext : Q'.comp (Subalgebra.inclusion hd.1.1) = Q := by
    refine hC.algHom_ext (fun f => (hQ'b _).trans_lt hη1) hQ fun l h => ?_
    change Q' ⟨C.coord l, hd.1.1 h⟩ = Qξ l
    have hmul : (⟨C.coord l, hd.1.1 h⟩ : C'.ring) * ⟨_, hmemR' (B l * monoX C' (μm l))⟩ =
        ⟨_, hmemR' (A l * monoX C' (μp l))⟩ := Subtype.ext (hrel l)
    have hQm := congrArg Q' hmul
    rw [map_mul Q', hQ'P, hQ'P] at hQm
    simp only [map_mul] at hQm
    have hrow := congrFun hθv0 (e₀ (some (e l)))
    simp only [evalVec, Equiv.symm_apply_apply, Pi.zero_apply] at hrow
    have hst := congrArg (evalInt θv) (hstarP γI l)
    simp only [map_mul, map_sub, hevC, hSv, hrow, mul_zero, hPI, hB₀,
      hγI] at hst
    have hγP : γ l * aeval pt (monoX C' (μp l)) =
        aeval pt (B l) * aeval pt (monoX C' (μm l)) * Qξ l := by
      rw [hγ, div_mul_cancel₀ _ (hmono0 _)]
    have key : aeval pt (B l) * aeval pt (monoX C' (μm l)) *
        (aeval xv (B l) * aeval xv (monoX C' (μm l))) *
          (Q' ⟨C.coord l, hd.1.1 h⟩ - Qξ l) = 0 := by
      linear_combination (aeval pt (B l) * aeval pt (monoX C' (μm l))) * hQm - hst +
        (aeval xv (B l) * aeval xv (monoX C' (μm l))) * hγP
    have hB0 : aeval pt (B l) ≠ 0 := fun h0 => by
      have := hB1 l
      rw [h0, map_zero] at this
      exact zero_ne_one this
    rcases mul_eq_zero.1 key with h0 | h0
    · exact absurd h0 (mul_ne_zero (mul_ne_zero hB0 (hmono0 _))
        (mul_ne_zero (hBxv l) (hmxv _)))
    · exact sub_eq_zero.1 h0
  refine ⟨Q', fun f h => DFunLike.congr_fun hext ⟨f, h⟩, η, hηJ, hη1, hQ'b, fun m h => ?_⟩
  have h1 : (⟨C'.coord m, h⟩ : C'.ring) = ⟨aeval pt (X (some m)), hmemR' _⟩ :=
    Subtype.ext (by simp only [aeval_X]; rfl)
  rw [h1, hQ'P, aeval_X, hxv, hxOf, hnrm]
  change absVal (C'.coord m + C'.normalizer m * θv (e₀ (some m)) - C'.coord m) ≤ _
  rw [add_sub_cancel_left, map_mul, mul_comm]
  exact mul_le_mul_left (hθe _) _

end IsRegularLocalChart

end Singularity.Charts
