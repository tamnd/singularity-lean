/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Nullstellensatz
import Singularity.Charts.Letter.PushClauses
import Singularity.Charts.Proof.MonicQuotientBasis
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# Small zeros of twist systems

Let `c` be a coefficient family of `p`-degree at most `D` with `|c| ≤ 1`, whose `inl` block `A`
at the top `p`-degree has `|det A| = 1`. For every `τ` the twist system `twistPoly p c` has a zero
`(s, τ)`, and every such zero has `|s_j| ≤ R` as soon as `|τ_j| ≤ R` and `1 ≤ R`. If moreover the
`inr` block at the top `p`-degree is the identity, `s^(p^D)` is `-A⁻¹ τ^(p^D)` up to an error
smaller than `R^(p^D)`, the input of `Charts.isGaussTuple_of_pow_eq_mulVec_add`.

## Main statements

* `Letter.eval_twistPoly_eq`: the twist system at `(s, τ)` is `A s^(p^D)` plus the rest.
* `Letter.exists_twistPoly_eq_zero`: the twist system has a zero `(s, τ)` for every `τ`.
* `Letter.absVal_le_of_twistPoly_eq_zero`: at a zero, `|τ_j| ≤ R` gives `|s_j| ≤ R`.
* `Letter.exists_pow_eq_mulVec_add_of_twistPoly_eq_zero`: `s^(p^D) = -N τ^(p^D) + δ` with
  `|δ_i| < R^(p^D)` for a left inverse `N` of `A`.

## The proofs

Solving for `s^(p^D)` with `A⁻¹` turns the system into `X_i^(p^D) + (terms of degree < p^D)`.
The quotient by such a system is free with a nonempty basis (`Charts.monicQuotientBasis`), so the
ideal is proper and the Nullstellensatz gives a zero. For the bound, if `M = max |s_j| > R`, the
rest has absolute value `< M^(p^D)`, and so does `A⁻¹` applied to it, since `A⁻¹` has entries of
absolute value at most `1`. This contradicts `|s_m^(p^D)| = M^(p^D)` at a maximizer `m`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

open scoped Matrix

universe u

namespace Singularity.Charts.Letter

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

variable {p e D : ℕ} {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ}

/-- The twist system at `(s, τ)` without the `inl` terms of top `p`-degree: the lower `inl` terms
and all `inr` terms. -/
noncomputable def twistRest (p : ℕ) (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → Ω)
    (s τ : Fin e → Ω) (i : Fin e) : Ω :=
  (∑ j, ∑ d : Fin D, c i (Sum.inl j) d.castSucc * s j ^ p ^ (d : ℕ)) +
    ∑ j, ∑ d, c i (Sum.inr j) d * τ j ^ p ^ (d : ℕ)

/-- The twist system at `(s, τ)` is the top `inl` block applied to `s^(p^D)`, plus the rest. -/
theorem eval_twistPoly_eq (s τ : Fin e → Ω) (i : Fin e) :
    eval (Sum.elim s τ) (twistPoly p c i) =
      ((Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)) *ᵥ fun j => s j ^ p ^ D) i +
        twistRest p c s τ i := by
  simp only [twistPoly, twistRest, map_add, map_sum, map_mul, map_pow, eval_C, eval_X,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_castSucc, Finset.sum_add_distrib, Fin.val_castSucc, Fin.val_last]
  ring

/-- At a zero of the twist system, a left inverse `N` of the top `inl` block gives
`s^(p^D) = -N (rest)`. -/
theorem pow_eq_neg_mulVec_twistRest {N : Matrix (Fin e) (Fin e) Ω}
    (hN : N * Matrix.of (fun i j => c i (Sum.inl j) (Fin.last D)) = 1) {s τ : Fin e → Ω}
    (h : ∀ i, eval (Sum.elim s τ) (twistPoly p c i) = 0) :
    (fun j => s j ^ p ^ D) = -(N *ᵥ twistRest p c s τ) := by
  have hA : (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)) *ᵥ (fun j => s j ^ p ^ D) =
      -twistRest p c s τ := funext fun i => by
    have he := eval_twistPoly_eq (c := c) (p := p) s τ i
    rw [h i] at he
    exact eq_neg_of_add_eq_zero_left he.symm
  rw [← Matrix.mulVec_neg, ← hA, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec]

private theorem absVal_mul_pow_lt (hp : 1 < p) {y x : Ω} {B C : ℝ≥0} (hy : absVal y ≤ 1)
    (hx : absVal x ≤ B) (hB : 1 ≤ B) {d n : ℕ} (hdn : d ≤ n) (hC : B ^ p ^ n < C) :
    absVal (y * x ^ p ^ d) < C := by
  rw [map_mul, map_pow]
  calc absVal y * absVal x ^ p ^ d ≤ 1 * B ^ p ^ d :=
        mul_le_mul' hy (pow_le_pow_left₀ zero_le hx _)
    _ ≤ B ^ p ^ n := by
        rw [one_mul]
        exact pow_le_pow_right₀ hB (Nat.pow_le_pow_right (by omega) hdn)
    _ < C := hC

private theorem absVal_mulVec_lt {N : Matrix (Fin e) (Fin e) Ω} (hN : ∀ i j, absVal (N i j) ≤ 1)
    {v : Fin e → Ω} {C : ℝ≥0} (hC : C ≠ 0) (hv : ∀ j, absVal (v j) < C) (i : Fin e) :
    absVal ((N *ᵥ v) i) < C := by
  simp only [Matrix.mulVec, dotProduct]
  exact Valuation.map_sum_lt absVal hC fun j _ => (map_mul absVal _ _).trans_lt
    ((mul_le_of_le_one_left zero_le (hN i j)).trans_lt (hv j))

/-- **Twist zeros exist.** Over the algebraically closed model, if `1 < p` and the top `inl`
block of `c` is invertible, then for every `τ` the twist system has a zero `(s, τ)`. -/
theorem exists_twistPoly_eq_zero [IsAlgClosed Ω] (hp : 1 < p)
    (hu : IsUnit (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)).det) (τ : Fin e → Ω) :
    ∃ s : Fin e → Ω, ∀ i, eval (Sum.elim s τ) (twistPoly p c i) = 0 := by
  classical
  set A := Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)
  let L : Fin e → MvPolynomial (Fin e) Ω := fun l =>
    (∑ j, ∑ d : Fin D, C (c l (Sum.inl j) d.castSucc) * X j ^ p ^ (d : ℕ)) +
      C (∑ j, ∑ d, c l (Sum.inr j) d * τ j ^ p ^ (d : ℕ))
  let f : Fin e → MvPolynomial (Fin e) Ω := fun i => X i ^ p ^ D + ∑ l, C (A⁻¹ i l) * L l
  have hq : 0 < p ^ D := pow_pos (by omega) D
  have hf : ∀ i, (f i - X i ^ p ^ D).totalDegree < p ^ D := fun i => by
    simp only [f, L, add_sub_cancel_left]
    refine (totalDegree_finsetSum _ _).trans_lt ((Finset.sup_lt_iff hq).2 fun l _ => ?_)
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
    · refine (totalDegree_finsetSum _ _).trans_lt ((Finset.sup_lt_iff hq).2 fun j _ => ?_)
      refine (totalDegree_finsetSum _ _).trans_lt ((Finset.sup_lt_iff hq).2 fun d _ => ?_)
      refine (totalDegree_mul _ _).trans_lt ?_
      rw [totalDegree_C, zero_add, totalDegree_X_pow]
      exact Nat.pow_lt_pow_right hp d.isLt
    · rw [totalDegree_C]
      exact hq
  have hne : Ideal.span (Set.range f) ≠ ⊤ := fun htop => by
    have : Subsingleton (MvPolynomial (Fin e) Ω ⧸ Ideal.span (Set.range f)) :=
      Ideal.Quotient.subsingleton_iff.2 htop
    exact (monicQuotientBasis f hf).ne_zero (fun _ => ⟨0, hq⟩) (Subsingleton.elim _ _)
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨s, hs⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hJ
  have hz : ∀ i, eval s (f i) = 0 := fun i => by
    have hmem : f i ∈ J := hIJ (Ideal.subset_span ⟨i, rfl⟩)
    rw [hs, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    exact hmem
  have hL : ∀ l, eval s (L l) = twistRest p c s τ l := fun l => by
    simp [L, twistRest]
  have hv : (fun j => s j ^ p ^ D) + A⁻¹ *ᵥ twistRest p c s τ = 0 := funext fun i => by
    have he := hz i
    simp only [f, map_add, map_pow, eval_X, map_sum, map_mul, eval_C, hL] at he
    simpa [Matrix.mulVec, dotProduct] using he
  refine ⟨s, fun i => ?_⟩
  have h2 := congrArg (fun w => A *ᵥ w) hv
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  have h3 := congrFun h2 i
  rw [Pi.add_apply, Pi.zero_apply] at h3
  rw [eval_twistPoly_eq]
  exact h3

/-- **Twist zeros are small.** If `1 < p`, `|c| ≤ 1`, the top `inl` block has `|det| = 1`, and
`|τ_j| ≤ R` with `1 ≤ R`, then every zero `(s, τ)` of the twist system has `|s_i| ≤ R`. -/
theorem absVal_le_of_twistPoly_eq_zero (hp : 1 < p) (hc : ∀ i j d, absVal (c i j d) ≤ 1)
    (hdet : absVal (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)).det = 1) {R : ℝ≥0}
    (hR : 1 ≤ R) {s τ : Fin e → Ω} (hτ : ∀ j, absVal (τ j) ≤ R)
    (h : ∀ i, eval (Sum.elim s τ) (twistPoly p c i) = 0) (i : Fin e) : absVal (s i) ≤ R := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => absVal (s j))
    ⟨i, Finset.mem_univ _⟩
  set M := absVal (s m)
  have hRM : R < M := hlt.trans_le (hm i (Finset.mem_univ _))
  have hM : 1 < M := hR.trans_lt hRM
  have hq0 : p ^ D ≠ 0 := pow_ne_zero _ (by omega)
  have hMq : M ^ p ^ D ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hM).ne'
  have hrest : ∀ l, absVal (twistRest p c s τ l) < M ^ p ^ D := fun l => by
    rw [twistRest]
    exact Valuation.map_add_lt absVal
      (Valuation.map_sum_lt absVal hMq fun j _ => Valuation.map_sum_lt absVal hMq fun d _ =>
        absVal_mul_pow_lt hp (hc l _ _) (hm j (Finset.mem_univ _)) hM.le le_rfl
          (pow_lt_pow_right₀ hM (Nat.pow_lt_pow_right hp d.isLt)))
      (Valuation.map_sum_lt absVal hMq fun j _ => Valuation.map_sum_lt absVal hMq fun d _ =>
        absVal_mul_pow_lt hp (hc l _ _) (hτ j) hR (Nat.lt_succ_iff.1 d.isLt)
          (pow_lt_pow_left₀ hRM zero_le hq0))
  have hu : IsUnit (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)).det :=
    isUnit_iff_ne_zero.2 fun h0 => by
      rw [h0, map_zero] at hdet
      exact zero_ne_one hdet
  have hinv := Polydisc.valuation_inv_apply_le_one (w := absVal)
    (M := Matrix.of fun i j => c i (Sum.inl j) (Fin.last D))
    (fun l k => by rw [Matrix.of_apply]; exact hc l (Sum.inl k) (Fin.last D)) hdet
  have hpow := congrFun (pow_eq_neg_mulVec_twistRest (Matrix.nonsing_inv_mul _ hu) h) m
  simp only [Pi.neg_apply] at hpow
  have hlt' : absVal (s m ^ p ^ D) < M ^ p ^ D := by
    rw [hpow, Valuation.map_neg]
    exact absVal_mulVec_lt hinv hMq hrest m
  exact hlt'.ne (map_pow _ _ _)

/-- **Twist zeros as a perturbed linear system.** If the top `inr` block is the identity and `N`
is a left inverse of the top `inl` block with `|N| ≤ 1`, a zero `(s, τ)` with `|s_j|, |τ_j| ≤ R`,
`1 < R`, has `s^(p^D) = -N τ^(p^D) + δ` with `|δ_i| < R^(p^D)`. -/
theorem exists_pow_eq_mulVec_add_of_twistPoly_eq_zero (hp : 1 < p)
    (hc : ∀ i j d, absVal (c i j d) ≤ 1)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0)
    {N : Matrix (Fin e) (Fin e) Ω}
    (hN : N * Matrix.of (fun i j => c i (Sum.inl j) (Fin.last D)) = 1)
    (hN1 : ∀ i j, absVal (N i j) ≤ 1) {R : ℝ≥0} (hR : 1 < R) {s τ : Fin e → Ω}
    (hs : ∀ j, absVal (s j) ≤ R) (hτ : ∀ j, absVal (τ j) ≤ R)
    (h : ∀ i, eval (Sum.elim s τ) (twistPoly p c i) = 0) :
    ∃ δ : Fin e → Ω, (∀ i, absVal (δ i) < R ^ p ^ D) ∧
      ∀ i, s i ^ p ^ D = ((-N) *ᵥ fun j => τ j ^ p ^ D) i + δ i := by
  classical
  have hRq : R ^ p ^ D ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hR).ne'
  have hsplit : ∀ l, twistRest p c s τ l - τ l ^ p ^ D =
      (∑ j, ∑ d : Fin D, c l (Sum.inl j) d.castSucc * s j ^ p ^ (d : ℕ)) +
        ∑ j, ∑ d : Fin D, c l (Sum.inr j) d.castSucc * τ j ^ p ^ (d : ℕ) := fun l => by
    have htl : ∑ j, c l (Sum.inr j) (Fin.last D) * τ j ^ p ^ D = τ l ^ p ^ D := by
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [htop, Ne.symm hj]) (by simp)]
      simp [htop]
    rw [← htl, twistRest]
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Finset.sum_add_distrib]
    ring
  have hlow : ∀ l, absVal ((twistRest p c s τ - fun j => τ j ^ p ^ D) l) < R ^ p ^ D :=
    fun l => by
      rw [Pi.sub_apply, hsplit l]
      exact Valuation.map_add_lt absVal
        (Valuation.map_sum_lt absVal hRq fun j _ => Valuation.map_sum_lt absVal hRq fun d _ =>
          absVal_mul_pow_lt hp (hc _ _ _) (hs j) hR.le le_rfl
            (pow_lt_pow_right₀ hR (Nat.pow_lt_pow_right hp d.isLt)))
        (Valuation.map_sum_lt absVal hRq fun j _ => Valuation.map_sum_lt absVal hRq fun d _ =>
          absVal_mul_pow_lt hp (hc _ _ _) (hτ j) hR.le le_rfl
            (pow_lt_pow_right₀ hR (Nat.pow_lt_pow_right hp d.isLt)))
  refine ⟨-(N *ᵥ (twistRest p c s τ - fun j => τ j ^ p ^ D)), fun i => ?_, fun i => ?_⟩
  · rw [Pi.neg_apply, Valuation.map_neg]
    exact absVal_mulVec_lt hN1 hRq hlow i
  · have hpow := congrFun (pow_eq_neg_mulVec_twistRest hN h) i
    simp only [Pi.neg_apply] at hpow
    rw [hpow, Matrix.neg_mulVec, Matrix.mulVec_sub]
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring

/-- **Small twist zeros.** Under the hypotheses of `absVal_le_of_twistPoly_eq_zero`, over the
algebraically closed model, for every `τ` with `|τ_j| ≤ R` there is a zero `(s, τ)` with
`|s_j| ≤ R`. -/
theorem exists_twistPoly_eq_zero_absVal_le [IsAlgClosed Ω] (hp : 1 < p)
    (hc : ∀ i j d, absVal (c i j d) ≤ 1)
    (hdet : absVal (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)).det = 1) {R : ℝ≥0}
    (hR : 1 ≤ R) {τ : Fin e → Ω} (hτ : ∀ j, absVal (τ j) ≤ R) :
    ∃ s : Fin e → Ω, (∀ i, eval (Sum.elim s τ) (twistPoly p c i) = 0) ∧
      ∀ i, absVal (s i) ≤ R := by
  have hu : IsUnit (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D)).det :=
    isUnit_iff_ne_zero.2 fun h0 => by
      rw [h0, map_zero] at hdet
      exact zero_ne_one hdet
  obtain ⟨s, hs⟩ := exists_twistPoly_eq_zero hp hu τ
  exact ⟨s, hs, absVal_le_of_twistPoly_eq_zero hp hc hdet hR hτ hs⟩

end Singularity.Charts.Letter
