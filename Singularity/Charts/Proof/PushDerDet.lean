/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Charts.Proof.NearLiftPoint

/-!
# Determinants of derivations along a series

Let `σ` be a Gauss tuple over a subfield `G ⊆ E` of `Ω`, and let `D_a` be derivations of `E` that
satisfy `|D_a x| L ≤ |x|` with `L > 0`, kill `σ` and map `G` into `G`. If `x_l ∈ E` with
`|x_l| ≤ 1` is the sum of a series `∑_m c_{l,m} σ^m` with coefficients in `G`, then
`|det (D_a c_{l,0})| ≤ |det (D_a x_l)|`.

## Main results

* `Charts.derivation_prod_pow_eq_zero`: a derivation that kills each `s_i` kills `s^m`.
* `Charts.absVal_det_derivation_const_le`: the bound on determinants.

## The proof

Truncate each series to a finite set `M` of exponents containing `0`. The truncated matrix
`B = (D_a ∑_{m ∈ M} c_{l,m} σ^m)` is the value at `σ` of a matrix of polynomials over `G`, so
`det B` is the value at `σ` of a polynomial over `G` with constant term `det (D_a c_{l,0})`, and
the Gauss norm gives `|det (D_a c_{l,0})| ≤ |det B|`. With `|z| = L`, the matrices `z A` and `z B`
have entries in `𝒪` and are close, so `det A` and `det B` are close, since the determinant is
`1`-Lipschitz on `𝒪`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section SeriesDet

variable {G E : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}

/-- A derivation that kills each `s_i` kills each monomial `s^m`. -/
theorem derivation_prod_pow_eq_zero (D : Derivation k E (HahnSeries ℝ κ)) {s : Fin n → E}
    (hs : ∀ i, D (s i) = 0) (m : Fin n → ℕ) : D (∏ i, s i ^ m i) = 0 := by
  refine Finset.prod_induction _ (fun x => D x = 0) (fun a b ha hb => ?_) D.map_one_eq_zero
    fun i _ => ?_
  · rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  · rw [Derivation.leibniz_pow, hs, smul_zero, smul_zero]

variable {σ : Fin n → HahnSeries ℝ κ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Determinants along a series.** Let `σ` be a Gauss tuple over `G ≤ E`, and `D_a` derivations
of `E` with `|D_a x| L ≤ |x|`, `L > 0`, that kill `σ` and map `G` into `G`. If `x_l ∈ E` with
`|x_l| ≤ 1` is the sum of the series `∑_m c_{l,m} σ^m` with `c_{l,m} ∈ G`, then
`|det (D_a c_{l,0})| ≤ |det (D_a x_l)|`. -/
theorem absVal_det_derivation_const_le {t : Fin n → ℝ≥0} (hσ : IsGaussTuple G σ t)
    (hGE : G ≤ E) (hσE : ∀ i, σ i ∈ E) (D : ι → Derivation k E (HahnSeries ℝ κ)) {L : ℝ≥0}
    (hL : 0 < L) (hD : ∀ a x, absVal (D a x) * L ≤ absVal (x : HahnSeries ℝ κ))
    (hDσ : ∀ a i, D a ⟨σ i, hσE i⟩ = 0)
    (hDG : ∀ a (g : G), D a (IntermediateField.inclusion hGE g) ∈ G)
    (x : ι → E) (hx : ∀ l, absVal (x l : HahnSeries ℝ κ) ≤ 1) (c : ι → (Fin n → ℕ) → G)
    (hser : ∀ l, ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin n → ℕ), ∀ M' : Finset (Fin n → ℕ),
      M ⊆ M' → absVal ((x l : HahnSeries ℝ κ) -
        ∑ m ∈ M', (c l m : HahnSeries ℝ κ) * ∏ i, σ i ^ m i) < ε) :
    absVal (Matrix.of fun a l => D a (IntermediateField.inclusion hGE (c l 0))).det ≤
      absVal (Matrix.of fun a l => D a (x l)).det := by
  classical
  set inc := IntermediateField.inclusion hGE
  set C₀ : Matrix ι ι (HahnSeries ℝ κ) := Matrix.of fun a l => D a (inc (c l 0))
  set A : Matrix ι ι (HahnSeries ℝ κ) := Matrix.of fun a l => D a (x l)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨z, hz⟩ := exists_absVal_eq (κ := κ) hL
  have hLN : 0 < L ^ Fintype.card ι := pow_pos hL _
  have hγ : 0 < absVal C₀.det * L ^ Fintype.card ι := mul_pos (zero_le.trans_lt hlt) hLN
  set ε : ℝ≥0 := min 1 (absVal C₀.det * L ^ Fintype.card ι / 2)
  have hε : 0 < ε := lt_min one_pos (half_pos hγ)
  have hεγ : ε < absVal C₀.det * L ^ Fintype.card ι := (min_le_right _ _).trans_lt (half_lt_self hγ)
  -- the truncations
  choose M hM using fun l => hser l ε hε
  set M' := insert 0 (Finset.univ.biUnion M)
  set S : ι → E := fun l => ∑ m ∈ M', inc (c l m) * ∏ i, (⟨σ i, hσE i⟩ : E) ^ m i
  have hxS : ∀ l, absVal ((x l - S l : E) : HahnSeries ℝ κ) < ε := fun l => by
    have h := hM l M' fun m hm => Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, hm⟩)
    convert h using 3
    simp [S, inc]
  set B : Matrix ι ι (HahnSeries ℝ κ) := Matrix.of fun a l => D a (S l)
  have hB : ∀ a l, B a l = ∑ m ∈ M', D a (inc (c l m)) * ∏ i, σ i ^ m i := fun a l => by
    simp only [B, S, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.leibniz, derivation_prod_pow_eq_zero (D a) (hDσ a), smul_zero, zero_add,
      Algebra.smul_def, IntermediateField.algebraMap_apply, mul_comm]
    simp
  -- `det A` and `det B` are close
  have hzA : ∀ a l, absVal (z * A a l) ≤ 1 := fun a l => by
    rw [map_mul, hz, mul_comm]; exact (hD a (x l)).trans (hx l)
  have hzAB : ∀ a l, absVal (z * A a l - z * B a l) ≤ ε := fun a l => by
    rw [← mul_sub, map_mul, hz, mul_comm]
    have h := hD a (x l - S l)
    rw [map_sub] at h
    exact h.trans (hxS l).le
  have hzB : ∀ a l, absVal (z * B a l) ≤ 1 := fun a l => by
    rw [show z * B a l = z * A a l - (z * A a l - z * B a l) by ring]
    exact (absVal.map_sub _ _).trans (max_le (hzA a l) ((hzAB a l).trans (min_le_left _ _)))
  have hdet := absVal_det_sub_le (A := z • A) (B := z • B) (fun a l => hzA a l)
    (fun a l => hzB a l) (fun a l => hzAB a l)
  rw [Matrix.det_smul, Matrix.det_smul, ← mul_sub, map_mul, map_pow, hz] at hdet
  have hAB : absVal (A.det - B.det) < absVal C₀.det := by
    refine lt_of_mul_lt_mul_left ?_ (zero_le (a := L ^ Fintype.card ι))
    rw [mul_comm (L ^ _) (absVal C₀.det)]
    exact hdet.trans_lt hεγ
  -- `det B` is the value at `σ` of a polynomial over `G` with constant term `det C₀`
  set P : Matrix ι ι (MvPolynomial (Fin n) G) := Matrix.of fun a l =>
    ∑ m ∈ M', MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) ⟨D a (inc (c l m)), hDG a _⟩
  have hPB : MvPolynomial.aeval σ P.det = B.det := by
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a l => ?_)
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, hB]
    simp only [P, Matrix.of_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp
  have he : ∀ m : Fin n → ℕ, Finsupp.equivFunOnFinite.symm m = 0 ↔ m = 0 := fun m => by
    rw [Equiv.symm_apply_eq]; rfl
  have hPc : ∀ a l, MvPolynomial.constantCoeff (P a l) = ⟨D a (inc (c l 0)), hDG a _⟩ :=
    fun a l => by simp [P, MvPolynomial.constantCoeff_monomial, he, M']
  have hP0 : ((MvPolynomial.constantCoeff P.det : G) : HahnSeries ℝ κ) = C₀.det := by
    rw [RingHom.map_det]
    refine (AlgHom.map_det G.val _).trans (congrArg Matrix.det (Matrix.ext fun a l => ?_))
    simp [hPc, C₀]
  have hGB : absVal C₀.det ≤ absVal B.det := by
    rw [← hPB, hσ, ← hP0, MvPolynomial.constantCoeff_eq]
    by_cases h0 : P.det.coeff 0 = 0
    · simp [h0]
    · refine le_trans ?_ (Finset.le_sup (f := fun d => absVal ((P.det.coeff d : G) :
        HahnSeries ℝ κ) * d.prod fun i e => t i ^ e) (MvPolynomial.mem_support_iff.2 h0))
      simp
  have hB' : absVal B.det < absVal C₀.det := by
    rw [show B.det = A.det - (A.det - B.det) by ring]
    exact (absVal.map_sub _ _).trans_lt (max_lt hlt hAB)
  exact (hGB.trans_lt hB').false

end SeriesDet

end Singularity.Charts
