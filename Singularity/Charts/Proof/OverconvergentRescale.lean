/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.OverconvergentTaylor

/-!
# Small coefficients in scaled variables

Let `𝒪` be the closed unit ball of a subfield `L` of `Ω`. A polynomial over `𝒪` whose
coefficients have absolute value at most `|ϖ| δ` is `ϖ` times a polynomial with coefficients of
absolute value at most `δ`. A polynomial with small coefficients stays a polynomial with small
coefficients in the scaled variables `ν X`, for every `ν` with `|ν|` close to `1`, and the same
holds for polynomials over polynomial rings.

## Main statements

* `HenselFun.exists_eq_C_mul`: division of a polynomial with small coefficients by `ϖ`.
* `HenselFun.exists_rescale`: a polynomial with small coefficients is a polynomial with small
  coefficients in the scaled variables `ν X`, for `|ν|` close to `1`.
* `HenselFun.exists_rescale_map`: the same for polynomials over `𝒪[X₁, …, X_e]`.

This is part of item O2 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

section Rescale

private theorem coeff_sum_monomial {S σ : Type*} [CommSemiring S] (s : Finset (σ →₀ ℕ))
    (f : (σ →₀ ℕ) → S) (hf : ∀ d ∉ s, f d = 0) (d : σ →₀ ℕ) :
    (∑ d' ∈ s, monomial d' (f d')).coeff d = f d := by
  classical
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf d h).symm

/-- Scaling the variables by `ν` multiplies a monomial of degree `n` by `ν ^ n`. -/
theorem aeval_C_mul_X_monomial {S τ : Type*} [CommRing S] (ν : S) (s : τ →₀ ℕ) (b : S) :
    aeval (fun l => C ν * X l) (monomial s b : MvPolynomial τ S) =
      monomial s (ν ^ s.degree * b) := by
  have e : (s.prod fun _ k => (C ν : MvPolynomial τ S) ^ k) = C (ν ^ s.degree) := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_pow]
    rfl
  rw [aeval_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod_mul, e, algebraMap_eq, map_mul]
  ring

private theorem coe_ne_zero {ν : 𝒪} (h : ν ≠ 0) : (((ν : 𝒪) : L) : Ω) ≠ 0 := by
  simpa using h

/-- A polynomial over `𝒪` all of whose coefficients have absolute value at most `|ϖ| δ` is `ϖ`
times a polynomial with coefficients of absolute value at most `δ`. -/
theorem exists_eq_C_mul {σ : Type*} {q : MvPolynomial σ 𝒪} {ϖ : 𝒪} (hϖ : ϖ ≠ 0) {δ : ℝ≥0}
    (hδ : δ ≤ 1)
    (hq : ∀ d, absVal (((q.coeff d : 𝒪) : L) : Ω) ≤ absVal (((ϖ : 𝒪) : L) : Ω) * δ) :
    ∃ q' : MvPolynomial σ 𝒪, q = C ϖ * q' ∧ ∀ d, absVal (((q'.coeff d : 𝒪) : L) : Ω) ≤ δ := by
  have hϖ' : (ϖ : L) ≠ 0 := by simpa using hϖ
  have hpos : 0 < absVal (((ϖ : 𝒪) : L) : Ω) := pos_iff_ne_zero.2 (by simpa using coe_ne_zero hϖ)
  have hb : ∀ d, absVal ((((q.coeff d : 𝒪) : L) / ϖ : L) : Ω) ≤ δ := fun d => by
    rw [IntermediateField.coe_div, map_div₀, div_le_iff₀ hpos, mul_comm]
    exact hq d
  let b : (σ →₀ ℕ) → 𝒪 := fun d => ⟨((q.coeff d : 𝒪) : L) / ϖ, (hb d).trans hδ⟩
  have hb0 : ∀ d ∉ q.support, b d = 0 := fun d hd => by
    have h0 : q.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
    exact Subtype.ext (by simp [b, h0])
  refine ⟨∑ d ∈ q.support, monomial d (b d), ?_, fun d => ?_⟩
  · conv_lhs => rw [q.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [C_mul_monomial]
    congr 1
    exact Subtype.ext (by simp [b, mul_div_cancel₀ _ hϖ'])
  · rw [coeff_sum_monomial _ b hb0]
    exact hb d

/-- **Rescaling.** A polynomial with small coefficients is, for every `ν` with `|ν|` close to `1`,
a polynomial with small coefficients in the scaled variables `ν X`. -/
theorem exists_rescale {σ : Type*} {q : MvPolynomial σ 𝒪} (hq : HasSmallCoeffs q) :
    ∃ θ : ℝ≥0, θ < 1 ∧ ∀ ν : 𝒪, θ < absVal (((ν : 𝒪) : L) : Ω) →
      ∃ q' : MvPolynomial σ 𝒪, HasSmallCoeffs q' ∧ aeval (fun l => C ν * X l) q' = q := by
  classical
  let t : (σ →₀ ℕ) → ℝ≥0 := fun d => if d.degree = 0 then 0 else
    absVal (((q.coeff d : 𝒪) : L) : Ω) ^ ((d.degree : ℝ)⁻¹)
  refine ⟨q.support.sup t, (Finset.sup_lt_iff (by simp)).2 fun d _ => ?_, fun ν hν => ?_⟩
  · simp only [t]
    split_ifs with h
    · exact zero_lt_one
    · exact NNReal.rpow_lt_one (hq d) (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero h)))
  have hpos : 0 < absVal (((ν : 𝒪) : L) : Ω) := (zero_le).trans_lt hν
  have hν0 : (ν : L) ≠ 0 := fun h0 => by simp [h0] at hpos
  have key : ∀ d, absVal (((q.coeff d : 𝒪) : L) : Ω) < absVal (((ν : 𝒪) : L) : Ω) ^ d.degree := by
    intro d
    by_cases hd : d ∈ q.support
    · by_cases h : d.degree = 0
      · rw [h, pow_zero]
        exact hq d
      · have htd : t d < absVal (((ν : 𝒪) : L) : Ω) := (Finset.le_sup hd).trans_lt hν
        have := pow_lt_pow_left₀ htd (zero_le) h
        simp only [t, h, ↓reduceIte] at this
        rwa [NNReal.rpow_inv_natCast_pow _ h] at this
    · have h0 : q.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
      rw [h0]
      simpa using pow_pos hpos d.degree
  have hb : ∀ d, absVal ((((q.coeff d : 𝒪) : L) / (ν : L) ^ d.degree : L) : Ω) < 1 := fun d => by
    rw [IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow,
      div_lt_one (pow_pos hpos _)]
    exact key d
  let b : (σ →₀ ℕ) → 𝒪 := fun d => ⟨((q.coeff d : 𝒪) : L) / (ν : L) ^ d.degree, (hb d).le⟩
  have hb0 : ∀ d ∉ q.support, b d = 0 := fun d hd => by
    have h0 : q.coeff d = 0 := by simpa [MvPolynomial.mem_support_iff] using hd
    exact Subtype.ext (by simp [b, h0])
  refine ⟨∑ d ∈ q.support, monomial d (b d), fun d => ?_, ?_⟩
  · rw [coeff_sum_monomial _ b hb0]
    exact hb d
  · rw [map_sum]
    conv_rhs => rw [q.as_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [aeval_C_mul_X_monomial]
    congr 1
    exact Subtype.ext (by simp [b, mul_div_cancel₀ _ (pow_ne_zero _ hν0)])

/-- **Rescaling** of a polynomial whose coefficients are polynomials with small coefficients:
rescale each coefficient. -/
theorem exists_rescale_map {σ τ : Type*} {F : MvPolynomial τ (MvPolynomial σ 𝒪)}
    (hF : ∀ w, HasSmallCoeffs (F.coeff w)) :
    ∃ θ : ℝ≥0, θ < 1 ∧ ∀ ν : 𝒪, θ < absVal (((ν : 𝒪) : L) : Ω) →
      ∃ F' : MvPolynomial τ (MvPolynomial σ 𝒪), (∀ w, HasSmallCoeffs (F'.coeff w)) ∧
        MvPolynomial.map (aeval fun l => C ν * X l : MvPolynomial σ 𝒪 →ₐ[𝒪] _).toRingHom F' =
          F := by
  classical
  choose θ hθ hres using fun w => exists_rescale (hF w)
  refine ⟨F.support.sup θ, (Finset.sup_lt_iff (by simp)).2 fun w _ => hθ w, fun ν hν => ?_⟩
  have hex : ∀ w, ∃ q' : MvPolynomial σ 𝒪, HasSmallCoeffs q' ∧
      aeval (fun l => C ν * X l) q' = F.coeff w := by
    intro w
    by_cases hw : w ∈ F.support
    · exact hres w ν ((Finset.le_sup hw).trans_lt hν)
    · have h0 : F.coeff w = 0 := by simpa [MvPolynomial.mem_support_iff] using hw
      exact ⟨0, fun d => by simp, by rw [h0, map_zero]⟩
  choose q' hq' hq'eq using hex
  let b : (τ →₀ ℕ) → MvPolynomial σ 𝒪 := fun w => if w ∈ F.support then q' w else 0
  have hb0 : ∀ w ∉ F.support, b w = 0 := fun w hw => by simp only [b, hw, ↓reduceIte]
  refine ⟨∑ w ∈ F.support, monomial w (b w), fun w => ?_, ?_⟩
  · rw [coeff_sum_monomial _ b hb0]
    by_cases hw : w ∈ F.support
    · simp only [b, hw, ↓reduceIte]
      exact hq' w
    · simp only [b, hw, ↓reduceIte]
      intro d
      simp
  · rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [map_monomial]
    congr 1
    simp only [b, hw, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact hq'eq w

end Rescale

end Singularity.Charts.HenselFun
