/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.OverconvergentRescale

/-!
# Overconvergence of the Newton correction

Let `𝒪` be the closed unit ball of a subfield `L` of `Ω`. For a square system `G` over
`𝒪[X₁, …, X_e]` with a root `y₀` modulo the small coefficients, and a Jacobian determinant that is
a unit `c` of `𝒪` modulo the small coefficients, a Newton iteration with the fixed inverse `c⁻¹`
gives a root `y₁` with arbitrarily small values. After the substitution `y₁ + ϖ W`, the system
multiplied by the adjugate of its Jacobian matrix becomes `ϖ` times a system that is `c W` plus
small terms. Its coefficients are polynomials with small coefficients, so they stay polynomials
with small coefficients in the scaled variables `ν X`, for every `ν` with `|ν|` close to `1`
(`HenselFun.exists_overconvergent_newton`).

## Main statements

* `HenselFun.exists_newton`: the Newton iteration with a fixed inverse.
* `HenselFun.exists_overconvergent_newton`: the overconvergence of the Newton correction.

This is the last part of item O2 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

open scoped Matrix

universe u

namespace Singularity.Charts.HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

section Newton

variable {e m : ℕ}

private theorem integer_le_one : ∀ r : 𝒪, absVal (((r : 𝒪) : L) : Ω) ≤ 1 :=
  fun r => r.2

set_option maxHeartbeats 1000000 in
/-- **Newton iteration with a fixed inverse.** A root modulo the small coefficients, with Jacobian
determinant a unit `c` modulo the small coefficients, moves by small coefficients to a root up to
`ε`, keeping the Jacobian determinant. -/
theorem exists_newton (G : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) 𝒪))
    (y₀ : Fin m → MvPolynomial (Fin e) 𝒪) (c : 𝒪) (hc : IsUnit c)
    (hG : ∀ i, HasSmallCoeffs (aeval y₀ (G i)))
    (hJ : HasSmallCoeffs (aeval y₀ (jacobianDet G) - C c)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ y₁ : Fin m → MvPolynomial (Fin e) 𝒪, (∀ i, HasSmallCoeffs (y₁ i - y₀ i)) ∧
      HasSmallCoeffs (aeval y₁ (jacobianDet G) - C c) ∧
        ∀ i, gaussNorm (MvPolynomial.map (Subring.subtype 𝒪) (aeval y₁ (G i))) 1 ≤ ε := by
  have hR := integer_le_one (L := L)
  let N : MvPolynomial (Fin e) 𝒪 → ℝ≥0 := fun x =>
    gaussNorm (MvPolynomial.map (Subring.subtype 𝒪) x) 1
  have hadd : ∀ a b, N (a + b) ≤ max (N a) (N b) := fun a b => by
    simp only [N, map_add]
    exact gaussNorm_add_le _ _
  have hmul : ∀ a b, N (a * b) ≤ N a * N b := fun a b => by
    simp only [N, map_mul]
    exact gaussNorm_mul_le _ _
  have hsum : ∀ (f : Fin m → MvPolynomial (Fin e) 𝒪) {δ : ℝ≥0},
      (∀ j ∈ Finset.univ, N (f j) ≤ δ) → N (∑ j, f j) ≤ δ := fun f δ hf => by
    simp only [N, map_sum]
    exact gaussNorm_sum_le _ _ hf
  have hone : ∀ a, N a ≤ 1 := gaussNorm_map_subtype_le_one hR
  obtain ⟨c', hc'⟩ : ∃ c' : 𝒪, c * c' = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ≥0, η = max (Finset.univ.sup fun i => N (aeval y₀ (G i)))
      (N (aeval y₀ (jacobianDet G) - C c)) := ⟨_, rfl⟩
  have hη1 : η < 1 := by
    rw [hη]
    exact max_lt
      ((Finset.sup_lt_iff (by simp)).2 fun i _ => gaussNorm_map_subtype_lt_one_iff.2 (hG i))
      (gaussNorm_map_subtype_lt_one_iff.2 hJ)
  have step : ∀ n : ℕ, ∃ y : Fin m → MvPolynomial (Fin e) 𝒪,
      (∀ i, N (y i - y₀ i) ≤ η) ∧ N (aeval y (jacobianDet G) - C c) ≤ η ∧
        ∀ i, N (aeval y (G i)) ≤ η ^ (n + 1) := fun n => by
    induction n with
    | zero =>
      refine ⟨y₀, fun i => ?_, by rw [hη]; exact le_max_right _ _, fun i => ?_⟩
      · rw [sub_self]
        exact gaussNorm_le fun d => by simp
      · rw [zero_add, pow_one, hη]
        exact (Finset.le_sup (f := fun i => N (aeval y₀ (G i)))
          (Finset.mem_univ i)).trans (le_max_left _ _)
    | succ n ih =>
      obtain ⟨y, hy, hdet, hGy⟩ := ih
      obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin e) 𝒪),
          M = Matrix.of fun a b => aeval y (pderiv b (G a)) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : Fin m → MvPolynomial (Fin e) 𝒪, v = fun j => aeval y (G j) :=
        ⟨_, rfl⟩
      obtain ⟨h, hh⟩ : ∃ h : Fin m → MvPolynomial (Fin e) 𝒪,
          h = fun b => -C c' * ∑ j, M.adjugate b j * v j := ⟨_, rfl⟩
      have hvb : ∀ j, N (v j) ≤ η ^ (n + 1) := by
        rw [hv]
        exact hGy
      have hdetM : aeval y (jacobianDet G) = M.det := by
        rw [aeval_jacobianDet, hM]
      have hMh : ∀ i, ∑ b, M i b * h b = -C c' * M.det * v i := fun i => by
        have hMA : ∀ j, ∑ b, M i b * M.adjugate b j = if i = j then M.det else 0 := fun j => by
          have := congrArg (fun N => N i j) (Matrix.mul_adjugate M)
          simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero] using this
        calc ∑ b, M i b * h b = -C c' * ∑ j, (∑ b, M i b * M.adjugate b j) * v j := by
              simp only [hh, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_comm.trans
                (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring)
          _ = _ := by
              simp only [hMA, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
                mul_assoc]
      have hpow : η ^ (n + 1) ≤ η := pow_le_of_le_one (zero_le) hη1.le (Nat.succ_ne_zero n)
      have hhb : ∀ b, N (h b) ≤ η ^ (n + 1) := fun b => by
        simp only [hh]
        refine (hmul _ _).trans ((mul_le_mul' (hone _) ?_).trans
          (one_mul _).le)
        exact hsum _ fun j _ => (hmul _ _).trans
          ((mul_le_mul' (hone _) (hvb j)).trans (one_mul _).le)
      have hspan : ∀ x ∈ Ideal.span (Set.range h), N x ≤ η ^ (n + 1) := fun x hx =>
        gaussNorm_map_subtype_le_of_mem_span hR (by rintro _ ⟨b, rfl⟩; exact hhb b) hx
      refine ⟨fun l => y l + h l, fun i => ?_, ?_, fun i => ?_⟩
      · show N (y i + h i - y₀ i) ≤ η
        rw [show y i + h i - y₀ i = (y i - y₀ i) + h i by ring]
        exact (hadd _ _).trans (max_le (hy i) ((hhb i).trans hpow))
      · rw [show aeval (fun l => y l + h l) (jacobianDet G) - C c =
            (aeval (fun l => y l + h l) (jacobianDet G) - aeval y (jacobianDet G)) +
              (aeval y (jacobianDet G) - C c) by ring]
        exact (hadd _ _).trans
          (max_le ((hspan _ (aeval_add_sub_mem y h _)).trans hpow) hdet)
      · have hTb : N (aeval (fun l => y l + h l) (G i) - aeval y (G i) -
            ∑ b, aeval y (pderiv b (G i)) * h b) ≤ η ^ (n + 1 + 1) := by
          refine gaussNorm_map_subtype_le_of_mem_span hR ?_ (aeval_add_sub_sub_mem y h (G i))
          rintro _ ⟨bb, rfl⟩
          refine (hmul _ _).trans ((mul_le_mul' (hhb _) (hhb _)).trans ?_)
          rw [← pow_add]
          exact pow_le_pow_of_le_one (zero_le) hη1.le (by omega)
        have hlin : aeval y (G i) + ∑ b, aeval y (pderiv b (G i)) * h b =
            -C c' * (M.det - C c) * v i := by
          have h1 : ∑ b, aeval y (pderiv b (G i)) * h b = ∑ b, M i b * h b := by
            simp only [hM, Matrix.of_apply]
          have h2 : C c' * C c = (1 : MvPolynomial (Fin e) 𝒪) := by
            rw [← map_mul, mul_comm, hc', map_one]
          have hvi : v i = aeval y (G i) := by rw [hv]
          rw [h1, hMh i, ← hvi]
          linear_combination (-v i) * h2
        have hsmall : N (-C c' * (M.det - C c) * v i) ≤ η ^ (n + 1 + 1) := by
          have hd : N (M.det - C c) ≤ η := by
            rw [← hdetM]
            exact hdet
          refine (hmul _ _).trans ((mul_le_mul' ((hmul _ _).trans
            ((mul_le_mul' (hone _) hd).trans (one_mul _).le)) (hvb i)).trans ?_)
          exact le_of_eq (by ring)
        rw [show aeval (fun l => y l + h l) (G i) =
            (aeval (fun l => y l + h l) (G i) - aeval y (G i) -
              ∑ b, aeval y (pderiv b (G i)) * h b) +
              (aeval y (G i) + ∑ b, aeval y (pderiv b (G i)) * h b) by ring, hlin]
        exact (hadd _ _).trans (max_le hTb hsmall)
  obtain ⟨n, hn⟩ := _root_.exists_pow_lt_of_lt_one hε hη1
  obtain ⟨y, hy, hdet, hGy⟩ := step n
  exact ⟨y, fun i => gaussNorm_map_subtype_lt_one_iff.1 ((hy i).trans_lt hη1),
    gaussNorm_map_subtype_lt_one_iff.1 (hdet.trans_lt hη1), fun i => (hGy i).trans
      ((pow_le_pow_of_le_one (zero_le) hη1.le (Nat.le_succ n)).trans hn.le)⟩

set_option maxHeartbeats 1000000 in
/-- **Overconvergence of the Newton correction.** A square system over the polynomial ring over
`𝒪`, with a root `y₀` modulo the small coefficients and Jacobian determinant a unit `c` modulo the
small coefficients, has a better root `y₁` such that, at `y₁ + ϖ W`, the system multiplied by the
adjugate of its Jacobian matrix is `ϖ` times a system that is `c W` plus small terms, with
coefficients polynomials in the scaled variables `ν X` for every `ν` with `|ν|` close to `1`. -/
theorem exists_overconvergent_newton
    (G : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) 𝒪))
    (y₀ : Fin m → MvPolynomial (Fin e) 𝒪) (c : 𝒪)
    (hc : IsUnit c) (hG : ∀ i, HasSmallCoeffs (aeval y₀ (G i)))
    (hJ : HasSmallCoeffs (aeval y₀ (jacobianDet G) - C c))
    (ϖ : 𝒪) (hϖ0 : ϖ ≠ 0) (hϖ1 : absVal (((ϖ : L)) : Ω) < 1) :
    ∃ (y₁ : Fin m → MvPolynomial (Fin e) 𝒪) (θ : ℝ≥0), θ < 1 ∧
      (∀ i, HasSmallCoeffs (y₁ i - y₀ i)) ∧ HasSmallCoeffs (aeval y₁ (jacobianDet G) - C c) ∧
      ∀ ν : 𝒪, θ < absVal (((ν : L)) : Ω) →
        ∃ H : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) 𝒪),
          (∀ i d, HasSmallCoeffs ((H i - C (C c) * X i).coeff d)) ∧
          ∀ i, ∑ j, C ((Matrix.of fun a b => aeval y₁ (pderiv b (G a))).adjugate i j) *
              aeval (fun l => C (y₁ l) + C (C ϖ) * X l) (G j) =
            C (C ϖ) * MvPolynomial.map
              (aeval fun l : Fin e => C ν * X l : MvPolynomial (Fin e) 𝒪 →ₐ[_] _).toRingHom
              (H i) := by
  have hR := integer_le_one (L := L)
  have hpos : 0 < absVal (((ϖ : 𝒪) : L) : Ω) :=
    pos_iff_ne_zero.2 (by simpa using hϖ0)
  obtain ⟨y₁, hy₁, hJ₁, hG₁⟩ := exists_newton G y₀ c hc hG hJ
    (ε := absVal (((ϖ : 𝒪) : L) : Ω) * 2⁻¹) (mul_pos hpos (inv_pos.2 two_pos))
  choose t ht htb using fun j => exists_eq_C_mul (q := aeval y₁ (G j)) hϖ0 two_inv_lt_one.le
    fun d => by
      have hd := coeff_mul_le_gaussNorm (MvPolynomial.map (Subring.subtype 𝒪) (aeval y₁ (G j))) 1 d
      simp only [coeff_map, Subring.coe_subtype, Pi.one_apply, one_pow, Finsupp.prod_fun_one,
        mul_one] at hd
      exact hd.trans (hG₁ j)
  have hts : ∀ j, t j ∈ ballCIdeal 𝒪 e := fun j =>
    (mem_ballCIdeal_iff 𝒪 hR).2 fun d => (htb j d).trans_lt two_inv_lt_one
  choose Q hQ using fun i => exists_adjugate_taylor G y₁ (C ϖ) i
  set M := Matrix.of fun a b => aeval y₁ (pderiv b (G a)) with hM
  obtain ⟨K, hK⟩ : ∃ K : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) 𝒪),
      K = fun i => C ((M.adjugate *ᵥ t) i) + C M.det * X i + C (C ϖ) * Q i := ⟨_, rfl⟩
  have hsum : ∀ i, ∑ j, C (M.adjugate i j) * aeval (fun l => C (y₁ l) + C (C ϖ) * X l) (G j) =
      C (C ϖ) * K i := by
    intro i
    have hv : (M.adjugate *ᵥ fun j => aeval y₁ (G j)) i = C ϖ * (M.adjugate *ᵥ t) i := by
      simp only [Matrix.mulVec, dotProduct, ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hQ i, hv, hK, map_mul]
    ring
  have hD : ∀ i w, HasSmallCoeffs ((K i - C (C c) * X i).coeff w) := by
    intro i
    have hmem : K i - C (C c) * X i ∈ Ideal.map (C : MvPolynomial (Fin e) 𝒪 →+* _)
        (ballCIdeal 𝒪 e) := by
      have hdet : M.det - C c ∈ ballCIdeal 𝒪 e := by
        rw [mem_ballCIdeal_iff 𝒪 hR, hM, ← aeval_jacobianDet]
        exact hJ₁
      have ht' : (M.adjugate *ᵥ t) i ∈ ballCIdeal 𝒪 e := by
        rw [show (M.adjugate *ᵥ t) i = ∑ j, M.adjugate i j * t j from rfl]
        exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hts j)
      rw [show K i - C (C c) * X i = C ((M.adjugate *ᵥ t) i) + C (M.det - C c) * X i +
          C (C ϖ) * Q i by rw [hK, map_sub]; ring]
      refine add_mem (add_mem (Ideal.mem_map_of_mem _ ht')
        (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hdet))) ?_
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (C_mem_ballCIdeal hϖ1))
    intro w
    exact (mem_ballCIdeal_iff 𝒪 hR).1 ((mem_map_C_iff.1 hmem) w)
  choose θ hθ hres using fun i => exists_rescale_map (hD i)
  refine ⟨y₁, Finset.univ.sup θ, (Finset.sup_lt_iff (by simp)).2 fun i _ => hθ i,
    hy₁, hJ₁, fun ν hν => ?_⟩
  choose D hDs hDeq using fun i => hres i ν ((Finset.le_sup (Finset.mem_univ i)).trans_lt hν)
  refine ⟨fun i => C (C c) * X i + D i, fun i w => ?_, fun i => ?_⟩
  · beta_reduce
    rw [show C (C c) * X i + D i - C (C c) * X i = D i by ring]
    exact hDs i w
  · beta_reduce
    rw [hsum i, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, hDeq i]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq]
    ring

end Newton

end Singularity.Charts.HenselFun
