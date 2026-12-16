/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.OverconvergentLift
import Singularity.Charts.Tower.MonicRelation

/-!
# Overconvergent evaluation of Henselian functions

Let `f` be a Henselian function on the closed unit polydisc over the closed unit ball `𝒪` of a
subfield `L` of `Ω`, and suppose that `|f| ≤ θ < |ϖ|` at one Gauss point. Then `f = ϖ f'` on all
isometric points of the closed polydisc, where `f'` is a Henselian function with residue `0` in
the variables scaled by any `ν` with `|ν|` close to `1`. The same `f'` exists over every subring of
`𝒪` that contains a fixed finite set of coefficients (`HenselFun.IsHenselFun.overconvergent`).

The proof represents `f` by a Hensel system, applies the Newton correction
`HenselFun.exists_overconvergent_newton`, and solves the corrected system, which is a unit times
the identity plus small terms, over each scaled point.

## Main statements

* `HenselFun.IsHenselFun.overconvergent`: the overconvergent evaluation.

This is item O3 of block B2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

namespace HenselFun

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

section Overconvergent

set_option maxHeartbeats 3200000 in
/-- **Overconvergent evaluation.** Let `f` be a Henselian function on the closed unit polydisc over
`𝒪`, with `|f| ≤ θ < |ϖ|` at one Gauss point. Then, on all isometric points of the closed polydisc,
`f = ϖ f'` for a Henselian `f'` with residue `0` in the variables scaled by any `ν` with `|ν|` close
to `1`, over every subring of `𝒪` that contains a fixed finite set `S`. -/
theorem IsHenselFun.overconvergent {e : ℕ}
    {f : (MvPolynomial (Fin e) 𝒪 →+* Ω) → Ω}
    (hf : ∃ a₀, IsHenselFun (ballCIdeal 𝒪 e) f a₀)
    {P₀ : 𝒪 →+* Ω} (hP₀ : IsIsometricPt P₀) {s₀ : Fin e → Ω}
    (hs₀ : IsGaussPt P₀ s₀) {θ : ℝ≥0} (hθ : absVal (f (evalPt P₀ s₀)) ≤ θ)
    {ϖ : 𝒪} (hϖ : θ < absVal (((ϖ : L)) : Ω))
    (hL : ∃ r : L, r ≠ 0 ∧ absVal ((r : L) : Ω) < 1) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : 𝒪, ρ < absVal (((ν : L)) : Ω) →
      ∃ S : Finset L, (∀ x ∈ S, absVal (x : Ω) ≤ 1) ∧
        ∀ (R : Subring L) (hR : R ≤ 𝒪), (↑S : Set L) ⊆ R →
          ∃ f' : (MvPolynomial (Fin e) R →+* Ω) → Ω, IsHenselFun (ballCIdeal R e) f' 0 ∧
            ∀ P : 𝒪 →+* Ω, IsIsometricPt P → ∀ s : Fin e → Ω,
              (∀ i, absVal (s i) ≤ 1) →
                f (evalPt P s) =
                  P ϖ * f' (evalPt (P.comp (Subring.inclusion hR)) fun i => P ν * s i) := by
  classical
  have hR𝒪 : ∀ r : 𝒪, absVal (((r : 𝒪) : L) : Ω) ≤ 1 := fun r => r.2
  obtain ⟨-, p, z, -, hfz⟩ := hf
  obtain ⟨r₀, hr₀0, hr₀1⟩ := hL
  let r : 𝒪 := ⟨r₀, hr₀1.le⟩
  have hr1 : absVal (((r : 𝒪) : L) : Ω) < 1 := hr₀1
  have hr0 : r ≠ 0 := fun h => hr₀0 (congrArg Subtype.val h)
  have hϖpos : 0 < absVal (((ϖ : 𝒪) : L) : Ω) := (zero_le).trans_lt hϖ
  have hϖ0 : ϖ ≠ 0 := fun h => by simp [h] at hϖpos
  have habs₂ : absVal ((((ϖ * r : 𝒪) : 𝒪) : L) : Ω) =
      absVal (((ϖ : 𝒪) : L) : Ω) * absVal (((r : 𝒪) : L) : Ω) := by
    rw [MulMemClass.coe_mul, IntermediateField.coe_mul, map_mul]
  have hϖ₂lt : absVal ((((ϖ * r : 𝒪) : 𝒪) : L) : Ω) < absVal (((ϖ : 𝒪) : L) : Ω) := by
    rw [habs₂]
    exact mul_lt_of_lt_one_right hϖpos hr1
  have hϖ₂1 : absVal ((((ϖ * r : 𝒪) : 𝒪) : L) : Ω) < 1 := hϖ₂lt.trans_le (hR𝒪 ϖ)
  obtain ⟨c, hc, hJc⟩ := exists_isUnit_sub_hasSmallCoeffs p.hJ
  obtain ⟨c', hc'⟩ : ∃ c' : 𝒪, c * c' = 1 := ⟨_, hc.mul_val_inv⟩
  have hc1 : absVal (((c : 𝒪) : L) : Ω) = 1 :=
    (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.1 hc
  have hG : ∀ i, HasSmallCoeffs (aeval p.y₀ (p.G i)) := fun i =>
    (mem_ballCIdeal_iff 𝒪 hR𝒪).1 (p.hG i)
  obtain ⟨y₁, θ₁, hθ₁, hy₁, hJ₁, hnew⟩ :=
    exists_overconvergent_newton p.G p.y₀ c hc hG hJc (ϖ * r) (mul_ne_zero hϖ0 hr0) hϖ₂1
  set M := Matrix.of fun a b => aeval y₁ (pderiv b (p.G a)) with hM
  -- The corrected system transfers solutions back to the original system.
  have transfer : ∀ (ν : 𝒪) (H : Fin p.m → MvPolynomial (Fin p.m) (MvPolynomial (Fin e) 𝒪)),
      (∀ i, ∑ j, C (M.adjugate i j) * aeval (fun l => C (y₁ l) + C (C (ϖ * r)) * X l) (p.G j) =
        C (C (ϖ * r)) * MvPolynomial.map
          (aeval fun l : Fin e => C ν * X l : MvPolynomial (Fin e) 𝒪 →ₐ[_] _).toRingHom (H i)) →
      ∀ P : 𝒪 →+* Ω, IsIsometricPt P → ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ 1) →
        ∀ W : Fin p.m → Ω, (∀ l, absVal (W l) < 1) →
          (∀ i, MvPolynomial.eval₂ (evalPt P fun l => P ν * s l) W (H i) = 0) →
            p.IsSolution (evalPt P s) fun l =>
              evalPt P s (y₁ l) + evalPt P s (C (ϖ * r)) * W l := by
    intro ν H hH P hP s hs W hW hHW
    have hπ := isAdmissiblePoint_evalPt hR𝒪 hP hs
    have hPϖ : evalPt P s (C (ϖ * r)) = P (ϖ * r) := by rw [evalPt_apply, eval₂_C]
    refine ⟨fun j => ?_, fun l => ?_⟩
    · have hv : ∀ i, ∑ j, evalPt P s (M.adjugate i j) *
          MvPolynomial.eval₂ (evalPt P s)
            (fun l => evalPt P s (y₁ l) + evalPt P s (C (ϖ * r)) * W l) (p.G j) = 0 := by
        intro i
        have h := congrArg (MvPolynomial.eval₂ (evalPt P s) W) (hH i)
        rw [eval₂_mul, eval₂_C, eval₂_map, evalPt_comp_aeval, hHW i, mul_zero, eval₂_sum] at h
        simp only [eval₂_mul, eval₂_C, eval₂_aeval_shift] at h
        exact h
      have hdet : absVal (evalPt P s M.det) = 1 := by
        have hd : M.det - C c ∈ ballCIdeal 𝒪 e := by
          rw [mem_ballCIdeal_iff 𝒪 hR𝒪, hM, ← aeval_jacobianDet]
          exact hJ₁
        have h1 := hπ.2 _ hd
        rw [map_sub] at h1
        have hcc : absVal (evalPt P s (C c)) = 1 := by
          rw [evalPt_apply, eval₂_C, hP c, hc1]
        rw [← hcc]
        exact Valuation.map_eq_of_sub_lt _ (by rw [hcc]; exact h1)
      have hMv : evalPt P s M.det *
          MvPolynomial.eval₂ (evalPt P s)
            (fun l => evalPt P s (y₁ l) + evalPt P s (C (ϖ * r)) * W l) (p.G j) = 0 := by
        have hMA : ∀ b, ∑ i, M j i * M.adjugate i b = if j = b then M.det else 0 := fun b => by
          have := congrArg (fun N => N j b) (Matrix.mul_adjugate M)
          simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
            mul_one, mul_zero] using this
        calc _ = ∑ b, evalPt P s (∑ i, M j i * M.adjugate i b) *
              MvPolynomial.eval₂ (evalPt P s)
                (fun l => evalPt P s (y₁ l) + evalPt P s (C (ϖ * r)) * W l) (p.G b) := by
              simp only [hMA, apply_ite (evalPt P s), map_zero, ite_mul, zero_mul,
                Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          _ = ∑ i, evalPt P s (M j i) * ∑ b, evalPt P s (M.adjugate i b) *
              MvPolynomial.eval₂ (evalPt P s)
                (fun l => evalPt P s (y₁ l) + evalPt P s (C (ϖ * r)) * W l) (p.G b) := by
              simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ = 0 := by simp only [hv, mul_zero, Finset.sum_const_zero]
      rcases mul_eq_zero.1 hMv with h0 | h0
      · rw [h0, map_zero] at hdet
        exact absurd hdet zero_ne_one
      · exact h0
    · rw [show evalPt P s (y₁ l) + evalPt P s (C (ϖ * r)) * W l - evalPt P s (p.y₀ l) =
          evalPt P s (y₁ l - p.y₀ l) + evalPt P s (C (ϖ * r)) * W l by rw [map_sub]; ring]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt (hπ.2 _
        ((mem_ballCIdeal_iff 𝒪 hR𝒪).2 (hy₁ l))) ?_)
      rw [map_mul, hPϖ, hP]
      exact (mul_le_of_le_one_right (zero_le) (hW l).le).trans_lt hϖ₂1
  have hR' : ∀ R : Subring L, R ≤ 𝒪 → ∀ x : R, absVal (((x : R) : L) : Ω) ≤ 1 :=
    fun R hR x => hR x.2
  have hCc : (C c * C c' : MvPolynomial (Fin e) 𝒪) = 1 := by rw [← map_mul, hc', map_one]
  -- The value of `z` at `y₁ + ϖ r W`.
  obtain ⟨Z₁, hZ₁⟩ := exists_aeval_C_add_C_mul_X y₁ (C (ϖ * r)) z
  -- The Gauss point bounds the coefficients of `z (y₁)`.
  obtain ⟨H₁, hH₁s, hH₁⟩ := hnew 1 (by simpa using hθ₁)
  let q₁ := HenselSystem.ofNearDiag (I := ballCIdeal 𝒪 e) H₁ (C c) (C c') hCc fun i =>
    mem_map_C_iff.2 fun w => (mem_ballCIdeal_iff 𝒪 hR𝒪).2 (hH₁s i w)
  have hπ₀ := isAdmissiblePoint_evalPt hR𝒪 hP₀ hs₀.1
  have hπ₀' : IsAdmissiblePoint (ballCIdeal 𝒪 e) (evalPt P₀ fun l => P₀ 1 * s₀ l) :=
    isAdmissiblePoint_evalPt hR𝒪 hP₀ fun l => by rw [map_one, one_mul]; exact hs₀.1 l
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Fin p.m → Ω, q₁.IsSolution (evalPt P₀ fun l => P₀ 1 * s₀ l) W₀ :=
    q₁.exists_isSolution hπ₀'
  have hW₀1 : ∀ l, absVal (W₀ l) < 1 := fun l => by
    have h := hW₀.2 l
    change absVal (W₀ l - evalPt P₀ (fun l => P₀ 1 * s₀ l) 0) < 1 at h
    rwa [map_zero, sub_zero] at h
  set θ' := max θ (absVal ((((ϖ * r : 𝒪) : 𝒪) : L) : Ω)) with hθ'
  have hθ'ϖ : θ' < absVal (((ϖ : 𝒪) : L) : Ω) := max_lt hϖ hϖ₂lt
  have hz₁ : absVal (evalPt P₀ s₀ (aeval y₁ z)) ≤ θ' := by
    have h := hfz _ hπ₀ _ (transfer 1 H₁ hH₁ P₀ hP₀ s₀ hs₀.1 W₀ hW₀1 hW₀.1)
    rw [← eval₂_aeval_shift (evalPt P₀ s₀) y₁ (C (ϖ * r)) W₀ z, hZ₁, eval₂_add, eval₂_C,
      eval₂_mul, eval₂_C] at h
    rw [show evalPt P₀ s₀ (aeval y₁ z) = f (evalPt P₀ s₀) -
        evalPt P₀ s₀ (C (ϖ * r)) * MvPolynomial.eval₂ (evalPt P₀ s₀) W₀ Z₁ by rw [h]; ring]
    refine (Valuation.map_sub _ _ _).trans (max_le_max hθ ?_)
    rw [map_mul, evalPt_apply, eval₂_C, hP₀]
    exact mul_le_of_le_one_right' (absVal_eval₂_le_one hπ₀.1 (fun l => (hW₀1 l).le) Z₁)
  obtain ⟨t, ht, htb⟩ := exists_eq_C_mul (q := aeval y₁ z) hϖ0
    (δ := θ' / absVal (((ϖ : 𝒪) : L) : Ω)) (div_le_one_of_le₀ hθ'ϖ.le (zero_le))
    fun d => by
      rw [mul_div_cancel₀ _ hϖpos.ne']
      exact ((hP₀ _).symm.trans_le (hs₀.2 _ d)).trans hz₁
  have hts : t ∈ ballCIdeal 𝒪 e := (mem_ballCIdeal_iff 𝒪 hR𝒪).2 fun d =>
    (htb d).trans_lt ((div_lt_one hϖpos).2 hθ'ϖ)
  obtain ⟨Zs, hZs⟩ : ∃ Zs : MvPolynomial (Fin p.m) (MvPolynomial (Fin e) 𝒪),
      Zs = C t + C (C r) * Z₁ := ⟨_, rfl⟩
  have hZfull : aeval (fun l => C (y₁ l) + C (C (ϖ * r)) * X l) z = C (C ϖ) * Zs := by
    rw [hZ₁, ht, hZs, mul_add (C (C ϖ) : MvPolynomial (Fin p.m) (MvPolynomial (Fin e) 𝒪)),
      ← mul_assoc (C (C ϖ) : MvPolynomial (Fin p.m) (MvPolynomial (Fin e) 𝒪)) (C (C r)) Z₁,
      ← map_mul (C : MvPolynomial (Fin e) 𝒪 →+* MvPolynomial (Fin p.m) (MvPolynomial (Fin e) 𝒪)),
      ← map_mul (C : MvPolynomial (Fin e) 𝒪 →+* MvPolynomial (Fin p.m) (MvPolynomial (Fin e) 𝒪)),
      ← map_mul (C : 𝒪 →+* MvPolynomial (Fin e) 𝒪)]
  have hZsmall : ∀ w, HasSmallCoeffs (Zs.coeff w) := by
    have hmem : Zs ∈ Ideal.map (C : MvPolynomial (Fin e) 𝒪 →+* _) (ballCIdeal 𝒪 e) := by
      rw [hZs]
      exact add_mem (Ideal.mem_map_of_mem _ hts)
        (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (C_mem_ballCIdeal hr1)))
    exact fun w => (mem_ballCIdeal_iff 𝒪 hR𝒪).1 (mem_map_C_iff.1 hmem w)
  obtain ⟨θZ, hθZ, hres⟩ := exists_rescale_map hZsmall
  refine ⟨max θ₁ θZ, max_lt hθ₁ hθZ, fun ν hν => ?_⟩
  obtain ⟨H, hHs, hH⟩ := hnew ν ((le_max_left _ _).trans_lt hν)
  obtain ⟨Z', hZ's, hZ'⟩ := hres ν ((le_max_right _ _).trans_lt hν)
  refine ⟨insert (c : L) (insert (c' : L)
    (coeffSet Z' ∪ Finset.univ.biUnion fun i => coeffSet (H i))), fun x hx => ?_,
    fun R hR hS => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | hx | ⟨i, hi⟩
    · exact c.2
    · exact c'.2
    · exact absVal_le_one_of_mem_coeffSet hx
    · exact absVal_le_one_of_mem_coeffSet hi
  have hcR : (c : L) ∈ R := hS (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hc'R : (c' : L) ∈ R :=
    hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hSZ : (↑(coeffSet Z') : Set L) ⊆ R := fun x hx => hS (Finset.mem_coe.2
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))))
  have hSH : ∀ i, (↑(coeffSet (H i)) : Set L) ⊆ R := fun i x hx => hS (Finset.mem_coe.2
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)))))
  have hRR := hR' R hR
  choose HR hHR using fun i => exists_map_map_eq hR (H i) (hSH i)
  obtain ⟨ZR, hZR⟩ := exists_map_map_eq hR Z' hSZ
  let cR : R := ⟨c, hcR⟩
  let cR' : R := ⟨c', hc'R⟩
  have hcR1 : (C cR * C cR' : MvPolynomial (Fin e) R) = 1 := by
    have hcc : (c : L) * (c' : L) = 1 := by
      have h := congrArg (fun x : 𝒪 => (x : L)) hc'
      simpa using h
    rw [← map_mul, show cR * cR' = 1 from Subtype.ext hcc, map_one]
  have hHR' : ∀ i, HR i - C (C cR) * X i ∈ Ideal.map C (ballCIdeal R e) := fun i =>
    mem_map_C_iff.2 fun w => (mem_ballCIdeal_iff R hRR).2 fun d => by
      have hmap : MvPolynomial.map (MvPolynomial.map (Subring.inclusion hR))
          (HR i - C (C cR) * X i) = H i - C (C c) * X i := by
        rw [map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X, hHR i]
        rfl
      rw [coe_coeff_coeff_of_map_map hR hmap]
      exact hHs i w d
  let q := HenselSystem.ofNearDiag HR (C cR) (C cR') hcR1 hHR'
  have hZR0 : aeval q.y₀ ZR - 0 ∈ ballCIdeal R e := by
    rw [sub_zero]
    exact aeval_zero_mem_of_mem_map (mem_map_C_iff.2 fun w => (mem_ballCIdeal_iff R hRR).2
      fun d => by rw [coe_coeff_coeff_of_map_map hR hZR]; exact hZ's w d)
  refine ⟨fun π' => if h : IsAdmissiblePoint (ballCIdeal R e) π' then
    MvPolynomial.eval₂ π' (Classical.choose (q.exists_isSolution h)) ZR else 0,
    ⟨q, ZR, hZR0, fun π' hπ' y hy => ?_⟩, fun P hP s hs => ?_⟩
  · simp only [hπ', ↓reduceDIte]
    rw [(q.existsUnique_isSolution hπ').unique (Classical.choose_spec (q.exists_isSolution hπ'))
      hy]
  have hπ := isAdmissiblePoint_evalPt hR𝒪 hP hs
  have hs' : ∀ i, absVal (P ν * s i) ≤ 1 := fun i => by
    rw [map_mul, hP]
    exact mul_le_one' (hR𝒪 ν) (hs i)
  have hπ' := isAdmissiblePoint_evalPt hRR (P := P.comp (Subring.inclusion hR))
    (fun x => hP _) hs'
  obtain ⟨W, hWdef⟩ : ∃ W : Fin p.m → Ω, W = Classical.choose (q.exists_isSolution hπ') :=
    ⟨_, rfl⟩
  have hWs : q.IsSolution (evalPt (P.comp (Subring.inclusion hR)) fun i => P ν * s i) W := by
    rw [hWdef]
    exact Classical.choose_spec (q.exists_isSolution hπ')
  have hW1 : ∀ l, absVal (W l) < 1 := fun l => by
    have h := hWs.2 l
    change absVal (W l - evalPt (P.comp (Subring.inclusion hR)) (fun i => P ν * s i) 0) < 1 at h
    rwa [map_zero, sub_zero] at h
  have hHW : ∀ i, MvPolynomial.eval₂ (evalPt P fun l => P ν * s l) W (H i) = 0 := fun i => by
    rw [← hHR i, eval₂_map, evalPt_comp_map]
    exact hWs.1 i
  have hsol := transfer ν H hH P hP s hs _ hW1 hHW
  rw [hfz _ hπ _ hsol]
  simp only [hπ', ↓reduceDIte]
  rw [← hWdef, ← eval₂_aeval_shift (evalPt P s) y₁ (C (ϖ * r)) W z,
    hZfull, ← hZ', eval₂_mul, eval₂_C, eval₂_map, evalPt_comp_aeval, ← hZR, eval₂_map,
    evalPt_comp_map, evalPt_apply, eval₂_C]
  rfl

end Overconvergent

end HenselFun

end Singularity.Charts
