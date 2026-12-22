/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PrimitiveElement
import Singularity.Charts.Proof.SeparatingTrace
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Wild.InsideMinpoly

/-!
# A primitive Hensel root

Item C-DC1b of Statement C (issue #1435). Let `R ⊆ 𝒪` be integrally closed with field of
fractions `K`, and let `θ` be a Hensel root over `R` of a monic `G`. For `z = P(θ) / Q(θ)` with
`|Q(θ)| = 1`, the separating trace `u` is a Hensel root over `R` with `K(u) = K(z)`, and
`z = P₁(u) / Q₁(u)` with `|Q₁(u)| = 1`.

* `Charts.adjoin_eq_and_absVal_derivative_eq_one`: an element `u` of `E` with `|u| = 1` and
  `|σ u| < 1` under the other embeddings `σ` generates `E`, and `|m'(u)| = 1`.
* `Charts.exists_primitive_henselRoot`: the Hensel root `u` and the polynomials `P₁`, `Q₁`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- Let `u ∈ E` be integral over `R` with `|u| = 1` and `|σ u| < 1` for the embeddings `σ ≠ id`
of `E` over `K`. Then `K(u) = E` and `|m'(u)| = 1` for the minimal polynomial `m` of `u`
over `R`. -/
theorem adjoin_eq_and_absVal_derivative_eq_one [IsAlgClosed Ω] {R : Subalgebra k Ω}
    [IsIntegrallyClosed R] {K : IntermediateField k Ω} (hRK : (R : Set Ω) ⊆ K)
    (hKR : ∀ x ∈ K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) {E : IntermediateField K Ω}
    [FiniteDimensional K E] [Algebra.IsSeparable K E] {u : E} (huint : IsIntegral R (u : Ω))
    (huabs : absVal (u : Ω) = 1) (hσu : ∀ σ : E →ₐ[K] Ω, σ ≠ E.val → absVal (σ u) < 1) :
    IntermediateField.adjoin K {(u : Ω)} = E ∧
      absVal (aeval (u : Ω) (derivative (minpoly R (u : Ω)))) = 1 := by
  classical
  have hEu : IntermediateField.adjoin K {(u : Ω)} = E := by
    have hprim : IntermediateField.adjoin K {u} = ⊤ :=
      (Field.primitive_element_iff_algHom_eq_of_eval K Ω (fun _ => IsAlgClosed.splits _) u
        E.val).2 fun ψ hψ => by
          by_contra hne
          have h := hσu ψ (Ne.symm hne)
          rw [← hψ] at h
          exact lt_irrefl _ (huabs.symm.trans_lt h)
    rw [← IntermediateField.lift_adjoin_simple K E u, hprim, IntermediateField.lift_top K E]
  refine ⟨hEu, ?_⟩
  have huK : IsIntegral K (u : Ω) := (Algebra.IsIntegral.isIntegral (R := K) u).map E.val
  rw [← eval_map_algebraMap, ← derivative_map,
    ← minpoly_map_eq_of_isIntegrallyClosed hRK hKR huint]
  have hmon := (minpoly.monic huK).map (algebraMap K Ω)
  have hroot : (u : Ω) ∈ ((minpoly K (u : Ω)).map (algebraMap K Ω)).roots :=
    (mem_roots hmon.ne_zero).2 (IsRoot.def.2 (by rw [eval_map_algebraMap]; exact minpoly.aeval K _))
  have hsep : (minpoly K (u : Ω)).Separable := by
    have h := Algebra.IsSeparable.isSeparable K u
    rwa [IsSeparable, ← minpoly.algebraMap_eq (algebraMap E Ω).injective u] at h
  have hnd := nodup_roots (hsep.map (f := algebraMap K Ω))
  rw [(IsAlgClosed.splits _).eval_root_derivative hmon hroot, map_multiset_prod,
    Multiset.map_map]
  refine Multiset.prod_eq_one fun r hr => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hr
  obtain ⟨hau, ha'⟩ := (Multiset.Nodup.mem_erase_iff hnd).1 ha
  let φ := (IntermediateField.algHomAdjoinIntegralEquiv K huK).symm ⟨a, ha'⟩
  let ψ : E →ₐ[K] Ω := φ.comp (IntermediateField.equivOfEq hEu.symm : E →ₐ[K] _)
  have hφ : ψ u = a :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K huK ⟨a, ha'⟩
  have ha1 := hσu ψ fun h => hau (by rw [← hφ, h]; rfl)
  rw [hφ] at ha1
  change absVal ((u : Ω) - a) = 1
  rw [Valuation.map_sub_eq_of_lt_left _ (ha1.trans_eq huabs.symm), huabs]

/-- **A primitive Hensel root.** Let `R ⊆ 𝒪` be integrally closed with field of fractions `K`
and `θ` a Hensel root over `R` of a monic `G`, and let `z = P(θ) / Q(θ)` with `|Q(θ)| = 1`. Then
`K(z)` holds an element `u` integral over `R` with `|u - 1| < 1` and `|m'(u)| = 1` for its minimal
polynomial `m` over `R`, and `z Q₁(u) = P₁(u)` for `P₁`, `Q₁` over `R` with `|Q₁(u)| = 1`. -/
theorem exists_primitive_henselRoot [IsAlgClosed Ω]
    {R : Subalgebra k Ω} [IsIntegrallyClosed R] {K : IntermediateField k Ω}
    (hR : ∀ x ∈ R, absVal x ≤ 1) (hRinv : ∀ x ∈ R, absVal x = 1 → x⁻¹ ∈ R)
    (hRK : (R : Set Ω) ⊆ K) (hKR : ∀ x ∈ K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    {G : Polynomial Ω} (hGm : G.Monic) (hG : ∀ i, G.coeff i ∈ R)
    {θ θ₀ z : Ω} (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hθ₀ : θ₀ ∈ R) (hθθ₀ : absVal (θ - θ₀) < 1)
    {P Q : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) (hQ : ∀ i, Q.coeff i ∈ R)
    (hQθ : absVal (Q.eval θ) = 1) (hz : z = P.eval θ / Q.eval θ) :
    ∃ u ∈ IntermediateField.adjoin k ((K : Set Ω) ∪ {z}),
      IsIntegral R u ∧ absVal (u - 1) < 1 ∧
      absVal (aeval u (derivative (minpoly R u))) = 1 ∧
      ∃ P₁ Q₁ : Polynomial Ω, (∀ i, P₁.coeff i ∈ R) ∧ (∀ i, Q₁.coeff i ∈ R) ∧
        absVal (Q₁.eval u) = 1 ∧ z * Q₁.eval u = P₁.eval u := by
  classical
  obtain ⟨H, hHR, hH1, hHβ⟩ := exists_separating_polynomial hR hRinv hGm hG hGθ hG' hθ₀ hθθ₀
  -- the fields `L = K(θ)`, `E = K(z)` and `M = E(θ)`
  have hsepθ : IsSeparable K θ := isSeparable_of_eval_derivative_ne_zero hGm
    (fun i => hRK (hG i)) hGθ fun h => by rw [h, map_zero] at hG'; exact zero_ne_one hG'
  obtain ⟨L, hL⟩ : ∃ L, L = IntermediateField.adjoin K {θ} := ⟨_, rfl⟩
  have : FiniteDimensional K L := by
    subst hL; exact IntermediateField.adjoin.finiteDimensional hsepθ.isIntegral
  have : Algebra.IsSeparable K L := by
    subst hL; exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K Ω).2 hsepθ
  have hθL : θ ∈ L := hL ▸ IntermediateField.mem_adjoin_simple_self K θ
  have hzL : z ∈ L := hz ▸ div_mem
    (eval_mem_of_coeff_mem L (fun i => L.algebraMap_mem ⟨_, hRK (hP i)⟩) hθL)
    (eval_mem_of_coeff_mem L (fun i => L.algebraMap_mem ⟨_, hRK (hQ i)⟩) hθL)
  obtain ⟨E, hE⟩ : ∃ E, E = IntermediateField.adjoin K {z} := ⟨_, rfl⟩
  have hEL : E ≤ L := hE ▸ IntermediateField.adjoin_simple_le_iff.2 hzL
  have hzE : z ∈ E := hE ▸ IntermediateField.mem_adjoin_simple_self K z
  have : FiniteDimensional K E := by
    subst hE
    exact IntermediateField.adjoin.finiteDimensional
      ((Algebra.IsIntegral.isIntegral (R := K) (⟨z, hzL⟩ : L)).map L.val)
  have : Algebra.IsSeparable K E :=
    Algebra.IsSeparable.of_algHom K L (IntermediateField.inclusion hEL)
  have hsepE : IsSeparable E θ := IsSeparable.tower_top (L := E) hsepθ
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField E Ω, M = IntermediateField.adjoin E {θ} := ⟨_, rfl⟩
  have : FiniteDimensional E M := by
    subst hM; exact IntermediateField.adjoin.finiteDimensional hsepE.isIntegral
  have : Algebra.IsSeparable E M := by
    subst hM; exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E Ω).2 hsepE
  have hθM : θ ∈ M := hM ▸ IntermediateField.mem_adjoin_simple_self E θ
  have hmk : ∀ W : Polynomial Ω, (∀ i, W.coeff i ∈ R) → W.eval θ ∈ M := fun W hW =>
    eval_mem_of_coeff_mem M (fun i => M.algebraMap_mem ⟨_, E.algebraMap_mem ⟨_, hRK (hW i)⟩⟩) hθM
  let x : ∀ W : Polynomial Ω, (∀ i, W.coeff i ∈ R) → M := fun W hW =>
    ⟨H.eval θ, hmk H hHR⟩ * ⟨W.eval θ, hmk W hW⟩
  -- the Hensel root `u`
  have hone : ∀ i, (1 : Polynomial Ω).coeff i ∈ R := fun i => by
    rw [coeff_one]; split_ifs <;> simp
  have h1 := fun σ : E →ₐ[K] Ω =>
    absVal_trace_sub_lt hR hRK hGm hG hGθ hHR hHβ hP hQ hz hE hM hone (x 1 hone) rfl σ
  obtain ⟨u, hu⟩ : ∃ u : E, u = Algebra.trace E M (x 1 hone) := ⟨_, rfl⟩
  have hu1 : absVal ((u : Ω) - 1) < 1 := by
    have := (h1 E.val).1 rfl
    rw [eval_one, mul_one, ← hu] at this
    change absVal ((u : Ω) - H.eval θ) < 1 at this
    rw [show (u : Ω) - 1 = ((u : Ω) - H.eval θ) + (H.eval θ - 1) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt this hH1)
  have huabs : absVal (u : Ω) = 1 :=
    (Valuation.map_eq_of_sub_lt _ (hu1.trans_eq (map_one _).symm)).trans (map_one _)
  have hσu : ∀ σ : E →ₐ[K] Ω, σ ≠ E.val → absVal (σ u) < 1 := fun σ hσ => by
    rw [hu]; exact (h1 σ).2.1 hσ
  have huint : IsIntegral R (u : Ω) := by rw [hu]; exact (h1 E.val).2.2
  obtain ⟨hEu, hderiv⟩ := adjoin_eq_and_absVal_derivative_eq_one hRK hKR huint huabs hσu
  -- the trace trick
  have hdne : aeval (u : Ω) (derivative (minpoly R (u : Ω))) ≠ 0 := fun h => by
    rw [h, map_zero] at hderiv; exact zero_ne_one hderiv
  have hmemE : ∀ e : E, (e : Ω) ∈ IntermediateField.adjoin K {(u : Ω)} := fun e => by
    rw [hEu]; exact e.2
  have hPt := absVal_trace_sub_lt hR hRK hGm hG hGθ hHR hHβ hP hQ hz hE hM hP (x P hP) rfl E.val
  have hQt := absVal_trace_sub_lt hR hRK hGm hG hGθ hHR hHβ hP hQ hz hE hM hQ (x Q hQ) rfl E.val
  obtain ⟨Q₁, hQ₁R, hQ₁⟩ := exists_eval_eq_of_mem_adjoin_insert
    (aeval_derivative_minpoly_mul_mem_adjoin_insert hRK hKR huint hdne
      (hmemE (Algebra.trace E M (x Q hQ))) hQt.2.2)
  obtain ⟨P₁, hP₁R, hP₁⟩ := exists_eval_eq_of_mem_adjoin_insert
    (aeval_derivative_minpoly_mul_mem_adjoin_insert hRK hKR huint hdne
      (hmemE (Algebra.trace E M (x P hP))) hPt.2.2)
  have hQθ0 : Q.eval θ ≠ 0 := fun h => by rw [h, map_zero] at hQθ; exact zero_ne_one hQθ
  have hzs : z * (Algebra.trace E M (x Q hQ) : Ω) = Algebra.trace E M (x P hP) := by
    have hxe : x P hP = algebraMap E M ⟨z, hzE⟩ * x Q hQ := Subtype.ext (by
      change H.eval θ * P.eval θ = z * (H.eval θ * Q.eval θ)
      rw [hz, mul_left_comm, div_mul_cancel₀ _ hQθ0])
    rw [hxe, ← Algebra.smul_def, map_smul, smul_eq_mul]
    rfl
  have hs1 : absVal (Algebra.trace E M (x Q hQ) : Ω) = 1 := by
    have hHθ : absVal (H.eval θ) = 1 :=
      (Valuation.map_eq_of_sub_lt _ (hH1.trans_eq (map_one _).symm)).trans (map_one _)
    have h1' : absVal (H.eval θ * Q.eval θ) = 1 := by rw [map_mul, hHθ, hQθ, one_mul]
    exact (Valuation.map_eq_of_sub_lt _ ((hQt.1 rfl).trans_eq h1'.symm)).trans h1'
  refine ⟨u, ?_, huint, hu1, hderiv, P₁, Q₁, hP₁R, hQ₁R, ?_, ?_⟩
  · rw [← IntermediateField.restrictScalars_adjoin, IntermediateField.mem_restrictScalars, ← hE]
    exact u.2
  · rw [hQ₁, map_mul, hderiv, hs1, one_mul]
  · rw [hQ₁, hP₁, mul_left_comm, hzs]

end Singularity.Charts
