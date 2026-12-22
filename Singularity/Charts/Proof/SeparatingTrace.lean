/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelZero
import Singularity.Charts.Proof.NearLiftBound
import Singularity.Charts.Proof.Presentable
import Singularity.Monomialization.Wild.EtaleNormal

/-!
# The separating trace

Item C-DC1b of Statement C (issue #1435). Let `θ` be a Hensel root over `R ⊆ 𝒪` of a monic `G`,
let `z = P(θ) / Q(θ)`, `E = K(z)` and `M = E(θ)`. For a polynomial `H` that is close to `1` at `θ`
and small at the other roots of `G`, the trace from `M` to `E` of `H(θ) W(θ)` is integral over `R`,
close to `H(θ) W(θ)`, and small under every other embedding of `E` over `K`.

* `Charts.exists_separating_polynomial`: the polynomial `H`.
* `Charts.exists_finset_ringHom_trace_eq_sum`: `σ(Tr x)` is the sum of the `τ x` over the
  embeddings `τ` that extend `σ`.
* `Charts.ringHom_eval_eq`: a ring map that fixes the coefficients of `W` commutes with `W`.
* `Charts.absVal_trace_sub_lt`: the bounds on the conjugates of the trace.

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

/-- For a Hensel root `θ` of a monic `G` over `R` and `θ₀ ∈ R` close to `θ`, there is `H` over
`R` with `|H(θ) - 1| < 1` and `|H(β)| < 1` at the other roots `β` of `G`. -/
theorem exists_separating_polynomial {R : Subalgebra k Ω}
    (hR : ∀ x ∈ R, absVal x ≤ 1) (hRinv : ∀ x ∈ R, absVal x = 1 → x⁻¹ ∈ R)
    {G : Polynomial Ω} (hGm : G.Monic) (hG : ∀ i, G.coeff i ∈ R)
    {θ θ₀ : Ω} (hGθ : G.eval θ = 0) (hG' : absVal (G.derivative.eval θ) = 1)
    (hθ₀ : θ₀ ∈ R) (hθθ₀ : absVal (θ - θ₀) < 1) :
    ∃ H : Polynomial Ω, (∀ i, H.coeff i ∈ R) ∧ absVal (H.eval θ - 1) < 1 ∧
      ∀ β, G.eval β = 0 → β ≠ θ → absVal (H.eval β) < 1 := by
  have hG1 : ∀ i, absVal (G.coeff i) ≤ 1 := fun i => hR _ (hG i)
  have hθ : absVal θ ≤ 1 := absVal_le_one_of_eval_eq_zero hGm hG1 hGθ
  have hθ₀1 := hR _ hθ₀
  have hθ₀θ : absVal (θ₀ - θ) < 1 := (Valuation.map_sub_swap _ _ _).trans_lt hθθ₀
  have hD : ∀ i, G.derivative.coeff i ∈ R := fun i => by
    rw [coeff_derivative]; exact mul_mem (hG _) (add_mem (natCast_mem R i) (one_mem R))
  obtain ⟨d, hd⟩ : ∃ d, d = G.derivative.eval θ₀ := ⟨_, rfl⟩
  have hdR : d ∈ R := hd ▸ eval_mem_of_coeff_mem R hD hθ₀
  have hd1 : absVal d = 1 := by
    have := absVal_eval_sub_eval_lt (fun i => hR _ (hD i)) hθ₀1 hθ hθ₀θ
    rw [← hd] at this
    exact (Valuation.map_eq_of_sub_lt _ (this.trans_eq hG'.symm)).trans hG'
  obtain ⟨c, hc⟩ : ∃ c, c = G.eval θ₀ := ⟨_, rfl⟩
  have hcR : c ∈ R := hc ▸ eval_mem_of_coeff_mem R hG hθ₀
  have hc1 : absVal c < 1 := by
    have := absVal_eval_sub_eval_lt hG1 hθ₀1 hθ hθ₀θ
    rwa [hGθ, sub_zero, ← hc] at this
  have hXR : ∀ j, (X - C θ₀).coeff j ∈ R := fun j => by
    rw [coeff_sub, coeff_X, coeff_C]
    exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp [hθ₀])
  have hGcR : ∀ j, (G - C c).coeff j ∈ R := fun j => by
    rw [coeff_sub, coeff_C]; exact sub_mem (hG j) (by split_ifs <;> simp [hcR])
  obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = (G - C c) /ₘ (X - C θ₀) := ⟨_, rfl⟩
  have hG₁R : ∀ i, G₁.coeff i ∈ R := fun i =>
    hG₁ ▸ (coeff_divByMonic_modByMonic_mem (monic_X_sub_C θ₀) hXR hGcR i).1
  have hfac : (X - C θ₀) * G₁ = G - C c := by
    rw [hG₁, mul_divByMonic_eq_iff_isRoot, IsRoot.def, eval_sub, eval_C, hc, sub_self]
  have hG₁θ₀ : G₁.eval θ₀ = d := by
    have := congrArg (fun p => (derivative p).eval θ₀) hfac
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at this
    rw [this, hd]
  have hd0 : d ≠ 0 := fun h => by rw [h, map_zero] at hd1; exact zero_ne_one hd1
  have hdinv1 : absVal d⁻¹ = 1 := by rw [map_inv₀, hd1, inv_one]
  refine ⟨C d⁻¹ * G₁, fun i => by rw [coeff_C_mul]; exact mul_mem (hRinv d hdR hd1) (hG₁R i),
    ?_, fun β hβ hβθ => ?_⟩
  · rw [eval_mul, eval_C, show d⁻¹ * G₁.eval θ - 1 = d⁻¹ * (G₁.eval θ - G₁.eval θ₀) by
      rw [hG₁θ₀, mul_sub, inv_mul_cancel₀ hd0], map_mul, hdinv1, one_mul]
    exact absVal_eval_sub_eval_lt (fun i => hR _ (hG₁R i)) hθ hθ₀1 hθθ₀
  · have hβ1 : absVal β ≤ 1 := absVal_le_one_of_eval_eq_zero hGm hG1 hβ
    have hβθ₀ : absVal (β - θ₀) = 1 := by
      refine le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hβ1 hθ₀1))
        (not_lt.1 fun h => hβθ ?_)
      exact Charts.eq_of_eval_eq_zero hG1 hθ₀1 (by rw [← hd]; exact hd1) hβ hGθ h hθθ₀
    have hev := congrArg (eval β) hfac
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_sub, hβ, eval_C, zero_sub] at hev
    have : absVal (β - θ₀) * absVal (G₁.eval β) = absVal c := by
      rw [← map_mul, hev, Valuation.map_neg]
    rw [hβθ₀, one_mul] at this
    rw [eval_mul, eval_C, map_mul, hdinv1, one_mul, this]
    exact hc1

/-- For a finite separable `M / E` and `σ : E → A` into an algebraically closed field, `σ(Tr x)`
is the sum of the `τ x` over the embeddings `τ : M → A` that extend `σ`. -/
theorem exists_finset_ringHom_trace_eq_sum {E M A : Type*} [Field E] [Field M] [Field A]
    [IsAlgClosed A] [Algebra E M] [FiniteDimensional E M] [Algebra.IsSeparable E M]
    (σ : E →+* A) :
    ∃ s : Finset (M →+* A), (∀ τ : M →+* A, τ ∈ s ↔ τ.comp (algebraMap E M) = σ) ∧
      ∀ x : M, σ (Algebra.trace E M x) = ∑ τ ∈ s, τ x := by
  classical
  let _ : Algebra E A := σ.toAlgebra
  refine ⟨Finset.univ.image fun τ : M →ₐ[E] A => (τ : M →+* A), fun τ => ⟨fun hτ => ?_,
    fun hτ => ?_⟩, fun x => ?_⟩
  · obtain ⟨τ', -, rfl⟩ := Finset.mem_image.1 hτ
    exact RingHom.ext fun e => τ'.commutes e
  · exact Finset.mem_image.2 ⟨{ τ with commutes' := fun e => RingHom.congr_fun hτ e },
      Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_image fun τ₁ _ τ₂ _ h => AlgHom.toRingHom_injective h]
    exact trace_eq_sum_embeddings A

/-- A ring map on a subring that fixes the coefficients of `W` sends `W(θ)` to `W(τ θ)`. -/
theorem ringHom_eval_eq {S : Type*} [SetLike S Ω] [SubringClass S Ω] {M : S} (τ : M →+* Ω)
    {W : Polynomial Ω} (hW : ∀ i, W.coeff i ∈ M) (hτ : ∀ i, τ ⟨W.coeff i, hW i⟩ = W.coeff i)
    {θ : Ω} (hθ : θ ∈ M) :
    τ ⟨W.eval θ, eval_mem_of_coeff_mem M hW hθ⟩ = W.eval (τ ⟨θ, hθ⟩) := by
  have h : (⟨W.eval θ, eval_mem_of_coeff_mem M hW hθ⟩ : M) =
      ∑ i ∈ Finset.range (W.natDegree + 1), (⟨W.coeff i, hW i⟩ : M) * ⟨θ, hθ⟩ ^ i :=
    Subtype.ext (by simp only [eval_eq_sum_range, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, SubmonoidClass.coe_pow])
  rw [h, map_sum, eval_eq_sum_range]
  simp only [map_mul, map_pow, hτ]

/-- **The separating trace.** Let `θ` be a root of a monic `G` over `R ⊆ K`, `H` small at the
other roots of `G`, `z = P(θ) / Q(θ)`, `E = K(z)` and `M = E(θ)`. For `x = H(θ) W(θ)` and
`σ : E → Ω` over `K`, `σ(Tr x)` is integral over `R`, it is close to `x` if `σ` is the inclusion,
and it is small otherwise. -/
theorem absVal_trace_sub_lt [IsAlgClosed Ω] {R : Subalgebra k Ω} {K : IntermediateField k Ω}
    (hR : ∀ x ∈ R, absVal x ≤ 1) (hRK : (R : Set Ω) ⊆ K)
    {G : Polynomial Ω} (hGm : G.Monic) (hG : ∀ i, G.coeff i ∈ R) {θ : Ω} (hGθ : G.eval θ = 0)
    {H : Polynomial Ω} (hHR : ∀ i, H.coeff i ∈ R)
    (hHβ : ∀ β, G.eval β = 0 → β ≠ θ → absVal (H.eval β) < 1)
    {P Q : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) (hQ : ∀ i, Q.coeff i ∈ R) {z : Ω}
    (hz : z = P.eval θ / Q.eval θ) {E : IntermediateField K Ω}
    (hE : E = IntermediateField.adjoin K {z}) {M : IntermediateField E Ω}
    (hM : M = IntermediateField.adjoin E {θ}) [FiniteDimensional E M] [Algebra.IsSeparable E M]
    {W : Polynomial Ω} (hW : ∀ i, W.coeff i ∈ R) (x : M)
    (hx : (x : Ω) = H.eval θ * W.eval θ) (σ : E →ₐ[K] Ω) :
    (σ = E.val → absVal (σ (Algebra.trace E M x) - H.eval θ * W.eval θ) < 1) ∧
      (σ ≠ E.val → absVal (σ (Algebra.trace E M x)) < 1) ∧
        IsIntegral R (σ (Algebra.trace E M x)) := by
  classical
  have hθM : θ ∈ M := hM ▸ IntermediateField.mem_adjoin_simple_self E θ
  have hzE : z ∈ E := hE ▸ IntermediateField.mem_adjoin_simple_self K z
  have hRM : ∀ V : Polynomial Ω, (∀ i, V.coeff i ∈ R) → ∀ i, V.coeff i ∈ M := fun V hV i =>
    M.algebraMap_mem (⟨_, E.algebraMap_mem ⟨_, hRK (hV i)⟩⟩ : E)
  obtain ⟨s, hs, hsum⟩ := exists_finset_ringHom_trace_eq_sum (M := M) (σ : E →+* Ω)
  have hev : ∀ τ ∈ s, ∀ V (hV : ∀ i, V.coeff i ∈ R),
      τ ⟨V.eval θ, eval_mem_of_coeff_mem M (hRM V hV) hθM⟩ = V.eval (τ ⟨θ, hθM⟩) :=
    fun τ hτ V hV => ringHom_eval_eq τ (hRM V hV) (fun i =>
      (RingHom.congr_fun ((hs τ).1 hτ) ⟨_, E.algebraMap_mem ⟨_, hRK (hV i)⟩⟩).trans
        (σ.commutes ⟨_, hRK (hV i)⟩)) hθM
  have hroot : ∀ τ ∈ s, G.eval (τ ⟨θ, hθM⟩) = 0 := fun τ hτ => by
    have h0 : (⟨G.eval θ, eval_mem_of_coeff_mem M (hRM G hG) hθM⟩ : M) = 0 := Subtype.ext hGθ
    rw [← hev τ hτ G hG, h0, map_zero]
  have hid : ∀ τ ∈ s, τ ⟨θ, hθM⟩ = θ → σ = E.val ∧ τ = M.val := fun τ hτ h => by
    have hzM : (⟨z, M.algebraMap_mem ⟨z, hzE⟩⟩ : M) =
        ⟨P.eval θ, eval_mem_of_coeff_mem M (hRM P hP) hθM⟩ /
          ⟨Q.eval θ, eval_mem_of_coeff_mem M (hRM Q hQ) hθM⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_div]; exact hz)
    have hσz : σ ⟨z, hzE⟩ = z := by
      refine (RingHom.congr_fun ((hs τ).1 hτ) ⟨z, hzE⟩).symm.trans ?_
      change τ ⟨z, M.algebraMap_mem ⟨z, hzE⟩⟩ = z
      rw [hzM, map_div₀, hev τ hτ P hP, hev τ hτ Q hQ, h, hz]
    have hσ : σ = E.val := IntermediateField.algHom_ext_of_eq_adjoin K hE fun y hy => by
      obtain rfl := Set.mem_singleton_iff.1 hy
      exact hσz
    refine ⟨hσ, ?_⟩
    have hτE : ∀ e, τ (algebraMap E M e) = algebraMap E Ω e := fun e => by
      have h1 := RingHom.congr_fun ((hs τ).1 hτ) e
      rw [hσ] at h1
      exact h1
    let τA : M →ₐ[E] Ω := { τ with commutes' := hτE }
    have : τA = M.val := IntermediateField.algHom_ext_of_eq_adjoin E hM fun y hy => by
      obtain rfl := Set.mem_singleton_iff.1 hy
      exact h
    exact congrArg AlgHom.toRingHom this
  have hxe : x = ⟨H.eval θ, eval_mem_of_coeff_mem M (hRM H hHR) hθM⟩ *
      ⟨W.eval θ, eval_mem_of_coeff_mem M (hRM W hW) hθM⟩ := Subtype.ext hx
  have hval : ∀ τ ∈ s, τ x = H.eval (τ ⟨θ, hθM⟩) * W.eval (τ ⟨θ, hθM⟩) := fun τ hτ => by
    rw [hxe, map_mul, hev τ hτ H hHR, hev τ hτ W hW]
  have hsmall : ∀ τ ∈ s, τ ≠ M.val → absVal (τ x) < 1 := fun τ hτ hne => by
    rw [hval τ hτ, map_mul]
    exact mul_lt_one_of_lt_of_le (hHβ _ (hroot τ hτ) fun h => hne (hid τ hτ h).2)
      (absVal_eval_le (fun i => hR _ (hW i))
        (absVal_le_one_of_eval_eq_zero hGm (fun i => hR _ (hG i)) (hroot τ hτ)))
  have hint : ∀ V : Polynomial Ω, (∀ i, V.coeff i ∈ R) → ∀ a, G.eval a = 0 →
      IsIntegral R (V.eval a) := by
    obtain ⟨Gr, hGr⟩ := (lifts_iff_coeff_lifts (f := algebraMap R Ω) G).2
      fun n => ⟨⟨_, hG n⟩, rfl⟩
    have hGr' : Gr.map (algebraMap R Ω) = G := hGr
    intro V hV a ha
    have hai : IsIntegral R a := ⟨Gr, monic_of_injective Subtype.val_injective (hGr' ▸ hGm),
      by rw [← eval_map, hGr', ha]⟩
    rw [eval_eq_sum_range]
    exact IsIntegral.sum _ fun i _ =>
      (isIntegral_algebraMap (x := (⟨_, hV i⟩ : R))).mul (hai.pow i)
  refine ⟨fun hσ => ?_, fun hσ => ?_, ?_⟩
  · have hMs : (M.val : M →+* Ω) ∈ s := (hs _).2 (by rw [hσ]; exact RingHom.ext fun _ => rfl)
    change absVal ((σ : E →+* Ω) (Algebra.trace E M x) - _) < 1
    rw [hsum, ← Finset.add_sum_erase s _ hMs, add_sub_right_comm]
    change absVal ((x : Ω) - H.eval θ * W.eval θ + _) < 1
    rw [hx, sub_self, zero_add]
    exact Valuation.map_sum_lt _ one_ne_zero fun τ hτ =>
      hsmall τ (Finset.mem_of_mem_erase hτ) (Finset.ne_of_mem_erase hτ)
  · change absVal ((σ : E →+* Ω) (Algebra.trace E M x)) < 1
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun τ hτ => hsmall τ hτ fun h => hσ ?_
    have h1 := (hs τ).1 hτ
    rw [h] at h1
    exact AlgHom.ext fun e => (RingHom.congr_fun h1 e).symm
  · change IsIntegral R ((σ : E →+* Ω) (Algebra.trace E M x))
    rw [hsum]
    exact IsIntegral.sum _ fun τ hτ => by
      rw [hval τ hτ, ← eval_mul]
      exact hint (H * W) (fun i => by
        rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (hHR _) (hW _)) _ (hroot τ hτ)

end Singularity.Charts
