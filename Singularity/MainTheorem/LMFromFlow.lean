/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ValuedFieldHahn
import Singularity.Flows.Terminal.Assembly
import Singularity.MainTheorem.SmallDimTwoStatements

/-!
# Local monomialization from Statement F

Over a perfect field `k` of characteristic `p > 0`, Statement F in transcendence degree `n` (`ApproximateAdditiveFlowOver p k n`) gives local monomialization in two forms, with no other open hypothesis.

* In the big field `Ω = κ((t^ℝ))`, for `κ` a big field of constants: every subfield `K₀` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings. This is the hypothesis (H1) of Statement C on `K₀` (`Charts.IsDatum.lm`), given its other parts `fg` and `trdeg_le`.
* Outside `Ω`: every function field `K/k` with `trdeg_k K ≤ n` and every real absolute value `v` of `K` trivial on `k` has LM in the sense of Section 8.3 (`Charts.ValuedField.HasLM`). This is the hypothesis of Proposition 8.4.8 (`LinkFrame.exists_isStable_controlsAt_of_hasLM`).

## Main results

* `Charts.hasLMAtAllEmbeddings_of_flow`: Proposition 20.4.5 from Statement F, LM at all embeddings in `Ω`.
* `Charts.hasLMAtAllEmbeddings_of_flow_of_essFiniteType`: the same for `K₀` essentially of finite type over `k`.
* `Charts.ValuedField.hasLM_of_hasLM_fieldRange`: Proposition 13.1.10(b) read back to `K`: if an isometric `k`-embedding `ι : K → Ω` has an image with LM, then `(K, v)` has LM.
* `Charts.ValuedField.hasLM_of_flow`: LM for function fields outside `Ω` from Statement F.

## The proof

Statement F gives Statement `T_n` (`Monomialization.statementT_of_approximateAdditiveFlowOver`), and Statements O and X hold in every transcendence degree over a perfect field (`Monomialization.statementO_of_perfect`, `Monomialization.statementX_of_perfect`). Proposition 20.4.5 (`Charts.hasLMAtAllEmbeddings_of_statements`) then gives LM at all embeddings in `Ω`.

Outside `Ω`, the last sentence of Theorem 14.4.1 (`Monomialization.exists_hasLM_of_statements`) gives an isometric `k`-embedding `ι : K → Ω` whose image has LM. An affine model `A` of `(K, v)` maps to the affine model `ι(A)` of `ι(K)` (`Monomialization.isAffineModelIn_map_of_isAffineModel`), and a finite set `Ψ ⊆ K^×` to `ι(Ψ)`. LM of `ι(K)` gives a monomial chart `C` of `ι(K)` with monomial denominators over `ι(A)` in which every `ι(ψ)` is adapted. Read through `ι` (`Charts.Chart.toValuedField`), `C` is a monomial chart of `K` with monomial denominators over `A` in which every `ψ` is adapted.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open NNReal

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open Monomialization in
/-- **Proposition 20.4.5 from Statement F.** Let `k` be perfect of characteristic `p > 0`, `κ` a big field of constants, and assume Statement F in transcendence degree `n`. Then every subfield `K₀ ⊆ Ω` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings. Statement `T_n` comes from Statement F, and Statements O and X from Statements 16.5.6 and 16.6.4. -/
theorem hasLMAtAllEmbeddings_of_flow [PerfectField k] {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hF : ApproximateAdditiveFlowOver p k n) (hκ : IsBigFieldConstants k κ)
    {K₀ : IntermediateField k (HahnSeries ℝ κ)} (hK : K₀.FG) (hn : Algebra.trdeg k K₀ ≤ n) :
    HasLMAtAllEmbeddings K₀ := by
  have := hκ.1
  have : ExpChar k p := ExpChar.prime Fact.out
  exact hasLMAtAllEmbeddings_of_statements (Fact.out : p.Prime).two_le
    (fun d _ _ => ⟨statementO_of_perfect k d κ hκ, statementX_of_perfect k d κ hκ⟩)
    (statementT_of_approximateAdditiveFlowOver hF κ hκ) hK hn

open Monomialization in
/-- **Proposition 20.4.5 from Statement F**, for a subfield `K₀ ⊆ Ω` essentially of finite type over `k`, which for a subfield is the same as finitely generated (`IntermediateField.essFiniteType_iff`). -/
theorem hasLMAtAllEmbeddings_of_flow_of_essFiniteType [PerfectField k] {p n : ℕ} [Fact p.Prime]
    [CharP k p] (hF : ApproximateAdditiveFlowOver p k n) (hκ : IsBigFieldConstants k κ)
    {K₀ : IntermediateField k (HahnSeries ℝ κ)} (hK : Algebra.EssFiniteType k K₀)
    (hn : Algebra.trdeg k K₀ ≤ n) : HasLMAtAllEmbeddings K₀ :=
  hasLMAtAllEmbeddings_of_flow hF hκ (IntermediateField.essFiniteType_iff.1 hK) hn

namespace ValuedField

variable {K : Type u} [Field K] [Algebra k K]

/-- **Proposition 13.1.10(b), read back to `K`.** Let `v` be a real absolute value of `K` trivial on `k` and `ι : K → Ω` a `k`-embedding with `|ι a| = v a`. If `ι(K)` has LM, then `(K, v)` has LM: for an affine model `A` of `(K, v)` and a finite `Ψ ⊆ K^×`, LM of `ι(K)` at the affine model `ι(A)` and at `ι(Ψ)` gives a monomial chart of `ι(K)`, which read through `ι` is a monomial chart of `K` with monomial denominators over `A` in which every `ψ ∈ Ψ` is adapted. -/
theorem hasLM_of_hasLM_fieldRange {v : AbsValue k K} {ι : K →ₐ[k] HahnSeries ℝ κ}
    (hι : ∀ a, absVal (ι a) = v.val a) (h : Charts.HasLM ι.fieldRange) : HasLM v := by
  classical
  intro A hA Ψ hΨ
  have hA' : IsAffineModelIn ι.fieldRange (A.map ι) :=
    Monomialization.isAffineModelIn_map_of_isAffineModel v.val ι hι hA.1
      fun a ha => v.mem_ring.1 (hA.2 ⟨a, ha⟩)
  have hΨ' : ∀ ψ ∈ Ψ.image ι, ψ ∈ ι.fieldRange ∧ ψ ≠ 0 := by
    simp only [Finset.mem_image]
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨AlgHom.mem_fieldRange.2 ⟨ψ, rfl⟩, (map_ne_zero ι).2 (hΨ ψ hψ)⟩
  obtain ⟨C, hC, hden, hadapt⟩ := h _ hA' _ hΨ'
  refine ⟨C.toValuedField ι, isMonomialChart_toValuedField hι hC,
    hasMonomialDenominators_toValuedField hι hC.toIsRegularLocalChart ?_, fun ψ hψ => ?_⟩
  · rw [← Subalgebra.coe_map]
    exact hden
  · exact (isAdapted_toValuedField_iff hι hC.toIsRegularLocalChart).2
      (hadapt _ (Finset.mem_image_of_mem ι hψ))

open Monomialization in
/-- **Local monomialization outside `Ω` from Statement F.** Let `k` be perfect of characteristic `p > 0` and assume Statement F in transcendence degree `n`. Then every function field `K/k` with `trdeg_k K ≤ n` and every real absolute value `v` of `K` trivial on `k` has LM. Theorem 14.4.1 with Corollary 17.4.2 (`Monomialization.exists_hasLM_of_statements`) gives an isometric `k`-embedding of `K` into `Ω` whose image has LM, and Proposition 13.1.10(b) reads LM back to `K` (`hasLM_of_hasLM_fieldRange`). -/
theorem hasLM_of_flow [PerfectField k] {p n : ℕ} [Fact p.Prime] [CharP k p]
    (hF : ApproximateAdditiveFlowOver p k n) (hK : IsFunctionField k K)
    (hn : Algebra.trdeg k K ≤ n) (v : AbsValue k K) : HasLM v := by
  obtain ⟨κ', _, _, hLM⟩ :=
    exists_hasLM_of_statements k p (statementT_of_approximateAdditiveFlowOver hF)
  obtain ⟨ι, hι, h⟩ := hLM K hK hn v.val v.map_algebraMap
  exact hasLM_of_hasLM_fieldRange hι h

end ValuedField

end Singularity.Charts
