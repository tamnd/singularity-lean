/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussDatumFlat
import Singularity.Charts.CorankZero
import Singularity.Charts.Proof.LMField

/-!
# The C♭ chart at a torus Gauss point

Item PC.8a of the route change for Statement P (issue #1432), part 8. Let `A` be a link frame over a perfect field `k` of characteristic `p` with the chain conditions, and let `w` be a valuative point of its link. Put `ŵ = w^T`, the torus Gauss point of `w` (`LinkFrame.torusLink`). This file discharges the remaining hypotheses of `LinkFrame.exists_isFlatSolution_gaussDatum` at `ŵ`, so the datum at `ŵ` has a solution of C♭ for every finite set `Ψ` of non-zero elements of `K`.

* The tuple `T = σ(t)` is a Gauss tuple over `K₀ = σ(K^T)` with the radii `|σ(t_i)|` (`LinkFrame.isGaussTuple_gaussCoord`). This is Lemma 8.4.4(4): at `ŵ` the valuation of `Σ_d c_d t^d` with `c_d ∈ K^T` is `max_d |c_d|_w |t|_w^d`, and `ŵ` agrees with `w` on `K^T` and at each `t_i`.
* `K₀` has LM (`LinkFrame.hasLM_gaussBase`), when local monomialization holds in every dimension from `1` to `n ≥ n(A)`. Here `K₀` is finitely generated over `k` with `trdeg_k K₀ = n(A)`, so it has LM at all embeddings (`Charts.hasLMAtAllEmbeddings_of_lmInDim`), and in particular at the identity.
* An isometric embedding `σ` for `ŵ` exists (`LinkFrame.exists_algHom_absVal_eq_functionFieldValuation`), the flows fix `k` since `k` is perfect, and every flow of the chain is integral after scaling, by the chain conditions.

## Main results

* `LinkFrame.isGaussTuple_gaussCoord`: `T` is a Gauss tuple over `K₀` at a torus Gauss point.
* `LinkFrame.hasLM_gaussBase`: `K₀` has LM.
* `LinkFrame.exists_isFlatSolution_torusLink`: at `ŵ` there is an isometric `σ`, and for every finite `Ψ ⊆ K ∖ {0}` the datum at `σ` with the set `σ(Ψ)` has a solution of C♭.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open AlgebraicGeometry NNReal

namespace Singularity

open Charts

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

attribute [local instance] LinkFrame.algebraFunctionField

variable {κ : Type u} [Field κ] [Algebra k κ] (σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ)

/-- **`T` is a Gauss tuple over `K₀` at a torus Gauss point** (Lemma 8.4.4(4)). Let `σ` be isometric for `ŵ = w^T`. A polynomial `P` over `K₀ = σ(K^T)` has coefficients `σ(c_d)` with `c_d ∈ K^T`, so `P(T) = σ(Σ_d c_d t^d)`. The monomials `c_d t^d` have the distinct weights `Σ_i d_i ℓ_i`, since the weights `ℓ_i` of the `t_i` are linearly independent. So the valuation of `ŵ` at the sum is `max_d |c_d|_w |t|_w^d` (`LinkFrame.torusValuation_sum`), and `ŵ` agrees with `w` on `K^T` and at each `t_i`. -/
theorem isGaussTuple_gaussCoord {w : A.Link} (hw : w.IsValuative)
    (hσ : ∀ a, absVal (σ a) = (torusLink w).functionFieldValuation (isValuative_torusLink hw) a) :
    IsGaussTuple (A.gaussBase σ) (A.gaussCoord σ) fun i => absVal (A.gaussCoord σ i) := by
  classical
  intro P
  set e := IntermediateField.equivMap A.invariantSubfield σ
  let c : (Fin A.j →₀ ℕ) → A.X.functionField := fun d => (e.symm (P.coeff d) : A.X.functionField)
  have hc : ∀ d, σ (c d) = (P.coeff d : HahnSeries ℝ κ) := fun d =>
    congrArg Subtype.val (e.apply_symm_apply (P.coeff d))
  have hc0 : ∀ d, c d ∈ A.weight 0 := fun d => (e.symm (P.coeff d)).2
  have hmem : ∀ d : Fin A.j →₀ ℕ, c d * ∏ i, A.torusCoord i ^ d i ∈
      A.weight (∑ i, ((d i : ℤ)) • (A.weightBasis i : Fin A.rank → ℤ)) := fun d => by
    have h := A.mul_mem_weight _ _ _ _ (hc0 d)
      (A.prod_zpow_mem_weight A.torusCoord_mem fun i => (d i : ℤ))
    simp only [zpow_natCast, zero_add] at h
    exact h
  have hinj : Set.InjOn (fun d : Fin A.j →₀ ℕ =>
      ∑ i, ((d i : ℤ)) • (A.weightBasis i : Fin A.rank → ℤ)) P.support := by
    intro d _ d' _ h
    have h0 := Fintype.linearIndependent_iff.1 A.linearIndependent_weightBasis
      (fun i => (d i : ℤ) - d' i) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 h)
    ext i
    have := h0 i
    omega
  have hval : ∀ f ∈ A.weight 0, absVal (σ f) = w.functionFieldValuation hw f := fun f hf => by
    rw [hσ, torusValuation_of_mem hw hf]
  have ht : ∀ i, absVal (A.gaussCoord σ i) = w.functionFieldValuation hw (A.torusCoord i) :=
    fun i => by rw [gaussCoord, hσ, torusValuation_of_mem hw (A.torusCoord_mem i)]
  have hP : MvPolynomial.aeval (A.gaussCoord σ) P =
      σ (∑ d ∈ P.support, c d * ∏ i, A.torusCoord i ^ d i) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod, hc]
    simp only [map_pow, gaussCoord]
    rfl
  rw [hP, hσ, torusValuation_sum hw hinj fun d _ => hmem d]
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, ← hc, hval _ (hc0 d), Finsupp.prod_fintype _ _ fun i => pow_zero _]
  simp only [map_pow, ht]

/-- **`K₀` has LM.** If local monomialization holds in every dimension from `1` to `n` and `n(A) ≤ n`, then `K₀ = σ(K^T)` has LM: it is finitely generated over `k` (`LinkFrame.fg_gaussBase`) with `trdeg_k K₀ = trdeg_k K^T = n(A)`, so it has LM at all embeddings, and at the identity in particular. -/
theorem hasLM_gaussBase [PerfectField k] {n : ℕ}
    (hLM : ∀ m, 1 ≤ m → m ≤ n → Monomialization.LMInDim k κ m) (hn : A.n ≤ n) :
    HasLM (A.gaussBase σ) := by
  refine (hasLMAtAllEmbeddings_of_lmInDim hLM (A.fg_gaussBase σ) ?_).hasLM
  rw [gaussBase, ← (IntermediateField.equivMap A.invariantSubfield σ).trdeg_eq]
  exact (A.trdeg_invariantField : Algebra.trdeg k A.invariantSubfield = A.n) ▸ Nat.cast_le.2 hn

open Classical in
/-- **The C♭ chart at a torus Gauss point.** Let `k` be perfect of characteristic `p`, let `A` have the chain conditions, and let local monomialization hold in every dimension from `1` to `n ≥ n(A)`. For a valuative point `w` of the link there is a `k`-embedding `σ : K → Ω` isometric for `ŵ = w^T`, and for every finite set `Ψ` of non-zero elements of `K` the datum at `σ` and the centre of `ŵ` with the set `σ(Ψ)` has a solution of C♭: a monomial chart of a Gauss extension `σ(K)(u)` with monomial denominators over the model, in which every `σ(ψ)` is adapted, with the flows stable and the moved chain flows integral after rescaling by the `u_b`. -/
theorem exists_isFlatSolution_torusLink {p n : ℕ} [Fact p.Prime] [CharP k p] [PerfectField k]
    [IsAlgClosed κ] (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h₁ : Cardinal.mk k < Algebra.trdeg k κ)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hA : A.ChainConditions)
    (hLM : ∀ m, 1 ≤ m → m ≤ n → Monomialization.LMInDim k κ m) (hn : A.n ≤ n)
    (w : A.Link) (hw : w.IsValuative) :
    ∃ σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ,
      (∀ a, absVal (σ a) = (torusLink w).functionFieldValuation (isValuative_torusLink hw) a) ∧
        ∀ Ψ : Finset A.X.functionField, 0 ∉ Ψ →
          ∃ S : (A.gaussDatum σ (A.flowsFixBase_of_perfectField p) (torusLink w).centre G
            (Ψ.image σ)).Solution, S.IsFlatSolution G := by
  obtain ⟨σ, hσ⟩ := A.exists_algHom_absVal_eq_functionFieldValuation p h₀.le (torusLink w)
    (isValuative_torusLink hw)
  refine ⟨σ, hσ, fun Ψ hΨ => ?_⟩
  have hc : ∀ i, 0 < absVal (A.gaussCoord σ i) := fun i =>
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero σ).2 (A.torusCoord_ne_zero i)))
  refine A.exists_isFlatSolution_gaussDatum σ h₀ h₁ hGiso hG hG1 _ (torusLink w)
    (isValuative_torusLink hw) hσ (fun l => (hA.integral l).imp fun _ h => h.chainAt _)
    (A.hasLM_gaussBase σ hLM hn) hc (A.isGaussTuple_gaussCoord σ hw hσ) fun ψ hψ => ?_
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
  exact ⟨⟨f, rfl⟩, (map_ne_zero σ).2 fun h => hΨ (h ▸ hf)⟩

end LinkFrame

end Singularity
