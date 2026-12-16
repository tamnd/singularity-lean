/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.LogJacobian
import Singularity.Charts.Proof.Bridges
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# A uniform bound on the logarithmic Jacobians of a regular local chart

Step 3 of the proof that the translations of a datum of Statement C have positive radius (Volume 10, Section 21.3, Question 21.3.1; part 1 of plan item SC-pos of #1435). Let `L` be a full subfield with local monomialization and `σ` a regular local chart of `L`. There is `ε ∈ (0, 1]` such that every finite set `Φ` of non-zero elements of `L` consists of adapted monomials of some monomial chart `C'` of `L` that dominates `σ` and has `ε ≤ |logJac(σ, C')|`. This is the hypothesis on `ε` that the lifting of near points through a regular local chart (plan item SC-lift, part (c)) takes.

**The proof.** Fullness gives a monomial chart `C₀` and `ε₀ > 0` with `ε₀ ≤ |logJac(C₀, C')|` for every monomial chart `C'` that dominates `C₀`. Let `M₁` be the logarithmic Jacobian matrix of `σ` with respect to `C₀`. Logarithmic Jacobian matrices compose (`Charts.IsLogJacobianMatrix.trans`), so `logJac(σ, C') = det M₁ · logJac(C₀, C')` for every `C'` that dominates `C₀`. Composing with the matrix of `C₀` with respect to `σ` gives the identity, so `η = |det M₁| > 0`, and `ε = min(1, η ε₀)` works once `C'` dominates both `σ` and `C₀` and has `Φ` among its adapted monomials.

**One chart dominating two.** Local monomialization applied to the affine model `A = A_σ ⊔ A₀` gives a monomial chart `C'` with monomial denominators over `A`. This alone does not give monomial denominators over `A_σ`, since `A ⊄ A_σ`. So write each generator `g` of `A₀` with `q_g g ∈ A_σ` for some non-zero `q_g ∈ A_σ`, and put the `q_g` among the adapted monomials. With `Q = ∏ q_g`, every `x ∈ A` has `Q^N x ∈ A_σ` for some `N`, so a monomial denominator `b ∈ A` of `f` gives the monomial denominator `Q^N b ∈ A_σ` of `f` (`Charts.HasMonomialDenominators.of_adjoin_union`). The same holds with the roles of `σ` and `C₀` exchanged.

## Main results

* `Charts.IsLogJacobianMatrix.trans`: logarithmic Jacobian matrices compose.
* `Charts.IsLogJacobianMatrix.det_ne_zero`: the logarithmic Jacobian between two regular local charts is non-zero.
* `Charts.HasLM.exists_dominates_dominates`: a monomial chart that dominates two given regular local charts and has a given finite set among its adapted monomials.
* `Charts.IsRegularLocalChart.exists_logJac_bound`: the uniform bound `ε` for a regular local chart of a full field with local monomialization.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization Monomialization.IsRegularLocalChart

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

section LogJacobian

/-- **Logarithmic Jacobian matrices compose** (Definition 20.1.6(b)). If `M₁` expresses the logarithmic differentials of `C` in those of `C₁` and `M₂` those of `C₁` in those of `C₂`, then `M₁ M₂` (after reindexing `M₂` along the bijection `e₁`) expresses those of `C` in those of `C₂`. -/
theorem IsLogJacobianMatrix.trans {C C₁ C₂ : Chart k κ} {e₁ : C.Idx ≃ C₁.Idx}
    {e₂ : C₁.Idx ≃ C₂.Idx} {M₁ : Matrix C.Idx C.Idx L} {M₂ : Matrix C₁.Idx C₁.Idx L}
    (h₁ : IsLogJacobianMatrix L C C₁ e₁ M₁) (h₂ : IsLogJacobianMatrix L C₁ C₂ e₂ M₂) :
    IsLogJacobianMatrix L C C₂ (e₁.trans e₂) (M₁ * M₂.submatrix e₁ e₁) := by
  intro l
  rw [h₁ l]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_smul, Equiv.trans_apply,
    mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h₂ (e₁ j), Finset.smul_sum]
  exact (Equiv.sum_comp e₁ fun m => M₁ l j • M₂ (e₁ j) m •
    ((ofAmbient L (C₂.normalizer (e₂ m)))⁻¹ •
      KaehlerDifferential.D k L (ofAmbient L (C₂.coord (e₂ m))))).symm

/-- Two regular local charts of `L` have the same number of coordinates, `trdeg_k L`. -/
theorem IsRegularLocalChart.nonempty_idx_equiv {C C' : Chart k κ} (hC : IsRegularLocalChart L C)
    (hC' : IsRegularLocalChart L C') : Nonempty (C.Idx ≃ C'.Idx) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  have h : C.r + C.c + C.s = C'.r + C'.c + C'.s := by
    exact_mod_cast hC.card_eq_trdeg.trans hC'.card_eq_trdeg.symm
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- The logarithmic Jacobian between two regular local charts is non-zero: composing with the matrix of `C'` with respect to `C` gives the identity matrix, by uniqueness of the logarithmic Jacobian matrix. -/
theorem IsLogJacobianMatrix.det_ne_zero {C C' : Chart k κ} (hC : IsRegularLocalChart L C)
    {e : C.Idx ≃ C'.Idx} {M : Matrix C.Idx C.Idx L} (h : IsLogJacobianMatrix L C C' e M) :
    M.det ≠ 0 := by
  classical
  have hc := h.trans (isLogJacobianMatrix_logDual (C := C') hC e.symm)
  rw [Equiv.self_trans_symm] at hc
  have h1 := (hc.eq_logDual hC).trans ((isLogJacobianMatrix_refl L C).eq_logDual hC).symm
  intro h0
  have := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end LogJacobian

section Dominates

/-- If `Q ∈ A₁` and `Q g ∈ A₁` for every `g ∈ s`, then every element `x` of the algebra generated by `A₁` and `s` has `Q^N x ∈ A₁` for some `N`. -/
theorem exists_pow_mul_mem_of_mem_adjoin_union {A₁ : Subalgebra k (HahnSeries ℝ κ)}
    {s : Set (HahnSeries ℝ κ)} {Q : HahnSeries ℝ κ} (hQ : Q ∈ A₁) (hs : ∀ g ∈ s, Q * g ∈ A₁)
    {x : HahnSeries ℝ κ} (hx : x ∈ Algebra.adjoin k ((A₁ : Set (HahnSeries ℝ κ)) ∪ s)) :
    ∃ N : ℕ, Q ^ N * x ∈ A₁ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rwa [pow_zero, one_mul]⟩
    · exact ⟨1, by rw [pow_one]; exact hs x hx⟩
  | algebraMap c => exact ⟨0, by rw [pow_zero, one_mul]; exact A₁.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have : Q ^ (N + M) * (x + y) = Q ^ M * (Q ^ N * x) + Q ^ N * (Q ^ M * y) := by ring
    rw [this]
    exact add_mem (mul_mem (pow_mem hQ M) hN) (mul_mem (pow_mem hQ N) hM)
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have : Q ^ (N + M) * (x * y) = (Q ^ N * x) * (Q ^ M * y) := by ring
    rw [this]
    exact mul_mem hN hM

/-- **Monomial denominators over a smaller ring.** Let `C'` have monomial denominators over the algebra generated by `A₁` and `s`, and let `Q ∈ A₁` be a monomial of `C'` with `Q g ∈ A₁` for every `g ∈ s`. Then `C'` has monomial denominators over `A₁`: a monomial denominator `b` of `f` gives the monomial denominator `Q^N b ∈ A₁`. -/
theorem HasMonomialDenominators.of_adjoin_union {C' : Chart k κ} (hz : ∀ i, C'.z i ≠ 0)
    {A₁ : Subalgebra k (HahnSeries ℝ κ)} {s : Set (HahnSeries ℝ κ)} {Q : HahnSeries ℝ κ}
    (hQ : Q ∈ A₁) (hQm : IsMonomial C' Q) (hs : ∀ g ∈ s, Q * g ∈ A₁)
    (h : HasMonomialDenominators C'
      (Algebra.adjoin k ((A₁ : Set (HahnSeries ℝ κ)) ∪ s) : Set (HahnSeries ℝ κ))) :
    HasMonomialDenominators C' (A₁ : Set (HahnSeries ℝ κ)) := by
  refine ⟨fun x hx => h.1 (Algebra.subset_adjoin (Or.inl hx)), fun f hf => ?_⟩
  obtain ⟨b, hb, hbm, hfb⟩ := h.2 f hf
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_adjoin_union hQ hs hb
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_mem_adjoin_union hQ hs hfb
  refine ⟨Q ^ (N + M) * b, ?_, isMonomial_mul hz (isMonomial_pow hz hQm _) hbm, ?_⟩
  · have : Q ^ (N + M) * b = Q ^ M * (Q ^ N * b) := by ring
    rw [this]
    exact mul_mem (pow_mem hQ M) hN
  · have : f * (Q ^ (N + M) * b) = Q ^ N * (Q ^ M * (f * b)) := by ring
    rw [this]
    exact mul_mem (pow_mem hQ N) hM

/-- Monomial denominators over the model of a chart give monomial denominators over its ring: the model lies in the local ring `R'`, its elements of absolute value `1` are units of `R'`, and the model lies in its own local ring. -/
theorem HasMonomialDenominators.ring {C C' : Chart k κ}
    (h : HasMonomialDenominators C' (C.model : Set (HahnSeries ℝ κ))) :
    HasMonomialDenominators C' (C.ring : Set (HahnSeries ℝ κ)) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨a, ha, s, hs, hs1, rfl⟩ := mem_localRing.1 hf
    rw [div_eq_mul_inv]
    exact mul_mem (h.1 ha) (inv_mem_localRing (A := C'.model) (h.1 hs) hs1)
  · obtain ⟨b, hb, hbm, hfb⟩ := h.2 f hf
    exact ⟨b, mem_localRing_of_mem hb, hbm, mem_localRing_of_mem hfb⟩

/-- Each element of `L` is `q⁻¹` times an element of an affine model `A` of `L`, with `q ∈ A` non-zero. -/
theorem IsAffineModelIn.exists_mul_mem {A : Subalgebra k (HahnSeries ℝ κ)}
    (hA : IsAffineModelIn L A) {g : HahnSeries ℝ κ} (hg : g ∈ L) :
    ∃ q, q ∈ A ∧ q ≠ 0 ∧ q * g ∈ A := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.2.1 g hg
  exact ⟨b, hb, hb0, by rwa [mul_div_cancel₀ _ hb0]⟩

/-- For affine models `A₁` and `A₂` of `L` and a finite generating set `t` of `A₂`, the product `Q` of non-zero elements `q_g ∈ A₁` with `q_g g ∈ A₁` satisfies `Q g ∈ A₁` for every `g ∈ t`. -/
theorem prod_mul_mem_of_mem {A₁ : Subalgebra k (HahnSeries ℝ κ)} {t : Finset (HahnSeries ℝ κ)}
    {q : HahnSeries ℝ κ → HahnSeries ℝ κ} (hq : ∀ g ∈ t, q g ∈ A₁ ∧ q g ≠ 0 ∧ q g * g ∈ A₁)
    {g : HahnSeries ℝ κ} (hg : g ∈ t) : (∏ g ∈ t, q g) * g ∈ A₁ := by
  classical
  rw [← Finset.prod_erase_mul t q hg, mul_assoc]
  exact mul_mem (prod_mem fun x hx => (hq x (Finset.mem_of_mem_erase hx)).1) (hq g hg).2.2

variable (L) in
/-- The algebra generated by two affine models of `L` is an affine model of `L`. -/
theorem isAffineModelIn_sup {A₁ A₂ : Subalgebra k (HahnSeries ℝ κ)} (h₁ : IsAffineModelIn L A₁)
    (h₂ : IsAffineModelIn L A₂) : IsAffineModelIn L (A₁ ⊔ A₂) := by
  refine ⟨h₁.1.sup h₂.1, ?_, fun f hf => ?_, fun a ha => ?_⟩
  · have : A₁ ⊔ A₂ ≤ L.toSubalgebra := sup_le (fun x hx => h₁.2.1 hx) fun x hx => h₂.2.1 hx
    exact fun x hx => this hx
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h₁.2.2.1 f hf
    exact ⟨a, le_sup_left (a := A₁) ha, b, le_sup_left (a := A₁) hb, hb0, rfl⟩
  · have hsup : A₁ ⊔ A₂ = Algebra.adjoin k ((A₁ : Set (HahnSeries ℝ κ)) ∪ A₂) := by
      rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
    rw [hsup] at ha
    exact absVal_le_one_of_mem_adjoin (fun x hx => hx.elim (h₁.2.2.2 x) (h₂.2.2.2 x)) ha

/-- The algebra `A₁ ⊔ A₂` is generated by `A₁` and a generating set of `A₂`. -/
theorem sup_eq_adjoin_union {A₁ A₂ : Subalgebra k (HahnSeries ℝ κ)} {t : Set (HahnSeries ℝ κ)}
    (ht : Algebra.adjoin k t = A₂) :
    A₁ ⊔ A₂ = Algebra.adjoin k ((A₁ : Set (HahnSeries ℝ κ)) ∪ t) := by
  rw [Algebra.adjoin_union, Algebra.adjoin_eq, ht]

/-- If `C'` has monomial denominators over `A₁ ⊔ A₂`, where `A₂` is generated by a finite set `t`, and the elements `q_g` with `q_g g ∈ A₁` are monomials of `C'`, then `C'` has monomial denominators over `A₁`. -/
theorem HasMonomialDenominators.of_sup {C' : Chart k κ} (hz : ∀ i, C'.z i ≠ 0)
    {A₁ A₂ : Subalgebra k (HahnSeries ℝ κ)} {t : Finset (HahnSeries ℝ κ)}
    (ht : Algebra.adjoin k (t : Set (HahnSeries ℝ κ)) = A₂) {q : HahnSeries ℝ κ → HahnSeries ℝ κ}
    (hq : ∀ g ∈ t, q g ∈ A₁ ∧ q g ≠ 0 ∧ q g * g ∈ A₁) (hqm : ∀ g ∈ t, IsMonomial C' (q g))
    (h : HasMonomialDenominators C' ((A₁ ⊔ A₂ : Subalgebra k (HahnSeries ℝ κ)) :
      Set (HahnSeries ℝ κ))) :
    HasMonomialDenominators C' (A₁ : Set (HahnSeries ℝ κ)) := by
  rw [sup_eq_adjoin_union ht] at h
  exact h.of_adjoin_union hz (prod_mem fun g hg => (hq g hg).1) (isMonomial_prod hz t hqm)
    fun g hg => prod_mul_mem_of_mem hq hg

/-- **One monomial chart dominating two regular local charts.** If `L` has local monomialization, `σ` and `τ` are regular local charts of `L` and `Φ` is a finite set of non-zero elements of `L`, then some monomial chart of `L` dominates both `σ` and `τ` and has every `φ ∈ Φ` as an adapted monomial. Apply local monomialization to the affine model `A_σ ⊔ A_τ`, with the coordinates `z` of both charts and the denominators that bring the generators of each model into the other model among the adapted monomials. -/
theorem HasLM.exists_dominates_dominates (hLM : HasLM L) {σ τ : Chart k κ}
    (hσ : IsRegularLocalChart L σ) (hτ : IsRegularLocalChart L τ) (Φ : Finset (HahnSeries ℝ κ))
    (hΦ : ∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) :
    ∃ C' : Chart k κ, IsMonomialChart L C' ∧ C'.Dominates σ ∧ C'.Dominates τ ∧
      ∀ φ ∈ Φ, IsAdapted C' φ := by
  classical
  obtain ⟨tσ, htσ⟩ := hσ.model.1
  obtain ⟨tτ, htτ⟩ := hτ.model.1
  have hgen : ∀ (A B : Subalgebra k (HahnSeries ℝ κ)), IsAffineModelIn L A → IsAffineModelIn L B →
      ∀ t : Finset (HahnSeries ℝ κ), Algebra.adjoin k (t : Set (HahnSeries ℝ κ)) = B →
        ∀ g ∈ t, ∃ q, q ∈ A ∧ q ≠ 0 ∧ q * g ∈ A := fun A B hA hB t ht g hg =>
    hA.exists_mul_mem (hB.2.1 (by rw [← ht]; exact Algebra.subset_adjoin hg))
  choose! qτ hqτ using hgen σ.model τ.model hσ.model hτ.model tτ htτ
  choose! qσ hqσ using hgen τ.model σ.model hτ.model hσ.model tσ htσ
  let Ψ : Finset (HahnSeries ℝ κ) := Φ ∪ tτ.image qτ ∪ tσ.image qσ ∪
    Finset.univ.image σ.z ∪ Finset.univ.image τ.z
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ L ∧ ψ ≠ 0 := by
    intro ψ hψ
    simp only [Ψ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hψ
    rcases hψ with (((hψ | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hΦ ψ hψ
    · exact ⟨hσ.model.2.1 (hqτ g hg).1, (hqτ g hg).2.1⟩
    · exact ⟨hτ.model.2.1 (hqσ g hg).1, (hqσ g hg).2.1⟩
    · exact ⟨hσ.model.localRing_subset (hσ.z_mem i), hσ.z_ne_zero i⟩
    · exact ⟨hτ.model.localRing_subset (hτ.z_mem i), hτ.z_ne_zero i⟩
  obtain ⟨C', hC', hden, had⟩ := hLM _ (isAffineModelIn_sup L hσ.model hτ.model) Ψ hΨ
  have hz := hC'.z_ne_zero
  have hdσ : HasMonomialDenominators C' (σ.model : Set (HahnSeries ℝ κ)) :=
    hden.of_sup hz htτ hqτ fun g hg => (had _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem qτ hg)))))).1
  have hdτ : HasMonomialDenominators C' (τ.model : Set (HahnSeries ℝ κ)) := by
    rw [sup_comm] at hden
    exact hden.of_sup hz htσ hqσ fun g hg => (had _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem qσ hg))))).1
  exact ⟨C', hC', ⟨hdσ.ring, fun i => (had _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem σ.z (Finset.mem_univ i))))).1⟩,
    ⟨hdτ.ring, fun i => (had _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem τ.z (Finset.mem_univ i)))).1⟩,
    fun φ hφ => had φ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ hφ))))⟩

end Dominates

/-- **A uniform bound on the logarithmic Jacobians of a regular local chart** (Step 3 of the proof of positive radii, Volume 10, Section 21.3). Let `L` be full with local monomialization, and `σ` a regular local chart of `L`. There is `ε ∈ (0, 1]` such that for every finite set `Φ` of non-zero elements of `L` some monomial chart `C'` of `L` dominates `σ`, has every `φ ∈ Φ` as an adapted monomial, and has `ε ≤ |logJac(σ, C')|`. With `C₀` and `ε₀` from fullness, take `ε = min(1, |logJac(σ, C₀)| ε₀)`, since `logJac(σ, C') = logJac(σ, C₀) logJac(C₀, C')` when `C'` dominates `C₀`. -/
theorem IsRegularLocalChart.exists_logJac_bound (hLM : HasLM L) (hfull : IsFull L)
    {σ : Chart k κ} (hσ : IsRegularLocalChart L σ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ 1 ∧ ∀ Φ : Finset (HahnSeries ℝ κ), (∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) →
      ∃ C' : Chart k κ, IsMonomialChart L C' ∧ C'.Dominates σ ∧ (∀ φ ∈ Φ, IsAdapted C' φ) ∧
        ∀ (e : σ.Idx ≃ C'.Idx) (M : Matrix σ.Idx σ.Idx L), IsLogJacobianMatrix L σ C' e M →
          ε ≤ absVal ((M.det : L) : HahnSeries ℝ κ) := by
  classical
  obtain ⟨C₀, hC₀, ε₀, hε₀, hfull⟩ := hfull
  obtain ⟨e₁⟩ := hσ.nonempty_idx_equiv hC₀.toIsRegularLocalChart
  have hM₁ := isLogJacobianMatrix_logDual (C := σ) hC₀.toIsRegularLocalChart e₁
  set M₁ := Matrix.of fun l m => (ofAmbient L (σ.normalizer l))⁻¹ *
    logDual hC₀.toIsRegularLocalChart (e₁ m) (ofAmbient L (σ.coord l)) with hM₁def
  set η := absVal ((M₁.det : L) : HahnSeries ℝ κ) with hηdef
  have hη : 0 < η := by
    refine pos_iff_ne_zero.2 fun h0 => hM₁.det_ne_zero hσ ?_
    rw [hηdef, Valuation.zero_iff] at h0
    exact_mod_cast h0
  refine ⟨min 1 (η * ε₀), lt_min one_pos (mul_pos hη hε₀), min_le_left _ _, fun Φ hΦ => ?_⟩
  obtain ⟨C', hC', hdσ, hd₀, had⟩ :=
    hLM.exists_dominates_dominates hσ hC₀.toIsRegularLocalChart Φ hΦ
  refine ⟨C', hC', hdσ, had, fun e M hM => ?_⟩
  have hM₀ := isLogJacobianMatrix_logDual (C := C₀) hC'.toIsRegularLocalChart (e₁.symm.trans e)
  have hcomp := hM₁.trans hM₀
  rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] at hcomp
  have heq := (hM.eq_logDual hC'.toIsRegularLocalChart).trans
    (hcomp.eq_logDual hC'.toIsRegularLocalChart).symm
  rw [heq, Matrix.det_mul, Matrix.det_submatrix_equiv_self, MulMemClass.coe_mul, map_mul]
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (hfull C' hC' hd₀ (e₁.symm.trans e) _ hM₀) zero_le)

end Singularity.Charts
