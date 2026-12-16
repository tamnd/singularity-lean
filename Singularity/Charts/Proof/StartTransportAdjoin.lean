/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StartTransport
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.Ascent

/-!
# The transported realization on a Gauss extension

Item S0b of block B1 of route R1 of Statement C, step 1, item 4. Let `F` be a formal flow of `L` that is a coordinate translation of a regular local chart of `L` and is not tight at its radius `r(F)`, let `σ : L → Ω` be an isometric ring map and `|b| ≤ r(F)`. The realization of `F` at `b` read through `σ` extends to a ring map `Q^σ_b : L → Ω` with the leading terms of `σ` (`Charts/Proof/StartTransport.lean`).

Let `w` be a Gauss tuple of positive radii `c` over `L` and `P` an isometric embedding of `L(w)` that is `σ` on `L`. Then `P(w)` is Gauss of radii `c` over `σ(L)`, and it stays Gauss over `Q^σ_b(L)`: for a non-zero polynomial `R` over `L`, `|R^{Q^σ_b}(P(w)) - R^σ(P(w))| < ‖R‖_c = |R^σ(P(w))|`. So there is an isometric embedding `τ` of `L(w)` that is `Q^σ_b` on `L` and `P` on `w`, and writing `x = R(w) / S(w)` shows that `τ` has the leading terms of `P`.

## Main statements

* `Charts.map_eval₂_adjoinTuple`: a ring map of `L(w)` sends the value of `R` at `w` to the value of `R` at the image of `w`, with coefficients mapped through its restriction to `L`.
* `Charts.FormalFlow.exists_realizeAdjoinVia`: the embedding `τ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} {w : ι → HahnSeries ℝ κ}

/-- The value in `L(w)` of a polynomial `R` over `L` at `w` is `R(w)`. -/
theorem coe_eval₂_adjoinTuple (R : MvPolynomial ι L) :
    ((MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R : adjoinTuple L w) :
        HahnSeries ℝ κ) = MvPolynomial.aeval w R := by
  change (adjoinTuple L w).val.toRingHom (MvPolynomial.eval₂ _ _ R) = _
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

/-- A ring map `τ` of `L(w)` sends the value of a polynomial `R` over `L` at `w` to the value of `R`
at `τ(w)`, with coefficients mapped through the restriction of `τ` to `L`. -/
theorem map_eval₂_adjoinTuple (τ : adjoinTuple L w →+* HahnSeries ℝ κ) (R : MvPolynomial ι L) :
    τ (MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R) =
        MvPolynomial.eval₂ (τ.comp (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom)
          (fun i => τ ⟨w i, mem_adjoinTuple L w i⟩) R :=
  MvPolynomial.eval₂_comp_left _ _ _ R

namespace FormalFlow

variable {F : FormalFlow L} {σ : L →+* HahnSeries ℝ κ} {C : Chart k κ} {l : C.Idx}
  (hC : IsRegularLocalChart L C) (h : IsCoordinateTranslation L C l F.toAlgHom)
  (hσ : ∀ x : L, absVal (σ x) = absVal (x : HahnSeries ℝ κ))
  (ht : ¬ IsTightAt L F.toAlgHom F.radius) {b : HahnSeries ℝ κ} (hb : absVal b ≤ F.radius)

/-- **Item 4.** Let `F` be not tight at its radius, `|b| ≤ r(F)`, `w` a Gauss tuple of positive
radii over `L` and `P` an isometric embedding of `L(w)` that is `σ` on `L`. Then some isometric
embedding `τ` of `L(w)` is the transported realization `Q^σ_b` on `L`, is `P` on `w`, and has the
leading terms of `P`. -/
theorem exists_realizeAdjoinVia {c : ι → ℝ≥0} (hw : IsGaussTuple L w c) (hc : ∀ i, 0 < c i)
    (P : adjoinTuple L w →+* HahnSeries ℝ κ) (hP : IsIsometricEmbedding P)
    (hPσ : ∀ f : L, P ⟨f, le_adjoinTuple L w f.2⟩ = σ f) :
    ∃ τ : adjoinTuple L w →+* HahnSeries ℝ κ, IsIsometricEmbedding τ ∧
      (∀ f : L, τ ⟨f, le_adjoinTuple L w f.2⟩ = realizeFieldVia hC h hσ ht hb f) ∧
      (∀ i, τ ⟨w i, mem_adjoinTuple L w i⟩ = P ⟨w i, mem_adjoinTuple L w i⟩) ∧
      HasSameLeadingTerms (adjoinTuple L w) P τ := by
  set ρ := realizeFieldVia hC h hσ ht hb
  set a' : ι → HahnSeries ℝ κ := fun i => P ⟨w i, mem_adjoinTuple L w i⟩
  have hPι : P.comp (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom = σ :=
    RingHom.ext hPσ
  have hPR : ∀ R : MvPolynomial ι L, P (MvPolynomial.eval₂
      (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R) =
        MvPolynomial.eval₂ σ a' R := fun R => by
    rw [map_eval₂_adjoinTuple, hPι]
  have hRw : ∀ R : MvPolynomial ι L, absVal (MvPolynomial.eval₂ σ a' R) = gaussNorm R c :=
    fun R => by rw [← hPR, hP, coe_eval₂_adjoinTuple]; exact hw R
  have hv : ∀ i, absVal (a' i) = c i := fun i => (hP _).trans (hw.absVal_eq i)
  have hdiff : ∀ R : MvPolynomial ι L, R ≠ 0 →
      absVal (MvPolynomial.eval₂ ρ a' R - MvPolynomial.eval₂ σ a' R) < gaussNorm R c :=
    fun R hR => absVal_eval₂_sub_eval₂_lt ρ σ (fun x hx =>
      (hasSameLeadingTerms_realizeFieldVia hC h hσ ht hb x hx).trans_eq (hσ x)) hv hc hR
  have hρR : ∀ R : MvPolynomial ι L, absVal (MvPolynomial.eval₂ ρ a' R) = gaussNorm R c := by
    intro R
    rcases eq_or_ne R 0 with rfl | hR
    · simp [gaussNorm]
    · rw [← hRw R]
      exact Valuation.map_eq_of_sub_lt _ ((hdiff R hR).trans_eq (hRw R).symm)
  obtain ⟨τ, hτ, hτL, hτw⟩ := exists_isIsometricEmbedding_adjoinTuple (σ := ρ) (a' := a') hw hc hρR
  refine ⟨τ, hτ, hτL, hτw, fun x hx0 => ?_⟩
  have hτR : ∀ R : MvPolynomial ι L, τ (MvPolynomial.eval₂
      (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R) =
        MvPolynomial.eval₂ ρ a' R := fun R => by
    rw [map_eval₂_adjoinTuple]
    congr 1
    · exact RingHom.ext hτL
    · exact funext hτw
  have key : ∀ R : MvPolynomial ι L, MvPolynomial.aeval w R ≠ 0 →
      absVal (τ (MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
        (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R) -
        P (MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
        (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R)) <
      absVal (P (MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
        (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R)) := fun R hR => by
    have hR0 : R ≠ 0 := fun h0 => hR (by rw [h0, map_zero])
    rw [hτR, hPR, hRw]
    exact hdiff R hR0
  obtain ⟨R, S, hS, hx⟩ := exists_eq_div_of_mem_adjoinTuple x.2
  have hR : MvPolynomial.aeval w R ≠ 0 := fun h0 => hx0 (Subtype.ext (by simp [hx, h0]))
  have hxRS : x = MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) R /
      MvPolynomial.eval₂ (IntermediateField.inclusion (le_adjoinTuple L w)).toRingHom
      (fun i => (⟨w i, mem_adjoinTuple L w i⟩ : adjoinTuple L w)) S :=
    Subtype.ext (by
      rw [IntermediateField.coe_div, coe_eval₂_adjoinTuple, coe_eval₂_adjoinTuple, hx])
  rw [hxRS, map_div₀, map_div₀]
  exact absVal_div_sub_lt (key R hR) (key S hS)

end FormalFlow

end Singularity.Charts
