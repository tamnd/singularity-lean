/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.NearLift
import Singularity.Charts.Proof.NearLiftNewton
import Singularity.Charts.Tower.LogJacInf
import Singularity.Charts.Tower.LogJacTransfer

/-!
# Lifting a point near an isometric embedding to a dominating chart

Let `C` be a regular local chart of a subfield `L` of `Ω = HahnSeries ℝ κ` with local
monomialization, `C'` a monomial chart of `L` that dominates `C`, with logarithmic Jacobian matrix
`M`, and `P : L → Ω` an isometric embedding over `k`. A point `π` of the ring of `C` that is near
`P`, with `|π ξ_l - P ξ_l| ≤ δ |n_l|` on the coordinates and `δ` below both `|det M|^2` and
`logJacInf(L, C')^2 |det M|`, extends to a point `π'` of the ring of `C'` with
`|π' f - P f| logJacInf(L, C') |det M| ≤ δ |f|`. This is item BL of block B1 of route R1 of
Statement C.

## Main results

* `Charts.transferRingHom`: the `k`-algebra map between subalgebras of `Ω` induced by an isomorphism
  `σ : L → L'` of subfields.
* `Charts.exists_lift_of_dominates_mul_logJacInf`: the case `P = L.val`.
* `Charts.exists_lift_of_dominates_of_isometric`: item BL.

## The proof

For `P = L.val`, lift `π` to the ring of `C'` with a bound `η` with `η |det M| ≤ δ` and `η < 1`
(`IsRegularLocalChart.exists_lift_of_dominates`). With `ε = logJacInf(L, C')`, which is at most `1`,
the hypothesis on `δ` gives `η < ε^2`, and local monomialization gives monomial charts that dominate
`C'`, are adapted to any finite set, and have `|det| ≥ ε`; so the lifted point extends to `L` with
`|π' f - f| ε ≤ η |f|` (`exists_lift_of_near`), and multiplying by `|det M|` gives the bound. For a
general `P`, move the charts, the matrix and `π` to the image `P(L)` by the isometric isomorphism
`σ : L → P(L)`, which keeps local monomialization, domination, logarithmic Jacobian matrices,
`|det M|` and the chart constant, apply the first case there, and move the lift back.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L L' : IntermediateField k (HahnSeries ℝ κ)}

/-- The `k`-algebra map `A → B`, `f ↦ σ f`, for subalgebras `A ⊆ L` and `B` of `Ω` with
`σ(A) ⊆ B`. -/
noncomputable def transferRingHom (σ : L ≃ₐ[k] L') {A B : Subalgebra k Ω} (hA : (A : Set Ω) ⊆ L)
    (hB : ∀ f ∈ A, transferFun σ f ∈ B) : A →ₐ[k] B where
  toFun f := ⟨transferFun σ f, hB f f.2⟩
  map_one' := Subtype.ext (by simpa using transferFun_algebraMap σ 1)
  map_mul' f g := Subtype.ext (transferFun_mul σ (hA f.2) (hA g.2))
  map_zero' := Subtype.ext (by simpa using transferFun_algebraMap σ 0)
  map_add' f g := Subtype.ext (transferFun_add σ (hA f.2) (hA g.2))
  commutes' c := Subtype.ext (transferFun_algebraMap σ c)

variable {C C' : Chart k κ}

/-- Item BL for `P = L.val`: a point `π` of the ring of `C` near the inclusion extends to the ring
of a dominating monomial chart `C'`, with `|π' f - f| logJacInf(L, C') |det M| ≤ δ |f|`. -/
theorem exists_lift_of_dominates_mul_logJacInf (hLM : HasLM L) (hC : IsRegularLocalChart L C)
    (hC' : IsMonomialChart L C') (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx}
    {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C C' e M) {δ : ℝ≥0}
    (hδ : δ < absVal ((M.det : L) : Ω) ^ 2)
    (hδε : δ < Bridge.logJacInf L C' ^ 2 * absVal ((M.det : L) : Ω)) (π : C.ring →ₐ[k] Ω)
    (hπ : ∀ f : C.ring, absVal (π f - (f : Ω)) < 1)
    (hπξ : ∀ l (h : C.coord l ∈ C.ring),
      absVal (π ⟨C.coord l, h⟩ - C.coord l) ≤ δ * absVal (C.normalizer l)) :
    ∃ π' : C'.ring →ₐ[k] Ω, (∀ f (h : f ∈ C.ring), π' ⟨f, hd.1.1 h⟩ = π ⟨f, h⟩) ∧
      ∀ f : C'.ring, absVal (π' f - (f : Ω)) * Bridge.logJacInf L C' * absVal ((M.det : L) : Ω) ≤
        δ * absVal (f : Ω) := by
  obtain ⟨π₁, hπ₁, η, hηJ, hη1, hπ₁1, hπ₁ξ⟩ :=
    hC.exists_lift_of_dominates hC'.toIsRegularLocalChart hd hM hδ π hπ hπξ
  refine ⟨π₁, hπ₁, fun f => ?_⟩
  rcases eq_or_ne (Bridge.logJacInf L C') 0 with h0 | h0
  · rw [h0, mul_zero, zero_mul]
    exact zero_le
  have hε1 : Bridge.logJacInf L C' ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) (Bridge.one_mem_logJacInf_set hC')
  have hηε : η < Bridge.logJacInf L C' ^ 2 :=
    lt_of_mul_lt_mul_right (hηJ.trans_lt hδε) zero_le
  have hε : ∀ Φ : Finset Ω, (∀ φ ∈ Φ, φ ∈ L ∧ φ ≠ 0) → ∃ D : Chart k κ,
      IsMonomialChart L D ∧ D.Dominates C' ∧ (∀ φ ∈ Φ, IsAdapted D φ) ∧
      ∀ (e' : C'.Idx ≃ D.Idx) (M' : Matrix C'.Idx C'.Idx L),
        IsLogJacobianMatrix L C' D e' M' → Bridge.logJacInf L C' ≤ absVal ((M'.det : L) : Ω) :=
    fun Φ hΦ => by
      obtain ⟨D, hD, hdD, hΦD⟩ := hC'.exists_dominates_of_hasLM hLM Φ hΦ
      exact ⟨D, hD, hdD, hΦD, fun _ _ hM' => Bridge.logJacInf_le_absVal_det hD hdD hM'⟩
  obtain ⟨Q', hQ', hQ'b⟩ := exists_lift_of_near hC'.toIsRegularLocalChart (pos_iff_ne_zero.2 h0)
    hε1 hε hηε π₁ (fun g => (hπ₁1 g).trans_lt hη1) hπ₁ξ
  have hf : (f : Ω) ∈ L := hC'.model.localRing_subset f.2
  have e1 : π₁ f = Q' ⟨f, hf⟩ := (hQ' f f.2 hf).symm
  calc absVal (π₁ f - (f : Ω)) * Bridge.logJacInf L C' * absVal ((M.det : L) : Ω)
      = absVal (Q' ⟨f, hf⟩ - (f : Ω)) * Bridge.logJacInf L C' * absVal ((M.det : L) : Ω) := by
        rw [e1]
    _ ≤ η * absVal (f : Ω) * absVal ((M.det : L) : Ω) :=
        mul_le_mul_of_nonneg_right (hQ'b ⟨f, hf⟩) zero_le
    _ = η * absVal ((M.det : L) : Ω) * absVal (f : Ω) := by ring
    _ ≤ δ * absVal (f : Ω) := mul_le_mul_of_nonneg_right hηJ zero_le

/-- **Item BL.** Let `C` be a regular local chart of `L`, which has LM, and `C'` a monomial chart of
`L` that dominates `C`, with logarithmic Jacobian matrix `M`. Let `P : L → Ω` be isometric, and `π`
a point of the ring of `C` with `|π f - P f| < 1` and `|π ξ_l - P ξ_l| ≤ δ |n_l|` on the
coordinates, where `δ < |det M|^2` and `δ < logJacInf(L, C')^2 |det M|`. Then `π` extends to a
point `π'` of the ring of `C'` with `|π' f - P f| logJacInf(L, C') |det M| ≤ δ |f|`. -/
theorem exists_lift_of_dominates_of_isometric (hLM : HasLM L) (hC : IsRegularLocalChart L C)
    (hC' : IsMonomialChart L C') (hd : C'.Dominates C) {e : C.Idx ≃ C'.Idx}
    {M : Matrix C.Idx C.Idx L} (hM : IsLogJacobianMatrix L C C' e M) {δ : ℝ≥0}
    (hδ : δ < absVal ((M.det : L) : Ω) ^ 2)
    (hδε : δ < Bridge.logJacInf L C' ^ 2 * absVal ((M.det : L) : Ω))
    (P : L →ₐ[k] Ω) (hP : ∀ f : L, absVal (P f) = absVal (f : Ω)) (π : C.ring →ₐ[k] Ω)
    (hπ : ∀ f (hR : f ∈ C.ring) (hL : f ∈ L), absVal (π ⟨f, hR⟩ - P ⟨f, hL⟩) < 1)
    (hπξ : ∀ l (hR : C.coord l ∈ C.ring) (hL : C.coord l ∈ L),
      absVal (π ⟨_, hR⟩ - P ⟨_, hL⟩) ≤ δ * absVal (C.normalizer l)) :
    ∃ π' : C'.ring →ₐ[k] Ω,
      (∀ f (h : f ∈ C.ring) (h' : f ∈ C'.ring), π' ⟨f, h'⟩ = π ⟨f, h⟩) ∧
      ∀ f (hR : f ∈ C'.ring) (hL : f ∈ L),
        absVal (π' ⟨f, hR⟩ - P ⟨f, hL⟩) * Bridge.logJacInf L C' * absVal ((M.det : L) : Ω) ≤
          δ * absVal f := by
  let σ : L ≃ₐ[k] P.fieldRange := P.equivFieldRange
  have hσ : IsIsometricEquiv σ := fun a =>
    (congrArg absVal (P.equivFieldRange_apply_coe a)).trans (hP a)
  have hP' : ∀ {x : Ω} (hx : x ∈ L), transferFun σ x = P ⟨x, hx⟩ := fun hx =>
    (transferFun_val σ ⟨_, hx⟩).trans (P.equivFieldRange_apply_coe _)
  have hR : (C.ring : Set Ω) ⊆ L := hC.model.localRing_subset
  have hR' : (C'.ring : Set Ω) ⊆ L := hC'.model.localRing_subset
  have hCσ := isRegularLocalChart_transferChart hσ hC
  have hJ : absVal (((M.map σ).det : P.fieldRange) : Ω) = absVal ((M.det : L) : Ω) := by
    have hdet : (M.map σ).det = σ M.det := (RingHom.map_det σ.toRingHom M).symm
    exact (congrArg (fun y : P.fieldRange => absVal (y : Ω)) hdet).trans (hσ M.det)
  have hε := logJacInf_transferChart σ hσ hC'.toIsRegularLocalChart
  -- the coordinates of `σ(C)`
  have hcm : ∀ l, C.coord l ∈ C.ring := by
    rintro (i | j | l)
    exacts [hC.z_mem i, hC.y_mem j, hC.w_mem l]
  have hco : ∀ l, (transferChart σ C).coord l = transferFun σ (C.coord l) := by
    rintro (i | j | l) <;> rfl
  have hno : ∀ l, absVal ((transferChart σ C).normalizer l) = absVal (C.normalizer l) := by
    rintro (i | l)
    exacts [absVal_transferFun hσ (hR (hC.z_mem i)), rfl]
  -- `π` read on the ring of `σ(C)`
  have hback : ∀ g ∈ (transferChart σ C).ring, transferFun σ.symm g ∈ C.ring := fun g hg => by
    obtain ⟨f, hf, rfl⟩ := exists_of_mem_transferChart_ring hσ hC hg
    rwa [transferFun_symm_transferFun σ (hR hf)]
  let πσ : (transferChart σ C).ring →ₐ[k] Ω :=
    π.comp (transferRingHom (A := (transferChart σ C).ring) σ.symm hCσ.model.localRing_subset hback)
  have hπσ : ∀ f (hf : f ∈ C.ring) (h : transferFun σ f ∈ (transferChart σ C).ring),
      πσ ⟨transferFun σ f, h⟩ = π ⟨f, hf⟩ := fun f hf _ =>
    congrArg π (Subtype.ext (transferFun_symm_transferFun σ (hR hf)))
  have hQ : ∀ g : (transferChart σ C).ring, absVal (πσ g - (g : Ω)) < 1 := by
    rintro ⟨g, hg⟩
    obtain ⟨f, hf, rfl⟩ := exists_of_mem_transferChart_ring hσ hC hg
    rw [hπσ f hf hg]
    change absVal (π ⟨f, hf⟩ - transferFun σ f) < 1
    rw [hP' (hR hf)]
    exact hπ f hf (hR hf)
  have hQξ : ∀ l (h : (transferChart σ C).coord l ∈ (transferChart σ C).ring),
      absVal (πσ ⟨_, h⟩ - (transferChart σ C).coord l) ≤
        δ * absVal ((transferChart σ C).normalizer l) := fun l h => by
    have h' : transferFun σ (C.coord l) ∈ (transferChart σ C).ring := hco l ▸ h
    have e1 : (⟨_, h⟩ : (transferChart σ C).ring) = ⟨transferFun σ (C.coord l), h'⟩ :=
      Subtype.ext (hco l)
    rw [e1, hπσ _ (hcm l) h', hco l, hP' (hR (hcm l)), hno l]
    exact hπξ l (hcm l) (hR (hcm l))
  -- the first case in `P(L)`
  obtain ⟨π'', hπ''C, hπ''⟩ := exists_lift_of_dominates_mul_logJacInf
    (hasLM_of_isIsometricEquiv hσ hLM) hCσ (isMonomialChart_transferChart hσ hC')
    (dominates_transferChart σ hσ hC hC'.toIsRegularLocalChart hd)
    (isLogJacobianMatrix_transferChart σ hC hC'.toIsRegularLocalChart hM)
    (by rw [← hJ] at hδ; exact hδ)
    (by rw [← hJ, ← hε] at hδε; exact hδε) πσ hQ hQξ
  -- move the lift back
  have hfwd : ∀ f ∈ C'.ring, transferFun σ f ∈ (transferChart σ C').ring := fun f hf =>
    (transferFun_mem_ring_iff hσ hC'.toIsRegularLocalChart (hR' hf)).2 hf
  refine ⟨π''.comp (transferRingHom σ hR' hfwd), fun f h h' => ?_, fun f hf hL => ?_⟩
  · have hm : transferFun σ f ∈ (transferChart σ C).ring :=
      (transferFun_mem_ring_iff hσ hC (hR h)).2 h
    exact (hπ''C _ hm).trans (hπσ f h hm)
  · have h1 := hπ'' ⟨transferFun σ f, hfwd f hf⟩
    have h2 : ((⟨transferFun σ f, hfwd f hf⟩ : (transferChart σ C').ring) : Ω) = P ⟨f, hL⟩ :=
      hP' hL
    rw [h2, hε, hP] at h1
    rw [← hJ]
    exact h1

end Singularity.Charts
