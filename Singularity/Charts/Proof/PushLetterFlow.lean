/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PushCentred
import Singularity.Charts.Proof.PushLetterMove
import Singularity.Charts.Proof.PushNearClose

/-!
# The pushed letter flow

Let `P` be a push over a tower record `R`, with `a` Gauss of radius `1` over `K`. This file builds
an isometric automorphism `gΘ` of `Ω` that fixes `k`, `u`, `a` and `c`, and that on the ring of
`C₁` in `K` sends `Q` to the lift `T₂` at `c / u` over `Q` on `C₂`. These are the four conditions
on the letter flow of a push.

Local monomialization of `K` and of `Q(K(u))`, the Gauss property of `a` over `K`, and the bound
`trdeg K(a) ≤ ℵ₀` are hypotheses of the statement; the later parts of item C-S4 supply them.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.absVal_c_div_u_le`: the bound `|c_i / u| ≤ ρ`.
* `Charts.Descent.PushView.IsPushCoreView.exists_gΘ`: the pushed letter flow.

## The proofs

The tuple `(u, c + s′, c)` is Gauss over `K(a)` with the radii of `(u, s′, c)`, so the large model
gives an isometric `k`-automorphism `j` of `Ω` that fixes `K(a)`, `u` and `c` and sends `s′` to
`c + s′`. Let `π₁` be the restriction to `C₁` of the centred point of `C₂` from
`Charts.Descent.PushView.IsPushCoreView.exists_centredPt`. The letter move with parameter
`τ = s′ / u` sends the base point to `π₁` and the one with parameter `j τ = τ + c / u` sends it to
`j ∘ π₁` (`Charts.Descent.PushView.IsPushCoreView.mΘ_comp_isometry`), so `close_add` makes the
move `W` of `π₁` with parameter `c / u` close to `j ∘ π₁`. By
`Charts.Descent.PushView.IsPushCoreView.exists_near_of_close`, `W` comes from an embedding `W′` of
`K` near `j ∘ Q`. The tuple `(u, a, c)` is Gauss over `j(Q(K))`, so the large model extends
`W′ ∘ (j ∘ Q)⁻¹` to an isometry `Φ` that fixes `(u, a, c)`, and `gΘ = Φ ∘ j`. On `C₁` it is
`W`, which `mΘ_eq` identifies with the lift `T₂`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- On a push, `(u, c + s′, c)` is Gauss over `K(a)` with the radii `(r, 1, …, 1)`. -/
private theorem isGaussTuple_shift :
    IsGaussTuple (adjoinTuple K a) (Sum.elim (Fin.cons (α := fun _ => Ω) P.u (P.c + P.s')) P.c)
      (Sum.elim (Fin.cons (α := fun _ => ℝ≥0) P.r 1) fun _ => 1) := by
  have h := isGaussTuple_cons_append_split (u := P.u) (s := P.s') (c := P.c) hP.gauss
  have hc := h.comp Sum.inr_injective
  rw [Sum.elim_comp_inr, Sum.elim_comp_inr] at hc
  -- Over `K(a)(c)`, add `(0, c)` to `(u, s′)`.
  have hyM : ∀ i, Fin.cons (α := fun _ => Ω) 0 P.c i ∈ adjoinTuple (adjoinTuple K a) P.c := by
    intro i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact zero_mem _
    | succ i => rw [Fin.cons_succ]; exact mem_adjoinTuple _ P.c i
  have hy : ∀ i, absVal (Fin.cons (α := fun _ => Ω) 0 P.c i) ≤
      Fin.cons (α := fun _ => ℝ≥0) P.r 1 i := by
    intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simpa using (hc.absVal_eq i).le
  have hadd := h.sumElim_swap.of_sumElim.add hyM hy
  have he : Fin.cons (α := fun _ => Ω) 0 P.c + Fin.cons (α := fun _ => Ω) P.u P.s' =
      Fin.cons (α := fun _ => Ω) P.u (P.c + P.s') := by
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simp
  rw [he] at hadd
  exact (hc.sumElim hadd).sumElim_swap

/-- On a push, there is an isometric `k`-automorphism of `Ω` that fixes `K(a)`, `u` and `c` and
sends `s′` to `c + s′`. -/
private theorem exists_shift (hk : IsLarge k κ)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, absVal (j z) = absVal z) ∧ (∀ x : adjoinTuple K a, j x = x) ∧
      j P.u = P.u ∧ (∀ i, j (P.c i) = P.c i) ∧ ∀ i, j (P.s' i) = P.c i + P.s' i := by
  have h := isGaussTuple_cons_append_split (u := P.u) (s := P.s') (c := P.c) hP.gauss
  have hpos : ∀ i, 0 < (Sum.elim (Fin.cons (α := fun _ => ℝ≥0) P.r 1) fun _ => 1 :
      Fin (R.e + 1) ⊕ Fin R.e → ℝ≥0) i := by
    rintro (i | i)
    · induction i using Fin.cases with
      | zero => simpa using hP.r_pos
      | succ i => simp
    · simp
  obtain ⟨j, hj, hjF, hja⟩ := hk.exists_isIsometric_of_isGaussTuple hF h hpos
    (σ := algebraMap (adjoinTuple K a) Ω)
    (a' := Sum.elim (Fin.cons (α := fun _ => Ω) P.u (P.c + P.s')) P.c) fun Q => by
      rw [← MvPolynomial.aeval_def, gaussNorm]
      exact hP.isGaussTuple_shift Q
  refine ⟨AlgEquiv.ofRingEquiv (f := j) fun x => (hjF (algebraMap k _ x)).trans
      (IsScalarTower.algebraMap_apply k (adjoinTuple K a) Ω x).symm, hj,
    fun x => (hjF x).trans (IntermediateField.algebraMap_apply _ x), by simpa using hja (Sum.inl 0),
    fun i => hja (Sum.inr i), fun i => by simpa using hja (Sum.inl i.succ)⟩

/-- On a push, `|c_i / u| ≤ ρ`. -/
theorem absVal_c_div_u_le (i : Fin R.e) : absVal (P.c i / P.u) ≤ R.ρ := by
  have h1 : absVal (P.c i) = 1 := by
    simpa using (isGaussTuple_cons_append_split (u := P.u) (s := P.s') (c := P.c)
      hP.gauss).absVal_eq (Sum.inr i)
  have hu : absVal P.u = P.r := by simpa using hP.isGaussTuple_us.absVal_eq 0
  rw [map_div₀, h1, hu, one_div]
  exact hP.inv_r_lt_ρ.le

/-- On a push, for `j` as in `exists_shift`, the move of `π₁` with parameter `c / u` is close to
`j ∘ π₁`, for every `π₁` that is `Q` on the ring of `C₁` in `K` and fixes `a`. -/
private theorem close_shift (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, absVal (j z) = absVal z)
    (hjK : ∀ x : adjoinTuple K a, j x = x) (hju : j P.u = P.u)
    (hjs : ∀ i, j (P.s' i) = P.c i + P.s' i) (π₁ : ChartPt R.C₁ a)
    (hK : ∀ f : chartSub K R.C₁, π₁ (chartPtIncl K R.C₁ a f) = P.QK (f : K))
    (ha₁ : ∀ i, π₁ (aPt R.C₁ a i) = a i) :
    R.Close (R.mΘ true (fun i => P.c i / P.u) π₁) ((j : Ω →ₐ[k] Ω).comp π₁) := by
  -- The move with parameter `τ` sends the base point to `π₁`.
  have h0 := hP.mΘ_comp_isometry (AlgHom.id k Ω) (fun _ => rfl) π₁ hK ha₁
  simp only [AlgHom.id_apply, AlgHom.id_comp] at h0
  have h0' : R.mΘ true (fun i => P.s' i / P.u) R.basePt = π₁ := h0
  -- The move with parameter `j τ` sends it to `j ∘ π₁`.
  have hB := R.eq_restrictChartPt_comp R.basePt (adjoinTuple K a).val (j : Ω →ₐ[k] Ω)
    (fun x => hjK x) (fun f => (R.basePt_apply _).trans (coe_chartPtIncl K R.C₁ a f))
    (fun i => (R.basePt_apply _).trans (coe_aPt _ _ _)) fun _ => rfl
  have h1 := hP.mΘ_comp_isometry (j : Ω →ₐ[k] Ω) hj π₁ hK ha₁
  rw [← hB] at h1
  have hτc : (fun i => P.s' i / P.u) + (fun i => P.c i / P.u) =
      fun i => (j : Ω →ₐ[k] Ω) (P.s' i / P.u) := by
    funext i
    show P.s' i / P.u + P.c i / P.u = (j : Ω →ₐ[k] Ω) (P.s' i / P.u)
    rw [AlgEquiv.coe_toAlgHom, map_div₀, hjs, hju, add_div, add_comm]
  have hτ : ∀ i, absVal (P.s' i / P.u) ≤ R.ρ := fun i =>
    (hP.isGaussTuple_div_u.absVal_eq i).trans_le hP.inv_r_lt_ρ.le
  have h := R.close_add R.basePt (R.lev_anti (by norm_num : 3 ≤ 6) R.basePt_mem_lev)
    (fun i => P.s' i / P.u) (fun i => P.c i / P.u) hτ hP.absVal_c_div_u_le
  rwa [h0', hτc, h1] at h

/-- On a push, for `j` as in `exists_shift` and an embedding `W′` of `K` near `j ∘ Q`, there is an
isometry `Φ` of `Ω` that fixes `k`, `u`, `a` and `c` and sends `j ∘ Q` to `W′` on `K`. -/
private theorem exists_extend_of_near (hk : IsLarge k κ) (ha : IsGaussTuple K a fun _ => 1)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, absVal (j z) = absVal z) (hju : j P.u = P.u)
    (hjz : ∀ i, j (Fin.append a P.c i) = Fin.append a P.c i) (W' : K →ₐ[k] Ω) {θ : ℝ≥0}
    (hθ : θ < 1) (hW' : ∀ x : K, absVal (W' x - j (P.QK x)) ≤ θ * absVal (j (P.QK x))) :
    ∃ Φ : Ω ≃+* Ω, IsIsometric Φ ∧ FixesGround k Φ ∧ (∀ x : K, Φ (j (P.QK x)) = W' x) ∧
      Φ P.u = P.u ∧ ∀ i, Φ (Fin.append a P.c i) = Fin.append a P.c i := by
  let ψ : K →ₐ[k] Ω := (j : Ω →ₐ[k] Ω).comp P.QK
  let φ : ψ.fieldRange →ₐ[k] Ω := W'.comp ψ.equivFieldRange.symm.toAlgHom
  have hφ : ∀ x : K, φ ⟨ψ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩ = W' x := fun x =>
    congrArg W' (ψ.equivFieldRange.symm_apply_eq.2
      (Subtype.ext (ψ.equivFieldRange_apply_coe x).symm))
  have hn : ∀ y : ψ.fieldRange, absVal (φ y - (y : Ω)) ≤ θ * absVal (y : Ω) := by
    rintro ⟨_, x, rfl⟩
    exact (congrArg (fun w => absVal (w - j (P.QK x))) (hφ x)).trans_le (hW' x)
  -- `(u, a, c)` is Gauss over `Q(K)`, hence over `j(Q(K))`.
  have hz := (isGaussTuple_fieldRange_iff P.QK _ _).1
    (hP.isGaussTuple_u.sumElim (hP.isGaussTuple_later_adjoin ha))
  have hjz' : ((j : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ Sum.elim ![P.u] (Fin.append a P.c) =
      Sum.elim ![P.u] (Fin.append a P.c) := by
    funext i
    rcases i with i | i
    · simpa using hju
    · simpa using hjz i
  have hzψ : IsGaussTuple ψ.fieldRange (Sum.elim ![P.u] (Fin.append a P.c))
      (Sum.elim (fun _ => P.r) fun _ => 1) := by
    refine (isGaussTuple_fieldRange_iff ψ _ _).2 fun q => ?_
    rw [show (ψ : K →+* Ω) = ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp P.QK from
        AlgHom.comp_toRingHom _ _, ← hjz', ← MvPolynomial.eval₂_comp_left, AlgHom.coe_toRingHom,
      AlgEquiv.coe_toAlgHom, hj, hz q]
    exact Finset.sup_congr rfl fun d _ => by
      rw [show ψ (q.coeff d) = j (P.QK (q.coeff d)) from rfl, hj]
  have hF' : Algebra.trdeg k ψ.fieldRange ≤ Cardinal.aleph0 :=
    (trdeg_fieldRange ψ).trans_le ((Monomialization.trdeg_le_of_le (le_adjoinTuple K a)).trans hF)
  obtain ⟨Φ, hΦ, hΦF, hΦz⟩ := hk.exists_isIsometric_of_isGaussTuple hF' hzψ
    (fun i => by rcases i with i | i; exacts [hP.r_pos, one_pos])
    (absVal_eval₂_eq_gaussNorm_of_near hzψ φ hθ hn)
  exact ⟨Φ, hΦ, fun c => (hΦF (algebraMap k _ c)).trans (φ.commutes c),
    fun x => (hΦF ⟨ψ x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩).trans (hφ x),
    by simpa using hΦz (Sum.inl 0), fun i => hΦz (Sum.inr i)⟩

/-- **The pushed letter flow.** On a push with `a` Gauss of radius `1` over `K`, there is an
isometric automorphism `gΘ` of `Ω` that fixes `k`, `u`, `a` and `c`, and on the ring of `C₁` in `K`
sends `Q` to the lift `T₂` at `c / u` over `Q` on `C₂`. -/
theorem exists_gΘ (hk : IsLarge k κ) (hLM : HasLM K) (hLMQ : HasLM P.Q.fieldRange)
    (ha : IsGaussTuple K a fun _ => 1)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) :
    ∃ gΘ : Ω ≃+* Ω, (IsIsometric gΘ ∧ FixesGround k gΘ) ∧ gΘ P.u = P.u ∧
      (∀ f : chartSub K R.C₁, gΘ (P.QK (f : K)) = R.T₂ true (extendPt (restrictPt P.QK R.C₂)
        fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f) ∧
      ∀ i, gΘ (Fin.append a P.c i) = Fin.append a P.c i := by
  obtain ⟨πQ, hcen, hKQ, haQ⟩ := hP.exists_centredPt ha
  -- The restriction of `πQ` to `C₁` is `Q` on the ring of `C₁` in `K` and fixes `a`.
  have hK₁ : ∀ f : chartSub K R.C₁, restrictChartPt πQ (R.h₂ true).dom.ring_le
      (chartPtIncl K R.C₁ a f) = P.QK (f : K) := fun f =>
    (restrictChartPt_apply πQ _ _).trans ((congrArg πQ (Subtype.ext
      ((coe_chartPtIncl K R.C₁ a f).trans (coe_chartPtIncl K R.C₂ a
        (chartSubIncl K (R.h₂ true).dom.ring_le f)).symm))).trans (hKQ _))
  have ha₁ : ∀ i, restrictChartPt πQ (R.h₂ true).dom.ring_le (aPt R.C₁ a i) = a i := fun i =>
    (restrictChartPt_apply πQ _ _).trans (haQ i _ (coe_aPt R.C₁ a i))
  obtain ⟨j, hj, hjK, hju, hjc, hjs⟩ := hP.exists_shift hk hF
  have hjz : ∀ i, j (Fin.append a P.c i) = Fin.append a P.c i := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hjK ⟨a i, mem_adjoinTuple K a i⟩
    | right i => rw [Fin.append_right]; exact hjc i
  -- The move of the restriction with parameter `c / u` comes from an embedding near `j ∘ Q`.
  obtain ⟨θ, hθ, W', hW'C, hW'⟩ := hP.exists_near_of_close hLM hLMQ ha
    (hP.close_shift j hj hjK hju hjs _ hK₁ ha₁) ((j : Ω →ₐ[k] Ω).comp P.Q)
    (fun x => hj (P.Q x)) fun f => (AlgHom.comp_apply _ _ _).trans
      (congrArg (j : Ω →ₐ[k] Ω) (hK₁ f))
  obtain ⟨Φ, hΦ, hΦk, hΦQ, hΦu, hΦz⟩ := hP.exists_extend_of_near hk ha hF j hj hju hjz W' hθ hW'
  have hring : (πQ : _ →+* Ω).comp (chartPtIncl K R.C₂ a) = restrictPt P.QK R.C₂ :=
    RingHom.ext hKQ
  refine ⟨(j : Ω ≃+* Ω).trans Φ, ⟨fun z => ?_, fun c => ?_⟩, ?_, fun f => ?_, fun i => ?_⟩
  · rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    exact (hΦ _).trans (hj z)
  · rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
    exact hΦk c
  · rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hju, hΦu]
  · rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hΦQ, hW'C,
      R.mΘ_eq πQ hcen true (fun i => P.c i / P.u) hP.absVal_c_div_u_le f, hring, hKQ R.ν₂,
      restrictPt_apply]
  · rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hjz i, hΦz i]

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
