/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ThetaStage
import Singularity.Charts.Tower.ChartTowerEq
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.Tower.LiftMove

/-!
# The moved point of a lift

Let `T` lift a point action from a regular local chart `C` to `C'` along `ν`, and let `π'` be a
centred point of the product chart of `C'` and a Gauss tuple `a` of radius `1`. For `s` with
`|s_i| |ν| ≤ 1`, the Θ stage at the extension of `π'` to `H(C', a)` and the input `π' ν · s`, read
on the product chart of `C`, is the moved point. It is centred, `T` on the ring of `C` and `π'` on
`a`.

## Main results

* `Tower.thetaStage_spec`: at a local contraction `β` and an input of the closed unit polydisc, the
  Θ stage is a local contraction of `H(C, a)`, `T` on the ring of `C` and `β` on `a`.
* `Tower.movedPt`, `Tower.isCentredPt_movedPt`, `Tower.movedPt_chartPtIncl`, `Tower.movedPt_aPt`.
-/

universe u

namespace Singularity.Charts.Tower

open HenselFun Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C C' : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {e : ℕ}

local notation "Ω" => HahnSeries ℝ κ

/-- A local contraction of `H(C', a)` read on `chartSub K C'[X]` at `x`, `|x_i| ≤ 1`, is admissible. -/
theorem isAdmissiblePoint_extendPt_chartSubToHensel
    (hQ' : chartHenselSubring C' a ≤ Valuation.integer (absVal (κ := κ)))
    {β : chartHenselSubring C' a →+* Ω} (hβ : IsLocalContraction β) {x : Fin e → Ω}
    (hx : ∀ i, absVal (x i) ≤ 1) :
    IsAdmissiblePoint (ballCIdeal (chartSub K C') e)
      (extendPt (β.comp (chartSubToHensel K C' a)) x) := by
  have hsm : smallIdeal (chartSub K C') ≤ (ballIdeal hQ').comap (chartSubToHensel K C' a) :=
    Ideal.span_le.2 fun _ hr => hr
  have hA : IsAdmissiblePoint (smallIdeal (chartSub K C')) (β.comp (chartSubToHensel K C' a)) :=
    ⟨fun _ => hβ.1 _, fun r hr => hβ.2 (chartSubToHensel K C' a r) (hsm hr)⟩
  rw [ballCIdeal_eq_map]
  exact hA.eval₂Hom hx

/-- **Closeness on `D[a]`.** A point `ρ` of `D` within `1` of `β` on the closed unit ball,
extended by `a ↦ β a`, stays within `1` of `β` on the closed unit ball of `D[a]`. -/
theorem absVal_adjoinExt_sub_lt {F : IntermediateField k Ω} {D : Subring Ω}
    (hDF : ∀ y ∈ D, y ∈ F) (ha : IsGaussTuple F a fun _ => 1) {H : Subring Ω}
    (hAH : adjoinRing D a ≤ H) {β : H →+* Ω} (hβ : ∀ z, absVal (β z) ≤ 1) {ρ : D →+* Ω}
    (hρ : ∀ y : D, absVal (ρ y) ≤ 1 ∧
      absVal (ρ y - β ⟨y, hAH (Subring.subset_closure (Or.inl y.2))⟩) < 1)
    {t : Fin N → Ω} (ht : ∀ j, t j = β ⟨a j, hAH (Subring.subset_closure (Or.inr ⟨j, rfl⟩))⟩)
    (y : Ω) (hy : y ∈ Subring.closure ((D : Set Ω) ∪ Set.range a)) :
    absVal (adjoinExt hDF ha ρ t ⟨y, hy⟩) ≤ 1 ∧
      absVal (adjoinExt hDF ha ρ t ⟨y, hy⟩ - β ⟨y, hAH hy⟩) < 1 := by
  have h1 : ∀ d (hd : d ∈ D), adjoinExt hDF ha ρ t ⟨d, Subring.subset_closure (Or.inl hd)⟩ = ρ ⟨d, hd⟩ :=
    fun _ hd => adjoinExt_of_mem hDF ha ρ t hd
  have h2 := adjoinExt_apply hDF ha ρ t
  generalize adjoinExt hDF ha ρ t = f at h1 h2 ⊢
  induction hy using Subring.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, rfl⟩
    · rw [h1 y hy]
      exact hρ ⟨y, hy⟩
    · rw [h2 j, ht j, sub_self, Valuation.map_zero]
      exact ⟨hβ _, zero_lt_one⟩
  | zero =>
    rw [show f ⟨0, zero_mem _⟩ = 0 from map_zero _,
      show β ⟨0, hAH (zero_mem _)⟩ = 0 from map_zero β, sub_zero, Valuation.map_zero]
    exact ⟨zero_le_one, zero_lt_one⟩
  | one =>
    rw [show f ⟨1, one_mem _⟩ = 1 from map_one _,
      show β ⟨1, hAH (one_mem _)⟩ = 1 from map_one β, sub_self, Valuation.map_zero, Valuation.map_one]
    exact ⟨le_rfl, zero_lt_one⟩
  | add x z hx hz ihx ihz =>
    have e1 : f ⟨x + z, add_mem hx hz⟩ = f ⟨x, hx⟩ + f ⟨z, hz⟩ := map_add f ⟨x, hx⟩ ⟨z, hz⟩
    have e2 : β ⟨x + z, hAH (add_mem hx hz)⟩ = β ⟨x, hAH hx⟩ + β ⟨z, hAH hz⟩ :=
      map_add β ⟨x, hAH hx⟩ ⟨z, hAH hz⟩
    rw [e1, e2, add_sub_add_comm]
    exact ⟨Valuation.map_add_le _ ihx.1 ihz.1, Valuation.map_add_lt _ ihx.2 ihz.2⟩
  | neg x hx ih =>
    have e1 : f ⟨-x, neg_mem hx⟩ = -f ⟨x, hx⟩ := map_neg f ⟨x, hx⟩
    have e2 : β ⟨-x, hAH (neg_mem hx)⟩ = -β ⟨x, hAH hx⟩ := map_neg β ⟨x, hAH hx⟩
    rw [e1, e2, neg_sub_neg, Valuation.map_neg, Valuation.map_sub_swap]
    exact ih
  | mul x z hx hz ihx ihz =>
    have e1 : f ⟨x * z, mul_mem hx hz⟩ = f ⟨x, hx⟩ * f ⟨z, hz⟩ := by rw [← map_mul]; rfl
    have e2 : β ⟨x * z, hAH (mul_mem hx hz)⟩ = β ⟨x, hAH hx⟩ * β ⟨z, hAH hz⟩ := by
      rw [← map_mul]; rfl
    rw [e1, e2, show f ⟨x, hx⟩ * f ⟨z, hz⟩ - β ⟨x, hAH hx⟩ * β ⟨z, hAH hz⟩ =
        (f ⟨x, hx⟩ - β ⟨x, hAH hx⟩) * f ⟨z, hz⟩ + β ⟨x, hAH hx⟩ * (f ⟨z, hz⟩ - β ⟨z, hAH hz⟩) by ring]
    refine ⟨?_, Valuation.map_add_lt _ ?_ ?_⟩
    · rw [Valuation.map_mul]
      exact mul_le_one' ihx.1 ihz.1
    · rw [Valuation.map_mul]
      exact mul_lt_one_of_lt_of_le ihx.2 ihz.1
    · rw [Valuation.map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le ihz.2 (hβ _)

/-- **Local extension.** A point `ρ` of `B ≤ H`, `H` Hensel closed, within `1` of a local
contraction `β` of `H` extends to a local contraction of the local ring of `B`. -/
theorem isLocalContraction_localExt {B : Subalgebra k Ω} {H : Subring Ω} (hH : IsHenselClosed H)
    (hBH : B.toSubring ≤ H) {β : H →+* Ω} (hβ : IsLocalContraction β) {ρ : B.toSubring →+* Ω}
    (hρ : ∀ y : B.toSubring, absVal (ρ y) ≤ 1 ∧ absVal (ρ y - β ⟨y, hBH y.2⟩) < 1) :
    IsLocalContraction (localExt ρ) ∧
      ∀ y : B.toSubring, localExt ρ ⟨y, mem_localRing_of_mem (A := B) y.2⟩ = ρ y := by
  have h1 : ∀ y : B.toSubring, absVal (y : Ω) = 1 → absVal (ρ y) = 1 := fun y hy => by
    have hb : absVal (β ⟨y, hBH y.2⟩) = 1 := hβ.absVal_map_eq_one
      (v := ⟨(y : Ω)⁻¹, hH.1 _ (hBH y.2) hy⟩) (Subtype.ext (mul_inv_cancel₀ (ne_zero_of_absVal_one hy)))
    exact (Valuation.map_eq_of_sub_lt _ ((hρ y).2.trans_eq hb.symm)).trans hb
  have h0 : ∀ s : B.toSubring, absVal (s : Ω) = 1 → ρ s ≠ 0 := fun s hs =>
    ne_zero_of_absVal_one (h1 s hs)
  refine ⟨⟨fun f => ?_, fun f hf => ?_⟩, fun y => ?_⟩
  · obtain ⟨p, hp1, hfp⟩ := exists_localRing_toSubring_rep f
    rw [localExt_apply h0 f hp1 hfp, map_div₀, h1 _ hp1, div_one]
    exact (hρ _).1
  · obtain ⟨p, hp1, hfp⟩ := exists_localRing_toSubring_rep f
    rw [localExt_apply h0 f hp1 hfp, map_div₀, h1 _ hp1, div_one,
      ← sub_add_cancel (ρ p.1) (β ⟨p.1, hBH p.1.2⟩)]
    have hp : absVal (p.1 : Ω) < 1 := by
      rwa [hfp, map_div₀, hp1, div_one] at hf
    exact Valuation.map_add_lt _ (hρ _).2 (hβ.2 _ hp)
  · rw [localExt_apply h0 ⟨y, mem_localRing_of_mem (A := B) y.2⟩ (p := (y, 1)) (by simp)
      (div_one _).symm]
    simp

/-- **The Θ stage at a local contraction** `β` of `H(C', a)` and an input `x` of the closed unit
polydisc is a local contraction of `H(C, a)` that is `T` on the ring of `C` and `β` on `a`. -/
theorem thetaStage_spec {ℓ : Letter.HenselianPointAction K e} {ν : chartSub K C'}
    {T : (MvPolynomial (Fin e) (chartSub K C') →+* Ω) → chartSub K C →+* Ω}
    (hC : IsRegularLocalChart K C) (hC' : IsRegularLocalChart K C')
    (ha : IsGaussTuple K a fun _ => 1) (h : IsActionLift K ℓ C C' ν T)
    {β : chartHenselSubring C' a →+* Ω} (hβ : IsLocalContraction β) {x : Fin e → Ω}
    (hx : ∀ i, absVal (x i) ≤ 1) :
    IsLocalContraction (thetaStage (fun _ hf => hC.model.localRing_subset hf) ha T β x) ∧
      (∀ f : chartSub K C, thetaStage (fun _ hf => hC.model.localRing_subset hf) ha T β x
        ⟨f, ring_le_chartHenselSubring C a (mem_chartSub.mp f.2)⟩ =
          T (extendPt (β.comp (chartSubToHensel K C' a)) x) f) ∧
      ∀ j, thetaStage (fun _ hf => hC.model.localRing_subset hf) ha T β x
        ⟨a j, mem_chartHenselSubring_apply j⟩ = β ⟨a j, mem_chartHenselSubring_apply j⟩ := by
  have hCK : ∀ y ∈ C.ring.toSubring, y ∈ K := fun _ hf => hC.model.localRing_subset hf
  have hP := isAdmissiblePoint_extendPt_chartSubToHensel (K := K)
    (hC'.chartHenselSubring_le_integer fun i => (ha.absVal_eq i).le) hβ hx
  set P := extendPt (β.comp (chartSubToHensel K C' a)) x with hPdef
  have hPC : ∀ g, P (MvPolynomial.C g) = β (chartSubToHensel K C' a g) := fun g => by
    simp only [hPdef, extendPt, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have hAQ : adjoinRing C.ring.toSubring a ≤ chartHenselSubring C' a :=
    Subring.closure_le.2 (Set.union_subset (fun _ hf => ring_le_chartHenselSubring C' a (h.ring_le hf))
      (by rintro _ ⟨j, rfl⟩; exact mem_chartHenselSubring_apply j))
  set ρ0 := (T P).comp (ringToChartSub hCK) with hρ0
  have hR : ∀ y : C.ring.toSubring, absVal (ρ0 y) ≤ 1 ∧
      absVal (ρ0 y - β ⟨y, hAQ (Subring.subset_closure (Or.inl y.2))⟩) < 1 := fun y => by
    obtain ⟨h1, h2⟩ := (h.hens (ringToChartSub hCK y)).absVal_sub_lt_and_le_one hP
    rw [hPC] at h1
    exact ⟨h2, h1⟩
  have hBA : (stageAlg C a).toSubring ≤ adjoinRing C.ring.toSubring a :=
    (toSubring_adjoin_union C.ring (Set.range a)).le
  have hB : (stageAlg C a).toSubring ≤ Valuation.integer (absVal (κ := κ)) := by
    rw [toSubring_adjoin_union]
    exact (le_hensClosure _).trans (hC.chartHenselSubring_le_integer fun i => (ha.absVal_eq i).le)
  set tθ : Fin N → Ω := fun j => β ⟨a j, mem_chartHenselSubring_apply (C := C') j⟩ with htθ
  obtain ⟨hLc, hLv⟩ := isLocalContraction_localExt (H := chartHenselSubring C' a)
    (isHenselClosed_hensClosure _) (hBA.trans hAQ) hβ
    (ρ := (adjoinExt (D := C.ring.toSubring) hCK ha ρ0 tθ).comp
      (RingEquiv.subringCongr (toSubring_adjoin_union C.ring (Set.range a))).toRingHom)
    fun y => absVal_adjoinExt_sub_lt hCK ha hAQ hβ.1 hR (t := tθ) (fun _ => rfl) _ (hBA y.2)
  have hED : Subring.closure ((C.ring : Set Ω) ∪ Set.range a) ≤ (localRing (stageAlg C a)).toSubring :=
    fun _ hy => mem_localRing_of_mem (A := stageAlg C a) ((toSubring_adjoin_union C.ring _).ge hy)
  have hDH : (localRing (stageAlg C a)).toSubring ≤ chartHenselSubring C a := by
    rw [← chartBaseRing_eq_localRing]
    exact fun _ hx => chartBaseRing_le_chartHenselSubring hx
  have hD := localRing_toSubring_le_integer hB
  have hloc : ∀ y ∈ (localRing (stageAlg C a)).toSubring, absVal y = 1 →
      y⁻¹ ∈ (localRing (stageAlg C a)).toSubring := fun _ hy h1 => inv_mem_localRing hy h1
  have hic := hC.isIntegrallyClosed_chartBaseRing ha fun i => (ha.absVal_eq i).le
  rw [chartBaseRing_eq_localRing] at hic
  refine ⟨isLocalContraction_hensExt hED hDH hD hloc hLc, fun f => ?_, fun j => ?_⟩
  · have hf : ((f : K) : Ω) ∈ stageAlg C a := Algebra.subset_adjoin (Or.inl (mem_chartSub.mp f.2))
    exact ((hensExt_inclusion hED hDH hD hloc hLc ⟨_, mem_localRing_of_mem (A := stageAlg C a) hf⟩).trans
      (hLv ⟨_, hf⟩)).trans (adjoinExt_of_mem hCK ha ρ0 tθ (mem_chartSub.mp f.2))
  · have hj : a j ∈ stageAlg C a := Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    exact ((hensExt_inclusion hED hDH hD hloc hLc ⟨_, mem_localRing_of_mem (A := stageAlg C a) hj⟩).trans
      (hLv ⟨_, hj⟩)).trans (adjoinExt_apply hCK ha ρ0 tθ j)

/-! ### The moved point -/

/-- The base of a move: `π'` on `chartSub K C'`, and `X_i ↦ π' ν · s_i`. -/
noncomputable abbrev movedBase (π' : ChartPt C' a) (ν : chartSub K C') (s : Fin e → Ω) :
    MvPolynomial (Fin e) (chartSub K C') →+* Ω :=
  extendPt ((extendToHensel π').comp (chartSubToHensel K C' a))
    fun i => π' (chartPtIncl K C' a ν) * s i

/-- The ring map of the product chart of `C` read off the Θ stage at `π'` and `π' ν · s`. -/
noncomputable def movedHom (hC : IsRegularLocalChart K C) (ha : IsGaussTuple K a fun _ => 1)
    (T : (MvPolynomial (Fin e) (chartSub K C') →+* Ω) → chartSub K C →+* Ω) (ν : chartSub K C')
    (π' : ChartPt C' a) (s : Fin e → Ω) : (productChart C a).ring →+* Ω :=
  (thetaStage (fun _ hf => hC.model.localRing_subset hf) ha T (extendToHensel π')
    fun i => π' (chartPtIncl K C' a ν) * s i).comp (inclHens C a)

open Classical in
/-- The **moved point**: `movedHom` when it fixes `k`, and the inclusion otherwise. -/
noncomputable def movedPt (hC : IsRegularLocalChart K C) (ha : IsGaussTuple K a fun _ => 1)
    (T : (MvPolynomial (Fin e) (chartSub K C') →+* Ω) → chartSub K C →+* Ω) (ν : chartSub K C')
    (π' : ChartPt C' a) (s : Fin e → Ω) : ChartPt C a :=
  if h : ∀ c : k, movedHom hC ha T ν π' s (algebraMap k _ c) = algebraMap k Ω c then
    { movedHom hC ha T ν π' s with commutes' := h }
  else (productChart C a).ring.val

variable {ℓ : Letter.HenselianPointAction K e} {ν : chartSub K C'} {π' : ChartPt C' a}
  {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → chartSub K C →+* HahnSeries ℝ κ}
  {s : Fin e → HahnSeries ℝ κ}

section Moved

variable (hC : IsRegularLocalChart K C) (hC' : IsRegularLocalChart K C')
  (ha : IsGaussTuple K a fun _ => 1) (h : IsActionLift K ℓ C C' ν T)
  (hπ' : IsCentredPt (ptTuple hC' a) π')
  (hs : ∀ i, absVal (s i) * absVal ((ν : K) : HahnSeries ℝ κ) ≤ 1)
include hC' h hπ' hs

/-- **The moved ring map** fixes `k`, is `T` at the base on the ring of `C` and `π'` on `a`. -/
theorem movedHom_spec :
    (∀ c : k, movedHom hC ha T ν π' s (algebraMap k _ c) = algebraMap k Ω c) ∧
      IsLocalContraction (thetaStage (fun _ hf => hC.model.localRing_subset hf) ha T
        (extendToHensel π') fun i => π' (chartPtIncl K C' a ν) * s i) ∧
      IsAdmissiblePoint (ballCIdeal (chartSub K C') e) (movedBase π' ν s) ∧
      (∀ g, movedBase π' ν s (MvPolynomial.C g) = π' (chartPtIncl K C' a g)) ∧
      (∀ f : chartSub K C, movedHom hC ha T ν π' s (chartPtIncl K C a f) = T (movedBase π' ν s) f) ∧
      ∀ j, movedHom hC ha T ν π' s (aPt C a j) = π' (aPt C' a j) := by
  have hβ := extendToHensel_spec
    (IsCentredPt.existsUnique_extend_chartHensel hC' ha (fun i => (ha.absVal_eq i).le) hπ').exists
  have hx : ∀ i, absVal (π' (chartPtIncl K C' a ν) * s i) ≤ 1 := fun i => by
    have hν : absVal (π' (chartPtIncl K C' a ν)) = absVal ((ν : K) : Ω) :=
      IsCentredPt.absVal_map_of_isMonomial hC' hπ' (mem_chartSub.mp ν.2) h.mono
    rw [Valuation.map_mul, hν, mul_comm]
    exact hs i
  have hT := thetaStage_spec hC hC' ha h hβ.1 hx
  have hP := isAdmissiblePoint_extendPt_chartSubToHensel (K := K)
    (hC'.chartHenselSubring_le_integer fun i => (ha.absVal_eq i).le) hβ.1 hx
  have hPC : ∀ g, movedBase π' ν s (MvPolynomial.C g) = π' (chartPtIncl K C' a g) := fun g => by
    rw [movedBase, extendPt, MvPolynomial.eval₂Hom_C]
    exact hβ.2 (chartPtIncl K C' a g)
  refine ⟨fun c => ?_, hT.1, hP, hPC, fun f => hT.2.1 f,
    fun j => (hT.2.2 j).trans (hβ.2 (aPt C' a j))⟩
  have hc : ∀ D : Chart k κ, chartPtIncl K D a (chartSubOfK K D c) = algebraMap k _ c :=
    fun D => Subtype.ext (coe_chartSubOfK K D c)
  rw [← hc C]
  refine (hT.2.1 (chartSubOfK K C c)).trans ?_
  rw [h.const c _ hP]
  exact (hPC _).trans ((congrArg π' (hc C')).trans (π'.commutes c))

theorem movedPt_apply (f : (productChart C a).ring) :
    movedPt hC ha T ν π' s f = movedHom hC ha T ν π' s f := by
  rw [movedPt, dite_eq_left (movedHom_spec hC hC' ha h hπ' hs).1]
  rfl

/-- **The moved point is `T` on the ring of `C`**, at the base `π'` and `X_i ↦ π' ν · s_i`. -/
theorem movedPt_chartPtIncl (f : chartSub K C) :
    movedPt hC ha T ν π' s (chartPtIncl K C a f) = T (movedBase π' ν s) f :=
  (movedPt_apply hC hC' ha h hπ' hs _).trans ((movedHom_spec hC hC' ha h hπ' hs).2.2.2.2.1 f)

/-- **The moved point is `π'` on `a`.** -/
theorem movedPt_aPt (j : Fin N) : movedPt hC ha T ν π' s (aPt C a j) = π' (aPt C' a j) :=
  (movedPt_apply hC hC' ha h hπ' hs _).trans ((movedHom_spec hC hC' ha h hπ' hs).2.2.2.2.2 j)

/-- **The moved point is centred** at the coordinates of `C` and `a`. -/
theorem isCentredPt_movedPt : IsCentredPt (ptTuple hC a) (movedPt hC ha T ν π' s) := by
  obtain ⟨-, hσ, hP, hPC, hf, hj⟩ := movedHom_spec hC hC' ha h hπ' hs
  have e := movedPt_apply hC hC' ha h hπ' hs
  refine ⟨fun f _ => by rw [e]; exact hσ.1 (inclHens C a f),
    fun f hf' => by rw [e]; exact hσ.2 (inclHens C a f) hf', ?_⟩
  rintro (i | j)
  · let zi : chartSub K C := ⟨⟨C.z i, hC.model.localRing_subset (hC.z_mem i)⟩, hC.z_mem i⟩
    obtain ⟨y, hy, hTy⟩ := h.unit zi (C.dominates_self.2 i)
    have hy1 : absVal (y (movedBase π' ν s)) = 1 := by
      have h1 := (hy.absVal_sub_lt_and_le_one hP).1
      rw [map_one, ← Valuation.map_one (absVal (κ := κ))] at h1
      rw [Valuation.map_eq_of_sub_lt _ h1, Valuation.map_one]
    rw [e, show ptTuple hC a (Sum.inl i) = chartPtIncl K C a zi from rfl, hf zi, hTy _ hP,
      Valuation.map_mul, hy1, mul_one, hPC]
    exact IsCentredPt.absVal_map_of_isMonomial hC' hπ' (h.dom.ring_le (hC.z_mem i)) (h.dom.2 i)
  · rw [e, show ptTuple hC a (Sum.inr j) = aPt C a j from rfl, hj j]
    exact hπ'.2.2 (Sum.inr j)

end Moved

end Singularity.Charts.Tower
