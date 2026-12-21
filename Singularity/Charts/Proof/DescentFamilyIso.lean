/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentGaussInputs
import Singularity.Charts.Proof.PushSolve
import Singularity.Charts.Proof.TowerBasePoint

/-!
# The family isometry at the descent chart

On a descent push with later Gauss variables `(u, b)`, the flow of each family is realised by an
isometric `k`-automorphism `j` of `Ω` that is the family on the henselization of `K(a)`, fixes
`(u, b)` and sends the push parameter `τ = s' / u` to a zero `s` of the twist system. At the
identity descent point the family move is then `j`, or `j⁻¹` backwards.

* `Charts.Descent.LaterGauss.exists_extend_family`: the family flow extends over `K(u, b)`.
* `Charts.Descent.symm_eq_on_henselization`: the inverse agrees with the inverse family.
* `Charts.Descent.LaterGauss.exists_familyIso`: the family isometry.
* `Charts.Descent.LaterGauss.mφ_idPt_eq`: the family move of the identity descent point.

## The proof

The family flow is a generic flow over `(K, a)`, and `(u, b)` is Gauss over `K(a)`, so it
extends to an isometry `g₀` that agrees with the flow on `K(a)^h`, fixes `(u, b)` and maps the
henselization `F''` of `F' = K(u, b)(a)` onto itself (`Charts.IsGenericFlow.exists_extend_fixing`).
The parameter `τ` is Gauss over `F'`, hence over its limits `F''`, and the twist system has a
zero `s` that is Gauss over `F''`. Since `g₀` is isometric and maps `F''` into itself, `s` is a
Gauss tuple over the image of `F''` under `g₀`, and since `F''` has countable transcendence
degree, a large `Ω` has an isometric automorphism `j` equal to `g₀` on `F''` with `j τ = s`
(`Charts.IsLarge.exists_isIsometric_of_isGaussTuple`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

/-- An isometry equal to the family on the henselization of `K(a)` has inverse equal to the
inverse family there. -/
theorem symm_eq_on_henselization {t : Fin n} {g : Ω ≃+* Ω}
    (hg : ∀ x ∈ henselization (adjoinTuple K a), g x = (FF t).g x) :
    ∀ x ∈ henselization (adjoinTuple K a), g.symm x = (FF t).g.symm x := by
  intro x hx
  rw [← (FF t).image_henselization] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [RingEquiv.symm_apply_apply, ← hg y hy, RingEquiv.symm_apply_apply]

namespace LaterGauss

variable {P : PushView R} {G : LaterGauss P}

/-- **The family flow over the later variables.** A family flow extends to an isometry that
agrees with it on the henselization of `K(a)`, fixes `(u, b)` and maps the henselization of
`K(u, b)(a)` onto itself. -/
theorem exists_extend_family (hP : P.IsPush) (hG : G.IsLater) (hk : IsLarge k κ)
    (hK : Algebra.trdeg k K ≤ Cardinal.aleph0) (ha : IsGaussTuple K a fun _ => 1) (t : Fin n) :
    ∃ g : Ω ≃+* Ω, IsIsometric g ∧
      (∀ x ∈ henselization (adjoinTuple K a), g x = (FF t).g x) ∧ (∀ i, g (G.ub i) = G.ub i) ∧
      g '' henselization (adjoinTuple (adjoinTuple K G.ub) a) =
        henselization (adjoinTuple (adjoinTuple K G.ub) a) := by
  have hc : ∀ i, 0 < (Fin.cons (α := fun _ => ℝ≥0) P.r G.rb : Fin (G.m + 1) → ℝ≥0) i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hP.r_pos
    | succ i => simpa using (hG.rb_mem i).1
  obtain ⟨g, hg, hgg, hgb⟩ := (show IsGenericFlow IsIsometric K a (FF t).g from
    ⟨(FF t).isIsometric, (FF t).map_param, (FF t).image_henselization⟩).exists_extend_fixing
    hk hK (fun _ h => h) (fun g τ hg hτ _ z => (hg (τ z)).trans (hτ z)) ha hc
    (isGaussTuple_ub hP hG)
  exact ⟨g, hg.1, hgg, hgb, hg.2.2⟩

/-- **The family isometry.** On a descent push with later Gauss variables `(u, b)`, for each
family `t` there are a zero `(s, τ)` of the twist system of `t`, `τ = s' / u`, with
`|s_i| ≤ 1 / r`, and an isometric `k`-automorphism `j` of `Ω` that is the family on the
henselization of `K(a)`, fixes `(u, b)` and sends `τ` to `s`. -/
theorem exists_familyIso [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (hP : P.IsDescentPush)
    (hG : G.IsLater) (hk : IsLarge k κ) (hK : Algebra.trdeg k K ≤ Cardinal.aleph0)
    (ha : IsGaussTuple K a fun _ => 1) (t : Fin n) :
    ∃ s : Fin R.e → Ω,
      (∀ i, MvPolynomial.eval (Sum.elim s P.pushParam) (twistPoly p (R.c t) i) = 0) ∧
      (∀ i, absVal (s i) ≤ P.r⁻¹) ∧ ∃ j : Ω ≃ₐ[k] Ω, (∀ z, absVal (j z) = absVal z) ∧
        (∀ x ∈ henselization (adjoinTuple K a), j x = (FF t).g x) ∧
        (∀ i, j (G.ub i) = G.ub i) ∧ ∀ i, j (P.pushParam i) = s i := by
  set F' := adjoinTuple (adjoinTuple K G.ub) a
  set F'' := henselizationField F'
  obtain ⟨g₀, hg₀, hg₀K, hg₀b, hg₀F⟩ := exists_extend_family hP.toIsPush hG hk hK ha t
  have hKaF' : adjoinTuple K a ≤ F' := IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (fun _ hx => le_adjoinTuple _ a (le_adjoinTuple K G.ub hx))
    (Set.range_subset_iff.2 (mem_adjoinTuple _ a)))
  have hτ : IsGaussTuple F'' P.pushParam fun _ => P.r⁻¹ :=
    (isGaussTuple_pushParam hP hG).of_limit fun f hf ε hε => (mem_henselizationField.1 hf).2 ε hε
  obtain ⟨s, hz, hs, hsF⟩ := hP.toIsPush.isPushCoreView.exists_twistPoly_eq_zero_isGaussTuple
    (hKaF'.trans (le_henselizationField F')) hτ t
  have hg₀k : FixesGround k g₀ := fun c =>
    (hg₀K _ (subset_henselization _ (IntermediateField.algebraMap_mem _ c))).trans
      ((FF t).fixesGround c)
  let ψ : F'' →ₐ[k] Ω := (AlgEquiv.ofRingEquiv hg₀k : Ω →ₐ[k] Ω).comp F''.val
  have hψF : ψ.fieldRange ≤ F'' := fun x hx => by
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact mem_henselizationField.2 (hg₀F.subset ⟨y, mem_henselizationField.1 y.2, rfl⟩)
  have hF'' : Algebra.trdeg k F'' ≤ Cardinal.aleph0 := by
    rw [Monomialization.trdeg_eq_of_isAlgebraic (le_henselizationField _)
      fun y hy => (mem_henselizationField.1 hy).1.isIntegral.isAlgebraic]
    exact trdeg_adjoinTuple_le_aleph0 (trdeg_adjoinTuple_le_aleph0 hK G.ub) a
  obtain ⟨j, hj, hjF, hjs⟩ := hk.exists_isIsometric_of_isGaussTuple hF'' hτ
    (fun _ => inv_pos.2 hP.r_pos) (σ := (ψ : F'' →+* Ω)) fun Pol => by
      rw [(isGaussTuple_fieldRange_iff ψ s _).1 (hsF.mono hψF) Pol, gaussNorm]
      exact Finset.sup_congr rfl fun d _ => by
        rw [show ψ (Pol.coeff d) = g₀ (Pol.coeff d) from rfl, hg₀]
  have hjk : FixesGround k j := fun c => (hjF (algebraMap k F'' c)).trans (hg₀k c)
  refine ⟨s, hz, hs, AlgEquiv.ofRingEquiv hjk, hj, fun x hx => ?_, fun i => ?_, hjs⟩
  · exact (hjF ⟨x, henselizationField_mono hKaF' (mem_henselizationField.2 hx)⟩).trans
      (hg₀K x hx)
  · exact (hjF ⟨_, le_henselizationField F' (le_adjoinTuple _ a (mem_adjoinTuple K G.ub i))⟩).trans
      (hg₀b i)

/-- **The family move of the identity.** For `j` equal to the family on the henselization of
`K(a)`, the family move of the identity descent point in the direction `b` is `j`, or `j⁻¹`
for `b = false`, after the inclusion. -/
theorem mφ_idPt_eq {t : Fin n} {j : Ω ≃ₐ[k] Ω}
    (hj : ∀ x ∈ henselization (adjoinTuple K a), j x = (FF t).g x) (b : Bool) :
    R.mφ t b G.idPt.1 =
      ((cond b j j.symm : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (productChart R.C₁ a).ring.val := by
  have hb : ∀ x ∈ adjoinTuple K a, (cond b j j.symm : Ω ≃ₐ[k] Ω) x = (FF t).flow b x := by
    intro x hx
    cases b
    · exact symm_eq_on_henselization (g := (j : Ω ≃+* Ω)) hj x (subset_henselization _ hx)
    · exact hj x (subset_henselization _ hx)
  rw [show G.idPt.1 = R.basePt from AlgHom.ext fun f => (R.basePt_apply f).symm]
  exact chartPt_ext R.mono.1.toIsRegularLocalChart
    (fun f => (R.mφ_basePt t b _).trans (hb _ (le_adjoinTuple K a (f : K).2)).symm)
    fun i => (R.mφ_basePt t b _).trans (hb _ (mem_adjoinTuple K a i)).symm

end LaterGauss

end Descent

end

end Singularity.Charts
