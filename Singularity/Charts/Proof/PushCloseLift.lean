/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.ModelLarge
import Singularity.Charts.Letter.GoodRadius.Slack
import Singularity.Charts.Proof.GaussExtend
import Singularity.Charts.Proof.PushLetterMove

/-!
# A point close to the base point is isometric

Let `P` be a push over a tower record `R`, with `τ = s′ / u`. A point `W` of the product chart of
`C₁` that is close to the base point is `j` after the inclusion of the product chart of `C₂`,
for an isometric `k`-automorphism `j` of `Ω` that fixes `τ`. Along the way, an embedding of `K(a)`
fixing `a` that is near the inclusion on `K` is near it on `K(a)`, and a Gauss tuple over a field
stays Gauss, in evaluated form, over a near image.

The large model, local monomialization of `K`, the Gauss property of `a` over `K` and the bound
`trdeg K(a) ≤ ℵ₀` are hypotheses here. They are discharged where this file is used: in the
assembly of the push core and in the construction of the flows of a push.

## Main statements

* `Charts.absVal_sub_le_of_near_adjoinTuple`: nearness on `K(a)`.
* `Charts.absVal_eval₂_eq_gaussNorm_of_near`: Gauss tuples over a near image, evaluated.
* `Charts.Tower.TowerData.eq_restrictChartPt_comp`: a point given by an automorphism on `K(a)`.
* `Charts.Descent.PushView.IsPushCoreView.exists_isometry_of_close`: a point close to the base
  point is an isometric automorphism fixing `τ`.
* `Charts.Descent.PushView.IsPushCoreView.exists_mΘ_eq_of_close`: the letter move at such a point.

## The proofs

The ring of `C₁` part of `W` is near the inclusion, with bound `θ < ε ^ 4` on the coordinates for
`ε` the log Jacobian bound of `C₁`, so it lifts to `P₁ : K → Ω` with `|P₁ f - f| ε ≤ θ |f|`
(`Charts.exists_lift_of_near`). Then `a` stays Gauss over `P₁(K)`, `P₁` extends to `K(a)` with
`a ↦ a`, the extension is near the inclusion on `K(a)`, so `τ` stays Gauss over its image, and the
large model gives `j` (`Charts.IsLarge.exists_isIsometric_of_isGaussTuple`). The letter move is
then `Charts.Descent.PushView.IsPushCoreView.mΘ_comp_isometry`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **Nearness on `K(a)`.** Let `a` be a Gauss tuple of radius `1` over `K` and `φ` a
`k`-embedding of `K(a)` fixing `a` with `|φ f - f| ≤ θ |f|` on `K`, `θ < 1`; then
`|φ x - x| ≤ θ |x|` on `K(a)`. -/
theorem absVal_sub_le_of_near_adjoinTuple {K : IntermediateField k Ω} {ι : Type*}
    {a : ι → Ω} (ha : IsGaussTuple K a fun _ => 1) (φ : adjoinTuple K a →ₐ[k] Ω)
    {θ : ℝ≥0} (hθ : θ < 1)
    (hK : ∀ f : K, absVal (φ (IntermediateField.inclusion (le_adjoinTuple K a) f) - (f : Ω)) ≤
      θ * absVal (f : Ω))
    (ha' : ∀ i, φ ⟨a i, mem_adjoinTuple K a i⟩ = a i) (x : adjoinTuple K a) :
    absVal (φ x - (x : Ω)) ≤ θ * absVal (x : Ω) := by
  classical
  set i₀ : K →+* adjoinTuple K a := (IntermediateField.inclusion (le_adjoinTuple K a)).toRingHom
  set g : ι → adjoinTuple K a := fun i => ⟨a i, mem_adjoinTuple K a i⟩
  -- A polynomial over `K` evaluated at `a` inside `K(a)`.
  have hv : ∀ P : MvPolynomial ι K,
      ((MvPolynomial.eval₂ i₀ g P : adjoinTuple K a) : Ω) = MvPolynomial.aeval a P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C f => rw [MvPolynomial.eval₂_C, MvPolynomial.aeval_C]; rfl
    | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, ← hp, ← hq]; rfl
    | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X, ← hp]; rfl
  have hφ : ∀ P : MvPolynomial ι K, φ (MvPolynomial.eval₂ i₀ g P) =
      MvPolynomial.eval₂ ((φ : adjoinTuple K a →+* Ω).comp i₀) a P := by
    intro P
    have h := MvPolynomial.eval₂_comp_left (φ : adjoinTuple K a →+* Ω) i₀ g P
    have hg : ((φ : adjoinTuple K a →+* Ω) ∘ g) = a := funext ha'
    rw [hg] at h
    exact h
  -- On polynomials: each coefficient moves by at most `θ |P_d|`, and `|P(a)| = max |P_d|`.
  have hpoly : ∀ P : MvPolynomial ι K, absVal (φ (MvPolynomial.eval₂ i₀ g P) -
      MvPolynomial.aeval a P) ≤ θ * absVal (MvPolynomial.aeval a P) := by
    intro P
    rw [ha P, hφ, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
      ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le absVal fun d hd => ?_
    have hprod : ∏ i ∈ d.support, absVal (a i ^ d i) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [map_pow, ha.absVal_eq i]; exact one_pow _
    rw [← sub_mul, map_mul, map_prod, hprod, mul_one]
    refine (hK (P.coeff d)).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    refine le_trans (le_of_eq ?_) (Finset.le_sup hd)
    simp [Finsupp.prod]
  obtain ⟨P, Q, -, hx⟩ := exists_eq_div_of_mem_adjoinTuple x.2
  have hx' : x = MvPolynomial.eval₂ i₀ g P / MvPolynomial.eval₂ i₀ g Q := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, hv, hv]
    exact hx
  rw [hx', map_div₀, IntermediateField.coe_div, hv, hv]
  exact absVal_div_sub_div_le hθ (hpoly P) (hpoly Q)

/-- **Gauss tuples over a near image, evaluated.** If `τ` is a Gauss tuple of radii `c` over `F`
and `φ` is a `k`-embedding of `F` with `|φ x - x| ≤ θ |x|`, `θ < 1`, then
`|P^φ(τ)| = ‖P‖_c` for every polynomial `P` over `F`. -/
theorem absVal_eval₂_eq_gaussNorm_of_near {F : IntermediateField k Ω} {ι : Type*}
    {τ : ι → Ω} {c : ι → ℝ≥0} (hτ : IsGaussTuple F τ c) (φ : F →ₐ[k] Ω) {θ : ℝ≥0}
    (hθ : θ < 1) (hn : ∀ x : F, absVal (φ x - (x : Ω)) ≤ θ * absVal (x : Ω))
    (P : MvPolynomial ι F) :
    absVal (MvPolynomial.eval₂ (φ : F →+* Ω) τ P) = gaussNorm P c := by
  have hval : ∀ y : F, absVal (φ y) = absVal (y : Ω) := fun y =>
    absVal_eq_of_sub_le_mul hθ (hn y)
  rw [(isGaussTuple_fieldRange_iff φ τ c).1 (hτ.of_near φ hθ hn) P, gaussNorm]
  exact Finset.sup_congr rfl fun d _ => by rw [hval]

/-- `j` after the inclusion of the product chart of `C'`, restricted to the product chart of `C`,
is `j` on the product chart of `C`. -/
theorem Tower.restrictChartPt_comp_val_apply {C C' : Chart k κ} {N : ℕ} {a : Fin N → Ω}
    (h : C.ring ≤ C'.ring) (j : Ω →ₐ[k] Ω) (f : (Monomialization.productChart C a).ring) :
    Tower.restrictChartPt (j.comp (Monomialization.productChart C' a).ring.val) h f = j f :=
  (Tower.restrictChartPt_apply _ h f).trans ((AlgHom.comp_apply _ _ _).trans
    (congrArg j ((Subalgebra.val_apply _ _).trans (Subtype.coe_mk _ _))))

namespace Tower.TowerData

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} (R : TowerData p K a FF ℓA)

/-- A point `W` of the product chart of `C₁` that agrees with an embedding `σ` of `K(a)` fixing
`a` is `j` after the inclusion of the product chart of `C₂`, for each `j` equal to `σ` on `K(a)`. -/
theorem eq_restrictChartPt_comp (W : ChartPt R.C₁ a) (σ : adjoinTuple K a →ₐ[k] Ω)
    (j : Ω →ₐ[k] Ω) (hj : ∀ x : adjoinTuple K a, j x = σ x)
    (hW : ∀ f : chartSub K R.C₁,
      W (chartPtIncl K R.C₁ a f) = σ (IntermediateField.inclusion (le_adjoinTuple K a) (f : K)))
    (hWa : ∀ i, W (aPt R.C₁ a i) = a i) (hσa : ∀ i, σ ⟨a i, mem_adjoinTuple K a i⟩ = a i) :
    W = restrictChartPt (j.comp (Monomialization.productChart R.C₂ a).ring.val)
      (R.h₂ true).dom.ring_le := by
  refine chartPt_ext R.mono.1.toIsRegularLocalChart (fun f => ?_) fun i => ?_
  · rw [hW f, ← hj, IntermediateField.coe_inclusion, restrictChartPt_comp_val_apply,
      coe_chartPtIncl]
  · rw [hWa i, restrictChartPt_comp_val_apply, coe_aPt]
    exact ((hj ⟨a i, mem_adjoinTuple K a i⟩).trans (hσa i)).symm

end Tower.TowerData

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **A close point is isometric.** On a push, with `τ = s′ / u`, a point `W` of the product chart
of `C₁` close to the base point is `j` after the inclusion of the product chart of `C₂`, for an
isometric `k`-automorphism `j` of `Ω` that fixes `τ`. -/
theorem exists_isometry_of_close (hLM : HasLM K) (hk : IsLarge k κ)
    (ha : IsGaussTuple K a fun _ => 1) (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0)
    {W : ChartPt R.C₁ a} (hW : R.Close R.basePt W) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, absVal (j z) = absVal z) ∧ (∀ i, j (P.s' i / P.u) = P.s' i / P.u) ∧
      W = restrictChartPt ((j : Ω →ₐ[k] Ω).comp (Monomialization.productChart R.C₂ a).ring.val)
        (R.h₂ true).dom.ring_le := by
  obtain ⟨hW1, hWξ, hWa⟩ := (R.close_def _ _).1 hW
  have hC₁ := R.mono.1.toIsRegularLocalChart
  set ε := Bridge.logJacInf K R.C₁
  have hθ : R.θ < ε ^ 4 := R.θ_lt
  have hε0 : 0 < ε := pos_iff_ne_zero.2 fun h0 => by simp [h0] at hθ
  have hε1 : ε ≤ 1 := csInf_le (OrderBot.bddBelow _) (Bridge.one_mem_logJacInf_set R.mono.1)
  have hθ2 : R.θ < ε ^ 2 := hθ.trans_le (pow_le_pow_of_le_one zero_le hε1 (by norm_num))
  have hθ' : R.θ / ε < 1 :=
    (div_lt_one hε0).2 (hθ.trans_le (pow_le_of_le_one zero_le hε1 (by norm_num)))
  -- The part of `W` on the ring of `C₁` lifts to `K`.
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : R.C₁.ring →ₐ[k] (Monomialization.productChart R.C₁ a).ring,
      ∀ f, (i₁ f : Ω) = f :=
    ⟨Subalgebra.inclusion Monomialization.ring_le_productChart, Subalgebra.coe_inclusion _⟩
  have hi₁' : ∀ x (h : x ∈ R.C₁.ring), (i₁ ⟨x, h⟩ : Ω) = x := fun x h => hi₁ ⟨x, h⟩
  have hb : ∀ f, R.basePt (i₁ f) = (f : Ω) := fun f => (R.basePt_apply _).trans (hi₁ f)
  have hξ : ∀ l (h : R.C₁.coord l ∈ R.C₁.ring), i₁ ⟨_, h⟩ = coordPt hC₁ a l := fun l h =>
    Subtype.ext ((hi₁' _ h).trans (coe_coordPt hC₁ a l).symm)
  obtain ⟨P₁, hP₁R, hP₁⟩ := exists_lift_of_near hC₁ hε0 hε1
    (Letter.forall_exists_dominates_logJacInf_le_absVal_det hLM hC₁) hθ2 (W.comp i₁)
    (fun f => by
      rw [AlgHom.comp_apply, ← hb f, Valuation.map_sub_swap]
      exact hW1 (i₁ f))
    fun l h => by
      rw [AlgHom.comp_apply, hξ l h, ← coe_coordPt hC₁ a l, ← R.basePt_apply (coordPt hC₁ a l),
        Valuation.map_sub_swap]
      exact hWξ l
  have hn : ∀ f : K, absVal (P₁ f - (f : Ω)) ≤ R.θ / ε * absVal (f : Ω) := fun f => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0]
    exact hP₁ f
  -- Extend to `K(a)` with `a ↦ a`, and move `τ` by the large model.
  obtain ⟨P₂, hP₂K, hP₂a⟩ := exists_extend_adjoinTuple_of_isGaussTuple (fun _ => one_pos) ha P₁
    (ha.of_near P₁ hθ' hn)
  have hn₂ := absVal_sub_le_of_near_adjoinTuple ha P₂ hθ' (fun f => by rw [hP₂K]; exact hn f) hP₂a
  obtain ⟨j, hj, hjF, hjτ⟩ := hk.exists_isIsometric_of_isGaussTuple hF hP.isGaussTuple_div_u
    (fun _ => inv_pos.2 hP.r_pos)
    (absVal_eval₂_eq_gaussNorm_of_near hP.isGaussTuple_div_u P₂ hθ' hn₂)
  let jA : Ω ≃ₐ[k] Ω := AlgEquiv.ofRingEquiv (f := j) fun c =>
    (hjF (algebraMap k _ c)).trans (P₂.commutes c)
  refine ⟨jA, hj, hjτ, R.eq_restrictChartPt_comp W P₂ (jA : Ω →ₐ[k] Ω) (fun x => hjF x)
    (fun f => ?_) (fun i => (hWa i).symm.trans ((R.basePt_apply _).trans (coe_aPt _ _ _))) hP₂a⟩
  have hf : chartPtIncl K R.C₁ a f = i₁ ⟨((f : K) : Ω), mem_chartSub.1 f.2⟩ :=
    Subtype.ext ((coe_chartPtIncl K R.C₁ a f).trans (hi₁' _ _).symm)
  exact (congrArg W hf).trans ((AlgHom.comp_apply W i₁ _).symm.trans
    ((hP₁R _ (mem_chartSub.1 f.2) (f : K).2).symm.trans (hP₂K f).symm))

/-- **The letter move at a close point.** On a push, with `τ = s′ / u`, the letter move with
parameter `τ` at a point close to the base point is `j ∘ π₁` for an isometric `k`-automorphism
`j` of `Ω`, for every `π₁` that is `Q` on the ring of `C₁` in `K` and fixes `a`. -/
theorem exists_mΘ_eq_of_close (hLM : HasLM K) (hk : IsLarge k κ)
    (ha : IsGaussTuple K a fun _ => 1) (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0)
    {W : ChartPt R.C₁ a} (hW : R.Close R.basePt W) (π₁ : ChartPt R.C₁ a)
    (hK : ∀ f : chartSub K R.C₁, π₁ (chartPtIncl K R.C₁ a f) = P.QK (f : K))
    (ha₁ : ∀ i, π₁ (aPt R.C₁ a i) = a i) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, absVal (j z) = absVal z) ∧
      R.mΘ true (fun i => P.s' i / P.u) W = (j : Ω →ₐ[k] Ω).comp π₁ := by
  obtain ⟨j, hj, hjτ, rfl⟩ := hP.exists_isometry_of_close hLM hk ha hF hW
  exact ⟨j, hj, (congrArg (fun s => R.mΘ true s _) (funext fun i => (hjτ i).symm)).trans
    (hP.mΘ_comp_isometry (j : Ω →ₐ[k] Ω) hj π₁ hK ha₁)⟩

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
