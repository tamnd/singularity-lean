/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushCloseLift
import Singularity.Charts.Proof.PushCorank
import Singularity.Charts.Proof.PushFullInputs
import Singularity.Charts.Proof.PushJacobianBound
import Singularity.Charts.Proof.PushUniformNear

/-!
# Nearness of two points of a push

Let `P` be a push over a tower record `R`, and `W`, `Y` two close points of the product chart of
`C₁`, where `Y` agrees on the ring of `C₁` in `K` with an embedding `Q′` of `K(u)` that has the
absolute values of `Q`. Then `W` comes from an embedding `W′` of `K` that is uniformly near `Q′` on
`K`. Along the way, two embeddings of `F(z)` that fix `z` and are near on `F` are near on `F(z)`
when `z` is Gauss over the image of the first.

Local monomialization of `K` and of `Q(K(u))` and the Gauss property of `a` over `K` are
hypotheses of the statements here; the later parts of item C-S4 supply them.

## Main statements

* `Charts.absVal_sub_le_of_near_adjoinTuple₂`: nearness of two embeddings on `F(z)`.
* `Charts.Descent.PushView.IsPushCoreView.exists_near_of_close`: a point close to one that agrees
  with `Q′` on `C₁` comes from an embedding of `K` near `Q′`.

## The proofs

For the first statement, a polynomial `P` over `F` moves by at most `θ |σ₁ P_d| |z|^d` in each
term, and `|σ₁ P(z)| = max_d |P_d| ρ^d` bounds all of them; quotients of polynomials then follow
from `Charts.absVal_div_sub_div_le`. For the second, `W` on the ring of `C₁` is close to `Q′`, so
`Charts.closeImpliesUniformlyNear_of` makes it uniformly near `Q′` there, with the inputs of the
push from `Charts.Descent.PushView.IsPushCoreView.isPushSeries` and
`Charts.pushedJacobianBound_of_isGaussTuple`. Nearness makes `W` injective on `chartSub K C₁`, so it
extends to the fraction field `K`, and `Charts.Tower.pointNear_of_chartSub` carries the bound to
all of `K`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **Nearness of two embeddings on `F(z)`.** If `z` is Gauss of radii `ρ` over `σ₁(F)` and
`σ₁ σ₂` fix `z` with `|σ₂ f - σ₁ f| ≤ θ |σ₁ f|` on `F`, `θ < 1`, the same holds on `F(z)`. -/
theorem absVal_sub_le_of_near_adjoinTuple₂ {F : IntermediateField k Ω} {ι : Type*} {z : ι → Ω}
    {ρ : ι → ℝ≥0} (σ₁ σ₂ : adjoinTuple F z →ₐ[k] Ω)
    (hz : ∀ P : MvPolynomial ι F, absVal (MvPolynomial.eval₂ ((σ₁ : adjoinTuple F z →+* Ω).comp
      (IntermediateField.inclusion (le_adjoinTuple F z)).toRingHom) z P) = gaussNorm P ρ)
    {θ : ℝ≥0} (hθ : θ < 1)
    (hF : ∀ f : F, absVal (σ₂ (IntermediateField.inclusion (le_adjoinTuple F z) f) -
      σ₁ (IntermediateField.inclusion (le_adjoinTuple F z) f)) ≤
      θ * absVal (σ₁ (IntermediateField.inclusion (le_adjoinTuple F z) f)))
    (h₁ : ∀ i, σ₁ ⟨z i, mem_adjoinTuple F z i⟩ = z i)
    (h₂ : ∀ i, σ₂ ⟨z i, mem_adjoinTuple F z i⟩ = z i) (x : adjoinTuple F z) :
    absVal (σ₂ x - σ₁ x) ≤ θ * absVal (σ₁ x) := by
  classical
  set i₀ : F →+* adjoinTuple F z := (IntermediateField.inclusion (le_adjoinTuple F z)).toRingHom
  set g : ι → adjoinTuple F z := fun i => ⟨z i, mem_adjoinTuple F z i⟩
  have hv : ∀ P : MvPolynomial ι F,
      ((MvPolynomial.eval₂ i₀ g P : adjoinTuple F z) : Ω) = MvPolynomial.aeval z P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C f => rw [MvPolynomial.eval₂_C, MvPolynomial.aeval_C]; rfl
    | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, ← hp, ← hq]; rfl
    | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X, ← hp]; rfl
  have hσ : ∀ σ : adjoinTuple F z →ₐ[k] Ω, (∀ i, σ (g i) = z i) → ∀ P : MvPolynomial ι F,
      σ (MvPolynomial.eval₂ i₀ g P) =
        MvPolynomial.eval₂ ((σ : adjoinTuple F z →+* Ω).comp i₀) z P := by
    intro σ hσz P
    have h := MvPolynomial.eval₂_comp_left (σ : adjoinTuple F z →+* Ω) i₀ g P
    have hg : ((σ : adjoinTuple F z →+* Ω) ∘ g) = z := funext hσz
    rw [hg] at h
    exact h
  have hzi : ∀ i, absVal (z i) = ρ i := fun i => by
    have h := hz (MvPolynomial.X i)
    rwa [MvPolynomial.eval₂_X, gaussNorm_X] at h
  have hc : ∀ c : F, absVal (((σ₁ : adjoinTuple F z →+* Ω).comp i₀) c) = absVal (c : Ω) :=
    fun c => by
      have h := hz (MvPolynomial.C c)
      rwa [MvPolynomial.eval₂_C, gaussNorm_C] at h
  -- On polynomials: each term moves by at most `θ |σ₁ P_d| ρ^d ≤ θ ‖P‖_ρ = θ |σ₁ P(z)|`.
  have hpoly : ∀ P : MvPolynomial ι F, absVal (σ₂ (MvPolynomial.eval₂ i₀ g P) -
      σ₁ (MvPolynomial.eval₂ i₀ g P)) ≤ θ * absVal (σ₁ (MvPolynomial.eval₂ i₀ g P)) := by
    intro P
    rw [hσ σ₂ h₂, hσ σ₁ h₁, hz P, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
      ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le absVal fun d hd => ?_
    have hprod : ∏ i ∈ d.support, absVal (z i ^ d i) = d.prod fun i e => ρ i ^ e :=
      Finset.prod_congr rfl fun i _ => by rw [map_pow, hzi]
    rw [← sub_mul, map_mul, map_prod, hprod]
    calc _ ≤ θ * absVal (((σ₁ : adjoinTuple F z →+* Ω).comp i₀) (P.coeff d)) *
          d.prod (fun i e => ρ i ^ e) := mul_le_mul_of_nonneg_right (hF (P.coeff d)) zero_le
      _ = θ * (absVal ((P.coeff d : F) : Ω) * d.prod fun i e => ρ i ^ e) := by
          rw [hc, mul_assoc]
      _ ≤ θ * gaussNorm P ρ := mul_le_mul_of_nonneg_left (Finset.le_sup
          (f := fun d => absVal ((P.coeff d : F) : Ω) * d.prod fun i e => ρ i ^ e) hd) zero_le
  obtain ⟨P, Q, -, hx⟩ := exists_eq_div_of_mem_adjoinTuple x.2
  have hx' : x = MvPolynomial.eval₂ i₀ g P / MvPolynomial.eval₂ i₀ g Q := by
    apply Subtype.ext
    rw [IntermediateField.coe_div, hv, hv]
    exact hx
  rw [hx', map_div₀, map_div₀]
  exact absVal_div_sub_div_le hθ (hpoly P) (hpoly Q)

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- A point close to one that agrees with `Q′` on `C₁` comes from an embedding of `K` near `Q′`. -/
theorem exists_near_of_close (hLM : HasLM K) (hLMQ : HasLM P.Q.fieldRange)
    (ha : IsGaussTuple K a fun _ => 1) {W Y : ChartPt R.C₁ a} (hWY : R.Close W Y)
    (Q' : adjoinTuple K ![P.u] →ₐ[k] Ω) (hQ' : ∀ x, absVal (Q' x) = absVal (P.Q x))
    (hY : ∀ f : chartSub K R.C₁, Y (chartPtIncl K R.C₁ a f) =
      Q' (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f : K))) :
    ∃ θ' < (1 : ℝ≥0), ∃ W' : K →ₐ[k] Ω,
      (∀ f : chartSub K R.C₁, W' (f : K) = W (chartPtIncl K R.C₁ a f)) ∧
      ∀ x : K, absVal (W' x - Q' (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) x)) ≤
        θ' * absVal (Q' (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) x)) := by
  obtain ⟨hW1, hWξ, -⟩ := (R.close_def _ _).1 hWY
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : R.C₁.ring →ₐ[k] (Monomialization.productChart R.C₁ a).ring,
      ∀ f, (i₁ f : Ω) = f :=
    ⟨Subalgebra.inclusion Monomialization.ring_le_productChart, Subalgebra.coe_inclusion _⟩
  -- `Y` is `Q′` on the ring of `C₁`.
  have hYQ : ∀ (f : R.C₁.ring) (g : adjoinTuple K ![P.u]), (g : Ω) = f → Y (i₁ f) = Q' g := by
    intro f g hg
    let f' : chartSub K R.C₁ :=
      ⟨⟨f, Chart.ring_subset_of_model_subset R.mono.1.model.2.1 f.2⟩, mem_chartSub.2 f.2⟩
    exact (congrArg Y (Subtype.ext ((hi₁ f).trans (coe_chartPtIncl K R.C₁ a f').symm))).trans
      ((hY f').trans (congrArg Q' (Subtype.ext hg.symm :
        IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f' : K) = g)))
  have hu1 : absVal P.u < 1 :=
    (by simpa using hP.isGaussTuple_us.absVal_eq 0 : absVal P.u = P.r).trans_lt hP.r_lt_one
  -- So `W` is uniformly near `Q′` on the ring of `C₁`.
  obtain ⟨θ', hθ', hnear⟩ := closeImpliesUniformlyNear_of (F := adjoinTuple K a) hLM R.mono.1
    R.mono.2.2.1.toIsRegularLocalChart R.θ_lt R.ring_C₁_subset_C₃ R.isMonomial_C₃_of_C₁
    (hP.Q_u (adjoinParam K P.u) rfl) hP.absVal_Q_of_isMonomial
    (by obtain ⟨_, _, h⟩ := hP.isPushSeries; exact ⟨_, _, _, _, _, _, h⟩)
    hP.absVal_Q_le_one hu1 hLMQ (pushedJacobianBound_of_isGaussTuple ha fun _ => one_pos) Q' hQ'
    (W.comp i₁) (fun f g hg => by rw [AlgHom.comp_apply, ← hYQ f g hg]; exact hW1 (i₁ f))
    fun l f g hf hg => by
      rw [AlgHom.comp_apply, ← hYQ f g hg, show i₁ f = coordPt R.mono.1.toIsRegularLocalChart a l
        from Subtype.ext ((hi₁ f).trans hf)]
      exact hWξ l
  have hφ : ∀ f : chartSub K R.C₁, absVal (W (chartPtIncl K R.C₁ a f) -
      Q' (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f : K))) ≤
      θ' * absVal (Q' (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f : K))) := by
    intro f
    have h := hnear ⟨_, mem_chartSub.1 f.2⟩
      (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (f : K)) rfl
    rwa [AlgHom.comp_apply, show i₁ ⟨_, mem_chartSub.1 f.2⟩ = chartPtIncl K R.C₁ a f from
      Subtype.ext ((hi₁ _).trans (coe_chartPtIncl K R.C₁ a f).symm)] at h
  -- Nearness makes `W` injective on `chartSub K C₁`, so it extends to `K`.
  have hinj : Function.Injective
      ((W : (Monomialization.productChart R.C₁ a).ring →+* Ω).comp (chartPtIncl K R.C₁ a)) :=
    (injective_iff_map_eq_zero _).2 fun f hf => by
      change W (chartPtIncl K R.C₁ a f) = 0 at hf
      have h := absVal_eq_of_sub_le_mul hθ' (hφ f)
      rw [hf, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero, map_eq_zero] at h
      exact Subtype.ext h
  have := isFractionRing_chartSub R.mono.1.toIsRegularLocalChart
  let W' : K →ₐ[k] Ω :=
    { IsFractionRing.lift hinj with
      commutes' := fun c => by
        change IsFractionRing.lift hinj (algebraMap (chartSub K R.C₁) K (chartSubOfK K R.C₁ c)) = _
        rw [IsFractionRing.lift_algebraMap]
        exact (congrArg W (Subtype.ext (coe_chartSubOfK K R.C₁ c) :
          chartPtIncl K R.C₁ a (chartSubOfK K R.C₁ c) = algebraMap k _ c)).trans (W.commutes c) }
  have hW' : ∀ f : chartSub K R.C₁, (W' : K →+* Ω) (f : K) = W (chartPtIncl K R.C₁ a f) :=
    fun f => IsFractionRing.lift_algebraMap hinj f
  refine ⟨θ', hθ', W', hW', fun x => pointNear_of_chartSub R.mono.1.toIsRegularLocalChart hθ'
    (P := (Q' : adjoinTuple K ![P.u] →+* Ω).comp
      (IntermediateField.inclusion (le_adjoinTuple K ![P.u])).toRingHom)
    (P' := (W' : K →+* Ω)) (fun f => ?_) x⟩
  rw [hW' f]
  exact hφ f

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
