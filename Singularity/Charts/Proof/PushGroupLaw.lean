/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushCentred
import Singularity.Charts.Proof.PushGround
import Singularity.Charts.Proof.PushLetterIsometry
import Singularity.Charts.Proof.PushNearClose

/-!
# The group law of the pushed letter flow

Let `P` be a push over a tower record `R` over `(K, a)`, and let `g` be an isometric automorphism
of `Ω` that fixes `k`, `u` and `(a, c)` and is the lift `T₂` at `c / u` over `Q` on the ring of
`C₁`. Then `g` has a group law over the later field `Q(K(u))` and the tuple `(a, c)`, with
constant `0`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.hasGroupLaw_gΘ`: the group law over `Q(K(u))`.
* `Charts.Configuration.hasGroupLaw_gΘ`: the same over the later field `Q(K₀)(Q(T), u)`.

## The proofs

Take the centred point `π` on `C₂` that is `Q` on `K` and fixes `a`. On the product chart of
`C₁`, `g ∘ π` is the move `mΘ` at `π` with parameter `c / u`. Let the moves by `a′`, `a″` and
`a′ + a″` be given by isometries `j₁`, `j₂` and `j₃`. Then `j₂ ∘ g ∘ Q` and `j₃ ∘ g ∘ Q` on the
ring of `C₁` are the two sides of the relation `close_add` at `j₁ ∘ π`, with parameters `j₁ (c / u)`
and `j₂ (c / u)`. A point close to one that is `j₃ ∘ g ∘ Q` comes from an embedding of `K` near
`j₃ ∘ g ∘ Q`, and this embedding is `j₂ ∘ g ∘ Q`, since `K` is the fraction field of the ring of
`C₁`. Nearness on `Q(K)` then passes to `Q(K)(u)`, over which `u` is Gauss of radius `r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A ring automorphism of `Ω` that fixes `k`, as a `k`-algebra map. -/
private noncomputable def algOf (j : Ω ≃+* Ω) (hj : FixesGround k j) : Ω →ₐ[k] Ω :=
  { (j : Ω →+* Ω) with commutes' := hj }

private theorem algOf_apply (j : Ω ≃+* Ω) (hj : FixesGround k j) (z : Ω) : algOf j hj z = j z :=
  rfl

namespace Tower.TowerData

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} (R : TowerData p K a FF ℓA)

/-- Centred points of the product chart of `C₂` that agree on the ring of `C₂` have the same
moves on the ring of `C₁`. -/
private theorem mΘ_congr {ψ ψ' : ChartPt R.C₂ a}
    (hψ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ)
    (hψ' : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) ψ')
    (h : ∀ r : chartSub K R.C₂, ψ (chartPtIncl K R.C₂ a r) = ψ' (chartPtIncl K R.C₂ a r))
    {s : Fin R.e → Ω} (hs : ∀ i, absVal (s i) ≤ R.ρ) (f : chartSub K R.C₁) :
    R.mΘ true s (restrictChartPt ψ (R.h₂ true).dom.ring_le) (chartPtIncl K R.C₁ a f) =
      R.mΘ true s (restrictChartPt ψ' (R.h₂ true).dom.ring_le) (chartPtIncl K R.C₁ a f) := by
  have hc : (ψ : _ →+* Ω).comp (chartPtIncl K R.C₂ a) =
      (ψ' : _ →+* Ω).comp (chartPtIncl K R.C₂ a) := RingHom.ext h
  rw [R.mΘ_eq ψ hψ true s hs f, R.mΘ_eq ψ' hψ' true s hs f, hc, h R.ν₂]

end Tower.TowerData

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The group law of the pushed letter flow.** An isometric automorphism `g` of `Ω` fixing `k`,
`u` and `(a, c)`, and equal to the lift `T₂` at `c / u` over `Q` on the ring of `C₁`, has a group
law over `Q(K(u))` and `(a, c)`, with constant `0`. -/
theorem hasGroupLaw_gΘ (hLM : HasLM K) (hLMQ : HasLM P.Q.fieldRange)
    (ha : IsGaussTuple K a fun _ => 1) {g : Ω ≃+* Ω} (hg : IsIsometric g ∧ FixesGround k g)
    (hgu : g P.u = P.u)
    (hgeq : ∀ f : chartSub K R.C₁, g (P.QK (f : K)) = R.T₂ true (extendPt (restrictPt P.QK R.C₂)
      fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f)
    (hgfix : ∀ i, g (Fin.append a P.c i) = Fin.append a P.c i) :
    HasGroupLaw P.Q.fieldRange (Fin.append a P.c) g := by
  obtain ⟨π, hπ, hπK, hπa⟩ := hP.exists_centredPt ha
  have hC₁ := R.mono.1.toIsRegularLocalChart
  have hle : R.C₁.ring ≤ R.C₂.ring := (R.h₂ true).dom.ring_le
  set G := algOf g hg.2 with hGdef
  have hπ₁K : ∀ f : chartSub K R.C₁,
      restrictChartPt π hle (chartPtIncl K R.C₁ a f) = P.QK (f : K) := fun f =>
    (restrictChartPt_apply π hle _).trans (hπK (chartSubIncl K hle f))
  have hQKL : ∀ x : K, P.QK x ∈ P.Q.fieldRange := fun x =>
    AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion (le_adjoinTuple K ![P.u]) x, rfl⟩
  have huL : P.u ∈ P.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨adjoinParam K P.u, hP.Q_u _ rfl⟩
  have hkL : ∀ c : k, algebraMap k Ω c ∈ P.Q.fieldRange := P.Q.fieldRange.algebraMap_mem
  have hu : absVal P.u = P.r := by
    simpa only [PushView.tuple, PushView.radii, Fin.cons_zero] using hP.gauss.absVal_eq 0
  have hτ : ∀ i, absVal (P.c i / P.u) ≤ R.ρ := fun i => by
    have h := hP.gauss.absVal_eq (Fin.natAdd R.e i).succ
    simp only [PushView.tuple, PushView.radii, Fin.cons_succ, Fin.append_right,
      Pi.one_apply] at h
    rw [map_div₀, hu, h, one_div]
    exact hP.inv_r_lt_ρ.le
  -- On the product chart of `C₁`, `g ∘ π` is the move at `π` with parameter `c / u`.
  have hG : G.comp (restrictChartPt π hle) =
      R.mΘ true (fun i => P.c i / P.u) (restrictChartPt π hle) := by
    refine chartPt_ext hC₁ (fun f => ?_) fun i => ?_
    · rw [R.mΘ_eq π hπ true _ hτ f]
      have hpt : extendPt ((π : _ →+* Ω).comp (chartPtIncl K R.C₂ a))
            (fun i => π (chartPtIncl K R.C₂ a R.ν₂) * (P.c i / P.u)) =
          extendPt (restrictPt P.QK R.C₂) fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u) := by
        rw [show (π : _ →+* Ω).comp (chartPtIncl K R.C₂ a) = restrictPt P.QK R.C₂ from
          RingHom.ext hπK, hπK R.ν₂]
        rfl
      exact (congrArg G (hπ₁K f)).trans
        ((hgeq f).trans (congrArg (fun φ => R.T₂ true φ f) hpt).symm)
    · have hlev := R.lev_anti (by norm_num : 1 ≤ 6) (R.lev_six π hπ)
      rw [(R.coord_eq _ hlev i).1 true _ hτ, AlgHom.comp_apply,
        (restrictChartPt_apply π hle (aPt R.C₁ a i)).trans (hπa i _ rfl), hGdef, algOf_apply]
      simpa only [Fin.append_left] using hgfix (Fin.castAdd R.e i)
  have hE : ∀ J : Ω →ₐ[k] Ω, (∀ z, absVal (J z) = absVal z) →
      (J.comp G).comp (restrictChartPt π hle) =
        R.mΘ true (fun i => J (P.c i / P.u)) (restrictChartPt (J.comp π) hle) := fun J hJ =>
    (AlgHom.comp_assoc _ _ _).trans ((congrArg (AlgHom.comp J) hG).trans
      (R.mΘ_comp_isometry_of_centred hπ J hJ hτ).symm)
  refine ⟨0, fun _ => zero_mem _, fun _ => by simp, fun a' a'' _ Q₁ Q₂ Q₃ h₁ h₂ h₃ => ?_⟩
  obtain ⟨j₁, hj₁, hj₁L, hj₁a, hQ₁⟩ := h₁
  obtain ⟨j₂, hj₂, hj₂L, hj₂a, hQ₂⟩ := h₂
  obtain ⟨j₃, hj₃, hj₃L, hj₃a, hQ₃⟩ := h₃
  have hfix₁ : FixesGround k j₁ := fun c => hj₁L _ (hkL c)
  have hfix₃ : FixesGround k j₃ := fun c => hj₃L _ (hkL c)
  have hfix₂ : FixesGround k j₂ := fun c =>
    (hj₂L _ (hkL c)).trans ((hQ₁ _ (hkL c)).trans (by rw [hg.2 c, hfix₁ c]))
  have hu₁ : j₁ P.u = P.u := hj₁L _ huL
  have hu₃ : j₃ P.u = P.u := hj₃L _ huL
  have hu₂ : j₂ P.u = P.u := (hj₂L _ huL).trans ((hQ₁ _ huL).trans (by rw [hgu, hu₁]))
  set J₁ := algOf j₁ hfix₁ with hJ₁
  set J₂ := algOf j₂ hfix₂ with hJ₂
  set J₃ := algOf j₃ hfix₃ with hJ₃
  have hs : ∀ J : Ω →ₐ[k] Ω, (∀ z, absVal (J z) = absVal z) →
      ∀ i, absVal (J (P.c i / P.u)) ≤ R.ρ := fun J hJ i => (hJ _).trans_le (hτ i)
  have hsum : ((fun i => J₁ (P.c i / P.u)) + fun i => J₂ (P.c i / P.u)) =
      fun i => J₃ (P.c i / P.u) := funext fun i => by
    have hb₁ := hj₁a (Fin.natAdd N i)
    have hb₂ := hj₂a (Fin.natAdd N i)
    have hb₃ := hj₃a (Fin.natAdd N i)
    simp only [Fin.append_right, Pi.zero_apply, zero_mul, add_zero] at hb₁ hb₂ hb₃
    show j₁ (P.c i / P.u) + j₂ (P.c i / P.u) = j₃ (P.c i / P.u)
    rw [map_div₀, map_div₀, map_div₀, hu₁, hu₂, hu₃, hb₁, hb₂, hb₃, add_div]
  have hcen := fun (J : Ω →ₐ[k] Ω) (hJ : ∀ z, absVal (J z) = absVal z) => hπ.comp_isometry J hJ
  -- The two sides of `close_add` at `j₁ ∘ π` on the ring of `C₁`.
  have hW : ∀ f : chartSub K R.C₁, R.mΘ true (fun i => J₂ (P.c i / P.u))
      (R.mΘ true (fun i => J₁ (P.c i / P.u)) (restrictChartPt (J₁.comp π) hle))
        (chartPtIncl K R.C₁ a f) = J₂ (G (P.QK (f : K))) := fun f => by
    rw [← hE J₁ hj₁]
    refine (R.mΘ_congr (ψ := J₁.comp (G.comp π))
      ((hπ.comp_isometry G hg.1).comp_isometry J₁ hj₁) (hcen J₂ hj₂) (fun r => ?_)
      (hs J₂ hj₂) f).trans ?_
    · simp only [AlgHom.comp_apply, hJ₁, hJ₂, hGdef, algOf_apply, hπK r]
      exact ((hj₂L _ (hQKL _)).trans (hQ₁ _ (hQKL _))).symm
    · rw [← hE J₂ hj₂, AlgHom.comp_apply, AlgHom.comp_apply, hπ₁K f]
  have hY : ∀ f : chartSub K R.C₁, R.mΘ true (fun i => J₃ (P.c i / P.u))
      (restrictChartPt (J₁.comp π) hle) (chartPtIncl K R.C₁ a f) = J₃ (G (P.QK (f : K))) :=
    fun f => by
    refine (R.mΘ_congr (hcen J₁ hj₁) (hcen J₃ hj₃) (fun r => ?_) (hs J₃ hj₃) f).trans ?_
    · simp only [AlgHom.comp_apply, hJ₁, hJ₃, algOf_apply, hπK r]
      exact (hj₁L _ (hQKL _)).trans (hj₃L _ (hQKL _)).symm
    · rw [← hE J₃ hj₃, AlgHom.comp_apply, AlgHom.comp_apply, hπ₁K f]
  have hclose := R.close_add _ (R.lev_anti (by norm_num : 3 ≤ 6) (R.lev_six _ (hcen J₁ hj₁)))
    _ _ (hs J₁ hj₁) (hs J₂ hj₂)
  rw [hsum] at hclose
  obtain ⟨θ', hθ', W', hW'C, hW'near⟩ := hP.exists_near_of_close hLM hLMQ ha hclose
    ((J₃.comp G).comp P.Q) (fun x => (hj₃ (g (P.Q x))).trans (hg.1 (P.Q x))) hY
  -- The embedding `W′` of `K` is `j₂ ∘ g ∘ Q`, as `K` is the fraction field of the ring of `C₁`.
  have := isFractionRing_chartSub hC₁
  have hW'f : ∀ f : chartSub K R.C₁,
      W' (algebraMap _ K f) = J₂ (G (P.QK (algebraMap _ K f))) := fun f =>
    (hW'C f).trans (hW f)
  have hW' : ∀ x : K, W' x = J₂ (G (P.QK x)) := fun x => by
    obtain ⟨f, f', -, rfl⟩ := IsFractionRing.div_surjective (chartSub K R.C₁) x
    rw [map_div₀ W', map_div₀ P.QK, map_div₀ G, map_div₀ J₂, hW'f, hW'f]
  -- Nearness on `Q(K)` passes to `Q(K)(u)`.
  have hzfix : ∀ j : Ω ≃+* Ω, j P.u = P.u → ∀ i, j (g (![P.u] i)) = ![P.u] i := fun j hj i => by
    rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero, hgu, hj]
  refine ⟨θ', hθ', fun f hf => ?_⟩
  rw [hQ₂ f hf, hQ₃ f hf]
  refine absVal_sub_le_of_near_adjoinTuple₂ (ρ := fun _ => P.r)
    ((J₃.comp G).comp (adjoinTuple P.field ![P.u]).val)
    ((J₂.comp G).comp (adjoinTuple P.field ![P.u]).val) (fun Pl => ?_) hθ' (fun y => ?_)
    (hzfix j₃ hu₃) (hzfix j₂ hu₂) ⟨f, hP.fieldRange_Q ▸ hf⟩
  · refine Eq.trans ?_ ((hj₃ _).trans ((hg.1 _).trans (hP.isGaussTuple_u Pl)))
    congr 1
    induction Pl using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂_C, MvPolynomial.aeval_C]; rfl
    | add p q hp hq => rw [MvPolynomial.eval₂_add, hp, hq, map_add, map_add, map_add]
    | mul_X p i hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, map_mul, MvPolynomial.aeval_X,
        map_mul, map_mul, hzfix j₃ hu₃ i]
  · obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
    have h := hW'near x
    rw [hW' x] at h
    show absVal (j₂ (g y) - j₃ (g y)) ≤ θ' * absVal (j₃ (g y))
    rw [← hx]
    exact h

end PushView.IsPushCoreView

end Descent

namespace Configuration

variable {X : Configuration k κ} {p : ℕ} {FF : Fin X.q → Bridge.IsometricFamily X.field X.a}
  {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction X.field 1}
  {R : Tower.TowerData p X.field X.a FF ℓA} (V : Descent.PushView R)

/-- **The group law over the later field.** On a push, an automorphism `g` as in
`Descent.PushView.IsPushCoreView.hasGroupLaw_gΘ` has a group law over `Q(K₀)(Q(T), u)`. -/
theorem hasGroupLaw_gΘ (hV : V.IsPushCoreView) (hLM : HasLM X.field)
    (hLMQ : HasLM V.Q.fieldRange) (ha : IsGaussTuple X.field X.a fun _ => 1) {g : Ω ≃+* Ω}
    (hg : IsIsometric g ∧ FixesGround k g) (hgu : g V.u = V.u)
    (hgeq : ∀ f : Tower.chartSub X.field R.C₁, g (V.QK (f : X.field)) =
      R.T₂ true (Tower.extendPt (Tower.restrictPt V.QK R.C₂)
        fun i => Tower.restrictPt V.QK R.C₂ R.ν₂ * (V.c i / V.u)) f)
    (hgfix : ∀ i, g (Fin.append X.a V.c i) = Fin.append X.a V.c i) :
    HasGroupLaw (X.pushField V.Q) (Fin.append X.a V.c) g := by
  rw [pushField_eq V hV]
  exact hV.hasGroupLaw_gΘ hLM hLMQ ha hg hgu hgeq hgfix

end Configuration

end Singularity.Charts
