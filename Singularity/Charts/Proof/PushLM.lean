/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LMField
import Singularity.Charts.Proof.PushCentred
import Singularity.Charts.Proof.PushFamilies
import Singularity.Charts.Proof.PushGround

/-!
# The LM property of the image of a push

Let `V` be a view over a tower record `R` of a configuration `X` whose core conditions hold, and
whose families realize the flows of `X`. This file proves that the image `Q(K(u))` of `V` has
the LM property (`Charts.Configuration.IsConfiguration.hasLM_fieldRange_Q`), the hypothesis of
`exists_push_of_tower` on the image of every core view.

**The extension of `Q`.** The tuple `a` is Gauss of radius `1` over `K(u)` and over `Q(K(u))`,
so `Q` extends to `K(u)(a)` with `a ↦ a`
(`Charts.Descent.PushView.IsPushCoreView.exists_Qa`).

**The torus flows.** The pushed families `g₁` of
`Charts.Descent.PushView.IsPushCoreView.exists_pushedFamilies` are built from the LM property of
`K` alone. At the extension of `Q`, a pushed family over a torus flow for `T_i` over `K₀` is a
torus flow for `Q(T_i)` over `Q(K₀)`
(`Charts.Configuration.isTorusFlow_push`). By Lemma 20.2.9(c), `Q(T)` is a Gauss tuple over
`Q(K₀)` with the radii `|Q(T_i)| > 0` (`Charts.Configuration.isGaussTuple_pushT`).

**The ascent.** `Q(K₀)` has LM at all embeddings by Proposition 20.4.3. By Theorem 20.4.1 the
LM property ascends to `Q(K₀)(Q(T)) = Q(K)`, and then to `Q(K)(u) = Q(K(u))`, since `u` is Gauss
of radius `r > 0` over `Q(K)`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.exists_Qa`: the extension of `Q` fixing `a`.
* `Charts.Configuration.isTorusFlow_push`: the pushed torus flows.
* `Charts.Configuration.isGaussTuple_pushT`: `Q(T)` is a Gauss tuple over `Q(K₀)`.
* `Charts.Configuration.IsConfiguration.hasLM_fieldRange_Q`: the LM property of `Q(K(u))`.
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

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- On a push, `a` is Gauss of radius `1` over `K(u)` when it is Gauss of radius `1` over `K`. -/
theorem isGaussTuple_a_adjoin (ha : IsGaussTuple K a fun _ => 1) :
    IsGaussTuple (adjoinTuple K ![P.u]) a fun _ => 1 := by
  have h := hP.isGaussTuple_us.comp
    (Function.injective_of_subsingleton fun _ : Fin 1 => (0 : Fin (R.e + 1)))
  have e₁ : (Fin.cons (α := fun _ => Ω) P.u P.s' ∘ fun _ : Fin 1 => (0 : Fin (R.e + 1))) =
      ![P.u] := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have e₂ : (Fin.cons (α := fun _ => ℝ≥0) P.r 1 ∘ fun _ : Fin 1 => (0 : Fin (R.e + 1))) =
      fun _ => P.r := funext fun _ => rfl
  rw [e₁, e₂] at h
  exact (ha.sumElim h).sumElim_swap.of_sumElim

/-- On a push, `a` is Gauss of radius `1` over `Q(K(u))` when it is Gauss of radius `1`
over `K`. -/
theorem isGaussTuple_a_fieldRange_Q (ha : IsGaussTuple K a fun _ => 1) :
    IsGaussTuple P.Q.fieldRange a fun _ => 1 := by
  have h := (hP.isGaussTuple_later_adjoin ha).comp (Fin.castAdd_injective N R.e)
  rw [show Fin.append a P.c ∘ Fin.castAdd R.e = a from funext (Fin.append_left a P.c)] at h
  rw [hP.fieldRange_Q]
  exact h

/-- **The extension of `Q`.** On a push with `a` Gauss of radius `1` over `K`, `Q` extends to a
`k`-embedding of `K(u)(a)` that fixes `a`. -/
theorem exists_Qa (ha : IsGaussTuple K a fun _ => 1) :
    ∃ Qa : adjoinTuple (adjoinTuple K ![P.u]) a →ₐ[k] Ω,
      (∀ (f : adjoinTuple K ![P.u]) (x : adjoinTuple (adjoinTuple K ![P.u]) a),
        (f : Ω) = x → Qa x = P.Q f) ∧
      ∀ i (x : adjoinTuple (adjoinTuple K ![P.u]) a), (x : Ω) = a i → Qa x = a i := by
  obtain ⟨Qa, h₁, h₂⟩ := exists_extend_adjoinTuple_of_isGaussTuple (fun _ => one_pos)
    (hP.isGaussTuple_a_adjoin ha) P.Q (hP.isGaussTuple_a_fieldRange_Q ha)
  refine ⟨Qa, fun f x hfx => ?_, fun i x hx => ?_⟩
  · rw [← h₁ f]
    exact congrArg Qa (Subtype.ext hfx.symm)
  · rw [← h₂ i]
    exact congrArg Qa (Subtype.ext hx)

end PushView.IsPushCoreView

end Descent

namespace Configuration

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}

section View

variable {X : Configuration k κ} {p : ℕ} {FF : Fin X.q → Bridge.IsometricFamily X.field X.a}
  {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction X.field 1}
  {R : Tower.TowerData p X.field X.a FF ℓA} (V : Descent.PushView R)

/-- **The pushed torus flows.** Let `Qa` extend `Q` to `K(u)(a)` and fix `a`, and let `g` satisfy
`g ∘ Q = Qa ∘ g_t` on `K`. If `g_t` is a torus flow for `T_i` over `K₀`, then `g` is a torus flow
for `Q(T_i)` over `Q(K₀)`. -/
theorem isTorusFlow_push {t : Fin X.q} (hFF : (FF t).g = X.g t)
    (Qa : adjoinTuple (adjoinTuple X.field ![V.u]) X.a →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple X.field ![V.u]) (x : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
      (f : Ω) = x → Qa x = V.Q f)
    (hQa : ∀ i (x : adjoinTuple (adjoinTuple X.field ![V.u]) X.a), (x : Ω) = X.a i → Qa x = X.a i)
    {g : Ω ≃+* Ω}
    (hg : ∀ (f : X.field) (h : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
      (FF t).g (f : Ω) = (h : Ω) → g (V.QK f) = Qa h)
    {i : Fin X.j} (htor : IsTorusFlow X.K₀ X.T i X.a (X.g t)) :
    IsTorusFlow (X.pushK₀ V.Q) (fun i => pushFun V.Q (X.T i)) i X.a g := by
  have hT : ∀ j, X.T j ∈ X.field := mem_adjoinTuple X.K₀ X.T
  have hm : ∀ y ∈ X.field, y ∈ adjoinTuple (adjoinTuple X.field ![V.u]) X.a := fun _ hy =>
    le_adjoinTuple _ _ (le_adjoinTuple _ _ hy)
  have hQK : ∀ (f : X.field) (h : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
      (f : Ω) = h → Qa h = V.QK f := fun f h hfh =>
    hQ (IntermediateField.inclusion (le_adjoinTuple X.field ![V.u]) f) h hfh
  have hp : ∀ j, pushFun V.Q (X.T j) = V.QK ⟨X.T j, hT j⟩ := fun j =>
    (QK_eq_pushFun V ⟨X.T j, hT j⟩).symm
  refine ⟨fun f hf => ?_, ?_, fun i' hi' => ?_⟩
  · rw [pushK₀_eq_fieldRange V] at hf
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    have e := hg (IntermediateField.inclusion (le_adjoinTuple X.K₀ X.T : X.K₀ ≤ X.field) y)
      ⟨y, hm _ (le_adjoinTuple X.K₀ X.T y.2)⟩ (by rw [hFF]; exact htor.1 y y.2)
    exact e.trans (hQK _ _ rfl)
  · obtain ⟨l, hl⟩ := htor.2.1
    refine ⟨l, ?_⟩
    have e := hg ⟨X.T i, hT i⟩
      (⟨X.T i, hm _ (hT i)⟩ * (1 + ⟨X.a l, mem_adjoinTuple _ X.a l⟩)) (by rw [hFF]; exact hl)
    show g (pushFun V.Q (X.T i)) = pushFun V.Q (X.T i) * (1 + X.a l)
    rw [hp, e, map_mul, map_add, map_one, hQK ⟨X.T i, hT i⟩ ⟨X.T i, hm _ (hT i)⟩ rfl,
      hQa l ⟨X.a l, mem_adjoinTuple _ X.a l⟩ rfl]
  · have e := hg ⟨X.T i', hT i'⟩ ⟨X.T i', hm _ (hT i')⟩
      (by rw [hFF]; exact htor.2.2 i' hi')
    show g (pushFun V.Q (X.T i')) = pushFun V.Q (X.T i')
    rw [hp]
    exact e.trans (hQK _ _ rfl)

/-- **`Q(T)` is Gauss over `Q(K₀)`.** On a core view of a configuration whose families realize
its flows, with isometric families `g₁` that satisfy `g₁_Q`, `Q(T)` is a Gauss tuple of radii
`|Q(T_i)|` over `Q(K₀)`, by Lemma 20.2.9(c). -/
theorem isGaussTuple_pushT (hX : X.IsConfiguration G n) (hFF : ∀ t, (FF t).g = X.g t)
    (hV : V.IsPushCoreView) {g₁ : Fin X.q → Ω ≃+* Ω} (hg₁ : ∀ t, IsIsometric (g₁ t))
    (hg₁Q : ∀ Qa : adjoinTuple (adjoinTuple X.field ![V.u]) X.a →ₐ[k] Ω,
      (∀ (f : adjoinTuple X.field ![V.u]) (x : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
        (f : Ω) = x → Qa x = V.Q f) →
      (∀ i (x : adjoinTuple (adjoinTuple X.field ![V.u]) X.a), (x : Ω) = X.a i → Qa x = X.a i) →
      ∀ t (f : X.field) (h : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
        (FF t).g (f : Ω) = (h : Ω) → g₁ t (V.QK f) = Qa h) :
    IsGaussTuple (X.pushK₀ V.Q) (fun i => pushFun V.Q (X.T i))
      fun i => absVal (pushFun V.Q (X.T i)) := by
  obtain ⟨Qa, hQ, hQa⟩ := hV.exists_Qa hX.gauss
  have hK : X.pushK₀ V.Q ≤ V.field := by
    rw [field_eq_adjoinTuple V]
    exact le_adjoinTuple _ _
  have hT : ∀ i, pushFun V.Q (X.T i) ∈ V.field := fun i => by
    rw [field_eq_adjoinTuple V]
    exact mem_adjoinTuple _ (fun i => pushFun V.Q (X.T i)) i
  have hle : V.field ≤ V.Q.fieldRange := by
    rw [hV.fieldRange_Q]
    exact le_adjoinTuple _ _
  refine isGaussTuple_of_isTorusFlow hK hT ((hV.isGaussTuple_a_fieldRange_Q hX.gauss).mono hle)
    fun i => ?_
  obtain ⟨t, ht⟩ := hX.torus i
  exact ⟨g₁ t, hg₁ t, isTorusFlow_push V (hFF t) Qa hQ hQa (hg₁Q Qa hQ hQa t) ht⟩

/-- On a core view of a configuration whose families realize its flows, with isometric families
`g₁` that satisfy `g₁_Q`, the image `Q(K(u))` has the LM property, by Theorem 20.4.1. -/
theorem hasLM_fieldRange_Q_of_families (hX : X.IsConfiguration G n)
    (hFF : ∀ t, (FF t).g = X.g t) (hV : V.IsPushCoreView) {g₁ : Fin X.q → Ω ≃+* Ω}
    (hg₁ : ∀ t, IsIsometric (g₁ t))
    (hg₁Q : ∀ Qa : adjoinTuple (adjoinTuple X.field ![V.u]) X.a →ₐ[k] Ω,
      (∀ (f : adjoinTuple X.field ![V.u]) (x : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
        (f : Ω) = x → Qa x = V.Q f) →
      (∀ i (x : adjoinTuple (adjoinTuple X.field ![V.u]) X.a), (x : Ω) = X.a i → Qa x = X.a i) →
      ∀ t (f : X.field) (h : adjoinTuple (adjoinTuple X.field ![V.u]) X.a),
        (FF t).g (f : Ω) = (h : Ω) → g₁ t (V.QK f) = Qa h) :
    HasLM V.Q.fieldRange := by
  have hc : ∀ i, 0 < absVal (pushFun V.Q (X.T i)) := fun i => by
    have hp : pushFun V.Q (X.T i) = V.QK ⟨X.T i, mem_adjoinTuple X.K₀ X.T i⟩ :=
      (QK_eq_pushFun V ⟨X.T i, mem_adjoinTuple X.K₀ X.T i⟩).symm
    rw [hp, pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact (map_ne_zero _).2 fun h =>
      hX.algebraicIndependent.ne_zero i (congrArg Subtype.val h)
  have hK₀ : HasLM (X.pushK₀ V.Q) := by
    rw [pushK₀_eq_fieldRange V]
    exact (hX.lm.image _).hasLM
  have hK₀fg : (X.pushK₀ V.Q).FG := by
    rw [pushK₀_eq_fieldRange V]
    exact fg_fieldRange hX.fg _
  have hF : HasLM V.field := by
    rw [field_eq_adjoinTuple V]
    exact hasLM_gaussExtension hK₀ hK₀fg (isGaussTuple_pushT V hX hFF hV hg₁ hg₁Q) hc
  rw [hV.fieldRange_Q]
  exact hasLM_gaussExtension hF (fg_fieldRange hX.fg_field V.QK) hV.isGaussTuple_u
    fun _ => hV.r_pos

end View

/-- **The LM property of the image of a push.** Over a tower record of a configuration in a large
model whose families realize its flows, the image `Q(K(u))` of every core view has the LM
property, when the allowed automorphisms are isometric. -/
theorem IsConfiguration.hasLM_fieldRange_Q [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP k p]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (h1 : Cardinal.mk k < Algebra.trdeg k κ)
    {X : Configuration k κ} (hX : X.IsConfiguration G n) (hG' : ∀ g, G g → IsIsometric g)
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a} (hFF : ∀ t, (FF t).g = X.g t) {nA : ℕ}
    {ℓA : Fin nA → Letter.HenselianPointAction X.field 1}
    (R : Tower.TowerData p X.field X.a FF ℓA) :
    ∀ V : Descent.PushView R, V.IsPushCoreView → HasLM V.Q.fieldRange := by
  intro V hV
  obtain ⟨π, hπ, hK, ha₂⟩ := hV.exists_centredPt hX.gauss
  obtain ⟨g₁, hg₁, -, hg₁Q, -⟩ :=
    hV.exists_pushedFamilies h0 h1 (hX.hasLM_field hG') hX.fg_field hX.gauss hπ hK ha₂
  exact hasLM_fieldRange_Q_of_families V hX hFF hV (fun t => (hg₁ t).1) hg₁Q

end Configuration

end

end Singularity.Charts
