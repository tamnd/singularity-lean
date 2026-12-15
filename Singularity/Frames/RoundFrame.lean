/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CriticalRadius
import Singularity.Frames.LocalBox

/-!
# Round frames

Definition 11.4.5 of Volume 10 of the handbook. Let `A = (X, π, c)` be a link frame, `θ` a Hasse-Schmidt map of `K` and `Λ > 0` such that appending `(θ, Λ)` to `c` gives a chain, with character `χ` in (C1). For `0 < r ≤ Λ` the round frame `A(θ, r)` lives on `X' = X × 𝔸^1`, with coordinate `t`. Its graded pair is that of the cube frame `A_{v}` for one variable, with boundary `π 𝒪_{X'}`, and its chain consists of the flows `θ_i'` of `A_{v}` (the flows of `c` fixing `t`) with the radii `Λ_i`, followed by the flow `φ` with `φ(t) = t` and `φ_m(g) = t^m θ_m(g)` for `g ∈ K`, with radius `r`.

## The proof

The map `φ` is the extension to `K' = K(t)` (`Singularity.affineSpaceFlow`) of the ring map `g ↦ θ(g)|_(ε ↦ t ε)`, which is `PowerSeries.rescale t` after `θ`, fixing `t`. Its constant term is the identity. Condition (C1): for `g ∈ K_ℓ`, `φ_m(g t^a) = θ_m(g) t^(a + m) ∈ K_(ℓ + m χ) t^(a + m)`, so `φ` has character `(χ, 1)`.

For (C3), let `z` be a point of the link of `X'` and `z_0` its restriction to `X`, a point of the link of `A`. Steps 2 and 3 of the proof of (C3) for the cube frames (`Singularity.isBoundedSeries_algebraMap_stalkIdeal`) reduce the bound to the germs of `X` and to `t`. For a germ `g` of `X`, `|φ_m(g)|_z r^m ≤ |θ_m(g)|_(z_0) r^m ≤ 1`, by `|t|_z ≤ 1` and (C2) for `(θ, Λ)` (which follows from (C3) for `(θ, Λ)`, `LinkFrame.flow_bounded`), and `φ(t) = t` is bounded by `1`. More generally, if `J` is an ideal of `X` with `|θ_m(f)|_(z_0) r^m ≤ |J|_(z_0)` for every germ `f` of `J` and `m ≥ 1` at every point `z_0` (that is `N_{J,z_0}(r) = |J|_(z_0)`, `LinkFrame.FlowBounded`), then `φ` maps the germs of `J 𝒪_{X'}` to series bounded by `|J 𝒪_{X'}|_z` for the radius `r`. For `J = π` this is (C3) for `φ`, since `r ≤ Λ`. For a stable ideal `J` of `A` with `r ≤ ρ_J(z_0)` at every point `z_0` (Definition 11.4.3), it shows that `J 𝒪_{X'}` is a stable ideal of `A(θ, r)`, the remark after Definition 11.4.5: the other flows are those of `A_{v}`, for which `J 𝒪_{X'}` is stable (Proposition 11.3.2(2)).

## Main definitions

* `Singularity.LinkFrame.roundFlow`: the flow `φ` on `X × 𝔸^n` for a chosen coordinate `t = t_u`.
* `Singularity.LinkFrame.roundFrame`: the round frame `A(θ, r)` on `X × 𝔸^{v}`.

## Main results

* `Singularity.LinkFrame.roundFlow_weight`: (C1) for `φ`, with the character `(χ, e_u)`.
* `Singularity.LinkFrame.roundFlow_stalkIdeal`: the bound for the germs of `J 𝒪_{X'}`, and (C3) for `φ`.
* `Singularity.LinkFrame.isStable_roundFrame`, `Singularity.LinkFrame.isStable_roundFrame_of_le_criticalRadius`: the pullback of a stable ideal of `A` with `N_{J,z_0}(r) = |J|_(z_0)` everywhere, for instance with `r ≤ ρ_J(z_0)` everywhere, is stable for `A(θ, r)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (n : Type u) (u₀ : n)
  (θ : A.X.functionField →+* PowerSeries A.X.functionField) (hθ : ∀ g, constantCoeff (θ g) = g)

/-- The flow `φ` of the round frame on `X × 𝔸^n` for the coordinate `t = t_u` (Definition 11.4.5): `φ(t_v) = t_v` and `φ(g) = θ(g)|_(ε ↦ t ε)` for `g ∈ K`, that is `φ_m(g) = t^m θ_m(g)`. -/
noncomputable def roundFlow : 𝔸(n; A.X).functionField →+* 𝔸(n; A.X).functionField⟦X⟧ :=
  affineSpaceFlow ((rescale (affineSpaceVar n A.X u₀)).comp
      ((PowerSeries.map (affineSpaceFieldMap n A.X)).comp θ))
    (fun v => C (affineSpaceVar n A.X v))
    (fun g => by
      rw [← coeff_zero_eq_constantCoeff_apply, RingHom.comp_apply, coeff_rescale, pow_zero, one_mul,
        RingHom.comp_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hθ])
    fun v => constantCoeff_C _

theorem coeff_roundFlow_map (m : ℕ) (g : A.X.functionField) :
    coeff m (A.roundFlow n u₀ θ hθ (affineSpaceFieldMap n A.X g)) =
      affineSpaceVar n A.X u₀ ^ m * affineSpaceFieldMap n A.X (coeff m (θ g)) := by
  rw [roundFlow, affineSpaceFlow_map, RingHom.comp_apply, coeff_rescale, RingHom.comp_apply,
    coeff_map]

theorem roundFlow_var (v : n) :
    A.roundFlow n u₀ θ hθ (affineSpaceVar n A.X v) = C (affineSpaceVar n A.X v) :=
  affineSpaceFlow_var ..

theorem constantCoeff_roundFlow (y : 𝔸(n; A.X).functionField) :
    constantCoeff (A.roundFlow n u₀ θ hθ y) = y :=
  constantCoeff_affineSpaceFlow ..

/-- Condition (C1) for the flow `φ` of the round frame: if `θ` has the character `χ`, then `φ` has the character `(χ, e_u)`. -/
theorem roundFlow_weight [Fintype n] [DecidableEq n] {χ : Fin A.rank → ℤ}
    (hχ : ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ → coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
    (p : (Fin A.rank → ℤ) × (n → ℤ)) (F : 𝔸(n; A.X).functionField) (m : ℕ)
    (hF : F ∈ A.cubeWeight n p) :
    coeff m (A.roundFlow n u₀ θ hθ F) ∈ A.cubeWeight n (p + (m : ℤ) • (χ, Pi.single u₀ 1)) := by
  refine A.isHomogeneousSeries_of_mem_cubeWeight n (A.constantCoeff_roundFlow n u₀ θ hθ)
    (fun ℓ g hg m => ?_) (fun v => ?_) hF m
  · rw [coeff_roundFlow_map]
    refine (A.mem_cubeWeight n).2 ⟨_, hχ ℓ g m hg, ?_⟩
    rw [Finset.prod_eq_single u₀ (fun v _ hv => by simp [hv]) (by simp)]
    simp [mul_comm]
  · rw [roundFlow_var]
    exact isHomogeneousSeries_C (A.affineSpaceVar_mem_cubeWeight n v)

/-- Condition (C2) for a flow `θ` that extends the chain with radius `Λ`: `|θ_m(g)|_z Λ^m ≤ 1` for every germ `g` at the centre of a point `z` of the link. -/
theorem normLE_coeff_flow_of_flowBounded (hθ : ∀ g, constantCoeff (θ g) = g) {Λ : ℝ} (hΛ : 0 < Λ)
    (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
      coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
    (hC3 : ∀ z, FlowBounded θ Λ A.boundary z) (z : A.Link) (g : A.X.presheaf.stalk z.centre)
    (m : ℕ) : z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m) := by
  have h := (A.snocFlow θ Λ hΛ hθ hC1 hC3).flow_bounded (Fin.last _) z
    (mem_dom_iff.2 inDom_snoc_last) g m
  rw [snocFlow_flow_last, snocFlow_radius_last] at h
  exact h

theorem normLE_affineSpaceVar_pow {X : Scheme.{u}} [IsIntegral X] (w : BethPoint 𝔸(n; X)) (m : ℕ) :
    w.NormLE (affineSpaceVar n X u₀ ^ m) 1 := by
  induction m with
  | zero => simpa using BethPoint.normLE_one (w := w)
  | succ m ih => simpa [pow_succ] using ih.mul (normLE_affineSpaceVar w u₀)

/-- The bound for the flow `φ` of the round frame with radius `r`, given (C2) for `(θ, Λ)` with `r ≤ Λ`: if `N_{J,z_0}(r) = |J|_(z_0)` at every point `z_0` of the link of `A`, then `|φ_m(f)|_z r^m ≤ |J 𝒪|_z` for every germ `f` of `J 𝒪` at the centre of a point `z` of the link of `X × 𝔸^n` and every `m`. -/
theorem roundFlow_stalkIdeal {Λ r : ℝ} (hr : 0 < r) (hrΛ : r ≤ Λ)
    (hC2 : ∀ (z : A.Link) (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m))
    {J : A.X.IdealSheafData} (hJ : ∀ z, FlowBounded θ r J z)
    (w : LinkPoint 𝔸(n; A.X) (A.boundary.comap (𝔸(n; A.X) ↘ A.X)))
    {g : 𝔸(n; A.X).presheaf.stalk w.centre}
    (hg : g ∈ stalkIdeal (J.comap (𝔸(n; A.X) ↘ A.X)) w.centre) (m : ℕ) :
    w.NormLE (coeff m (A.roundFlow n u₀ θ hθ (algebraMap _ _ g)))
      (w.idealNorm (J.comap (𝔸(n; A.X) ↘ A.X)) / r ^ m) := by
  have hκ := affineSpaceFieldMap_comp_algebraMap n w.centre (X := A.X)
  refine isBoundedSeries_algebraMap_stalkIdeal hr (A.constantCoeff_roundFlow n u₀ θ hθ)
    (fun g m => ?_) (fun v => ?_) (w.idealNorm_nonneg _) (fun g hg m => ?_) hg m
  · rw [coeff_roundFlow_map]
    have h := BethPoint.NormLE.comap hκ (hC2 (LinkPoint.comap _ w) g m)
    refine ((normLE_affineSpaceVar_pow n u₀ w.toBethPoint m).mul h).mono ?_
    rw [one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos hr m) (pow_le_pow_left₀ hr.le hrΛ m)
  · rw [roundFlow_var]
    exact BethPoint.isBoundedSeries_C hr (normLE_affineSpaceVar w.toBethPoint v)
  · rw [coeff_roundFlow_map]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, one_mul, pow_zero, div_one, coeff_zero_eq_constantCoeff_apply, hθ,
        affineSpaceFieldMap_algebraMap_stalk]
      refine (w.toBethPoint.normLE_algebraMap _).mono (w.toBethPoint.seminorm_le_idealNorm ?_)
      rw [stalkIdeal_comap]
      exact Ideal.mem_map_of_mem _ hg
    · have h := hJ (LinkPoint.comap _ w) g hg m hm
      rw [LinkPoint.idealNorm_comap] at h
      exact ((normLE_affineSpaceVar_pow n u₀ w.toBethPoint m).mul (BethPoint.NormLE.comap hκ h)).mono
        (one_mul _).le

section Round

variable (v : Patching.Var) {Λ r : ℝ} (hr : 0 < r) (hrΛ : r ≤ Λ)
  (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
    coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
  (hC3 : ∀ z, FlowBounded θ Λ A.boundary z)

/-- The coordinate `t` of `X × 𝔸^{v}`. -/
def roundVar : ULift.{u} ({v} : Finset Patching.Var) :=
  ⟨⟨v, Finset.mem_singleton_self v⟩⟩

/-- The chain of the round frame `A(θ, r)`: the flows `θ_i'` of `A_{v}` fixing `t`, followed by `φ`. -/
noncomputable def roundFlows : Fin (A.chainLength + 1) →
    (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X).functionField →+*
      𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X).functionField⟦X⟧) :=
  Fin.snoc (α := fun _ => _) (A.cubeFlow _) (A.roundFlow _ (roundVar v) θ hθ)

theorem roundFlows_castSucc (i : Fin A.chainLength) :
    A.roundFlows θ hθ v i.castSucc = A.cubeFlow _ i :=
  Fin.snoc_castSucc (α := fun _ => _) _ _ _

theorem roundFlows_last : A.roundFlows θ hθ v (Fin.last _) = A.roundFlow _ (roundVar v) θ hθ :=
  Fin.snoc_last (α := fun _ => _) _ _

variable (r) in
/-- The radii of the round frame `A(θ, r)`: the radii `Λ_i` of `A`, followed by `r`. -/
noncomputable def roundRadii : Fin (A.chainLength + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) A.radius r

variable (r) in
theorem roundRadii_castSucc (i : Fin A.chainLength) : A.roundRadii r i.castSucc = A.radius i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

variable (r) in
theorem roundRadii_last : A.roundRadii r (Fin.last _) = r :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

/-- The round frame `A(θ, r)` (Definition 11.4.5) on `X × 𝔸^{v}`: the graded pair of the cube frame `A_{v}`, with the flows `θ_i'` of `A_{v}` and the radii `Λ_i`, followed by the flow `φ` with radius `r`. -/
noncomputable def roundFrame : LinkFrame.{u} k :=
  { A.cubeLinkFrame {v} with
    chainLength := A.chainLength + 1
    flow := A.roundFlows θ hθ v
    radius := A.roundRadii r
    flowDomain := Fin.snoc (α := fun _ => Set _)
      (fun i => (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X) ⁻¹' A.flowDomain i) Set.univ
    isOpen_flowDomain := Fin.lastCases (by simp) fun i => by
      simpa only [Fin.snoc_castSucc] using! (A.isOpen_flowDomain i).preimage
        (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X).continuous
    radius_pos := Fin.lastCases (by rw [roundRadii_last]; exact hr) fun i => by
      rw [roundRadii_castSucc]; exact A.radius_pos i
    constantCoeff_flow := Fin.lastCases (fun g => by
        rw [roundFlows_last]; exact A.constantCoeff_roundFlow _ (roundVar v) θ hθ g)
      fun i g => by rw [roundFlows_castSucc]; exact A.constantCoeff_cubeFlow _ i g
    flow_weight := Fin.lastCases (by
        obtain ⟨χ, hχ⟩ := hC1
        refine ⟨(A.cubeIndexEquiv {v}).symm (χ, Pi.single (roundVar v) 1), fun ℓ g m hg => ?_⟩
        have e : ∀ q, A.cubeIndexEquiv {v} (q + (m : ℤ) • (A.cubeIndexEquiv {v}).symm
            (χ, Pi.single (roundVar v) 1)) =
            A.cubeIndexEquiv {v} q + (m : ℤ) • (χ, Pi.single (roundVar v) 1) := fun q => by
          rw [map_add, map_zsmul, AddEquiv.apply_symm_apply]
        rw [roundFlows_last]
        have h := A.roundFlow_weight _ (roundVar v) θ hθ hχ (A.cubeIndexEquiv {v} ℓ) g m hg
        rw [← e ℓ] at h
        exact h)
      fun i => by
        obtain ⟨χ, hχ⟩ := A.cubeFlow_weight (ULift.{u} ({v} : Finset Patching.Var)) i
        refine ⟨(A.cubeIndexEquiv {v}).symm χ, fun ℓ g m hg => ?_⟩
        have e : ∀ q, A.cubeIndexEquiv {v} (q + (m : ℤ) • (A.cubeIndexEquiv {v}).symm χ) =
            A.cubeIndexEquiv {v} q + (m : ℤ) • χ := fun q => by
          rw [map_add, map_zsmul, AddEquiv.apply_symm_apply]
        rw [roundFlows_castSucc]
        have h := hχ (A.cubeIndexEquiv {v} ℓ) g m hg
        rw [← e ℓ] at h
        exact h
    flow_boundary := OnDomain.of_mem <| Fin.lastCases (fun w _ g hg m _ => by
        rw [roundFlows_last, roundRadii_last]
        exact A.roundFlow_stalkIdeal _ _ θ hθ hr hrΛ
          (A.normLE_coeff_flow_of_flowBounded θ hθ (hr.trans_le hrΛ) hC1 hC3)
          (fun z => (hC3 z).anti hr hrΛ) w hg m)
      fun i w hw g hg m _ => by
        rw [roundFlows_castSucc, roundRadii_castSucc]
        exact A.cubeFlow_boundary _ i w
          (mem_dom_iff.2 ((inDom_preimage rfl).1 (inDom_snoc_castSucc.1 hw))) hg m }

theorem roundFrame_flow_castSucc (i : Fin A.chainLength) :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).flow i.castSucc = A.cubeFlow _ i :=
  A.roundFlows_castSucc θ hθ v i

theorem roundFrame_radius_castSucc (i : Fin A.chainLength) :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).radius i.castSucc = A.radius i :=
  A.roundRadii_castSucc r i

theorem roundFrame_flow_last :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).flow (Fin.last _) = A.roundFlow _ (roundVar v) θ hθ :=
  A.roundFlows_last θ hθ v

theorem roundFrame_radius_last : (A.roundFrame θ hθ v hr hrΛ hC1 hC3).radius (Fin.last _) = r :=
  A.roundRadii_last r

/-- The remark after Definition 11.4.5: if `J` is a stable ideal of `A` with `N_{J,z_0}(r) = |J|_(z_0)` at every point `z_0` of the link, then `J 𝒪_{X'}` is a stable ideal of the round frame `A(θ, r)`. -/
theorem isStable_roundFrame {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    (hJr : ∀ z, FlowBounded θ r J z) :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).IsStable
      (J.comap (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X)) := by
  have hc : (A.cubeLinkFrame {v}).IsStable
      (J.comap (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X)) :=
    CubeFrame.isStable_comap_proj (A.cubeFrame {v}) hJ
  refine ⟨hc.1, hc.2.1, OnDomain.of_mem <|
    Fin.lastCases (fun w _ f hf m _ => ?_) fun i w hw f hf m hm => ?_⟩
  · rw [roundFrame_flow_last, roundFrame_radius_last]
    exact A.roundFlow_stalkIdeal _ _ θ hθ hr hrΛ
      (A.normLE_coeff_flow_of_flowBounded θ hθ (hr.trans_le hrΛ) hC1 hC3) hJr w hf m
  · have e : (A.cubeLinkFrame {v}).flow (Fin.cast rfl (Fin.castAdd _ i)) = A.cubeFlow _ i :=
      A.cubeLinkFrame_flow_castAdd {v} i rfl
    have e' : (A.cubeLinkFrame {v}).radius (Fin.cast rfl (Fin.castAdd _ i)) = A.radius i :=
      A.cubeLinkFrame_radius_castAdd {v} i rfl
    -- the domain of the `i`th flow of `A_{v}` is the preimage of `D_i`, as for its flow
    have hD : (A.cubeLinkFrame {v}).flowDomain (Fin.cast rfl (Fin.castAdd _ i)) =
        (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X) ⁻¹' A.flowDomain i := by
      first
        | exact Fin.append_left
            (fun j => (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X) ⁻¹' A.flowDomain j)
            (fun _ : Fin ({v} : Finset Patching.Var).card => Set.univ) i
        | exact (congrFun (show (A.cubeLinkFrame {v}).flowDomain = Fin.append _ _ from rfl) _).trans
            (Fin.append_left _ _ i)
    have h := hc.2.2.apply (i := Fin.cast rfl (Fin.castAdd _ i)) (w := w)
      ((inDom_preimage hD).2
        ((inDom_preimage (D := A.flowDomain) (i := i) (i' := i)
          (D' := fun j => (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X) ⁻¹' A.flowDomain j)
          (f := 𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X) rfl).1
          (inDom_snoc_castSucc.1 hw))) f hf m hm
    rw [e, e'] at h
    rw [roundFrame_flow_castSucc, roundFrame_radius_castSucc]
    exact h

/-- The remark after Definition 11.4.5 through the critical radius: if `J` is a stable ideal of `A` and `r ≤ ρ_J(z_0)` at every point `z_0` of the link (Definition 11.4.3), then `J 𝒪_{X'}` is a stable ideal of `A(θ, r)`. -/
theorem isStable_roundFrame_of_le_criticalRadius {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    (hJr : ∀ z, r ≤ criticalRadius θ Λ J z) :
    (A.roundFrame θ hθ v hr hrΛ hC1 hC3).IsStable
      (J.comap (𝔸(ULift.{u} ({v} : Finset Patching.Var); A.X) ↘ A.X)) := by
  have hΛ := hr.trans_le hrΛ
  have hC2 := A.normLE_coeff_flow_of_flowBounded θ hθ hΛ hC1 hC3
  refine A.isStable_roundFrame θ hθ v hr hrΛ hC1 hC3 hJ fun z => ?_
  exact (flowBounded_iff_le_criticalRadius (mul_pos hΛ (idealNorm_pos hJ z))
    (mul_le_of_le_one_right hΛ.le (z.idealNorm_le_one J))
    (flowBounded_mul_idealNorm hΛ hJ (hC2 z)) hr hrΛ).2 (hJr z)

end Round

end LinkFrame

end Singularity
