/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FramePatching
import Singularity.Frames.StableIdeals

/-!
# The critical radius

Definition 11.4.3 of Volume 10 of the handbook. Let `A = (X, π, c)` be a link frame, `θ` a Hasse-Schmidt map of `K` and `Λ > 0`. For a stable ideal `J` of `A`, a point `z` of the link with centre `x` and `0 < ρ ≤ Λ`, put `N_{J,z}(ρ) = sup {|θ_d(f)|_z ρ^d : f ∈ J_x, d ≥ 0}`. The critical radius `ρ_J(z)` is the largest `ρ ∈ (0, Λ]` with `N_{J,z}(ρ) = |J|_z`. The round frames of Definition 11.4.5 adjoin the flow `θ` at a radius below the critical radii of the ideals at hand.

## The proof

The term `d = 0` gives `N_{J,z}(ρ) ≥ |J|_z`, so `N_{J,z}(ρ) = |J|_z` says `|θ_d(f)|_z ρ^d ≤ |J|_z` for `f ∈ J_x` and `d ≥ 1` (`LinkFrame.FlowBounded`). This condition holds for `ρ' ≤ ρ` if it holds for `ρ`, and it holds for `ρ` if it holds for every `ρ' < ρ`, because `|q|_z ≤ c` is a closed condition in `c` (`BethPoint.NormLE.of_forall_lt`). So the set of such `ρ` in `(0, Λ]` is an interval `(0, ρ_J(z)]` once it is nonempty. If `(θ, Λ)` satisfies (C2) at `z`, that is `|θ_d(g)|_z Λ^d ≤ 1` for every germ `g`, then `ρ = Λ |J|_z` lies in it, since `|J|_z ≤ 1`; and `|J|_z > 0` for a stable ideal.

Condition (C3) for `(θ, ρ)` at `z` is the condition for `J = π`. So appending `(θ, ρ)` to the chain of `A` gives a chain if and only if `ρ ≤ ρ_π(z)` for every `z` (`LinkFrame.isChainExtension_iff`), and then a stable ideal `J` of `A` is stable for the longer chain if and only if `ρ ≤ ρ_J(z)` for every `z` (`LinkFrame.isStable_snocFlow_iff_le_criticalRadius`).

## Main definitions

* `LinkFrame.FlowBounded θ ρ J z`: `N_{J,z}(ρ) = |J|_z`.
* `LinkFrame.criticalRadius θ Λ J z`: the critical radius `ρ_J(z)`.
* `LinkFrame.snocFlow`: the frame `A` with `(θ, ρ)` appended to its chain.

## Main results

* `LinkFrame.flowBounded_iff_le_criticalRadius`: for `0 < ρ ≤ Λ`, `N_{J,z}(ρ) = |J|_z` if and only if `ρ ≤ ρ_J(z)`.
* `LinkFrame.mul_idealNorm_le_criticalRadius`: `ρ_J(z) ≥ Λ |J|_z > 0` under (C2).
* `LinkFrame.isChainExtension_iff`, `LinkFrame.isStable_snocFlow_iff_le_criticalRadius`: the two readings of the critical radius after Definition 11.4.3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries Filter Topology

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}} [IsIntegral X] {w : BethPoint X}

/-- The bound `|q|_w ≤ c` gives `|a|_w ≤ c |b|_w` for every representation `q = a / b`. -/
theorem NormLE.seminorm_le {q : X.functionField} {c : ℝ} (h : w.NormLE q c)
    {a b : X.presheaf.stalk w.centre}
    (hq : q * algebraMap _ X.functionField b = algebraMap _ X.functionField a) :
    w.seminorm a ≤ c * w.seminorm b := by
  obtain ⟨a', b', hb', hq', ha'⟩ := h
  have he : a * b' = a' * b := IsFractionRing.injective _ X.functionField (by
    rw [map_mul, map_mul, ← hq, ← hq']
    ring)
  refine le_of_mul_le_mul_right ?_ hb'
  calc w.seminorm a * w.seminorm b' = w.seminorm a' * w.seminorm b := by
        rw [← map_mul, he, map_mul]
    _ ≤ c * w.seminorm b' * w.seminorm b := mul_le_mul_of_nonneg_right ha' (apply_nonneg _ _)
    _ = c * w.seminorm b * w.seminorm b' := by ring

/-- The bound `|q|_w ≤ c` is closed in `c`: it holds if `|q|_w ≤ c'` for every `c' > c`. -/
theorem NormLE.of_forall_lt {q : X.functionField} {c : ℝ} (h : ∀ c', c < c' → w.NormLE q c') :
    w.NormLE q c := by
  obtain ⟨a, b, hb, hq, -⟩ := h (c + 1) (lt_add_one c)
  refine ⟨a, b, hb, hq, ?_⟩
  refine le_of_not_gt fun hlt => ?_
  have hr : c < w.seminorm a / w.seminorm b := (lt_div_iff₀ hb).2 hlt
  have h1 := (h _ (left_lt_add_div_two.2 hr)).seminorm_le hq
  have h2 := mul_lt_mul_of_pos_right (add_div_two_lt_right.2 hr) hb
  rw [div_mul_cancel₀ _ hb.ne'] at h2
  linarith

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  (θ : A.X.functionField →+* PowerSeries A.X.functionField)

/-- `N_{J,z}(ρ) = |J|_z` (Definition 11.4.3): `|θ_d(f)|_z ρ^d ≤ |J|_z` for every germ `f` of `J` at the centre of `z` and every `d ≥ 1`. The term `d = 0` is `|f|_z ≤ |J|_z`. -/
def FlowBounded (ρ : ℝ) (J : A.X.IdealSheafData) (z : A.Link) : Prop :=
  ∀ f ∈ stalkIdeal J z.centre, ∀ m : ℕ, 0 < m →
    z.NormLE (coeff m (θ (algebraMap _ _ f))) (z.idealNorm J / ρ ^ m)

/-- The critical radius `ρ_J(z)` of the stable ideal `J` at the point `z` of the link, for the flow `θ` with radius `Λ` (Definition 11.4.3): the largest `ρ ∈ (0, Λ]` with `N_{J,z}(ρ) = |J|_z`. It is a maximum when `(θ, Λ)` satisfies (C2) at `z` (`LinkFrame.flowBounded_criticalRadius`). -/
noncomputable def criticalRadius (Λ : ℝ) (J : A.X.IdealSheafData) (z : A.Link) : ℝ :=
  sSup {ρ | 0 < ρ ∧ ρ ≤ Λ ∧ FlowBounded θ ρ J z}

variable {θ}

/-- `N_{J,z}(ρ') = |J|_z` for `0 < ρ' ≤ ρ` if `N_{J,z}(ρ) = |J|_z`. -/
theorem FlowBounded.anti {ρ ρ' : ℝ} {J : A.X.IdealSheafData} {z : A.Link}
    (h : FlowBounded θ ρ J z) (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) : FlowBounded θ ρ' J z :=
  fun f hf m hm => (h f hf m hm).mono (div_le_div_of_nonneg_left (z.idealNorm_nonneg J)
    (pow_pos hρ' m) (pow_le_pow_left₀ hρ'.le hle m))

/-- `N_{J,z}(ρ) = |J|_z` if `N_{J,z}(ρ') = |J|_z` for every `ρ' < ρ`. -/
theorem flowBounded_of_forall_lt {ρ : ℝ} {J : A.X.IdealSheafData} {z : A.Link} (hρ : 0 < ρ)
    (h : ∀ ρ', 0 < ρ' → ρ' < ρ → FlowBounded θ ρ' J z) : FlowBounded θ ρ J z := by
  intro f hf m hm
  refine BethPoint.NormLE.of_forall_lt fun c hc => ?_
  have hcont : ContinuousAt (fun r : ℝ => z.idealNorm J / r ^ m) ρ :=
    continuousAt_const.div (continuousAt_id.pow m) (pow_ne_zero _ hρ.ne')
  have hev : ∀ᶠ r in 𝓝[<] ρ, (z.idealNorm J / r ^ m < c ∧ 0 < r) ∧ r < ρ :=
    (((hcont.eventually (gt_mem_nhds hc)).and (lt_mem_nhds hρ)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨r, ⟨hrc, hr⟩, hrρ⟩ := hev.exists
  exact (h r hr hrρ f hf m hm).mono hrc.le

section Critical

variable {Λ : ℝ} {J : A.X.IdealSheafData} {z : A.Link}

theorem bddAbove_criticalSet : BddAbove {ρ | 0 < ρ ∧ ρ ≤ Λ ∧ FlowBounded θ ρ J z} :=
  ⟨Λ, fun _ h => h.2.1⟩

/-- The critical radius is at least every `ρ ∈ (0, Λ]` with `N_{J,z}(ρ) = |J|_z`. -/
theorem le_criticalRadius {ρ : ℝ} (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ) (h : FlowBounded θ ρ J z) :
    ρ ≤ criticalRadius θ Λ J z :=
  le_csSup bddAbove_criticalSet ⟨hρ, hρΛ, h⟩

variable {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀Λ : ρ₀ ≤ Λ) (h₀ : FlowBounded θ ρ₀ J z)
include hρ₀ hρ₀Λ h₀

theorem criticalRadius_pos : 0 < criticalRadius θ Λ J z :=
  hρ₀.trans_le (le_criticalRadius hρ₀ hρ₀Λ h₀)

/-- The critical radius is a maximum: `N_{J,z}(ρ_J(z)) = |J|_z`. -/
theorem flowBounded_criticalRadius : FlowBounded θ (criticalRadius θ Λ J z) J z := by
  refine flowBounded_of_forall_lt (criticalRadius_pos hρ₀ hρ₀Λ h₀) fun ρ hρ hlt => ?_
  obtain ⟨ρ', ⟨-, -, h'⟩, hρ'⟩ := exists_lt_of_lt_csSup
    (s := {ρ | 0 < ρ ∧ ρ ≤ Λ ∧ FlowBounded θ ρ J z}) ⟨ρ₀, hρ₀, hρ₀Λ, h₀⟩ hlt
  exact h'.anti hρ hρ'.le

/-- Definition 11.4.3: for `0 < ρ ≤ Λ`, `N_{J,z}(ρ) = |J|_z` if and only if `ρ ≤ ρ_J(z)`. The set of such `ρ` is the interval `(0, ρ_J(z)]`. -/
theorem flowBounded_iff_le_criticalRadius {ρ : ℝ} (hρ : 0 < ρ) (hρΛ : ρ ≤ Λ) :
    FlowBounded θ ρ J z ↔ ρ ≤ criticalRadius θ Λ J z :=
  ⟨le_criticalRadius hρ hρΛ, fun h => (flowBounded_criticalRadius hρ₀ hρ₀Λ h₀).anti hρ h⟩

end Critical

/-- Definition 11.4.3: if `(θ, Λ)` satisfies (C2) at `z`, that is `|θ_d(g)|_z Λ^d ≤ 1` for every germ `g` at the centre and every `d`, then `N_{J,z}(Λ |J|_z) = |J|_z` for a stable ideal `J`. -/
theorem flowBounded_mul_idealNorm {Λ : ℝ} (hΛ : 0 < Λ) {J : A.X.IdealSheafData} (hJ : A.IsStable J)
    {z : A.Link}
    (hC2 : ∀ (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m)) :
    FlowBounded θ (Λ * z.idealNorm J) J z := by
  have hpos := idealNorm_pos hJ z
  have hle := z.idealNorm_le_one J
  intro f _ m hm
  refine (hC2 f m).mono ?_
  rw [mul_pow, div_le_div_iff₀ (pow_pos hΛ m) (mul_pos (pow_pos hΛ m) (pow_pos hpos m)), one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one hpos.le hle hm.ne') (pow_pos hΛ m).le).trans_eq
    (mul_comm _ _)

/-- Definition 11.4.3: under (C2) at `z`, `ρ_J(z) ≥ Λ |J|_z`. -/
theorem mul_idealNorm_le_criticalRadius {Λ : ℝ} (hΛ : 0 < Λ) {J : A.X.IdealSheafData}
    (hJ : A.IsStable J) {z : A.Link}
    (hC2 : ∀ (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m)) :
    Λ * z.idealNorm J ≤ criticalRadius θ Λ J z :=
  le_criticalRadius (mul_pos hΛ (idealNorm_pos hJ z))
    (mul_le_of_le_one_right hΛ.le (z.idealNorm_le_one J)) (flowBounded_mul_idealNorm hΛ hJ hC2)

/-- After Definition 11.4.3: if `θ` has a character and `(θ, Λ)` satisfies (C2) at `z`, then for `0 < ρ ≤ Λ` the flow `θ` with radius `ρ` can extend the chain of `A` at `z` if and only if `ρ ≤ ρ_π(z)`. -/
theorem isChainExtension_iff {Λ : ℝ} (hΛ : 0 < Λ) {z : A.Link}
    (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
      coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
    (hC2 : ∀ (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m)) {ρ : NNReal} (hρ : 0 < ρ)
    (hρΛ : (ρ : ℝ) ≤ Λ) :
    A.IsChainExtension z θ ρ ↔ (ρ : ℝ) ≤ criticalRadius θ Λ A.boundary z := by
  rw [← flowBounded_iff_le_criticalRadius (mul_pos hΛ (idealNorm_pos A.isStable_boundary z))
    (mul_le_of_le_one_right hΛ.le (z.idealNorm_le_one _))
    (flowBounded_mul_idealNorm hΛ A.isStable_boundary hC2) (NNReal.coe_pos.2 hρ) hρΛ]
  exact and_iff_right hC1

variable (A θ) in
/-- The frame `A` with the flow `θ` of radius `ρ` appended to its chain, when `θ` is a Hasse-Schmidt map (constant term the identity), has a character (C1) and satisfies (C3) for `ρ` at every point of the link. -/
noncomputable def snocFlow (ρ : ℝ) (hρ : 0 < ρ) (hθ : ∀ g, constantCoeff (θ g) = g)
    (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
      coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
    (hC3 : ∀ z, FlowBounded θ ρ A.boundary z) : LinkFrame.{u} k :=
  { A with
    chainLength := A.chainLength + 1
    flow := Fin.snoc (α := fun _ => _) A.flow θ
    radius := Fin.snoc (α := fun _ => ℝ) A.radius ρ
    flowDomain := Fin.snoc (α := fun _ => Set A.X) A.flowDomain Set.univ
    isOpen_flowDomain := Fin.lastCases (by simp) fun i => by simpa using A.isOpen_flowDomain i
    radius_pos := Fin.lastCases (by simpa using hρ) fun i => by simpa using A.radius_pos i
    constantCoeff_flow := Fin.lastCases (fun g => by simpa using hθ g) fun i g => by
      simpa using A.constantCoeff_flow i g
    flow_weight := Fin.lastCases (by simpa using hC1) fun i => by simpa using A.flow_weight i
    flow_boundary := OnDomain.of_mem <| Fin.lastCases
      (fun z _ g hg m hm => by simpa using hC3 z g hg m hm) fun i w hw => by
        simpa using A.flow_boundary.apply (i := i) (w := w) (inDom_snoc_castSucc.1 hw) }

section Snoc

variable {ρ : ℝ} {hρ : 0 < ρ} {hθ : ∀ g, constantCoeff (θ g) = g}
  {hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
    coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ)}
  {hC3 : ∀ z, FlowBounded θ ρ A.boundary z}

theorem snocFlow_flow_castSucc (i : Fin A.chainLength) :
    (A.snocFlow θ ρ hρ hθ hC1 hC3).flow i.castSucc = A.flow i :=
  Fin.snoc_castSucc (α := fun _ => _) _ _ _

theorem snocFlow_radius_castSucc (i : Fin A.chainLength) :
    (A.snocFlow θ ρ hρ hθ hC1 hC3).radius i.castSucc = A.radius i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem snocFlow_flow_last : (A.snocFlow θ ρ hρ hθ hC1 hC3).flow (Fin.last _) = θ :=
  Fin.snoc_last (α := fun _ => _) _ _

theorem snocFlow_radius_last : (A.snocFlow θ ρ hρ hθ hC1 hC3).radius (Fin.last _) = ρ :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

end Snoc

/-- After Definition 11.4.3: a stable ideal for the longer chain is a stable ideal of `A` with `N_{J,z}(ρ) = |J|_z` at every point of the link. -/
theorem isStable_snocFlow_iff {ρ : ℝ} (hρ : 0 < ρ) (hθ : ∀ g, constantCoeff (θ g) = g)
    (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
      coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
    (hC3 : ∀ z, FlowBounded θ ρ A.boundary z) {J : A.X.IdealSheafData} :
    (A.snocFlow θ ρ hρ hθ hC1 hC3).IsStable J ↔ A.IsStable J ∧ ∀ z, FlowBounded θ ρ J z := by
  refine ⟨fun h => ⟨⟨h.1, h.2.1, OnDomain.of_mem fun i z hz f hf m hm => ?_⟩,
    fun z f hf m hm => ?_⟩, fun h => ⟨h.1.1, h.1.2.1, OnDomain.of_mem <|
      Fin.lastCases (fun z _ f hf m hm => ?_) fun i z hz f hf m hm => ?_⟩⟩
  · have := h.2.2.apply (i := i.castSucc) (w := z) (inDom_snoc_castSucc.2 hz) f hf m hm
    rw [snocFlow_flow_castSucc, snocFlow_radius_castSucc] at this
    exact this
  · have := h.2.2.apply (i := Fin.last _) (w := z) inDom_snoc_last f hf m hm
    rw [snocFlow_flow_last, snocFlow_radius_last] at this
    exact this
  · rw [snocFlow_flow_last, snocFlow_radius_last]
    exact h.2 z f hf m hm
  · rw [snocFlow_flow_castSucc, snocFlow_radius_castSucc]
    exact h.1.2.2.apply (i := i) (w := z) (inDom_snoc_castSucc.1 hz) f hf m hm

/-- After Definition 11.4.3: if `(θ, Λ)` satisfies (C2) at every point of the link and `0 < ρ ≤ Λ`, then a stable ideal `J` of `A` is stable for the chain with `(θ, ρ)` appended if and only if `ρ ≤ ρ_J(z)` for every `z`. -/
theorem isStable_snocFlow_iff_le_criticalRadius {Λ : ℝ} (hΛ : 0 < Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρΛ : ρ ≤ Λ) (hθ : ∀ g, constantCoeff (θ g) = g)
    (hC1 : ∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
      coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ))
    (hC2 : ∀ (z : A.Link) (g : A.X.presheaf.stalk z.centre) (m : ℕ),
      z.NormLE (coeff m (θ (algebraMap _ _ g))) (1 / Λ ^ m))
    (hC3 : ∀ z, FlowBounded θ ρ A.boundary z) {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    (A.snocFlow θ ρ hρ hθ hC1 hC3).IsStable J ↔ ∀ z, ρ ≤ criticalRadius θ Λ J z := by
  rw [isStable_snocFlow_iff, and_iff_right hJ]
  exact forall_congr' fun z => flowBounded_iff_le_criticalRadius
    (mul_pos hΛ (idealNorm_pos hJ z)) (mul_le_of_le_one_right hΛ.le (z.idealNorm_le_one J))
    (flowBounded_mul_idealNorm hΛ hJ (hC2 z)) hρ hρΛ

end LinkFrame

end Singularity
