/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.DeltaHensel

/-!
# Uniqueness and composition of the specializations of patch rings

This file is part III of the patch base of route Θ for Statement C♭ (item Θ3 of Statement C): uniqueness of the specialization (Lemma A, uniqueness) and the composition identities of Lemma B. A specialization of the patch ring of `δ` over `S` at `τ` is fixed by its values on `S` and on `τ`. Under a local contraction, the patch ring lands in a `δ'`-Hensel closed ring `T` when its generators do and `δ(τ)` goes to a `δ'`-unit of `T`. So a composite of patches is a ring hom into a second patch ring, and two specializations of a composite agree as soon as they agree on the generators.

## Main results

* `Charts.specialize_unique_deltaHens`: two local contractions of the patch ring of `δ` over `S` at `τ` that agree on `S` and on `τ` are equal.
* `Charts.chartHensel_ringHom_ext`: two local contractions of `H(C, a)` that agree on the chart ring and on `a` are equal.
* `Charts.IsDeltaUnit.trans`: in a subring of `𝒪`, a `δ₁`-unit is a `δ'`-unit when `δ₁` is a `δ'`-unit.
* `Charts.map_deltaHens_mem`, `Charts.map_hensClosure_mem`: a local contraction of `deltaHens D δ` (of `Hens(D)`) maps into a `δ'`-Hensel closed `T ≤ 𝒪` (a Hensel closed `T`) when it maps `D` into `T` and `δ` to a `δ'`-unit of `T`.
* `Charts.exists_comp_subtype_eq_deltaHens`, `Charts.exists_comp_subtype_eq_patchRing`: such a local contraction factors through `T`. This builds the composite of two patches as a ring hom into a patch ring.
* `Charts.specialize_comp_eq`, `Charts.specialize_comp_eq_hensClosure`: the composition identity `σ' ∘ Φ = σ` for local contractions `σ'`, `σ` and a ring hom `Φ` that is a local contraction, as soon as both sides agree on the generators.
* `Charts.isometric_comp_specialize_eq`: equivariance, `g ∘ σ = σ'` for an isometric `g` when both sides agree on the generators.

## The proofs

Uniqueness: the equalizer of the two maps contains `S` and `τ`, hence `S[τ]`, and two local contractions of `deltaHens (S[τ]) (δ(τ))` that agree on `S[τ]` are equal (`Charts.ringHom_ext_deltaHens`). The image lemma: the preimage `E` of `T` in `deltaHens D δ` contains `D` and is `δ`-Hensel closed, so it is everything. For a `δ`-unit `u` of `E`, the inverse `u⁻¹` lies in `deltaHens D δ`, so `|σ u| = 1`, and `|σ u σ w - σ(δ)^n| < 1` because `σ` is a local contraction; so `σ u` is a `σ(δ)`-unit of `T`, hence a `δ'`-unit by `IsDeltaUnit.trans`, and `σ(u⁻¹) = (σ u)⁻¹ ∈ T`. A Hensel root `ϑ` over `E` maps to a root of the image polynomial, at distance `< 1` from the image of the approximate root, where the derivative is the image of a `δ`-unit of `E`; so `σ ϑ ∈ T`. The composition identities are uniqueness applied to `σ' ∘ Φ`, a local contraction by `IsLocalContraction.comp`.

## The choices

* Nothing here depends on the shape of the patches: the identities hold for every patch ring and every ring hom `Φ` between such rings, including the constant patch `δ = 1`.
* `IsDeltaUnit.trans` lets the target be the patch ring of a multiple of `σ(δ)`, such as the denominator `δ_j^Φ(τ) δ_l(τ')` of a two-variable patch.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ
local notation "𝒪" => Valuation.integer (absVal (κ := κ))

/-! ### Uniqueness -/

/-- **Lemma A, uniqueness.** Two local contractions of the patch ring of `δ` over `S` at `τ` that agree on `S` and on `τ` are equal. -/
theorem specialize_unique_deltaHens {S : Subring Ω} {e : ℕ} {τ : Fin e → Ω}
    {δ : MvPolynomial (Fin e) S} {σ₁ σ₂ : patchRing S τ δ →+* Ω}
    (h₁ : IsLocalContraction σ₁) (h₂ : IsLocalContraction σ₂)
    (hS : ∀ x : S, σ₁ ⟨x, patchRing.left_le x.2⟩ = σ₂ ⟨x, patchRing.left_le x.2⟩)
    (hτ : ∀ i, σ₁ ⟨τ i, patchRing.τ_mem i⟩ = σ₂ ⟨τ i, patchRing.τ_mem i⟩) : σ₁ = σ₂ := by
  refine ringHom_ext_deltaHens h₁ h₂ fun x hx => ?_
  have hE : adjoinRing S τ ≤ (σ₁.eqLocus σ₂).map (patchRing S τ δ).subtype :=
    Subring.closure_le.2 (Set.union_subset
      (fun y hy => Subring.mem_map.2 ⟨⟨y, patchRing.left_le hy⟩, hS ⟨y, hy⟩, rfl⟩)
      (by
        rintro _ ⟨i, rfl⟩
        exact Subring.mem_map.2 ⟨⟨τ i, patchRing.τ_mem i⟩, hτ i, rfl⟩))
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hE hx)
  obtain rfl : y = ⟨x, le_deltaHens _ _ hx⟩ := Subtype.ext hyx
  exact hy

/-- Two local contractions of `H(C, a)` that agree on the chart ring and on each `a_i` are equal. -/
theorem chartHensel_ringHom_ext {C : Chart k κ} {N : ℕ} {a : Fin N → Ω}
    {σ₁ σ₂ : chartHenselSubring C a →+* Ω} (h₁ : IsLocalContraction σ₁)
    (h₂ : IsLocalContraction σ₂)
    (hR : ∀ (f : Ω) (hf : f ∈ C.ring), σ₁ ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩ =
      σ₂ ⟨f, mem_chartHenselSubring_of_mem_ring hf⟩)
    (hA : ∀ i, σ₁ ⟨a i, mem_chartHenselSubring_apply i⟩ = σ₂ ⟨a i, mem_chartHenselSubring_apply i⟩) :
    σ₁ = σ₂ := by
  refine ringHom_ext_hensClosure h₁ h₂ fun x hx => ?_
  have hE : Subring.closure ((C.ring : Set Ω) ∪ Set.range a) ≤
      (σ₁.eqLocus σ₂).map (chartHenselSubring C a).subtype :=
    Subring.closure_le.2 (Set.union_subset
      (fun f hf => Subring.mem_map.2 ⟨⟨f, mem_chartHenselSubring_of_mem_ring hf⟩, hR f hf, rfl⟩)
      (by
        rintro _ ⟨i, rfl⟩
        exact Subring.mem_map.2 ⟨⟨a i, mem_chartHenselSubring_apply i⟩, hA i, rfl⟩))
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hE hx)
  obtain rfl : y = ⟨x, le_hensClosure _ hx⟩ := Subtype.ext hyx
  exact hy

/-! ### Images of `δ`-Hensel closures -/

/-- In a subring of `𝒪`, a `δ₁`-unit is a `δ'`-unit when `δ₁` is a `δ'`-unit. -/
theorem IsDeltaUnit.trans {T : Subring Ω} (hT : T ≤ 𝒪) {δ₁ δ' u : Ω}
    (hu : IsDeltaUnit T δ₁ u) (h₁ : IsDeltaUnit T δ' δ₁) : IsDeltaUnit T δ' u := by
  obtain ⟨hu1, w, hw, n, hn⟩ := hu
  obtain ⟨hδ1, w', hw', m, hm⟩ := h₁
  refine ⟨hu1, w * w' ^ n, T.mul_mem hw (T.pow_mem hw' n), m * n, ?_⟩
  have hw'1 : absVal w' ≤ 1 := hT hw'
  have hA : absVal (δ₁ * w') ≤ 1 := by
    rw [map_mul, hδ1, one_mul]
    exact hw'1
  have hB : absVal (δ' ^ m) ≤ 1 :=
    calc absVal (δ' ^ m) = absVal (δ₁ * w' - (δ₁ * w' - δ' ^ m)) := by rw [sub_sub_cancel]
      _ ≤ max (absVal (δ₁ * w')) (absVal (δ₁ * w' - δ' ^ m)) := Valuation.map_sub _ _ _
      _ ≤ 1 := max_le hA hm.le
  have hgeom : absVal ((δ₁ * w') ^ n - (δ' ^ m) ^ n) < 1 := by
    rw [← geom_sum₂_mul, map_mul]
    refine (mul_le_of_le_one_left zero_le ?_).trans_lt hm
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le hA) (pow_le_one₀ zero_le hB)
  have heq : u * (w * w' ^ n) - δ' ^ (m * n) =
      (u * w - δ₁ ^ n) * w' ^ n + ((δ₁ * w') ^ n - (δ' ^ m) ^ n) := by
    rw [pow_mul]
    ring
  rw [heq]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hgeom)
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hw'1)).trans_lt hn

/-- A polynomial with coefficients in `H` comes from a polynomial over `H`. -/
private theorem exists_map_subtype_eq {H : Subring Ω} {P : Polynomial Ω}
    (hc : ∀ i, P.coeff i ∈ H) : ∃ P₀ : Polynomial H, P₀.map H.subtype = P :=
  ⟨P.toSubring H fun x hx => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hc n, Polynomial.map_toSubring _ _ _⟩

/-- An element of absolute value `1` is not `0`. -/
private theorem ne_zero_of_absVal_eq_one {x : Ω} (h : absVal x = 1) : x ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h
  exact zero_ne_one h

/-- A local contraction of `deltaHens D δ` maps into a `δ'`-Hensel closed `T ≤ 𝒪` when it maps `D` into `T` and `δ` to a `δ'`-unit of `T`. -/
theorem map_deltaHens_mem {D : Subring Ω} {δ : Ω} (hδ : δ ∈ D)
    {σ : deltaHens D δ →+* Ω} (hσ : IsLocalContraction σ) {T : Subring Ω} (hT𝒪 : T ≤ 𝒪)
    {δ' : Ω} (hT : IsDeltaHenselClosed δ' T)
    (hDT : ∀ x (hx : x ∈ D), σ ⟨x, le_deltaHens D δ hx⟩ ∈ T)
    (hδT : IsDeltaUnit T δ' (σ ⟨δ, le_deltaHens D δ hδ⟩)) (y : deltaHens D δ) : σ y ∈ T := by
  have hH := isDeltaHenselClosed_deltaHens D δ
  have hmemE : ∀ z : deltaHens D δ, (z : Ω) ∈ (T.comap σ).map (deltaHens D δ).subtype ↔ σ z ∈ T :=
    fun z => ⟨fun hz => by
      obtain ⟨y, hy, hyz⟩ := Subring.mem_map.1 hz
      obtain rfl := Subtype.ext hyz
      exact hy, fun hz => Subring.mem_map.2 ⟨z, hz, rfl⟩⟩
  have hEH : (T.comap σ).map (deltaHens D δ).subtype ≤ deltaHens D δ := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subring.mem_map.1 hx
    exact y.2
  have hinv : ∀ v : deltaHens D δ, IsDeltaUnit (deltaHens D δ) δ v →
      ∃ hv : (v : Ω)⁻¹ ∈ deltaHens D δ, v * ⟨_, hv⟩ = 1 := fun v hv =>
    ⟨hH.1 v v.2 hv, Subtype.ext (mul_inv_cancel₀ (ne_zero_of_absVal_eq_one hv.1))⟩
  have hunit : ∀ v : deltaHens D δ, IsDeltaUnit ((T.comap σ).map (deltaHens D δ).subtype) δ v →
      IsDeltaUnit T δ' (σ v) := by
    intro v hv
    obtain ⟨hvi, hvv⟩ := hinv v (hv.mono hEH)
    obtain ⟨-, w, hw, n, hn⟩ := hv
    refine IsDeltaUnit.trans hT𝒪 ⟨hσ.absVal_map_eq_one hvv, _, (hmemE ⟨w, hEH hw⟩).1 hw, n, ?_⟩ hδT
    rw [← map_pow, ← map_mul, ← map_sub]
    exact hσ.2 _ hn
  have hE : IsDeltaHenselClosed δ ((T.comap σ).map (deltaHens D δ).subtype) := by
    refine ⟨fun u hu hδu => ?_, ?_⟩
    · obtain ⟨u', hu'T, rfl⟩ := Subring.mem_map.1 hu
      obtain ⟨hvi, huv⟩ := hinv u' (hδu.mono hEH)
      refine (hmemE ⟨_, hvi⟩).2 ?_
      have hmul : σ u' * σ ⟨_, hvi⟩ = 1 := by rw [← map_mul, huv, map_one]
      rw [eq_inv_of_mul_eq_one_right hmul]
      exact hT.1 _ hu'T (hunit u' hδu)
    · intro P hP hc ϑ h0 ϑ₀ hϑ₀ hlt hδu
      obtain ⟨P₀, hP₀⟩ := exists_map_subtype_eq fun i => hEH (hc i)
      have hϑH : ϑ ∈ deltaHens D δ :=
        hH.2 P hP (fun i => hEH (hc i)) ϑ h0 ϑ₀ (hEH hϑ₀) hlt (hδu.mono hEH)
      obtain ⟨t₀, ht₀T, rfl⟩ := Subring.mem_map.1 hϑ₀
      refine (hmemE ⟨ϑ, hϑH⟩).2 ?_
      have hcoe : ∀ i, ((P₀.coeff i : deltaHens D δ) : Ω) = P.coeff i := fun i => by
        rw [← hP₀, Polynomial.coeff_map]
        rfl
      have hev : ∀ x : deltaHens D δ, ((P₀.eval x : deltaHens D δ) : Ω) = P.eval (x : Ω) :=
        fun x => by
          rw [← hP₀]
          exact (Polynomial.eval_map_apply (f := (deltaHens D δ).subtype) x).symm
      have hev' : ∀ x : deltaHens D δ,
          ((P₀.derivative.eval x : deltaHens D δ) : Ω) = P.derivative.eval (x : Ω) := fun x => by
        rw [← hP₀, Polynomial.derivative_map]
        exact (Polynomial.eval_map_apply (f := (deltaHens D δ).subtype) x).symm
      have hP₀m : P₀.Monic := Polynomial.monic_of_injective Subtype.val_injective (by rw [hP₀]; exact hP)
      refine hT.2 (P₀.map σ) (hP₀m.map σ) (fun i => ?_) (σ ⟨ϑ, hϑH⟩) ?_ (σ t₀) ht₀T ?_ ?_
      · rw [Polynomial.coeff_map]
        refine (hmemE _).1 ?_
        rw [hcoe]
        exact hc i
      · have hz : P₀.eval ⟨ϑ, hϑH⟩ = 0 := Subtype.ext (by rw [hev]; exact h0)
        rw [Polynomial.eval_map_apply, hz, map_zero]
      · rw [← map_sub]
        exact hσ.2 _ hlt
      · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
        refine hunit _ ?_
        rw [hev']
        exact hδu
  have hDE : D ≤ (T.comap σ).map (deltaHens D δ).subtype := fun x hx =>
    (hmemE ⟨x, le_deltaHens D δ hx⟩).2 (hDT x hx)
  exact (hmemE y).1 (deltaHens_le hDE hE y.2)

/-- A local contraction of `Hens(D)` maps into a Hensel closed `T` when it maps `D` into `T`. -/
theorem map_hensClosure_mem {D : Subring Ω} {σ : hensClosure D →+* Ω}
    (hσ : IsLocalContraction σ) {T : Subring Ω} (hT : IsHenselClosed T)
    (hDT : ∀ x (hx : x ∈ D), σ ⟨x, le_hensClosure D hx⟩ ∈ T) (y : hensClosure D) : σ y ∈ T := by
  have hH := isHenselClosed_hensClosure D
  have hmemE : ∀ z : hensClosure D, (z : Ω) ∈ (T.comap σ).map (hensClosure D).subtype ↔ σ z ∈ T :=
    fun z => ⟨fun hz => by
      obtain ⟨y, hy, hyz⟩ := Subring.mem_map.1 hz
      obtain rfl := Subtype.ext hyz
      exact hy, fun hz => Subring.mem_map.2 ⟨z, hz, rfl⟩⟩
  have hEH : (T.comap σ).map (hensClosure D).subtype ≤ hensClosure D := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subring.mem_map.1 hx
    exact y.2
  have hinv : ∀ v : hensClosure D, absVal (v : Ω) = 1 →
      ∃ hv : (v : Ω)⁻¹ ∈ hensClosure D, v * ⟨_, hv⟩ = 1 := fun v hv =>
    ⟨hH.1 v v.2 hv, Subtype.ext (mul_inv_cancel₀ (ne_zero_of_absVal_eq_one hv))⟩
  have hE : IsHenselClosed ((T.comap σ).map (hensClosure D).subtype) := by
    refine ⟨fun u hu h1 => ?_, ?_⟩
    · obtain ⟨u', hu'T, rfl⟩ := Subring.mem_map.1 hu
      obtain ⟨hvi, huv⟩ := hinv u' h1
      refine (hmemE ⟨_, hvi⟩).2 ?_
      have hmul : σ u' * σ ⟨_, hvi⟩ = 1 := by rw [← map_mul, huv, map_one]
      rw [eq_inv_of_mul_eq_one_right hmul]
      exact hT.1 _ hu'T (hσ.absVal_map_eq_one huv)
    · rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
      obtain ⟨P₀, hP₀⟩ := exists_map_subtype_eq fun i => hEH (hc i)
      have hϑH : ϑ ∈ hensClosure D :=
        hH.2 P hP (fun i => hEH (hc i)) ϑ h0 hd ⟨ϑ₀, hEH hϑ₀, hlt⟩
      obtain ⟨t₀, ht₀T, rfl⟩ := Subring.mem_map.1 hϑ₀
      refine (hmemE ⟨ϑ, hϑH⟩).2 ?_
      have hcoe : ∀ i, ((P₀.coeff i : hensClosure D) : Ω) = P.coeff i := fun i => by
        rw [← hP₀, Polynomial.coeff_map]
        rfl
      have hev : ∀ x : hensClosure D, ((P₀.eval x : hensClosure D) : Ω) = P.eval (x : Ω) :=
        fun x => by
          rw [← hP₀]
          exact (Polynomial.eval_map_apply (f := (hensClosure D).subtype) x).symm
      have hev' : ∀ x : hensClosure D,
          ((P₀.derivative.eval x : hensClosure D) : Ω) = P.derivative.eval (x : Ω) := fun x => by
        rw [← hP₀, Polynomial.derivative_map]
        exact (Polynomial.eval_map_apply (f := (hensClosure D).subtype) x).symm
      have hP₀m : P₀.Monic := Polynomial.monic_of_injective Subtype.val_injective (by rw [hP₀]; exact hP)
      refine hT.2 (P₀.map σ) (hP₀m.map σ) (fun i => ?_) (σ ⟨ϑ, hϑH⟩) ?_ ?_ ⟨σ t₀, ht₀T, ?_⟩
      · rw [Polynomial.coeff_map]
        refine (hmemE _).1 ?_
        rw [hcoe]
        exact hc i
      · have hz : P₀.eval ⟨ϑ, hϑH⟩ = 0 := Subtype.ext (by rw [hev]; exact h0)
        rw [Polynomial.eval_map_apply, hz, map_zero]
      · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
        have hd' : absVal ((P₀.derivative.eval ⟨ϑ, hϑH⟩ : hensClosure D) : Ω) = 1 := by
          rw [hev']
          exact hd
        obtain ⟨_, hvv⟩ := hinv _ hd'
        exact hσ.absVal_map_eq_one hvv
      · rw [← map_sub]
        exact hσ.2 _ hlt
  have hDE : D ≤ (T.comap σ).map (hensClosure D).subtype := fun x hx =>
    (hmemE ⟨x, le_hensClosure D hx⟩).2 (hDT x hx)
  exact (hmemE y).1 (hensClosure_le hDE hE y.2)

/-! ### Composites of patches -/

/-- A local contraction of `deltaHens D δ` that maps `D` into a `δ'`-Hensel closed `T ≤ 𝒪` and `δ` to a `δ'`-unit of `T` factors through `T`. -/
theorem exists_comp_subtype_eq_deltaHens {D : Subring Ω} {δ : Ω} (hδ : δ ∈ D)
    {σ : deltaHens D δ →+* Ω} (hσ : IsLocalContraction σ) {T : Subring Ω} (hT𝒪 : T ≤ 𝒪)
    {δ' : Ω} (hT : IsDeltaHenselClosed δ' T)
    (hDT : ∀ x (hx : x ∈ D), σ ⟨x, le_deltaHens D δ hx⟩ ∈ T)
    (hδT : IsDeltaUnit T δ' (σ ⟨δ, le_deltaHens D δ hδ⟩)) :
    ∃ Φ : deltaHens D δ →+* T, T.subtype.comp Φ = σ :=
  ⟨σ.codRestrict T (map_deltaHens_mem hδ hσ hT𝒪 hT hDT hδT), RingHom.ext fun _ => rfl⟩

/-- **The composite of patches.** A local contraction of the patch ring of `δ` over `S` at `τ` that maps `S` and `τ` into a `δ'`-Hensel closed `T ≤ 𝒪`, and `δ(τ)` to a `δ'`-unit of `T`, factors through `T`. -/
theorem exists_comp_subtype_eq_patchRing {S : Subring Ω} {e : ℕ} {τ : Fin e → Ω}
    {δ : MvPolynomial (Fin e) S} {σ : patchRing S τ δ →+* Ω} (hσ : IsLocalContraction σ)
    {T : Subring Ω} (hT𝒪 : T ≤ 𝒪) {δ' : Ω} (hT : IsDeltaHenselClosed δ' T)
    (hST : ∀ x : S, σ ⟨x, patchRing.left_le x.2⟩ ∈ T)
    (hτT : ∀ i, σ ⟨τ i, patchRing.τ_mem i⟩ ∈ T)
    (hδT : IsDeltaUnit T δ' (σ ⟨MvPolynomial.eval₂ S.subtype τ δ, patchRing.delta_mem τ δ⟩)) :
    ∃ Φ : patchRing S τ δ →+* T, T.subtype.comp Φ = σ := by
  refine exists_comp_subtype_eq_deltaHens (eval₂_mem_adjoinRing τ δ) hσ hT𝒪 hT (fun x hx => ?_) hδT
  have hE : adjoinRing S τ ≤ (T.comap σ).map (patchRing S τ δ).subtype :=
    Subring.closure_le.2 (Set.union_subset
      (fun y hy => Subring.mem_map.2 ⟨⟨y, patchRing.left_le hy⟩, hST ⟨y, hy⟩, rfl⟩)
      (by
        rintro _ ⟨i, rfl⟩
        exact Subring.mem_map.2 ⟨⟨τ i, patchRing.τ_mem i⟩, hτT i, rfl⟩))
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hE hx)
  obtain rfl : y = ⟨x, le_deltaHens _ _ hx⟩ := Subtype.ext hyx
  exact hy

/-- **The composition identity.** For a ring hom `Φ` from the patch ring of `δ` over `S` at `τ` into `T` that is a local contraction, and local contractions `σ'` of `T` and `σ` of the patch ring, `σ' ∘ Φ = σ` as soon as both sides agree on `S` and on `τ`. -/
theorem specialize_comp_eq {S : Subring Ω} {e : ℕ} {τ : Fin e → Ω} {δ : MvPolynomial (Fin e) S}
    {T : Subring Ω} {Φ : patchRing S τ δ →+* T} (hΦ : IsLocalContraction (T.subtype.comp Φ))
    {σ' : T →+* Ω} (hσ' : IsLocalContraction σ') {σ : patchRing S τ δ →+* Ω}
    (hσ : IsLocalContraction σ)
    (hS : ∀ x : S, σ' (Φ ⟨x, patchRing.left_le x.2⟩) = σ ⟨x, patchRing.left_le x.2⟩)
    (hτ : ∀ i, σ' (Φ ⟨τ i, patchRing.τ_mem i⟩) = σ ⟨τ i, patchRing.τ_mem i⟩) :
    σ'.comp Φ = σ :=
  specialize_unique_deltaHens (hσ'.comp hΦ) hσ hS hτ

/-- **The composition identity on `Hens(D)`.** For a ring hom `Φ` from `Hens(D)` into `T` that is a local contraction, and local contractions `σ'` of `T` and `σ` of `Hens(D)`, `σ' ∘ Φ = σ` as soon as both sides agree on `D`. -/
theorem specialize_comp_eq_hensClosure {D : Subring Ω} {T : Subring Ω} {Φ : hensClosure D →+* T}
    (hΦ : IsLocalContraction (T.subtype.comp Φ)) {σ' : T →+* Ω} (hσ' : IsLocalContraction σ')
    {σ : hensClosure D →+* Ω} (hσ : IsLocalContraction σ)
    (hD : ∀ x (hx : x ∈ D), σ' (Φ ⟨x, le_hensClosure D hx⟩) = σ ⟨x, le_hensClosure D hx⟩) :
    σ'.comp Φ = σ :=
  ringHom_ext_hensClosure (hσ'.comp hΦ) hσ hD

/-- **Equivariance.** For an isometric automorphism `g` of `Ω` and local contractions `σ`, `σ'` of the patch ring of `δ` over `S` at `τ`, `g ∘ σ = σ'` as soon as both sides agree on `S` and on `τ`. -/
theorem isometric_comp_specialize_eq {S : Subring Ω} {e : ℕ} {τ : Fin e → Ω}
    {δ : MvPolynomial (Fin e) S} {σ σ' : patchRing S τ δ →+* Ω} (hσ : IsLocalContraction σ)
    (hσ' : IsLocalContraction σ') {g : Ω ≃+* Ω} (hg : IsIsometric g)
    (hS : ∀ x : S, g (σ ⟨x, patchRing.left_le x.2⟩) = σ' ⟨x, patchRing.left_le x.2⟩)
    (hτ : ∀ i, g (σ ⟨τ i, patchRing.τ_mem i⟩) = σ' ⟨τ i, patchRing.τ_mem i⟩) :
    (g : Ω →+* Ω).comp σ = σ' :=
  specialize_unique_deltaHens (hσ.isometric_comp hg) hσ' hS hτ

end Singularity.Charts
