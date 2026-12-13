/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HensClosure
import Singularity.Charts.Proof.BallPoint
import Singularity.Charts.Proof.NearLiftBound

/-!
# The `δ`-Hensel closure and local contractions

This file is the base of the patch rings of route Θ for Statement C♭ (item Θ3 of Statement C, part I of the patch base). A patch of a Henselian formula lives on the ring `S[τ]` with the inverse of a polynomial `δ(τ)` and the Hensel roots over it: the `δ`-Hensel closure of `S[τ]`. Points of these rings are local contractions, ring homs into `Ω` that keep the closed and the open unit ball. Two local contractions out of a Hensel closure or a `δ`-Hensel closure that agree on the generators are equal.

## Main results

* `Charts.IsLocalContraction`: a ring hom `σ : S → Ω` with `|σ x| ≤ 1` for all `x`, and `|σ x| < 1` when `|x| < 1`. Isometric maps of a subring of `𝒪` (`IsLocalContraction.of_isometric`) and ball points of a subring of `𝒪` (`IsBallPoint.isLocalContraction`) are local contractions.
* `Charts.IsDeltaUnit`, `Charts.IsDeltaHenselClosed`, `Charts.deltaHens`: an element `u` with `|u| = 1` whose residue divides a power of the residue of `δ`, the subrings that hold the inverses of their `δ`-units and the Hensel roots with a `δ`-unit derivative at the approximate root, and the smallest such subring that contains `D`.
* `Charts.adjoinRing`, `Charts.patchRing`: the ring `S[τ]` and the patch ring `deltaHens (S[τ]) (δ(τ))`.
* `Charts.ringHom_ext_hensClosure`, `Charts.ringHom_ext_deltaHens`: two local contractions out of `Hens(D)`, or out of `deltaHens D δ`, that agree on `D` are equal.

## The proofs

The equalizer of two local contractions `σ₁, σ₂` is a subring that contains `D`. It holds the inverses: if `σ₁ u = σ₂ u` and `u u⁻¹ = 1`, then `σ₁ u⁻¹ = σ₁ u⁻¹ σ₂ u σ₂ u⁻¹ = σ₂ u⁻¹`. It holds the Hensel roots: for a root `ϑ` of a monic `P` whose coefficients and approximate root `ϑ₀` lie in the equalizer, both `σ₁ ϑ` and `σ₂ ϑ` are roots of the same polynomial `P^σ` with integral coefficients, within distance `< 1` of a point where the derivative of `P^σ` has absolute value `1`, so they are equal by Hensel uniqueness in `Ω` (`Charts.eq_of_eval_eq_zero`). The derivative has absolute value `1` there because it is `σ₁` of an element `u` whose inverse is in the ring: then `σ₁ u σ₁ u⁻¹ = 1` with both factors of absolute value at most `1`. So the equalizer is (`δ`-)Hensel closed and contains the closure.

## The choices

* `IsLocalContraction` asks no nearness `|σ x - x| < 1`: the specializations `τ ↦ π(ν₀) s` of route Θ send `τ`, of absolute value `1`, to a point of absolute value less than `1`. The two ball conditions are what Hensel uniqueness needs.
* `IsDeltaUnit S δ u` asks `|u| = 1` and `|u w - δ^n| < 1` for some `w ∈ S` and `n`. It is monotone in `S`, so an intersection of `δ`-Hensel closed subrings is `δ`-Hensel closed (`isDeltaHenselClosed_sInf`). The Hensel roots of a `δ`-Hensel closed ring ask the `δ`-unit condition at the approximate root `ϑ₀ ∈ S`, not at the root, so that the condition is about elements of `S`.
* The uniqueness theorems need no hypothesis on `D` or `δ`: the integrality that Hensel uniqueness needs comes from the local contractions.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### Local contractions -/

/-- `σ` is a **local contraction**: it maps `S` into the closed unit ball and the elements of `S` in the open unit ball into the open unit ball. -/
def IsLocalContraction {S : Subring (HahnSeries ℝ κ)} (σ : S →+* HahnSeries ℝ κ) : Prop :=
  (∀ x : S, absVal (σ x) ≤ 1) ∧ ∀ x : S, absVal (x : Ω) < 1 → absVal (σ x) < 1

namespace IsLocalContraction

variable {S T : Subring (HahnSeries ℝ κ)}

/-- A ring hom of a subring of `𝒪` that keeps absolute values is a local contraction. -/
theorem of_isometric (hS : S ≤ (absVal (κ := κ)).integer) {σ : S →+* HahnSeries ℝ κ}
    (h : ∀ x : S, absVal (σ x) = absVal (x : Ω)) : IsLocalContraction σ :=
  ⟨fun x => (h x).trans_le (hS x.2), fun x hx => (h x).trans_lt hx⟩

/-- A composite of local contractions is a local contraction. -/
theorem comp {σ : T →+* HahnSeries ℝ κ} {φ : S →+* T} (hσ : IsLocalContraction σ)
    (hφ : IsLocalContraction (T.subtype.comp φ)) : IsLocalContraction (σ.comp φ) :=
  ⟨fun x => hσ.1 (φ x), fun x hx => hσ.2 (φ x) (hφ.2 x hx)⟩

/-- An isometric automorphism of `Ω` after a local contraction is a local contraction. -/
theorem isometric_comp {σ : S →+* HahnSeries ℝ κ} (hσ : IsLocalContraction σ)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsIsometric g) :
    IsLocalContraction ((g : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp σ) :=
  ⟨fun x => (hg (σ x)).trans_le (hσ.1 x), fun x hx => (hg (σ x)).trans_lt (hσ.2 x hx)⟩

/-- A local contraction keeps the absolute value `1` of an element whose inverse is in the ring. -/
theorem absVal_map_eq_one {σ : S →+* HahnSeries ℝ κ} (hσ : IsLocalContraction σ) {u v : S}
    (huv : u * v = 1) : absVal (σ u) = 1 := by
  refine le_antisymm (hσ.1 u) ?_
  calc (1 : ℝ≥0) = absVal (σ u * σ v) := by rw [← map_mul, huv, map_one, map_one]
    _ = absVal (σ u) * absVal (σ v) := map_mul _ _ _
    _ ≤ absVal (σ u) := mul_le_of_le_one_right zero_le (hσ.1 v)

end IsLocalContraction

/-- A ball point of a subring of `𝒪` is a local contraction. -/
theorem IsBallPoint.isLocalContraction {S : Subring (HahnSeries ℝ κ)}
    (hS : S ≤ (absVal (κ := κ)).integer) {r : ℕ} {z : Fin r → HahnSeries ℝ κ} {η : ℝ≥0}
    {π : S →+* HahnSeries ℝ κ} (hπ : IsBallPoint k S z η π) : IsLocalContraction π :=
  ⟨fun x => hπ.absVal_map_le_one (hS x.2), fun _ hx => hπ.absVal_map_lt_one hx⟩

/-! ### `δ`-units and the `δ`-Hensel closure -/

/-- `u` is a **`δ`-unit** of `S`: `|u| = 1`, and `|u w - δ ^ n| < 1` for some `w ∈ S` and `n`, so that the residue of `u` divides a power of the residue of `δ`. -/
def IsDeltaUnit (S : Subring (HahnSeries ℝ κ)) (δ u : HahnSeries ℝ κ) : Prop :=
  absVal u = 1 ∧ ∃ w ∈ S, ∃ n : ℕ, absVal (u * w - δ ^ n) < 1

/-- `S` is **`δ`-Hensel closed**: it holds the inverses of its `δ`-units, and every root `ϑ` of a monic polynomial over `S` with `|ϑ - ϑ₀| < 1` for some `ϑ₀ ∈ S` at which the derivative is a `δ`-unit. -/
def IsDeltaHenselClosed (δ : HahnSeries ℝ κ) (S : Subring (HahnSeries ℝ κ)) : Prop :=
  (∀ u ∈ S, IsDeltaUnit S δ u → u⁻¹ ∈ S) ∧
    ∀ P : Polynomial (HahnSeries ℝ κ), P.Monic → (∀ i, P.coeff i ∈ S) → ∀ ϑ, P.eval ϑ = 0 →
      ∀ ϑ₀ ∈ S, absVal (ϑ - ϑ₀) < 1 → IsDeltaUnit S δ (P.derivative.eval ϑ₀) → ϑ ∈ S

/-- The **`δ`-Hensel closure** of `D`: the smallest `δ`-Hensel closed subring of `Ω` that contains `D`. -/
noncomputable def deltaHens (D : Subring (HahnSeries ℝ κ)) (δ : HahnSeries ℝ κ) : Subring (HahnSeries ℝ κ) :=
  sInf {S | D ≤ S ∧ IsDeltaHenselClosed δ S}

/-- `S[τ]`, the subring of `Ω` generated by `S` and the tuple `τ`. -/
noncomputable def adjoinRing (S : Subring (HahnSeries ℝ κ)) {e : ℕ} (τ : Fin e → HahnSeries ℝ κ) :
    Subring (HahnSeries ℝ κ) :=
  Subring.closure ((S : Set (HahnSeries ℝ κ)) ∪ Set.range τ)

/-- The **patch ring** of the polynomial `δ` over `S` at the tuple `τ`: the `δ(τ)`-Hensel closure of `S[τ]`. -/
noncomputable abbrev patchRing (S : Subring (HahnSeries ℝ κ)) {e : ℕ} (τ : Fin e → HahnSeries ℝ κ)
    (δ : MvPolynomial (Fin e) S) : Subring (HahnSeries ℝ κ) :=
  deltaHens (adjoinRing S τ) (MvPolynomial.eval₂ S.subtype τ δ)

/-- A `δ`-unit of `S` is a `δ`-unit of every larger ring. -/
theorem IsDeltaUnit.mono {S T : Subring (HahnSeries ℝ κ)} (hST : S ≤ T) {δ u : HahnSeries ℝ κ}
    (h : IsDeltaUnit S δ u) : IsDeltaUnit T δ u :=
  ⟨h.1, h.2.imp fun _ ⟨hw, hn⟩ => ⟨hST hw, hn⟩⟩

/-- A `δ`-unit of `S` is a `δ ε`-unit for every `ε ∈ S` with `|ε| ≤ 1`. -/
theorem IsDeltaUnit.mul_right {S : Subring (HahnSeries ℝ κ)} {δ u ε : HahnSeries ℝ κ}
    (h : IsDeltaUnit S δ u) (hε : ε ∈ S) (hε1 : absVal ε ≤ 1) : IsDeltaUnit S (δ * ε) u := by
  obtain ⟨h1, w, hw, n, hn⟩ := h
  refine ⟨h1, w * ε ^ n, S.mul_mem hw (S.pow_mem hε n), n, ?_⟩
  rw [show u * (w * ε ^ n) - (δ * ε) ^ n = ε ^ n * (u * w - δ ^ n) by ring, map_mul, map_pow]
  exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hε1)).trans_lt hn

/-- The element `δ` is a `δ`-unit of every ring that contains it, when `|δ| = 1`. -/
theorem isDeltaUnit_self {S : Subring (HahnSeries ℝ κ)} {δ : HahnSeries ℝ κ}
    (hδ1 : absVal δ = 1) : IsDeltaUnit S δ δ :=
  ⟨hδ1, 1, S.one_mem, 1, by simp⟩

/-- The field `Ω` is `δ`-Hensel closed. -/
theorem isDeltaHenselClosed_top (δ : HahnSeries ℝ κ) :
    IsDeltaHenselClosed δ (⊤ : Subring (HahnSeries ℝ κ)) :=
  ⟨fun _ _ _ => Subring.mem_top _, fun _ _ _ _ _ _ _ _ _ => Subring.mem_top _⟩

/-- An intersection of `δ`-Hensel closed subrings is `δ`-Hensel closed. -/
theorem isDeltaHenselClosed_sInf {δ : HahnSeries ℝ κ} {𝒮 : Set (Subring (HahnSeries ℝ κ))}
    (h : ∀ S ∈ 𝒮, IsDeltaHenselClosed δ S) : IsDeltaHenselClosed δ (sInf 𝒮) := by
  refine ⟨fun u hu hδu => Subring.mem_sInf.2 fun S hS =>
    (h S hS).1 u (Subring.mem_sInf.1 hu S hS) (hδu.mono (sInf_le hS)), ?_⟩
  intro P hP hc ϑ h0 ϑ₀ hϑ₀ hlt hδu
  exact Subring.mem_sInf.2 fun S hS => (h S hS).2 P hP (fun i => Subring.mem_sInf.1 (hc i) S hS)
    ϑ h0 ϑ₀ (Subring.mem_sInf.1 hϑ₀ S hS) hlt (hδu.mono (sInf_le hS))

/-- The valuation ring `𝒪` of `Ω` is `δ`-Hensel closed. -/
theorem isDeltaHenselClosed_integer (δ : HahnSeries ℝ κ) :
    IsDeltaHenselClosed δ (absVal (κ := κ)).integer := by
  refine ⟨fun u _ hu => ?_, fun _ _ _ ϑ _ ϑ₀ hϑ₀ hlt _ => ?_⟩
  · rw [Valuation.mem_integer_iff, map_inv₀, hu.1, inv_one]
  · rw [Valuation.mem_integer_iff] at hϑ₀ ⊢
    calc absVal ϑ = absVal (ϑ₀ + (ϑ - ϑ₀)) := by rw [add_sub_cancel]
      _ ≤ max (absVal ϑ₀) (absVal (ϑ - ϑ₀)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hϑ₀ hlt.le

section deltaHens

variable {D D' : Subring (HahnSeries ℝ κ)} {δ : HahnSeries ℝ κ}

/-- The ring `D` lies in its `δ`-Hensel closure. -/
theorem le_deltaHens (D : Subring (HahnSeries ℝ κ)) (δ : HahnSeries ℝ κ) : D ≤ deltaHens D δ :=
  le_sInf fun _ hS => hS.1

/-- The `δ`-Hensel closure is `δ`-Hensel closed. -/
theorem isDeltaHenselClosed_deltaHens (D : Subring (HahnSeries ℝ κ)) (δ : HahnSeries ℝ κ) :
    IsDeltaHenselClosed δ (deltaHens D δ) :=
  isDeltaHenselClosed_sInf fun _ hS => hS.2

/-- The `δ`-Hensel closure of `D` lies in every `δ`-Hensel closed subring that contains `D`. -/
theorem deltaHens_le {H : Subring (HahnSeries ℝ κ)} (hDH : D ≤ H) (hH : IsDeltaHenselClosed δ H) :
    deltaHens D δ ≤ H :=
  sInf_le ⟨hDH, hH⟩

/-- For a `δ`-Hensel closed `H`, `deltaHens D δ ⊆ H` exactly when `D ⊆ H`. -/
theorem deltaHens_le_iff {H : Subring (HahnSeries ℝ κ)} (hH : IsDeltaHenselClosed δ H) :
    deltaHens D δ ≤ H ↔ D ≤ H :=
  ⟨(le_deltaHens D δ).trans, fun h => deltaHens_le h hH⟩

/-- If `D ⊆ 𝒪`, then `deltaHens D δ ⊆ 𝒪`. -/
theorem deltaHens_le_integer (hD : D ≤ (absVal (κ := κ)).integer) :
    deltaHens D δ ≤ (absVal (κ := κ)).integer :=
  deltaHens_le hD (isDeltaHenselClosed_integer δ)

/-- `D ⊆ D'` gives `deltaHens D δ ⊆ deltaHens D' δ`. -/
theorem deltaHens_mono (h : D ≤ D') : deltaHens D δ ≤ deltaHens D' δ :=
  deltaHens_le (h.trans (le_deltaHens D' δ)) (isDeltaHenselClosed_deltaHens D' δ)

/-- If `δ' = δ ε` with `ε ∈ D` and `|ε| ≤ 1`, then `deltaHens D δ ⊆ deltaHens D δ'`: a `δ`-unit is a `δ'`-unit. -/
theorem deltaHens_le_of_dvd {ε : HahnSeries ℝ κ} (hε : ε ∈ D) (hε1 : absVal ε ≤ 1) :
    deltaHens D δ ≤ deltaHens D (δ * ε) := by
  have hε' := le_deltaHens D (δ * ε) hε
  have hH := isDeltaHenselClosed_deltaHens D (δ * ε)
  refine deltaHens_le (le_deltaHens D _) ⟨fun u hu hδu => hH.1 u hu (hδu.mul_right hε' hε1),
    fun P hP hc ϑ h0 ϑ₀ hϑ₀ hlt hδu => hH.2 P hP hc ϑ h0 ϑ₀ hϑ₀ hlt (hδu.mul_right hε' hε1)⟩

/-- The `δ`-Hensel closure holds the inverses of its `δ`-units. -/
theorem inv_mem_deltaHens {u : HahnSeries ℝ κ} (hu : u ∈ deltaHens D δ)
    (hδu : IsDeltaUnit (deltaHens D δ) δ u) : u⁻¹ ∈ deltaHens D δ :=
  (isDeltaHenselClosed_deltaHens D δ).1 u hu hδu

/-- If `δ ∈ D` and `|δ| = 1`, then `δ⁻¹` lies in the `δ`-Hensel closure of `D`. -/
theorem inv_delta_mem_deltaHens (hδ : δ ∈ D) (hδ1 : absVal δ = 1) : δ⁻¹ ∈ deltaHens D δ :=
  inv_mem_deltaHens (le_deltaHens D δ hδ) (isDeltaUnit_self hδ1)

/-- A local contraction of the `δ`-Hensel closure keeps `|δ| = 1`, since `δ⁻¹` lies in the ring. -/
theorem IsLocalContraction.absVal_map_delta (hδ : δ ∈ D) (hδ1 : absVal δ = 1)
    {σ : deltaHens D δ →+* HahnSeries ℝ κ} (hσ : IsLocalContraction σ) :
    absVal (σ ⟨δ, le_deltaHens D δ hδ⟩) = 1 :=
  hσ.absVal_map_eq_one (v := ⟨δ⁻¹, inv_delta_mem_deltaHens hδ hδ1⟩)
    (Subtype.ext (mul_inv_cancel₀ (by rintro rfl; simp at hδ1)))

end deltaHens

/-! ### Patch rings -/

namespace patchRing

variable {S : Subring (HahnSeries ℝ κ)} {e : ℕ} {τ : Fin e → HahnSeries ℝ κ}
  {δ : MvPolynomial (Fin e) S}

/-- The ring `S` lies in the patch ring. -/
theorem left_le : S ≤ patchRing S τ δ :=
  fun _ hx => le_deltaHens _ _ (Subring.subset_closure (Or.inl hx))

/-- Each entry of `τ` lies in the patch ring. -/
theorem τ_mem (i : Fin e) : τ i ∈ patchRing S τ δ :=
  le_deltaHens _ _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

end patchRing

/-- The value at `τ` of a polynomial over `S` lies in `S[τ]`. -/
theorem eval₂_mem_adjoinRing {S : Subring (HahnSeries ℝ κ)} {e : ℕ} (τ : Fin e → HahnSeries ℝ κ)
    (p : MvPolynomial (Fin e) S) : MvPolynomial.eval₂ S.subtype τ p ∈ adjoinRing S τ := by
  refine MvPolynomial.induction_on (motive := fun p => MvPolynomial.eval₂ S.subtype τ p ∈ adjoinRing S τ)
    p (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · rw [MvPolynomial.eval₂_C]
    exact Subring.subset_closure (Or.inl a.2)
  · rw [MvPolynomial.eval₂_add]
    exact add_mem hp hq
  · rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact mul_mem hp (Subring.subset_closure (Or.inr ⟨i, rfl⟩))

/-- The element `δ(τ)` lies in the patch ring. -/
theorem patchRing.delta_mem {S : Subring (HahnSeries ℝ κ)} {e : ℕ} (τ : Fin e → HahnSeries ℝ κ)
    (δ : MvPolynomial (Fin e) S) : MvPolynomial.eval₂ S.subtype τ δ ∈ patchRing S τ δ :=
  le_deltaHens _ _ (eval₂_mem_adjoinRing τ δ)

/-- The patch ring of `δ = 1` is the `1`-Hensel closure of `S[τ]`. -/
theorem patchRing_one (S : Subring (HahnSeries ℝ κ)) {e : ℕ} (τ : Fin e → HahnSeries ℝ κ) :
    patchRing S τ 1 = deltaHens (adjoinRing S τ) 1 := by
  unfold patchRing
  rw [MvPolynomial.eval₂_one]

/-! ### Uniqueness of local contractions -/

section Ext

variable {S : Subring (HahnSeries ℝ κ)}

/-- Two local contractions of `S` that agree on the coefficients of a polynomial `P` over `S` agree at each root `ϑ ∈ S` of `P` near a point `c ∈ S` where `σ₁ P'` has absolute value `1`: `|σ₁ ϑ - σ₁ c| < 1` and `|σ₂ ϑ - σ₁ c| < 1`. -/
private theorem eq_of_isRoot_of_isLocalContraction {σ₁ σ₂ : S →+* HahnSeries ℝ κ}
    (h₁ : IsLocalContraction σ₁) {P : Polynomial (HahnSeries ℝ κ)} (hc : ∀ i, P.coeff i ∈ S)
    (hPc : ∀ i, σ₁ ⟨P.coeff i, hc i⟩ = σ₂ ⟨P.coeff i, hc i⟩) {ϑ c : S} (h0 : P.eval (ϑ : Ω) = 0)
    (hd : ∀ v : S, (v : Ω) = P.derivative.eval (c : Ω) → absVal (σ₁ v) = 1)
    (hc₁ : absVal (σ₁ ϑ - σ₁ c) < 1) (hc₂ : absVal (σ₂ ϑ - σ₁ c) < 1) : σ₁ ϑ = σ₂ ϑ := by
  have hcs : (P.coeffs : Set (HahnSeries ℝ κ)) ⊆ S := fun x hx => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hc n
  set P₀ := P.toSubring S hcs
  have hmap : P₀.map S.subtype = P := Polynomial.map_toSubring _ _ _
  have hcoeff : ∀ n, P₀.coeff n = ⟨P.coeff n, hc n⟩ := fun n =>
    Subtype.ext (Polynomial.coeff_toSubring P S hcs)
  have hQ : P₀.map σ₂ = P₀.map σ₁ := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, hcoeff, hPc]
  have heval : ∀ x : S, P.eval (x : Ω) = ((P₀.eval x : S) : Ω) := fun x => by
    rw [← hmap]
    exact Polynomial.eval_map_apply (f := S.subtype) x
  have heval' : ∀ x : S, P.derivative.eval (x : Ω) = ((P₀.derivative.eval x : S) : Ω) := fun x => by
    rw [← hmap, Polynomial.derivative_map]
    exact Polynomial.eval_map_apply (f := S.subtype) x
  have hP₀ : P₀.eval ϑ = 0 := Subtype.ext (by rw [← heval, h0]; rfl)
  have hroot : ∀ σ : S →+* HahnSeries ℝ κ, (P₀.map σ).eval (σ ϑ) = 0 := fun σ => by
    rw [Polynomial.eval_map_apply, hP₀, map_zero]
  refine eq_of_eval_eq_zero (H := P₀.map σ₁) (x := σ₁ c) (fun i => ?_) (h₁.1 c) ?_ (hroot σ₁)
    (hQ ▸ hroot σ₂) hc₁ hc₂
  · rw [Polynomial.coeff_map]
    exact h₁.1 _
  · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact hd _ (heval' c).symm

/-- In a ring that maps to `Ω` by two ring homs, an inverse `v` of `u` with `σ₁ u = σ₂ u` has `σ₁ v = σ₂ v`. -/
private theorem eq_of_mul_eq_one_of_eq {σ₁ σ₂ : S →+* HahnSeries ℝ κ} {u v : S} (huv : u * v = 1)
    (hu : σ₁ u = σ₂ u) : σ₁ v = σ₂ v :=
  calc σ₁ v = σ₁ v * σ₂ (u * v) := by rw [huv, map_one, mul_one]
    _ = σ₁ (v * u) * σ₂ v := by rw [map_mul, map_mul, ← hu]; ring
    _ = σ₂ v := by rw [mul_comm v u, huv, map_one, one_mul]

/-- The equalizer of two ring homs out of `H`, as a subring of `Ω`. -/
private theorem mem_eqLocus_map {H : Subring (HahnSeries ℝ κ)} {σ₁ σ₂ : H →+* HahnSeries ℝ κ}
    {x : HahnSeries ℝ κ} :
    x ∈ (σ₁.eqLocus σ₂).map H.subtype ↔ ∃ hx : x ∈ H, σ₁ ⟨x, hx⟩ = σ₂ ⟨x, hx⟩ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- Two local contractions out of the Hensel closure `Hens(D)` that agree on `D` are equal. -/
theorem ringHom_ext_hensClosure {D : Subring (HahnSeries ℝ κ)}
    {σ₁ σ₂ : hensClosure D →+* HahnSeries ℝ κ}
    (h₁ : IsLocalContraction σ₁) (h₂ : IsLocalContraction σ₂)
    (h : ∀ x (hx : x ∈ D), σ₁ ⟨x, le_hensClosure D hx⟩ = σ₂ ⟨x, le_hensClosure D hx⟩) :
    σ₁ = σ₂ := by
  have hH := isHenselClosed_hensClosure D
  set E := (σ₁.eqLocus σ₂).map (hensClosure D).subtype
  have hEH : E ≤ hensClosure D := fun x hx => (mem_eqLocus_map.1 hx).1
  have hDE : D ≤ E := fun x hx => mem_eqLocus_map.2 ⟨_, h x hx⟩
  have hinv : ∀ u (hu : u ∈ (hensClosure D)), absVal u = 1 → ∃ hv : u⁻¹ ∈ (hensClosure D),
      (⟨u, hu⟩ : (hensClosure D)) * ⟨u⁻¹, hv⟩ = 1 := fun u hu h1 =>
    ⟨hH.1 u hu h1, Subtype.ext (mul_inv_cancel₀ (by rintro rfl; simp at h1))⟩
  have hE : IsHenselClosed E := by
    refine ⟨fun u hu h1 => ?_, ?_⟩
    · obtain ⟨hu, heq⟩ := mem_eqLocus_map.1 hu
      obtain ⟨hv, huv⟩ := hinv u hu h1
      exact mem_eqLocus_map.2 ⟨hv, eq_of_mul_eq_one_of_eq huv heq⟩
    · rintro P hP hc ϑ h0 hd ⟨ϑ₀, hϑ₀, hlt⟩
      obtain ⟨hϑ₀H, heq₀⟩ := mem_eqLocus_map.1 hϑ₀
      have hcH : ∀ i, P.coeff i ∈ hensClosure D := fun i => hEH (hc i)
      have hϑ : ϑ ∈ hensClosure D := hH.2 P hP hcH ϑ h0 hd ⟨ϑ₀, hϑ₀H, hlt⟩
      refine mem_eqLocus_map.2 ⟨hϑ, ?_⟩
      have hsub : ∀ σ : (hensClosure D) →+* HahnSeries ℝ κ, IsLocalContraction σ →
          absVal (σ ⟨ϑ, hϑ⟩ - σ ⟨ϑ₀, hϑ₀H⟩) < 1 := fun σ hσ => by
        rw [← map_sub]
        exact hσ.2 _ hlt
      refine eq_of_isRoot_of_isLocalContraction h₁ hcH
        (fun i => (mem_eqLocus_map.1 (hc i)).2) (ϑ := ⟨ϑ, hϑ⟩) (c := ⟨ϑ, hϑ⟩) h0
        (fun v hv => ?_) (by rw [sub_self, map_zero]; exact zero_lt_one) ?_
      · obtain ⟨hw, hvw⟩ := hinv _ v.2 (by rw [hv]; exact hd)
        exact h₁.absVal_map_eq_one (u := v) (v := ⟨_, hw⟩) hvw
      · have hsplit : σ₂ ⟨ϑ, hϑ⟩ - σ₁ ⟨ϑ, hϑ⟩ =
            (σ₂ ⟨ϑ, hϑ⟩ - σ₂ ⟨ϑ₀, hϑ₀H⟩) + (σ₁ ⟨ϑ₀, hϑ₀H⟩ - σ₁ ⟨ϑ, hϑ⟩) := by
          rw [heq₀]
          ring
        rw [hsplit]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt (hsub σ₂ h₂) ?_)
        rw [Valuation.map_sub_swap]
        exact hsub σ₁ h₁
  refine RingHom.ext fun x => ?_
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hensClosure_le hDE hE x.2)
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

/-- Two local contractions out of the `δ`-Hensel closure `deltaHens D δ` that agree on `D` are equal. -/
theorem ringHom_ext_deltaHens {D : Subring (HahnSeries ℝ κ)} {δ : HahnSeries ℝ κ}
    {σ₁ σ₂ : deltaHens D δ →+* HahnSeries ℝ κ}
    (h₁ : IsLocalContraction σ₁) (h₂ : IsLocalContraction σ₂)
    (h : ∀ x (hx : x ∈ D), σ₁ ⟨x, le_deltaHens D δ hx⟩ = σ₂ ⟨x, le_deltaHens D δ hx⟩) :
    σ₁ = σ₂ := by
  have hH := isDeltaHenselClosed_deltaHens D δ
  set E := (σ₁.eqLocus σ₂).map (deltaHens D δ).subtype
  have hEH : E ≤ deltaHens D δ := fun x hx => (mem_eqLocus_map.1 hx).1
  have hDE : D ≤ E := fun x hx => mem_eqLocus_map.2 ⟨_, h x hx⟩
  have hinv : ∀ u (hu : u ∈ (deltaHens D δ)), IsDeltaUnit (deltaHens D δ) δ u → ∃ hv : u⁻¹ ∈ (deltaHens D δ),
      (⟨u, hu⟩ : (deltaHens D δ)) * ⟨u⁻¹, hv⟩ = 1 := fun u hu h1 =>
    ⟨hH.1 u hu h1, Subtype.ext (mul_inv_cancel₀ (by rintro rfl; simpa using h1.1))⟩
  have hE : IsDeltaHenselClosed δ E := by
    refine ⟨fun u hu hδu => ?_, ?_⟩
    · obtain ⟨hu, heq⟩ := mem_eqLocus_map.1 hu
      obtain ⟨hv, huv⟩ := hinv u hu (hδu.mono hEH)
      exact mem_eqLocus_map.2 ⟨hv, eq_of_mul_eq_one_of_eq huv heq⟩
    · intro P hP hc ϑ h0 ϑ₀ hϑ₀ hlt hδu
      obtain ⟨hϑ₀H, heq₀⟩ := mem_eqLocus_map.1 hϑ₀
      have hcH : ∀ i, P.coeff i ∈ deltaHens D δ := fun i => hEH (hc i)
      have hϑ : ϑ ∈ deltaHens D δ := hH.2 P hP hcH ϑ h0 ϑ₀ hϑ₀H hlt (hδu.mono hEH)
      refine mem_eqLocus_map.2 ⟨hϑ, ?_⟩
      have hsub : ∀ σ : (deltaHens D δ) →+* HahnSeries ℝ κ, IsLocalContraction σ →
          absVal (σ ⟨ϑ, hϑ⟩ - σ ⟨ϑ₀, hϑ₀H⟩) < 1 := fun σ hσ => by
        rw [← map_sub]
        exact hσ.2 _ hlt
      refine eq_of_isRoot_of_isLocalContraction h₁ hcH
        (fun i => (mem_eqLocus_map.1 (hc i)).2) (ϑ := ⟨ϑ, hϑ⟩) (c := ⟨ϑ₀, hϑ₀H⟩) h0
        (fun v hv => ?_) (hsub σ₁ h₁) (by rw [heq₀]; exact hsub σ₂ h₂)
      obtain ⟨hw, hvw⟩ := hinv _ v.2 (by rw [hv]; exact hδu.mono hEH)
      exact h₁.absVal_map_eq_one (u := v) (v := ⟨_, hw⟩) hvw
  refine RingHom.ext fun x => ?_
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (deltaHens_le hDE hE x.2)
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

end Ext

end Singularity.Charts
