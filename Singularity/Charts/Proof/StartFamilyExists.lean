/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StartFlow
import Singularity.Charts.Proof.ThetaStart
import Singularity.Charts.Proof.ThetaWindow
import Singularity.Charts.Proof.GoodRadius
import Singularity.Charts.Proof.RadiusPositive
import Singularity.Charts.Proof.RadiusProperties
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Rescaled
import Singularity.Charts.GaussTower
import Singularity.Monomialization.Induction.Relative

/-!
# The start family exists

This file proves item J of block B1 of route R1 of Statement C: the start family of a translation `F`
along a non-monomial coordinate `y_j` of a monomial chart `C` of `K = K₀(T)`, with `|y_j|` below the cap of
`F` and `F` fixing every `T_i`. Let `a` be a Gauss tuple of radii `1` over `K`, and `M ⊇ K(a)` a field of
transcendence degree at most `ℵ₀`. Then:

* `F` has positive radius `r`, below its cap (Section 21.3), and its law is additive;
* some `u = (u₀, u₁, u₂)` is a Gauss tuple over `M` with radii `(r, c, c)`, where `c ∈ (0, 1)` avoids every
  rational power of `r`;
* some family `φ` is a start family of `F` at `s₀ = u₀ a_{j₀}` in the sense of `Charts.IsStartFamily`, and
  every `φ_s` fixes `k`.

The family is `φ_{s₀} = Φ`, the flow at the boundary for `F` (`Charts/Proof/BoundaryTranslation.lean`);
for every other `s` with `|s| ≤ r` it is the start flow of `Charts/Proof/StartFlow.lean`; and it is the
identity for `|s| > r`. Every `φ_s` with `|s| ≤ r` is the realization of `F` at `s` on the ring of `C`, and
so it fixes each `T_i`: it is the extension of that realization to `K`, and the realization at `T_i` is the
single term `T_i`.

## Main statements

* `Charts.FormalFlow.lawConst_eq_zero_of_isCoordinateTranslation`: the translation along a non-monomial or
  residue coordinate has law constant `0`.
* `Charts.FormalFlow.absValTendsToZero_realizeTerm_of_map_eq_C`: the realization converges at an element
  that the flow fixes.
* `Charts.exists_isStartFamily`: item J.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- A formal flow that is the translation along a non-monomial or residue coordinate `ξ` has law
constant `0`. At `ξ` the flow is `ξ + X`, so the coefficient of `s t` in its law is `0` on the left and
the law constant on the right. -/
theorem lawConst_eq_zero_of_isCoordinateTranslation {F : FormalFlow L} {C : Chart k κ}
    {m : Fin C.c ⊕ Fin C.s} (h : IsCoordinateTranslation L C (Sum.inr m) F.toAlgHom) :
    F.lawConst = 0 := by
  set y := ofAmbient L (C.coord (Sum.inr m))
  have h1 : ofAmbient L (1 : Ω) = 1 := by simpa using ofAmbient_coe (1 : L)
  have hy : F.toAlgHom y = MvPowerSeries.C y + MvPowerSeries.X () := by
    have e := h.map_self
    rw [show C.normalizer (Sum.inr m) = 1 from rfl, h1, map_one, one_mul] at e
    exact e
  have hy' : F.toAlgHom.toRingHom y = MvPowerSeries.C y + MvPowerSeries.X () := hy
  have hs := HasseSchmidtMap.hasSubst_law (K := L) F.lawConst
  have hl := F.hasLaw y
  change extendCoeffwise F.toAlgHom.toRingHom (F.toAlgHom.toRingHom y) =
    MvPowerSeries.subst _ (F.toAlgHom.toRingHom y) at hl
  simp only [hy', MvPowerSeries.subst_add hs, MvPowerSeries.subst_C, MvPowerSeries.subst_X hs,
    extendCoeffwise, RingHom.comp_apply, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X,
    sumFlatten_C_C, sumFlatten_C_X, sumFlatten_X] at hl
  have hz : (MvPowerSeries.C F.lawConst : MvPowerSeries (Unit ⊕ Unit) L) *
      (MvPowerSeries.X (Sum.inl ()) * MvPowerSeries.X (Sum.inr ())) = 0 := by
    linear_combination -hl
  have hc := congrArg (MvPowerSeries.coeff
    (Finsupp.single (Sum.inl ()) 1 + Finsupp.single (Sum.inr ()) 1 : Unit ⊕ Unit →₀ ℕ)) hz
  rwa [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, mul_one,
    MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial_same, mul_one, map_zero] at hc

/-- The realization of `F` at any `b` converges at an element `f` that `F` fixes, `F(f) = f`: only the
term of index `0` is non-zero. -/
theorem absValTendsToZero_realizeTerm_of_map_eq_C (F : FormalFlow L) (b : Ω) {f : L}
    (hf : F.toAlgHom f = PowerSeries.C f) : AbsValTendsToZero (F.realizeTerm b f) := fun ε hε =>
  ⟨1, fun e he => by
    rw [realizeTerm, hf, PowerSeries.coeff_C]
    simpa [show e ≠ 0 by omega] using hε⟩

end FormalFlow

/-- **Item J, the start family.** Let `C` be a monomial chart of `K = K₀(T)`, with `HasLM K` and `K`
full, and `F` a formal flow of `K` that translates along the non-monomial coordinate `y_j`, with
`|y_j|` below its cap, and fixes every `T_i`. Let `a` be a Gauss tuple of radii `1` over `K` and `M ⊇ K(a)`
of transcendence degree at most `ℵ₀`. Then `F` has positive radius `r` below its cap and law constant
`0`, some `u` is Gauss over `M` with radii `(r, c, c)` for some `c ∈ (0, 1)` that avoids every rational
power of `r`, and some family `φ` that fixes `k` is a start family of `F` at `u₀ a_{j₀}`. -/
theorem exists_isStartFamily {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {G : (Ω ≃+* Ω) → Prop} (hG : ∀ g : Ω ≃+* Ω, groundFixingFlows k κ g → G g)
    {K₀ : IntermediateField k Ω} {jT : ℕ} {T : Fin jT → Ω}
    (hLM : HasLM (adjoinTuple K₀ T)) (hfull : IsFull (adjoinTuple K₀ T))
    {N : ℕ} {a : Fin N → Ω} (j₀ : Fin N) (ha : IsGaussTuple (adjoinTuple K₀ T) a fun _ => 1)
    {M : IntermediateField k Ω} (hM : adjoinTuple (adjoinTuple K₀ T) a ≤ M)
    (hMt : Algebra.trdeg k M ≤ ℵ₀) {C : Chart k κ} (hC : IsMonomialChart (adjoinTuple K₀ T) C)
    (j : Fin C.c) (F : FormalFlow (adjoinTuple K₀ T))
    (hF : IsCoordinateTranslation (adjoinTuple K₀ T) C (Sum.inr (Sum.inl j)) F.toAlgHom)
    (hFT : ∀ i, F.toAlgHom (ofAmbient (adjoinTuple K₀ T) (T i)) =
      PowerSeries.C (ofAmbient (adjoinTuple K₀ T) (T i)))
    (hcap : absVal (C.y j) < F.cap) :
    0 < F.radius ∧ F.radius < F.cap ∧ F.lawConst = 0 ∧
    ∃ (u : Fin 3 → Ω) (φ : Ω → (Ω ≃+* Ω)),
      (∃ c : ℝ≥0, 0 < c ∧ c < 1 ∧ (∀ (n : ℕ) (m : ℤ), 0 < n → c ^ n ≠ F.radius ^ m) ∧
        IsGaussTuple M u ![F.radius, c, c]) ∧
      IsStartFamily G (adjoinTuple K₀ T) a u T C F φ (u 0 * a j₀) ∧ ∀ s, FixesGround k (φ s) := by
  classical
  have hR := hC.toIsRegularLocalChart
  obtain ⟨hrc, ht⟩ :=
    FormalFlow.not_isTightAt_radius_of_isCoordinateTranslation h0 h1 hC j F hF hcap
  have hr0 : 0 < F.radius := by
    obtain ⟨ρ, hρ0, hρ⟩ := hF.exists_isNormNonincreasingAt h0 h1 hLM hfull hR
    exact F.radius_pos_iff.2 ⟨ρ, hρ0, hρ⟩
  have hL : Algebra.trdeg k (adjoinTuple K₀ T) ≤ ℵ₀ :=
    (trdeg_le_of_le ((le_adjoinTuple (adjoinTuple K₀ T) a).trans hM)).trans hMt
  obtain ⟨c, hc0, hc1, hcr⟩ := exists_radius_avoid F.radius
  set ρ : Fin 3 → ℝ≥0 := ![F.radius, c, c] with hρdef
  have hρ : ∀ i, 0 < ρ i := fun i => by fin_cases i <;> simp [hρdef, hr0, hc0]
  obtain ⟨u, hu⟩ := (isLarge_model h0 h1 M hMt).2 3 (by norm_num) ρ hρ
  have hw : IsGaussTuple (adjoinTuple K₀ T) (Sum.elim u a) (Sum.elim ρ 1) :=
    (ha.sumElim (hu.mono hM)).sumElim_swap
  have hwc : ∀ i, 0 < Sum.elim ρ (1 : Fin N → ℝ≥0) i := by
    rintro (i | i)
    exacts [hρ i, one_pos]
  have hGf : ∀ g τ, groundFixingFlows k κ g → IsIsometric τ → FixesGround k τ →
      groundFixingFlows k κ (τ.trans g) := fun g τ hg hτ hτk => by
    obtain ⟨hgi, hgk⟩ := hg
    exact show IsIsometric _ ∧ FixesGround k _ from
      ⟨fun f => (hgi _).trans (hτ f), fun x => (congrArg g (hτk x)).trans (hgk x)⟩
  have hG1 : groundFixingFlows k κ (RingEquiv.refl Ω) :=
    show IsIsometric _ ∧ FixesGround k _ from ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨Φ, hΦi, hΦk, hΦg, hΦl, -, hΦR, hΦu⟩ :=
    IsCoordinateTranslation.exists_boundaryFlow_of_formalFlow h0 h1 hL hGf hG1 hR F hF hw hρ 0 j₀
      F.radius_le_cap F.isNormNonincreasingAt_radius
  obtain ⟨hΦG, hΦa, hΦH⟩ := id hΦg
  have hΦw : ∀ i, Φ (Sum.elim u a i) = Sum.elim u a i := by
    rintro (i | i)
    exacts [hΦu i, hΦa i]
  have hs₀ : absVal (u 0 * a j₀) ≤ F.radius := by
    rw [map_mul, hu.absVal_eq, ha.absVal_eq]
    simp [hρdef]
  have hTfix : ∀ s, absVal s ≤ F.radius → ∀ g : Ω ≃+* Ω,
      (∀ f ∈ C.ring, g f = F.realize s (ofAmbient (adjoinTuple K₀ T) f)) → ∀ i, g (T i) = T i := by
    intro s hs g hg i
    have hTi : ((ofAmbient (adjoinTuple K₀ T) (T i) : (adjoinTuple K₀ T)) : Ω) = T i := by
      rw [ofAmbient_of_mem (mem_adjoinTuple K₀ T i)]
    have e := FormalFlow.eq_realizeField_of_eq_realize hR hF ht hs g.toRingHom hg
      (ofAmbient (adjoinTuple K₀ T) (T i))
    rw [FormalFlow.realizeField_eq_realize hR hF ht hs
      (F.absValTendsToZero_realizeTerm_of_map_eq_C s (hFT i)), F.realize_of_map_eq_C s (hFT i),
      hTi] at e
    exact e
  have hP : ∀ s, ∃ g : Ω ≃+* Ω, (s = u 0 * a j₀ → g = Φ) ∧ IsIsometric g ∧ FixesGround k g ∧
      (∀ i, g (u i) = u i) ∧ (∀ i, g (a i) = a i) ∧ (∀ i, g (T i) = T i) ∧
      (absVal s ≤ F.radius → (∀ f ∈ C.ring, g f = F.realize s (ofAmbient (adjoinTuple K₀ T) f)) ∧
        ∀ x ∈ henselization (adjoinTuple (adjoinTuple K₀ T) (Sum.elim u a)), x ≠ 0 →
          absVal (g x - x) < absVal x) := fun s => by
    by_cases hs0 : s = u 0 * a j₀
    · subst hs0
      exact ⟨Φ, fun _ => rfl, hΦi, hΦk, hΦu, hΦa, hTfix _ hs₀ _ hΦR, fun _ => ⟨hΦR,
        fun _ hx hx0 => FormalFlow.absVal_sub_lt_of_eq_realize hR hF ht hs₀ hΦi hΦR hw hwc hΦw hx
          hx0⟩⟩
    by_cases hs : absVal s ≤ F.radius
    · obtain ⟨g, hgi, hgk, hgR, hgw, hgh⟩ :=
        FormalFlow.exists_startFlow hR hF ht hs h0 h1 hL hw hwc
      exact ⟨g, fun h => absurd h hs0, hgi, hgk, fun i => hgw (Sum.inl i),
        fun i => hgw (Sum.inr i), hTfix s hs g hgR, fun _ => ⟨hgR, hgh⟩⟩
    · exact ⟨RingEquiv.refl Ω, fun h => absurd h hs0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun h => absurd h hs⟩
  choose φ hφ0 hφi hφk hφu hφa hφT hφ using hP
  have hφΦ : φ (u 0 * a j₀) = Φ := hφ0 _ rfl
  have hH : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) u) a =
      adjoinTuple (adjoinTuple K₀ T) (Sum.elim u a) :=
    adjoinTuple_adjoinTuple (adjoinTuple K₀ T) u a
  refine ⟨hr0, hrc, FormalFlow.lawConst_eq_zero_of_isCoordinateTranslation hF, u, φ,
    ⟨c, hc0, hc1, hcr, hu⟩, ⟨fun s hs => (hφ s hs).1, ?_, ?_, hφi, hφu, hφa, hφT,
      fun s hs f hf hf0 => (hφ s hs).2 f (by rwa [← hH]) hf0⟩, hφk⟩
  · rw [hφΦ]
    exact show G Φ ∧ _ from ⟨hG _ hΦG, hΦa, hΦH⟩
  · rw [hφΦ]
    exact hΦl

end Singularity.Charts
