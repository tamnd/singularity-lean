/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Descent
import Singularity.Flows.Proof.Large.Embedding
import Singularity.Flows.Proof.Model.InitialDefs

/-!
# The initial model from its steps

Item F19 of the plan for Statement F (issue #1434), part 6. This file derives
`Singularity.Model.InitialModel k p` from the steps of `Proof/Model/InitialDefs.lean`.

Let `K` be a function field over a perfect field `k` of characteristic `p`. Step 1 gives a state
frame `t : Fin n → K`, `s`, and item F12 gives an isometric embedding `η : K → P` into a large
valued field. Step 2 gives a `c`-chart `Θ_c` at a `p`-basis `τ_c` for every `c > 1`. Fix
`c₀ = 2`. The transition from a chart `Θ` at `τ` to a map `Ψ` is the substitution
`X_i ↦ Ψ(τ_i) / η(τ_i) - 1` (`Singularity.Model.transition`). By the last condition of a chart,
`Ψ` is `Θ` followed by its transition. The transitions `D_c` from `Θ_{c₀}` to `Θ_c` satisfy the
hypotheses of step 5: `D_{c₀} = X`, and for `c' ≤ c` the transition from `Θ_c` to `Θ_{c'}` is a
`c`-automorphism `T`, with inverse the transition from `Θ_{c'}` to `Θ_c`, and `D_{c'} = D_c(T)`.
Step 5 gives a limit `G`, and `Φ = Θ_{c₀}(G)` is `Θ_c(U_c)` for a `c`-automorphism `U_c`, for
every `c > 1`. By step 3 it is a system of virtual coordinates. At the top level `n` the model
is the whole field `K` with `a = 0`: every variable is a base variable, and there are no fibre
variables, so the conditions on the base members and the fibre coordinates are empty.

## Main definitions

* `Singularity.Model.transition η τ Ψ`: the substitution `X_i ↦ Ψ(τ_i) / η(τ_i) - 1`.

## Main results

* `Singularity.Model.IsTaylorChart.eq_subst_transition`: a map with constant terms `η` is a chart
  followed by the transition.
* `Singularity.Model.isWeightBounded_transition`: the transition to a `c`-chart is bounded with
  weight `c`.
* `Singularity.Model.IsVirtualCoordinates.comp`: virtual coordinates pull back along a surjective
  map.
* `Singularity.Model.PowerSeriesModel.hasFibreCoordinates_top`: at the top level there are fibre
  coordinates.
* `Singularity.Model.initialModel_of_steps`: the initial model from the steps.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc

section Charts

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P]
  {w : Valuation P ℝ≥0} {n : ℕ}

theorem IsWeightBounded.hasSubst {c : ℝ≥0} {G : Fin n → MvPowerSeries (Fin n) P}
    (h : IsWeightBounded w c G) : HasSubst G :=
  hasSubst_of_constantCoeff_zero h.1

theorem IsWeightBounded.mono {c c' : ℝ≥0} (hcc' : c ≤ c') {G : Fin n → MvPowerSeries (Fin n) P}
    (h : IsWeightBounded w c G) : IsWeightBounded w c' G :=
  ⟨h.1, fun i u => (h.2 i u).trans (pow_le_pow_left₀ zero_le hcc' _)⟩

theorem IsAlmostAutomorphism.mono {c c' : ℝ≥0} (hcc' : c ≤ c')
    {U : Fin n → MvPowerSeries (Fin n) P} (h : IsAlmostAutomorphism w c U) :
    IsAlmostAutomorphism w c' U := by
  obtain ⟨hU, V, hV, h1, h2⟩ := h
  exact ⟨hU.mono hcc', V, hV.mono hcc', h1, h2⟩

variable {η : F →ₐ[k] P}

theorem IsTaylorChart.mono {c c' : ℝ≥0} (hcc' : c ≤ c') {τ : Fin n → F}
    {Θ : F →ₐ[k] MvPowerSeries (Fin n) P} (h : IsTaylorChart w η c τ Θ) :
    IsTaylorChart w η c' τ Θ where
  ne_zero := h.ne_zero
  constantCoeff_eq := h.constantCoeff_eq
  valuation_coeff_le g u :=
    (h.valuation_coeff_le g u).trans (mul_le_mul_left (pow_le_pow_left₀ zero_le hcc' _) _)
  apply_eq := h.apply_eq
  eq_subst := h.eq_subst

variable (η) in
/-- The transition from the family `τ` to the map `Ψ : F → P[[X]]`: the substitution
`X_i ↦ Ψ(τ_i) / η(τ_i) - 1`. -/
def transition (τ : Fin n → F) (Ψ : F →ₐ[k] MvPowerSeries (Fin n) P) :
    Fin n → MvPowerSeries (Fin n) P :=
  fun i => C (η (τ i))⁻¹ * Ψ (τ i) - 1

theorem constantCoeff_transition {τ : Fin n → F} {Ψ : F →ₐ[k] MvPowerSeries (Fin n) P}
    (hΨ : ∀ h, constantCoeff (Ψ h) = η h) {i : Fin n} (hτ : τ i ≠ 0) :
    constantCoeff (transition η τ Ψ i) = 0 := by
  rw [transition, map_sub, map_mul, constantCoeff_C, hΨ, map_one,
    inv_mul_cancel₀ ((map_ne_zero η).2 hτ), sub_self]

/-- A map with constant terms `η` is the chart `Θ` followed by the transition to it. -/
theorem IsTaylorChart.eq_subst_transition {c : ℝ≥0} {τ : Fin n → F}
    {Θ Ψ : F →ₐ[k] MvPowerSeries (Fin n) P} (hΘ : IsTaylorChart w η c τ Θ)
    (hΨ : ∀ h, constantCoeff (Ψ h) = η h) (h : F) :
    Ψ h = subst (transition η τ Ψ) (Θ h) :=
  hΘ.eq_subst Ψ hΨ h

/-- The transition from a chart to itself is the identity substitution. -/
theorem IsTaylorChart.transition_self {c : ℝ≥0} {τ : Fin n → F}
    {Θ : F →ₐ[k] MvPowerSeries (Fin n) P} (hΘ : IsTaylorChart w η c τ Θ) :
    transition η τ Θ = X := by
  funext i
  rw [transition, hΘ.apply_eq, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ ((map_ne_zero η).2 (hΘ.ne_zero i)), map_one, one_mul, add_sub_cancel_left]

/-- The transition from a family of nonzero elements to a `c`-chart is bounded with weight `c`. -/
theorem isWeightBounded_transition {c : ℝ≥0} {τ τ' : Fin n → F}
    {Ψ : F →ₐ[k] MvPowerSeries (Fin n) P} (hΨ : IsTaylorChart w η c τ' Ψ) (hτ : ∀ i, τ i ≠ 0) :
    IsWeightBounded w c (transition η τ Ψ) := by
  refine ⟨fun i => constantCoeff_transition hΨ.constantCoeff_eq (hτ i), fun i u => ?_⟩
  by_cases hu : u = 0
  · subst hu
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_transition hΨ.constantCoeff_eq (hτ i),
      map_zero]
    exact zero_le
  · have hη : w (η (τ i)) ≠ 0 := (Valuation.ne_zero_iff w).2 ((map_ne_zero η).2 (hτ i))
    simp only [transition, map_sub, coeff_C_mul, coeff_one, hu, ↓reduceIte, sub_zero, map_mul,
      map_inv₀]
    calc (w (η (τ i)))⁻¹ * w (coeff u (Ψ (τ i)))
        ≤ (w (η (τ i)))⁻¹ * (c ^ u.degree * w (η (τ i))) := by
          gcongr
          exact hΨ.valuation_coeff_le _ _
      _ = c ^ u.degree := by
          rw [mul_comm, mul_assoc, mul_inv_cancel₀ hη, mul_one]

/-- Substituting `W` into the transition to `Ψ` gives the transition to `Ψ` followed by `W`. -/
theorem subst_transition {τ : Fin n → F} {Ψ Ψ' : F →ₐ[k] MvPowerSeries (Fin n) P}
    {W : Fin n → MvPowerSeries (Fin n) P} (hW : HasSubst W) (hΨ' : ∀ h, Ψ' h = subst W (Ψ h))
    (i : Fin n) : subst W (transition η τ Ψ i) = transition η τ Ψ' i := by
  simp only [transition]
  rw [subst_sub hW, subst_mul hW, subst_C, ← hΨ', ← coe_substAlgHom hW, map_one]

end Charts

section Pullback

variable {k F F' P : Type*} [Field k] [Field F] [Field F'] [Field P] [Algebra k F] [Algebra k F']
  [Algebra k P] {p : ℕ} {w : Valuation P ℝ≥0} {σ : Type*} {η : F →ₐ[k] P}
  {Φ : F →ₐ[k] MvPowerSeries σ P}

/-- Virtual coordinates pull back along a surjective `k`-algebra map `e : F' → F`. -/
theorem IsVirtualCoordinates.comp (hΦ : IsVirtualCoordinates p w η Φ) (e : F' →ₐ[k] F)
    (he : Function.Surjective e) : IsVirtualCoordinates p w (η.comp e) (Φ.comp e) where
  constantCoeff_eq h := hΦ.constantCoeff_eq (e h)
  valuation_coeff_le h u := hΦ.valuation_coeff_le (e h) u
  exists_sum N m c hc := by
    obtain ⟨r, h, a, ha, hsum⟩ := hΦ.exists_sum N m c hc
    refine ⟨r, fun s => Function.surjInv he (h s), a, fun s => ?_, fun u hu => ?_⟩
    · simpa [Function.surjInv_eq he] using ha s
    · simpa [Function.surjInv_eq he] using hsum u hu

end Pullback

namespace PowerSeriesModel

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K}

/-- At the top level `n` there are no fibre variables, so every model has fibre coordinates. -/
theorem hasFibreCoordinates_top (S : PowerSeriesModel p w η t n) : S.HasFibreCoordinates := by
  have : IsEmpty (FibreIndex n n) := ⟨fun l => Nat.not_le.2 l.1.isLt l.2⟩
  refine ⟨fun l => isEmptyElim l, fun l => isEmptyElim l, fun G u => ⟨0, le_of_eq ?_⟩⟩
  rw [Subsingleton.elim u 0]
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty G]
  simp [MvPowerSeries.algebraMap_apply]

/-- The model at the top level on the whole field, from virtual coordinates on `K`. -/
def top {Φ : K →ₐ[k] MvPowerSeries (Fin n) P} (hΦ : IsVirtualCoordinates p w η Φ) :
    PowerSeriesModel p w η t n where
  M := ⊤
  a := 0
  pow_mem _ := IntermediateField.mem_top
  base_mem _ := IntermediateField.mem_top
  Φ := Φ.comp (⊤ : IntermediateField k K).val
  isVirtualCoordinates :=
    hΦ.comp _ fun x => ⟨⟨x, IntermediateField.mem_top⟩, rfl⟩
  base m := by
    have e : {m' : Fin n | (m' : ℕ) < n} = Set.univ := Set.eq_univ_of_forall fun m' => m'.isLt
    rw [e, varsIn_univ]
    exact Algebra.mem_top

end PowerSeriesModel

variable {k : Type u} [Field k] {p : ℕ}

/-- **The initial model from its steps.** Steps 1, 2, 3 and 5 of `Proof/Model/InitialDefs.lean`
give `Singularity.Model.InitialModel k p`. -/
theorem initialModel_of_steps (h1 : ExistsInitialStateFrame k p) (h2 : ExistsTaylorCharts k p)
    (h3 : VirtualCoordinatesOfCharts k p) (h5 : ExistsLimitSubstitution.{u}) :
    InitialModel k p := by
  intro _ _ _ K _ _ _ v _ _ hK hv hk hthick
  obtain ⟨n, t, s, hfr, hs⟩ := h1 K v hK hv hk hthick
  refine ⟨n, t, s, hfr, hs, ?_⟩
  obtain ⟨P, _, _, w, hP, η, hη⟩ :=
    exists_isLargeValuedField_algHom_of_isFunctionField p hK v
  obtain ⟨-, Θ₂, -⟩ := h2 K v t s hfr P w η hη 2 one_lt_two
  have : Nonempty (K →ₐ[k] MvPowerSeries (Fin n) P) := ⟨Θ₂⟩
  choose! τ Θ hΘ using h2 K v t s hfr P w η hη
  have hc₀ : (1 : ℝ≥0) < 2 := one_lt_two
  set c₀ : ℝ≥0 := 2
  let D : ℝ≥0 → Fin n → MvPowerSeries (Fin n) P := fun c => transition η (τ c₀) (Θ c)
  obtain ⟨G, hG⟩ := h5 P w hP.isSphericallyComplete hP.surjective n c₀ hc₀ D
    (hΘ c₀ hc₀).transition_self fun c c' hc' hc'c hcc₀ => by
      have hc : 1 < c := hc'.trans_le hc'c
      have hT := isWeightBounded_transition (τ := τ c) ((hΘ c' hc').mono hc'c) (hΘ c hc).ne_zero
      have hV := isWeightBounded_transition (τ := τ c') (hΘ c hc) (hΘ c' hc').ne_zero
      have eT := (hΘ c hc).eq_subst_transition (hΘ c' hc').constantCoeff_eq
      have eV := (hΘ c' hc').eq_subst_transition (hΘ c hc).constantCoeff_eq
      refine ⟨_, ⟨hT, _, hV, fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
      · rw [subst_transition hT.hasSubst eT, (hΘ c' hc').transition_self]
      · rw [subst_transition hV.hasSubst eV, (hΘ c hc).transition_self]
      · exact (subst_transition (τ := τ c₀) hT.hasSubst eT i).symm
  have hD : ∀ c, 1 < c → IsWeightBounded w c (D c) := fun c hc =>
    isWeightBounded_transition (τ := τ c₀) (hΘ c hc) (hΘ c₀ hc₀).ne_zero
  have hGs : HasSubst G := by
    obtain ⟨c', hc', -, U, hU, hGU⟩ := hG c₀ hc₀ le_rfl
    convert (hD c' hc').hasSubst.comp hU.1.hasSubst using 1
    funext i
    rw [hGU i, coe_substAlgHom]
  let Φ : K →ₐ[k] MvPowerSeries (Fin n) P :=
    ((substAlgHom (R := P) hGs).restrictScalars k).comp (Θ c₀)
  have hΦ : ∀ h, Φ h = subst G (Θ c₀ h) := fun h => by
    simp [Φ, coe_substAlgHom]
  have hle : ∀ c, 1 < c → c ≤ c₀ → ∃ (τ' : Fin n → K) (Θ' : K →ₐ[k] MvPowerSeries (Fin n) P)
      (U : Fin n → MvPowerSeries (Fin n) P), IsTaylorChart w η c τ' Θ' ∧
        IsAlmostAutomorphism w c U ∧ ∀ h, Φ h = subst U (Θ' h) := fun c hc hcc₀ => by
    obtain ⟨c', hc', hc'c, U, hU, hGU⟩ := hG c hc hcc₀
    refine ⟨τ c', Θ c', U, (hΘ c' hc').mono hc'c, hU, fun h => ?_⟩
    rw [hΦ, (hΘ c₀ hc₀).eq_subst_transition (hΘ c' hc').constantCoeff_eq h,
      subst_comp_subst_apply (hD c' hc').hasSubst hU.1.hasSubst]
    congr 1
    funext i
    exact hGU i
  have hvc : IsVirtualCoordinates p w η Φ := by
    refine h3 K P w η Φ fun c hc => ?_
    rcases le_total c c₀ with hcc₀ | hc₀c
    · exact hle c hc hcc₀
    · obtain ⟨τ', Θ', U, hΘ', hU, hΦU⟩ := hle c₀ hc₀ le_rfl
      exact ⟨τ', Θ', U, hΘ'.mono hc₀c, hU.mono hc₀c, hΦU⟩
  exact ⟨P, inferInstance, inferInstance, w, η, hP, hη, PowerSeriesModel.top hvc,
    (PowerSeriesModel.top hvc).hasFibreCoordinates_top⟩

end Model

end Singularity
