/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel

/-!
# The descent of the automorphisms of `S'` through its quotient coordinates

This file is part (c-ii) of step F26-8 of item F26 of the plan for Statement F (issue #1434), the step `Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one level.* of the subsection "The descent on levels" of Section 19.3). It proves the descent `BaseDescent` through quotient coordinates `W'` of the model `S'` of Taylor data over a state frame, and so the automorphism lifts of the Taylor data.

## Main results

* `Singularity.Model.LevelTower.TaylorData.baseDescent`: over a state frame, quotient coordinates of `S'` give the descent `BaseDescent`.
* `Singularity.Model.LevelTower.TaylorData.automorphismLift_of_isQuotientCoordinates`: over a state frame, quotient coordinates of `S'` give the automorphism lifts of the Taylor data.

## Proof

Let `φ` and `ψ` be isometric embeddings of `E` into a big extension `E'` which agree on `η'(K)`, and let `ρ` be integral without constant terms with `φ(Φ'(h)) ∘ ρ = ψ(Φ'(h))`. The base components of `ρ` involve only the base variables, with parts `r` in the base variables (`Isometric/BaseDescentFibre.lean`), so `r` is integral without constant terms and `φ(W') ∘ ρ = extendVars (φ(W') ∘ r)`. The series `g = φ(W') ∘ r` have the same values at two points of the open unit polydisc where `ψ(W')` has the same values (`Isometric/BaseDescentRel.lean`). The family `ψ(W')` is an Artin-Schreier tower, so `g = σ ∘ ψ(W')` with `σ` of sup norm at most that of `g`, which is at most `1` (`Singularity.Polydisc.IsArtinSchreierTower.exists_eq_subst`). The constant terms of `σ` are those of `g`, which are `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Algebra

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData) [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p]
  {v : Valuation K ℝ≥0} {s : ℕ}

/-- **The descent through quotient coordinates** (part (c-ii) of step F26-8). Over a state frame, if `W', β'` are quotient coordinates of `S'`, then the automorphisms of `S'` descend through `W'`. -/
theorem baseDescent (hS : StateFrame k p v t s) {κ : QuotientKind}
    (hq : Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β') : Y.BaseDescent := by
  intro E' φ ψ hφ hψ hφψ ρ hρ0 hρ hρΦ
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have hext := Y.extendVars_frameCoeff_of_subst_map hS φ ψ ρ hρ0 hρΦ
  have hsubst := Y.subst_extendVars_eq hS φ ψ ρ hρ0 hρΦ
  have hF3 := fun a a' : Fin j → E'.Q =>
    Y.valueAt_subst_W'_eq hS hφ hψ hφψ hρ0 hρ hρΦ hq (a := a) (a' := a')
  have : CharP E'.Q p := charP_of_injective_ringHom (φ : E.Q →+* E'.Q).injective p
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hP := E'.isLarge
  have hsc := hP.isSphericallyComplete
  set r : Fin j → MvPowerSeries (Fin j) E'.Q := fun m => frameCoeff hj (ρ (Fin.castLE hj m)) 0
    with hr_def
  -- `r` is integral without constant terms
  have hrc : ∀ m d, coeff d (r m) =
      coeff (Finsupp.mapDomain (Fin.castLE hj) d) (ρ (Fin.castLE hj m)) := fun m d => by
    rw [hext m, coeff_extendVars]
  have hri : ∀ m, HasIntegralCoeffs E'.val (r m) := fun m d => by
    rw [hrc]
    exact hρ _ _
  have hr0 : ∀ m, constantCoeff (r m) = 0 := fun m => by
    have h := hrc m 0
    rw [Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, hρ0] at h
    exact h
  -- the families `φ(W')` and `ψ(W')`
  have hWq := hq.isQuotientPolydisc
  have hWχ : ∀ χ : E.Q →ₐ[k] E'.Q, (∀ x, E'.val (χ x) = E.val x) → ∀ i,
      HasIntegralCoeffs E'.val (MvPowerSeries.map (χ : E.Q →+* E'.Q) (Y.W' i)) ∧
        constantCoeff (MvPowerSeries.map (χ : E.Q →+* E'.Q) (Y.W' i)) = 0 := fun χ hχ i =>
    ⟨fun u => by rw [coeff_map]; exact (hχ _).trans_le ((hWq.1 i).1 u),
      by rw [constantCoeff_map, (hWq.1 i).2, map_zero]⟩
  obtain ⟨r₀, hT⟩ := hq.exists_isArtinSchreierTower
  have hTψ := hT.map (ψ : E.Q →+* E'.Q) hψ hp0
  -- `g = φ(W') ∘ r` is integral and constant on the fibres of `ψ(W')`
  have hgi : ∀ i, HasIntegralCoeffs E'.val (subst r (MvPowerSeries.map (φ : E.Q →+* E'.Q)
      (Y.W' i))) := fun i u => LineFlows.coeff_subst_le E'.val hr0 hri (hWχ φ hφ i).1 u
  have hfib : ∀ i, ∀ x x' b : Fin j → E'.Q, InOpenUnitPolydisc E'.val x →
      InOpenUnitPolydisc E'.val x' →
      (∀ m, HasValueAt E'.val x (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' m)) (b m)) →
      (∀ m, HasValueAt E'.val x' (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' m)) (b m)) →
      ∀ y, HasValueAt E'.val x (subst r (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i))) y →
        HasValueAt E'.val x' (subst r (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i))) y := by
    intro i x x' b hx hx' hxb hx'b y hy
    have h := hF3 x x' hx hx' (fun m => by rw [(hxb m).valueAt_eq, (hx'b m).valueAt_eq]) i
    obtain ⟨y', hy'⟩ := exists_hasValueAt hsc (isUnitBounded_of_integral (hgi i)).1 hx'
    rw [hy.valueAt_eq, hy'.valueAt_eq] at h
    rwa [h]
  -- so `g = σ ∘ ψ(W')` by Lemma B-ii
  choose σ hσb hσn hgσ using fun i =>
    hTψ.exists_eq_subst hP (isUnitBounded_of_integral (hgi i)).1 (hfib i)
  refine ⟨σ, fun i => ?_, fun i u => ?_, fun i => ?_⟩
  · have h := congrArg constantCoeff (hgσ i)
    rw [constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero hr0) hr0,
      constantCoeff_subst_of_constantCoeff_zero
        (hasSubst_of_constantCoeff_zero fun m => (hWχ ψ hψ m).2) fun m => (hWχ ψ hψ m).2,
      (hWχ φ hφ i).2] at h
    exact h.symm
  · exact_mod_cast ((hσb i).coeff_le u).trans
      ((hσn i).trans (isUnitBounded_of_integral (hgi i)).2)
  · rw [hsubst, hgσ i]

/-- **Automorphism lifts** (part (c) of step F26-8). Over a state frame, if `W', β'` are quotient coordinates of `S'`, then the Taylor data have automorphism lifts. -/
theorem automorphismLift_of_isQuotientCoordinates (hS : StateFrame k p v t s) {κ : QuotientKind}
    (hq : Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β') : Y.AutomorphismLift :=
  Y.automorphismLift_of_baseDescent hS hq (Y.baseDescent hS hq)

end TaylorData

end LevelTower

variable (k : Type u) [Field k] (p : ℕ)

/-- **Automorphism lifts** (step F26-8 of item F26). When `W', β'` are quotient coordinates of the model `S'` of Taylor data over a level model, isometries fixing `η'(K)` lift to automorphisms of the tangent polydisc. The exponent `p` is prime, and the large field `P` is algebraically closed of characteristic `p`, hence perfect. -/
theorem taylorDataAutomorphismLift : TaylorDataAutomorphismLift k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hS E _ L Y hq
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : ExpChar P p := (expChar_prime_iff (R := P) hp.out).mpr inferInstance
  have := hS.isLarge.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  exact Y.automorphismLift_of_isQuotientCoordinates hS.stateFrame hq

end Model

end Singularity
