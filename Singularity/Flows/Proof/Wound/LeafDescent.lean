/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafEverywhereSteps
import Singularity.Flows.Proof.Wound.LevelPrefix
import Singularity.Flows.Proof.Wound.OrbitTransport
import Singularity.Flows.Proof.Wound.RadiusFinite
import Singularity.Flows.Proof.Wound.TowerFiniteOrbits

/-!
# Leaf discs from the tower

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3). This file proves
`existsLeafDisc_of_tower`: the universal Artin-Schreier solution gives a leaf disc of the quotient
coordinates of flat level data over the orbit of the origin under a line flow.

## Main results

* `Singularity.Model.exists_leafEverywhere_family`: over an integral curve `u` without constant
  terms, an admissible step has a leaf at every point. For an Artin-Schreier step on the coordinate
  `a` this needs finitely many sets of splitting radii of `u_a`.
* `Singularity.Model.exists_leafEverywhere_take`: the composite of the first `i` steps of the tower
  of `Y.W` has a leaf at every point over the orbit of the origin.
* `Singularity.Model.existsLeafDisc_of_tower`: `ArtinSchreierUniversal k p` implies
  `ExistsLeafDisc k p`.

## Proof

By `towerFiniteOrbits`, `Y.W` is the composite of an admissible tower `l` whose Artin-Schreier
steps have `π ≠ 0`. Induct on `i`. The composite of no steps is `X`, and `(U, T)` is a leaf of `X`
over the orbit `U` at every point. Given a leaf `(u, A)` of the first `i` steps, take a leaf
`(v, B)` of the step `s_i` over `u`: for an automorphism `V` with inverse `D` it is `(u(D), T)`.
For an Artin-Schreier step on `a`, the splitting radii of `u_a` take finitely many values
(`finite_splittingRadii`), so the universal solution gives `(e, y)` that is an Artin-Schreier leaf
at every point. The integrality of `e` and `y` comes from the leaf at `0`. Then
`(u(e) with y at a, e)` is a leaf of the step. Composing, `(v, A(B))` is a leaf of the first
`i + 1` steps. At `i` the length of `l` the composite is `Y.W`, and the leaf at the origin is a
leaf disc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc

section Family

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {j p : ℕ}
  [Fact p.Prime] [CharP P p] [PerfectRing P p]

/-- **One step of the tower.** Over a large field, let `u` be integral without constant terms and
`s` an admissible step whose Artin-Schreier data have `π ≠ 0` and finitely many sets of splitting
radii of `u_a`. Then the family of `s` has a leaf at every point over `u`. -/
theorem exists_leafEverywhere_family [PerfectField k] (h : ArtinSchreierUniversal k p)
    (hw : IsLargeValuedField k w) {s : TowerStep P j} (hs : s.IsAdmissible w)
    (hπ : ∀ a π, s = TowerStep.artinSchreier a π → π ≠ 0)
    {u : Fin j → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m))
    (hfin : ∀ a π, s = TowerStep.artinSchreier a π →
      {R : Set ℝ≥0 | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c (u a)}.Finite) :
    ∃ v B, IsLeafEverywhere w (s.family p) u v B := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hsc := hw.isSphericallyComplete
  have hsi := TowerStep.hasIntegralCoeffs_family hp hs
  cases s with
  | aut V =>
    obtain ⟨D, hDi, hD0, hDV, hVD⟩ := hs.1.exists_inverse hs.2
    exact ⟨_, _, IsLeafEverywhere.of_inverse (p := p) hsc (fun m => (hsi m).1) hs.2 hDi hD0 hDV
      hVD hu⟩
  | artinSchreier a π =>
    have hπ0 := hπ a π rfl
    have hπ1 : w π < 1 := hs
    obtain ⟨e, y, he0, hy0, hey⟩ :=
      h (Fact.out : p.Prime) P w hw π (u a) hπ0 hπ1 (hu a).1 (hu a).2 (hfin a π rfl)
    have h0 : IsLeafDisc w (artinSchreierSubst p (1 : Fin 2) π) _
        ![recentreTail w 0 e, recentreTail w 0 y] (recentreTail w 0 e) := hey 0 (by simp)
    have he := h0.u_integral 0
    have hy := h0.u_integral 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, recentreTail_zero he0,
      recentreTail_zero hy0] at he hy
    exact ⟨_, _, IsLeafEverywhere.of_artinSchreierLeafAt (p := p) hsc hπ0 hπ1.le hu he hy hey⟩

end Family

section Tower

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

/-- **Leaves along the tower.** Let `l` be an admissible tower with composite `Y.W` as given by
`towerFiniteOrbits`, and `L` a line flow. Then for every `i` up to the length of `l` the
composite of the first `i` steps has a leaf at every point over the orbit of the origin. -/
theorem exists_leafEverywhere_take [PerfectField k] [Fact p.Prime] [CharP P p]
    (h : ArtinSchreierUniversal k p) (L : LineFlow Y) {l : List (TowerStep P (j + 1))}
    (hl : IsAdmissibleTower w l) (hπ : ∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0)
    (hlW : towerSubst p l = Y.W)
    (horb : ∀ A : Set (Fin (j + 1) → P), (∀ a ∈ A, InOpenUnitPolydisc w a) →
      ∃ A₀ ⊆ A, A₀.Finite ∧ ∀ a ∈ A, ∃ a₀ ∈ A₀, ∃ g τ,
        PreservesTower w p l (Y.S.baseMap hj) g τ ∧
          ∀ m, valueAt w (fun i => g (a₀ i)) (τ m) = a m)
    {i : ℕ} (hi : i ≤ l.length) :
    ∃ u A, IsLeafEverywhere w (towerSubst p (l.take i))
      (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw := Y.T.isLarge
  have := hw.isAlgClosed
  have hU : ∀ m, PowerSeries.constantCoeff
      (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) m) = 0 ∧
      HasIntegralCoeffs w (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) m) :=
    fun m => ⟨L.constantCoeff_orbit m, L.hasIntegralCoeffs_orbit m⟩
  induction i with
  | zero => exact ⟨_, _, IsLeafEverywhere.id hw.isSphericallyComplete hU⟩
  | succ i ih =>
    obtain ⟨u, A, hu⟩ := ih (Nat.le_of_succ_le hi)
    have hi' : i < l.length := hi
    have hs : l[i].IsAdmissible w := hl _ (List.getElem_mem hi')
    obtain ⟨v, B, hv⟩ := exists_leafEverywhere_family h hw hs
      (fun a π ha => hπ a π (ha ▸ List.getElem_mem hi')) hu.u_integral
      (fun a π ha => L.finite_splittingRadii hl hlW horb hi' ha hu)
    refine ⟨v, PowerSeries.subst B A, ?_⟩
    rw [show towerSubst p (l.take (i + 1)) =
      fun m => subst (l[i].family p) (towerSubst p (l.take i) m) from
        funext (towerSubst_take_succ hp hl hi')]
    exact IsLeafEverywhere.trans (p := p) hw.isSphericallyComplete hu hv
      (TowerStep.hasIntegralCoeffs_family hp hs)
      (fun m => (hasIntegralCoeffs_towerSubst hp (hl.take i) m).1)

end Tower

variable (k : Type u) [Field k] (p : ℕ)

/-- **Leaf discs from the tower.** The universal Artin-Schreier solution gives the leaf discs of
`Singularity.Model.ExistsLeafDisc`. -/
theorem existsLeafDisc_of_tower (h : ArtinSchreierUniversal k p) : ExistsLeafDisc k p := by
  intro _ K _ _ _ v n t s j hj hF hsj P _ _ _ w η hη Y hO L
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one P p)⟩
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨l, hl, hπ, hlW, horb⟩ := towerFiniteOrbits k p K v t s j hj hF hsj P w η hη Y hO
  obtain ⟨u, A, hu⟩ := exists_leafEverywhere_take h L hl hπ hlW horb le_rfl
  rw [List.take_of_length_le le_rfl, hlW] at hu
  refine ⟨u, A, hu.leafDisc (fun m => ?_) fun m => L.constantCoeff_orbit m⟩
  rw [← hlW]
  exact (hasIntegralCoeffs_towerSubst hp hl m).2

end Model

end Singularity
