/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LevelPrefix
import Singularity.Flows.Proof.Wound.RadiusSymm

/-!
# Finitely many sets of splitting radii

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. Let `l` be an admissible tower with composite `Y.W` whose isometric
automorphisms have finitely many orbits on every set of points of the open unit polydisc, and let
`(u, A)` be a leaf of the first `i` steps over the orbit of the origin at every point, where the
`i`-th step is Artin-Schreier in the coordinate `a` with parameter `π`. Then the splitting radii of
`u_a` at the points `c` of the open unit disc form finitely many sets.

## Main results

* `Singularity.Polydisc.isOpenSurjective_towerSubst`: over a spherically complete algebraically
  closed field, the composite of an admissible tower maps the open unit polydisc onto itself.
* `Singularity.Model.LineFlow.finite_splittingRadii`: the sets of splitting radii of `u_a` are
  finitely many.

## Proof

Let `D` be the composite of the steps of `l` from the `i`-th on, which maps the open unit polydisc
onto itself. Every point `u(c)` is `D(x)` for a point `x`, and these points `x` lie in finitely
many orbits. If `x = τ(g(x₀))` with `(g, τ)` preserving the tower and `D(x₀) = u(c₀)`, the
automorphisms `τ'` of the levels of the tower give `τ'ᵢ(g(u(c₀))) = u(c)`, and
`splittingRadii_eq` gives equal splitting radii at `c` and `c₀`. So every set of splitting radii is
one of those at the points `c₀` chosen for the finitely many representatives `x₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

/-- **Towers are open surjective.** Over a spherically complete algebraically closed field, the
composite of an admissible tower maps the open unit polydisc onto itself. -/
theorem isOpenSurjective_towerSubst {P : Type*} [Field P] [IsAlgClosed P] {w : Valuation P ℝ≥0}
    {j p : ℕ} (hp : p.Prime) (hsc : IsSphericallyComplete w) {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) : IsOpenSurjective w (towerSubst p l) := by
  induction l with
  | nil => exact fun z hz => ⟨z, hz, fun m => hasValueAt_X z m⟩
  | cons s l ih =>
    have hZ := hasIntegralCoeffs_towerSubst hp.ne_zero hl.tail
    have hs := hl.head
    show IsOpenSurjective w fun m => subst (towerSubst p l) (s.family p m)
    refine IsOpenSurjective.subst hsc ?_
      (fun m => (TowerStep.hasIntegralCoeffs_family hp.ne_zero hs m).1.isUnitBounded)
      (ih hl.tail) (fun m => (hZ m).1) fun m => (hZ m).2
    cases s with
    | artinSchreier a π => exact isOpenSurjective_artinSchreierSubst hp hsc a hs
    | aut V =>
      have hV : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0 := hs
      exact hV.1.isOpenSurjective hsc hV.2

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

namespace LineFlow

/-- **Finitely many sets of splitting radii.** Let `l` be an admissible tower with composite
`Y.W` such that every set of points of the open unit polydisc lies in the orbits of finitely many
of its points under the pairs `(g, τ)` preserving the tower. For a leaf `(u, A)` of the first `i`
steps over the orbit of the origin at every point, with `i`-th step Artin-Schreier in the
coordinate `a` with parameter `π`, the splitting radii of `u_a` at the points of the open unit
disc form finitely many sets. -/
theorem finite_splittingRadii [Fact p.Prime] [CharP P p] (L : LineFlow Y)
    {l : List (TowerStep P (j + 1))} (hl : IsAdmissibleTower w l) (hlW : towerSubst p l = Y.W)
    (horb : ∀ A : Set (Fin (j + 1) → P), (∀ a ∈ A, InOpenUnitPolydisc w a) →
      ∃ A₀ ⊆ A, A₀.Finite ∧ ∀ a ∈ A, ∃ a₀ ∈ A₀, ∃ g τ,
        PreservesTower w p l (Y.S.baseMap hj) g τ ∧
          ∀ m, valueAt w (fun i => g (a₀ i)) (τ m) = a m)
    {i : ℕ} (hi : i < l.length) {a : Fin (j + 1)} {π : P}
    (hs : l[i] = TowerStep.artinSchreier a π) {u : Fin (j + 1) → PowerSeries P}
    {A : PowerSeries P}
    (hu : IsLeafEverywhere w (towerSubst p (l.take i))
      (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A) :
    {R : Set ℝ≥0 | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c (u a)}.Finite := by
  have hP := Y.T.isLarge
  have hsc := hP.isSphericallyComplete
  have := hP.isAlgClosed
  have hp : p.Prime := Fact.out
  have hui : ∀ b, HasIntegralCoeffs w (u b) := fun b => (hu.u_integral b).2
  have hu0 : ∀ b, constantCoeff (u b) = 0 := fun b => (hu.u_integral b).1
  -- the composite `D` of the steps from the `i`-th on
  have hDl : IsAdmissibleTower w (l.drop i) := hl.of_suffix (List.drop_suffix i l)
  have hDs := isOpenSurjective_towerSubst hp hsc hDl
  have hDi := hasIntegralCoeffs_towerSubst hp.ne_zero hDl
  -- the points `x` with `D(x) = u(c)` for some `c`
  obtain ⟨A₀, hA₀, hfin, hrep⟩ := horb {x | InOpenUnitPolydisc w x ∧ ∃ c, w c < 1 ∧
    ∀ m, valueAt w x (towerSubst p (l.drop i) m) = valueAt w (fun _ : Unit => c) (u m)}
    fun x hx => hx.1
  choose! c₀ hc₀ using fun x (hx : x ∈ A₀) => (hA₀ hx).2
  refine (hfin.image fun x => splittingRadii w p π (c₀ x) (u a)).subset ?_
  rintro R ⟨c, hc, rfl⟩
  have hpc : InOpenUnitPolydisc w fun b => valueAt w (fun _ : Unit => c) (u b) :=
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hui hu0 fun _ => hc
  obtain ⟨x, hx, hxD⟩ := hDs _ hpc
  obtain ⟨x₀, hx₀, g, τ, hpres, hgx⟩ :=
    hrep x ⟨hx, c, hc, fun m => (hxD m).valueAt_eq⟩
  obtain ⟨hc₀1, hx₀D⟩ := hc₀ x₀ hx₀
  refine ⟨x₀, hx₀, ?_⟩
  -- the automorphisms of the levels
  have hb : ∀ m, Y.S.baseMap hj m = subst (towerSubst p l) (Y.β m) := fun m => by
    rw [hlW]
    exact (Y.isQuotientCoordinates.baseMap_eq m).2
  obtain ⟨τ', hτ', hdrop, hstep, htake, hβ⟩ :=
    hpres.exists_levels hsc hl (fun m => (Y.isQuotientCoordinates.baseMap_eq m).1) hb
  -- `τ'ᵢ(g(u(c₀))) = u(c)`
  have hpt : ∀ m, valueAt w (fun b => g (valueAt w (fun _ : Unit => c₀ x₀) (u b))) (τ' i m) =
      valueAt w (fun _ : Unit => c) (u m) := fun m => by
    have e := valueAt_of_comp_eq_comp hsc g hpres.1 (hτ' i).1 hpres.2.1.1 hpres.2.1.2.1
      (fun b => (hDi b).1.isUnitBounded) (fun b => (hDi b).1)
      (fun b => by rw [(hDi b).2, map_zero]; exact zero_lt_one) (hdrop i) (hA₀ hx₀).1 m
    simp only [← hx₀D]
    rw [← e, show (fun b => valueAt w (fun i => g (x₀ i)) (τ b)) = x from funext hgx]
    exact (hxD m).valueAt_eq
  exact (L.splittingRadii_eq hl hi hs hu hpres.1 (hτ' 0) (hτ' i) (hτ' (i + 1)) (hstep i hi)
    (htake i hi.le) hβ hc₀1 hc hpt).symm

end LineFlow

end Model

end Singularity
