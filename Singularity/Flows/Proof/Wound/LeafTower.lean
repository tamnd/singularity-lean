/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TowerDivision
import Singularity.Flows.Proof.Wound.LeafDisc

/-!
# Leaf discs from Artin-Schreier towers

Part of item F41 of the plan for Statement F (issue #1434, Handbook Section 19.3). This file states
the inputs from which leaf discs of flat level data (`Singularity.Model.ExistsLeafDisc`) are built.
The construction climbs the Artin-Schreier tower of the quotient coordinates one step at a time,
and at each Artin-Schreier step it solves `y^p - π^(p-1) y = H(e)` universally.

* Recentring (`Singularity.Polydisc.recentre`): the series `H(c + T)` of a series `H` in one
  variable at a point `c`, with the sums taken for the absolute value. The splitting radii at `c`
  (`Singularity.Polydisc.splittingRadii`) are the radii `r < 1` of the discs on which
  `y^p - π^(p-1) y = H(c + T)` has a solution.
* Artin-Schreier leaves (`Singularity.Model.IsArtinSchreierLeaf`): a leaf disc of the coordinates
  `(X_0, X_1^p - π^(p-1) X_1)` over the curve `(T, H)`, that is, an integral solution `(e, y)` of
  `y^p - π^(p-1) y = H(e)` through which every integral solution factors.
* The universal Artin-Schreier solution (`Singularity.Model.ArtinSchreierUniversal`): over a large
  valued field, when only finitely many sets of splitting radii occur, some solution is an
  Artin-Schreier leaf after recentring at every point of the open unit disc.
* Finite orbits of the flat tower (`Singularity.Model.TowerFiniteOrbits`) and the homogeneity of
  the base map at every level (`Singularity.Model.BaseMapHomogeneousAtLevels`).

## Main definitions

* `Singularity.Polydisc.recentre`, `Singularity.Polydisc.splittingRadii`
* `Singularity.Polydisc.PreservesTower`
* `Singularity.Model.IsArtinSchreierLeaf`, `Singularity.Model.IsArtinSchreierLeafAt`
* `Singularity.Model.ArtinSchreierUniversal`, `Singularity.Model.TowerFiniteOrbits`,
  `Singularity.Model.BaseMapHomogeneousAtLevels`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Filter Topology

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Recentre

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The recentred series `H(c + T)`: its coefficient at `T^m` is the sum for `w` of
`C(l + m, m) H_(l+m) c^l` over `l`.

Not vacuous: for `H = T^2` the sums are finite and `H(c + T) = c^2 + 2 c T + T^2`. -/
def recentre (c : P) (H : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m =>
    valuedSum w fun l : ℕ => ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * c ^ l

/-- The recentred series `H(c + T) - H(c)`, without its constant term.

Not vacuous: for `H = T^2` it is `2 c T + T^2`. -/
def recentreTail (c : P) (H : PowerSeries P) : PowerSeries P :=
  recentre w c H - PowerSeries.C (PowerSeries.constantCoeff (recentre w c H))

/-- The equation `y^p - π^(p-1) y = H(c + T)` splits on the disc of radius `r`: it has a solution
`y` with `|y_m| r^m → 0`.

Not vacuous: for `H = T^p` and `d^p = π^(p-1)` it splits at every `c` exactly on the discs of
radius `r < |π|`. A solution is `y = c + T + s` with `s^p - d^p s = d^p (c + T)`, and the
coefficient of `T^(p^k)` in `s` has absolute value `|π|^(1 - p^k)`. -/
def ArtinSchreierSplitsAt (p : ℕ) (π c : P) (H : PowerSeries P) (r : ℝ≥0) : Prop :=
  ∃ y : PowerSeries P, y ^ p - PowerSeries.C (π ^ (p - 1)) * y = recentre w c H ∧
    Tendsto (fun m => w (PowerSeries.coeff m y) * r ^ m) atTop (𝓝 0)

/-- The splitting radii at `c`: the radii `0 < r < 1` of the discs on which
`y^p - π^(p-1) y = H(c + T)` splits.

Not vacuous: for `H = T^p` they are the radii `0 < r < |π|`, at every `c`. -/
def splittingRadii (p : ℕ) (π c : P) (H : PowerSeries P) : Set ℝ≥0 :=
  {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsAt w p π c H r}

end Recentre

section Preserves

variable {P : Type*} [Field P] {j : ℕ}

/-- The isometric automorphism `g` of `P` and the automorphism `τ` of the closed unit polydisc
preserve the base map `b`, `b ∘ τ = g(b)`, and descend through every level `Ω` of the tower `l`
(the composite of a tail of `l`): `Ω ∘ τ = τ' ∘ g(Ω)` for an automorphism `τ'` of the closed unit
polydisc.

Not vacuous: `g = id` and `τ = X` preserve every base map and every tower, with `τ' = X`. -/
def PreservesTower (w : Valuation P ℝ≥0) (p : ℕ) (l : List (TowerStep P j))
    (b : Fin j → MvPowerSeries (Fin j) P) (g : P ≃+* P) (τ : Fin j → MvPowerSeries (Fin j) P) :
    Prop :=
  (∀ x, w (g x) = w x) ∧ IsUnitPolydiscAutomorphism w τ ∧
    (∀ m, comp w τ (b m) = MvPowerSeries.map (g : P →+* P) (b m)) ∧
    ∀ l' ∈ l.tails, ∃ τ', IsUnitPolydiscAutomorphism w τ' ∧ ∀ m,
      comp w τ (towerSubst p l' m) =
        comp w (fun a => MvPowerSeries.map (g : P →+* P) (towerSubst p l' a)) (τ' m)

end Preserves

end Polydisc

namespace Model

open Polydisc Hull

section Leaf

variable {P : Type u} [Field P] (w : Valuation P ℝ≥0) (p : ℕ)

/-- An Artin-Schreier leaf: `(e, y)` is a leaf disc, with `A = e`, of the coordinates
`(X_0, X_1^p - π^(p-1) X_1)` over the curve `(T, H)`. So `e` and `y` are integral without constant
terms, `e` has a coefficient of absolute value `1` and a nonzero linear coefficient,
`y^p - π^(p-1) y = H(e)`, and every integral solution `(f, g)` of `g^p - π^(p-1) g = H(f)` without
constant terms, over every isometric extension, is `(e(θ), y(θ))` for an integral `θ`.

Not vacuous: for `H = T^p` and `d^p = π^(p-1)` with `|π| < 1`, take `e = Z^p - d Z` and `y = Z^p`.
Then `y^p - π^(p-1) y = e^p`, and a solution `(f, g)` has `(g - f)^p = d^p g`, so
`θ = (g - f) / d` has `θ^p = g`. Hence `θ` is integral, `y(θ) = g` and `e(θ) = f`. -/
def IsArtinSchreierLeaf (π : P) (H e y : PowerSeries P) : Prop :=
  IsLeafDisc w (artinSchreierSubst p (1 : Fin 2) π) ![PowerSeries.X, H] ![e, y] e

/-- An Artin-Schreier leaf at `c`: the recentred series `e(c + T) - e(c)` and `y(c + T) - y(c)`
form an Artin-Schreier leaf over `H(e(c) + T) - H(e(c))`.

Not vacuous: for `H = T^p`, `e = Z^p - d Z` and `y = Z^p` as in
`Singularity.Model.IsArtinSchreierLeaf`, the recentred series are again `T^p`, `T^p - d T` and
`T^p`, so this holds at every `c`. -/
def IsArtinSchreierLeafAt (π : P) (H e y : PowerSeries P) (c : P) : Prop :=
  IsArtinSchreierLeaf w p π (recentreTail w (PowerSeries.constantCoeff (recentre w c e)) H)
    (recentreTail w c e) (recentreTail w c y)

end Leaf

variable (k : Type u) [Field k] (p : ℕ)

/-- **The universal Artin-Schreier solution.** Over a large valued field, let `H` be integral
without constant term and `0 < |π| < 1`. Suppose that only finitely many sets of splitting radii of
`y^p - π^(p-1) y = H(c + T)` occur as `c` runs over the open unit disc. Then some `(e, y)` without
constant terms is an Artin-Schreier leaf at every point of the open unit disc.

Not vacuous: for `H = T^p` the splitting radii are the same at every `c`, and `e = Z^p - d Z`,
`y = Z^p` with `d^p = π^(p-1)` is a leaf at every point.

The finiteness hypothesis cannot be dropped. For `H = T^m` with `p ∤ m` and `m ≥ 2`, the splitting
radii at `c` change with `|c|`. No integral solution `(e, y)` has a coefficient of `e` of absolute
value `1`: the substitution `T = π^(p/m) X`, `y = π Y` turns the part of the curve over
`|T| ≤ |π|^(p/m)` into `Y^p - Y = X^m`, which has good reduction of genus `(p-1)(m-1)/2 > 0`, and
a closed disc in the preimage of that part would map onto it with nonconstant reduction. -/
def ArtinSchreierUniversal : Prop :=
  ∀ [PerfectField k], p.Prime → ∀ (P : Type u) [Field P] [Algebra k P] [CharP P p]
    (w : Valuation P ℝ≥0), IsLargeValuedField k w →
    ∀ (π : P) (H : PowerSeries P), π ≠ 0 → w π < 1 → PowerSeries.constantCoeff H = 0 →
      HasIntegralCoeffs w H →
      {R : Set ℝ≥0 | ∃ c : P, w c < 1 ∧ R = splittingRadii w p π c H}.Finite →
      ∃ e y : PowerSeries P, PowerSeries.constantCoeff e = 0 ∧ PowerSeries.constantCoeff y = 0 ∧
        ∀ c : P, w c < 1 → IsArtinSchreierLeafAt w p π H e y c

/-- **Finite orbits of the flat tower.** The quotient coordinates `Y.W` of flat level data are the
composite of an admissible tower `l` whose Artin-Schreier steps have `π ≠ 0`. Every set `A` of
points of the open unit polydisc is covered by finitely many of its points, up to pairs that
preserve the base map and descend through every level of `l`.

Not vacuous: in the polydisc model of `Singularity.Model.ExistsLeafDisc`, with `β` a translation
and `W = (X_0, X_1^2 - π X_1)`, a pair preserving the base map has `τ = X + d` with `d` integral.
It descends through `W`, since `W(X + d) = W + (d_0, d_1^2 - π d_1)`. The isometric automorphisms
of a large field move the base point to every point of the open polydisc, so one point of `A`
suffices. -/
def TowerFiniteOrbits : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved →
        ∃ l : List (TowerStep P (j + 1)), IsAdmissibleTower w l ∧
          (∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0) ∧ towerSubst p l = Y.W ∧
          ∀ A : Set (Fin (j + 1) → P), (∀ a ∈ A, InOpenUnitPolydisc w a) →
            ∃ A₀ ⊆ A, A₀.Finite ∧ ∀ a ∈ A, ∃ a₀ ∈ A₀, ∃ g τ,
              PreservesTower w p l (Y.S.baseMap hj) g τ ∧
                ∀ m, valueAt w (fun i => g (a₀ i)) (τ m) = a m

/-- **Homogeneity of the base map at the levels.** For level data of every kind, the base map is
homogeneous everywhere, with no families: over every big extension, every point `a` of the open
unit polydisc is the centre of an automorphism `τ` of the closed unit polydisc which, with an
isometric automorphism `g` of the extension, conjugates the base map to itself.

Not vacuous: at the kind `top` this is the homogeneity field of
`Singularity.Model.PowerSeriesModel.DeckProperties` for the empty set of families. For a base map
that is a Taylor map, `τ = X + a` works with an automorphism `g` that sends each constant term to
the value at `a`, since the translate of a Taylor map by `a` is the Taylor map followed by `g`. -/
def BaseMapHomogeneousAtLevels : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t (j + 1) hj κ),
        Y.T.toTangentSetting.OrthonormalPreserved →
        PowerSeriesModel.IsHomogeneousEverywhere k w (Y.S.baseMap hj) ∅

end Model

end Singularity
