/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.Isometric.VirtualValue

/-!
# Close covering of a full hull

This file is part of item R-W of the plan for Statement F (issue #1434). A full hull `Z` of Taylor
data `Y` is *closely covering* when, over every big extension `E'` of `E` with embedding `i`, one
countable set of maps `K → E'` serves every map `φ` close to `i ∘ η'` (at some ratio below `1`)
that agrees with `i ∘ η'` on the base field: `φ` is `g` applied to the value of the hull series of
`Z` at a point of the open unit polydisc, for an automorphism `g` trivial on the graded ring that
carries `i ∘ η'` to a member of the set. This is `FullHull.IsCountablyCovering` with the fixed
radius replaced by closeness.

The full hull meant here is the hull of radius `1` that the countable full hull construction
builds from a hull extension and the overlay of residue polydiscs. It is never the
chart hull `HullChart.fullHull` of `Isometric/CountableCover.lean`: for chart hulls the close
covering fails, so the overlay input below cannot be supplied for them.

## The argument

The covering is derived from four inputs, each kept as a hypothesis: virtual coordinates over
`i ∘ η'` taking every close map as a value at a point of the open unit polydisc, an isometric
automorphism trivial on the graded ring carrying `i ∘ η'` to any close map, the countability of the
points `b` of the open unit polydisc at which the base map takes the values `i(η'(t_m))`, and the
overlay of the expansion `Φ` with the hull series. The base coordinates of a point `a` of the
tangent polydisc are the values `b` of the first `j` components of the coordinate change `c` at
`a`.

Choose, for each `b` reached by a close map, one close map `φ'` together with its point `a'` with
base coordinates `b`, and let the countable set be the image of these choices. A close map `φ`
fixing the base field is the value of `i(Φ)` at a point `a` of the open unit polydisc
(`Singularity.Model.LevelTower.TaylorData.exists_hasValueAt_Φ`). On `t_m`, `m < j`, the Taylor
series is the base map of the model `S'` with the values of `c` substituted, so the base
coordinates `b` of `a` are a point where the base map takes the values `i(η'(t_m))`. The map chosen
for `b` is `g ∘ i ∘ η'` for an isometric `g`, and the overlay gives the point of the hull
polydisc.

## Main results

* `Singularity.Model.LevelTower.TaylorData.FullHull.IsCloseCovering`: the close covering of a full
  hull.
* `Singularity.Model.LevelTower.TaylorData.FullHull.isCloseCovering`: the close covering from the
  four inputs.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable {Y : L.TaylorData}

/-- **Close covering of a full hull.** Over every big extension `E'`, a countable set of maps
serves every map close to `i ∘ η'` and equal to it on the base field, through an automorphism
trivial on the graded ring and a point of the open unit polydisc of the hull. It is meant for the
radius `1` hull built from a hull extension and the overlay of residue polydiscs, never for the
chart hull `HullChart.fullHull`, where it fails. -/
def FullHull.IsCloseCovering (Z : Y.FullHull) : Prop :=
  ∀ E' : BigIsometricExtension k E.val, ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧
    ∀ φ : K →ₐ[k] E'.Q, IsCloseTo E'.val (fun h => E'.i (L.η' h)) φ →
      (∀ h ∈ baseField k t j, φ h = E'.i (L.η' h)) → ∃ φ' ∈ S, ∃ g : E'.Q ≃ₐ[k] E'.Q,
        IsTrivialOnGraded E'.val g ∧ (∀ h, g (E'.i (L.η' h)) = φ' h) ∧
          ∃ z : Fin (n - j) → E'.Q, (∀ l, E'.val (z l) < 1) ∧ ∀ h : K, ∃ y : E'.Q,
            HasValueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Z.H.ex ⟨h, trivial⟩))
              y ∧ φ h = g y

variable [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p] {v : Valuation K ℝ≥0}
  {s : ℕ}

/-- **The close covering from its inputs.** A full hull is closely covering given: virtual
coordinates over `i ∘ η'` with every close map as a value (`hU`); an isometric automorphism trivial
on the graded ring carrying `i ∘ η'` to any close map (`hC`); countably many base points where the
base map of `S'` takes the values `i(η'(t_m))` (`hB`); and the overlay of the expansion `Φ` with
the hull series for two points with the same base coordinates (`hO`). The hull `Z` is meant to be
the radius `1` hull built from a hull extension and the overlay of residue polydiscs, never the
chart hull `HullChart.fullHull`, for which `hO` fails. -/
theorem FullHull.isCloseCovering (Z : Y.FullHull) (hS : StateFrame k p v t s)
    (hU : ∀ E' : BigIsometricExtension k E.val, ∃ (m : ℕ) (Φ₀ : K →ₐ[k] MvPowerSeries (Fin m) E'.Q),
      IsVirtualCoordinates p E'.val (E'.i.comp L.η') Φ₀ ∧
        ∀ φ : K →ₐ[k] E'.Q, IsCloseTo E'.val (fun h => E'.i (L.η' h)) φ →
          ∃ a₀ : Fin m → E'.Q, InOpenUnitPolydisc E'.val a₀ ∧
            ∀ h, HasValueAt E'.val a₀ (Φ₀ h) (φ h))
    (hC : ∀ (E' : BigIsometricExtension k E.val) (φ' : K →ₐ[k] E'.Q),
      IsCloseTo E'.val (fun h => E'.i (L.η' h)) φ' →
        ∃ g : E'.Q ≃ₐ[k] E'.Q, (∀ x, E'.val (g x) = E'.val x) ∧ IsTrivialOnGraded E'.val g ∧
          ∀ h, g (E'.i (L.η' h)) = φ' h)
    (hB : ∀ E' : BigIsometricExtension k E.val,
      {b : Fin j → E'.Q | InOpenUnitPolydisc E'.val b ∧ ∀ m, HasValueAt E'.val b
        (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.baseMap hj m))
        (E'.i (L.η' (t (Fin.castLE hj m))))}.Countable)
    (hO : ∀ (E' : BigIsometricExtension k E.val) (φ φ' : K →ₐ[k] E'.Q) (a a' : Fin n → E'.Q)
        (b : Fin j → E'.Q) (g : E'.Q ≃ₐ[k] E'.Q),
      InOpenUnitPolydisc E'.val a → InOpenUnitPolydisc E'.val a' →
      (∀ h : Y.S'.M, HasValueAt E'.val a (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) (φ h)) →
      (∀ h : Y.S'.M,
        HasValueAt E'.val a' (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) (φ' h)) →
      (∀ m, HasValueAt E'.val (Sum.elim a Fin.elim0)
        (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c (Fin.castLE hj m))) (b m)) →
      (∀ m, HasValueAt E'.val (Sum.elim a' Fin.elim0)
        (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c (Fin.castLE hj m))) (b m)) →
      (∀ x, E'.val (g x) = E'.val x) → (∀ h, g (E'.i (L.η' h)) = φ' h) →
        ∃ z : Fin (n - j) → E'.Q, (∀ l, E'.val (z l) < 1) ∧ ∀ h : K, ∃ y : E'.Q,
          HasValueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Z.H.ex ⟨h, trivial⟩)) y ∧
            φ h = g y) :
    Z.IsCloseCovering := by
  classical
  unfold FullHull.IsCloseCovering
  intro E'
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p := charP_of_injective_ringHom (E'.i : E.Q →+* E'.Q).injective p
  have hι : ∀ x, E'.val ((E'.i : E.Q →+* E'.Q) x) = E.val x := fun x => E'.val_i x
  have hsc := E'.isLarge.isSphericallyComplete
  have hc0 : ∀ l, constantCoeff (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c l)) = 0 :=
    fun l => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have hci : ∀ l, HasIntegralCoeffs E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c l)) :=
    fun l u => by
      rw [coeff_map, hι]
      exact Y.valuation_coeff_c_le l u
  -- A close map recorded with a point at which it is the value of `Φ` on `M`, with base
  -- coordinates `b`, and one such record for every `b` that has one.
  obtain ⟨Good, hGood⟩ : ∃ Good : (Fin j → E'.Q) → (K →ₐ[k] E'.Q) × (Fin n → E'.Q) → Prop,
      ∀ b q, Good b q ↔ IsCloseTo E'.val (fun h => E'.i (L.η' h)) q.1 ∧
        InOpenUnitPolydisc E'.val q.2 ∧
        (∀ h : Y.S'.M,
          HasValueAt E'.val q.2 (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) (q.1 h)) ∧
        ∀ m, HasValueAt E'.val (Sum.elim q.2 Fin.elim0)
          (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c (Fin.castLE hj m))) (b m) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hex : ∀ b : Fin j → E'.Q, ∃ q, (∃ q', Good b q') → Good b q := fun b => by
    by_cases hb : ∃ q', Good b q'
    · exact ⟨hb.choose, fun _ => hb.choose_spec⟩
    · exact ⟨(E'.i.comp L.η', 0), fun h => absurd h hb⟩
  choose rep hrep using hex
  refine ⟨_, (hB E').image fun b => (rep b).1, fun φ hφ hφb => ?_⟩
  -- The close map `φ` is the value of `i(Φ)` at a point `a` of the open unit polydisc.
  obtain ⟨m₀, Φ₀, hΦ₀, hU₀⟩ := hU E'
  obtain ⟨a₀, ha₀, hχ⟩ := hU₀ φ hφ
  obtain ⟨a, ha, hΦa⟩ := Y.exists_hasValueAt_Φ hS hΦ₀ (φ : K →+* E'.Q) ha₀ hχ
  have hâ : InOpenUnitPolydisc E'.val (Sum.elim a Fin.elim0) := fun x => by
    cases x with
    | inl l => exact ha l
    | inr l => exact l.elim0
  -- The Taylor series take the values of `φ` at the point `a` of the tangent polydisc.
  have hs : HasSubst fun l : Fin n => (X (Sum.inl l) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q) :=
    hasSubst_of_constantCoeff_zero fun l => constantCoeff_X _
  have hT : ∀ h, HasValueAt E'.val (Sum.elim a Fin.elim0)
      (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylorK h)) (φ h) := fun h => by
    have hΦb : IsUnitBounded E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) :=
      isUnitBounded_of_le fun u => by
        rw [coeff_map, hι]
        exact Y.valuation_coeff_Φ_le h u
    rw [Y.taylorK_apply, Y.taylor_map, map_subst hs]
    simp only [map_X]
    exact HasValueAt.subst hsc (fun l => hasIntegralCoeffs_X (w := E'.val) (Sum.inl l))
      (fun l => constantCoeff_X _) hΦb hâ (fun l => hasValueAt_X _ (Sum.inl l)) (hΦa h)
  -- The values `d` of `c` at `a`; the base coordinates are the first `j` of them.
  choose d hd using fun l => exists_hasValueAt hsc (hci l).isUnitBounded hâ
  obtain ⟨r, hr, hâr⟩ := hâ.exists_le
  have hdo : InOpenUnitPolydisc E'.val d := fun l =>
    (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hci l) (hc0 l) hr.le hâr (hd l)).trans_lt hr
  -- At the base coordinates the base map of `S'` takes the values `i(η'(t_m))`.
  have hbZ : ∀ m, HasValueAt E'.val (fun m => d (Fin.castLE hj m))
      (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.baseMap hj m))
      (E'.i (L.η' (t (Fin.castLE hj m)))) := fun m => by
    have hMm : t (Fin.castLE hj m) ∈ Y.S'.M := Y.S'.base_mem ⟨Fin.castLE hj m, m.2⟩
    have hmem : t (Fin.castLE hj m) ∈ baseField k t j :=
      IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, m.2, rfl⟩
    -- The Taylor series of `t_m` is the base map with the values of `c` substituted.
    have hTm := hT (t (Fin.castLE hj m))
    have hsub : Y.taylorK (t (Fin.castLE hj m)) = subst Y.c (Y.S'.Φ ⟨_, hMm⟩) :=
      Y.taylorK_eq_subst_c ⟨_, hMm⟩
    have hEb : IsUnitBounded E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.Φ ⟨_, hMm⟩)) :=
      isUnitBounded_of_le fun u => by
        rw [coeff_map, hι]
        exact Y.S'.valuation_coeff_Φ_le _ u
    rw [hsub, map_subst (hasSubst_of_constantCoeff_zero Y.constantCoeff_c),
      Y.S'.Φ_base_eq_extendVars hj m, map_extendVars, hφb _ hmem] at hTm
    rw [Y.S'.Φ_base_eq_extendVars hj m, map_extendVars] at hEb
    -- The value of the base map at the base coordinates, carried up to `a`.
    have hFb : IsUnitBounded E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.baseMap hj m)) :=
      (Y.S'.isUnitBounded_baseMap hj m).map_of_isometry _ hι
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc hFb (z := fun m => d (Fin.castLE hj m))
      fun m => hdo _
    have hyd : HasValueAt E'.val d
        (extendVars hj (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.baseMap hj m))) y := by
      unfold extendVars
      exact HasValueAt.subst hsc (fun i => hasIntegralCoeffs_X (w := E'.val) (Fin.castLE hj i))
        (fun i => constantCoeff_X _) hFb hdo (fun i => hasValueAt_X d (Fin.castLE hj i)) hy
    have hya := HasValueAt.subst hsc hci hc0 hEb hâ hd hyd
    rw [hTm.unique hya]
    exact hy
  -- The recorded map for the base coordinates of `a`, conjugation and the overlay.
  have hgood : Good (fun m => d (Fin.castLE hj m)) (φ, a) :=
    (hGood _ _).2 ⟨hφ, ha, fun h => hΦa h, fun m => hd _⟩
  obtain ⟨hφ', ha', hΦa', hca'⟩ := (hGood _ _).1 (hrep _ ⟨_, hgood⟩)
  obtain ⟨g, hgi, hgt, hgη⟩ := hC E' _ hφ'
  exact ⟨(rep fun m => d (Fin.castLE hj m)).1, ⟨fun m => d (Fin.castLE hj m),
    ⟨fun m => hdo _, hbZ⟩, rfl⟩, g, hgt, hgη, hO E' φ (rep fun m => d (Fin.castLE hj m)).1 a
      (rep fun m => d (Fin.castLE hj m)).2 (fun m => d (Fin.castLE hj m)) g ha ha'
      (fun h => hΦa h) hΦa' (fun m => hd _) hca' hgi hgη⟩

end TaylorData

end LevelTower

end Model

end Singularity
