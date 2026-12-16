/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Level.OrderPCoordsAt
import Singularity.Flows.Proof.Level.PointTransport
import Singularity.Flows.Proof.Wound.LeafHomogeneous

/-!
# Translation pairs and the flat tower

Part of item F41 of the plan for Statement F (issue #1434). This file prepares the input
`Singularity.Model.TowerFiniteOrbits` of `Proof/Wound/LeafTower.lean`: the tower of the quotient
coordinates (step T) and the translation pairs (steps TP2 to TP4).

A translation pair is an isometric ring automorphism `g` of `P` with a point `c` of the open unit
polydisc. Its pullback sends a bounded series `f` to `g⁻¹(f(X + c))`.

## Main definitions

* `Singularity.Polydisc.pairPullback`: the pullback `g⁻¹(f(X + c))` of a translation pair.

## Main results

* `Singularity.Polydisc.IsArtinSchreierTower.exists_towerSubst_ne_zero`: an Artin-Schreier tower
  is the composite of an admissible tower whose Artin-Schreier steps have `π ≠ 0`.
* `Singularity.Polydisc.eq_zero_of_sum_towerMonomial_eq_zero`: the coefficients of an expansion
  along a tower are unique.
* `Singularity.Polydisc.pairPullback_pairPullback`: (TP2) pullbacks compose as pairs.
* `Singularity.Polydisc.pairPullback_symm_pairPullback`: (TP2) the inverse pair.
* `Singularity.Polydisc.valueAt_pairPullback`: (TP3) the value of a pullback at `y` is `g⁻¹` of
  the value at `g(y) + c`.
* `Singularity.Model.LevelData.exists_tower`: (T) the quotient coordinates of level data are the
  composite of an admissible tower whose Artin-Schreier steps have `π ≠ 0`.
* `Singularity.Model.LevelData.exists_pairPullback_baseMap`: (TP4) every point of the open unit
  polydisc is the translation part of a pair whose pullback fixes the base map.

## Proof

For (T), redo the induction of `IsArtinSchreierTower.exists_towerSubst`, keeping `π ≠ 0` from each
step. For (TP2), an isometric automorphism commutes with composition and moves the translation
`X + c` to the translation by the image of `c`, and two translations compose to the translation by
the sum. For (TP3), the value of a composition is the value at the composed point, and the value
of the image of a series under `g⁻¹` at `y` is `g⁻¹` of its value at `g(y)`. For (TP4), the large
field `P` is a big extension of itself, and the homogeneity of the base map of
`Proof/Wound/LeafHomogeneous.lean` gives an automorphism `g` with `b(X + a) = g(b)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section Tower

/-- **The tower keeps `π ≠ 0`.** An Artin-Schreier tower of height `r` is the composite of an
admissible tower with `r` Artin-Schreier steps, each with `π ≠ 0`. -/
theorem IsArtinSchreierTower.exists_towerSubst_ne_zero (hp : p ≠ 0) {r : ℕ}
    {W : Fin j → MvPowerSeries (Fin j) P} (hW : IsArtinSchreierTower w p r W) :
    ∃ l : List (TowerStep P j), IsAdmissibleTower w l ∧
      (∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0) ∧ towerDegree l = r ∧
        towerSubst p l = W := by
  induction hW with
  | base V hV hV0 =>
    refine ⟨[TowerStep.aut V], fun s hs => ?_, fun a π h => ?_, rfl,
      funext fun m => subst_X_self (V m)⟩
    · rw [List.mem_singleton] at hs
      subst hs
      exact (⟨hV, hV0⟩ : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0)
    · rw [List.mem_singleton] at h
      cases h
  | step r W a π V _ hπ0 hπ hV hV0 ih =>
    obtain ⟨l, hl, hl0, hdeg, hlW⟩ := ih
    refine ⟨TowerStep.aut V :: TowerStep.artinSchreier a π :: l, fun s hs => ?_,
      fun a' π' h => ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact (⟨hV, hV0⟩ : IsUnitPolydiscAutomorphism w V ∧ ∀ m, constantCoeff (V m) = 0)
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hπ
      · exact hl s hs
    · rcases List.mem_cons.1 h with h | h
      · cases h
      rcases List.mem_cons.1 h with h | h
      · rw [(TowerStep.artinSchreier.inj h).2]
        exact hπ0
      · exact hl0 a' π' h
    · show towerDegree l + 1 = r + 1
      rw [hdeg]
    · funext m
      show subst (fun m' => subst (towerSubst p l) (artinSchreierSubst p a π m')) (V m) = _
      rw [← subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π))
        (hasSubst_towerSubst hp hl), hlW]

/-- A tail of an admissible tower is admissible. -/
theorem IsAdmissibleTower.of_mem_tails {l l' : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    (h : l' ∈ l.tails) : IsAdmissibleTower w l' :=
  fun s hs => hl s (((List.mem_tails _ _).1 h).subset hs)

/-- **Uniqueness of the expansion along a tower.** If `∑_ρ g_ρ(Ω) β_ρ = 0` with bounded `g_ρ`,
then every `g_ρ` is `0`. -/
theorem eq_zero_of_sum_towerMonomial_eq_zero [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {g : (Fin (towerDegree l) → Fin p) → MvPowerSeries (Fin j) P}
    (hg : ∀ ρ, IsUnitBounded w (g ρ))
    (h : ∑ ρ, subst (towerSubst p l) (g ρ) * towerMonomial p l ρ = 0)
    (ρ : Fin (towerDegree l) → Fin p) : g ρ = 0 := by
  refine (hg ρ).eq_zero_of_unitNorm_eq_zero (le_antisymm ?_ (unitNorm_nonneg _))
  have h0 : unitNorm w (0 : MvPowerSeries (Fin j) P) = 0 :=
    le_antisymm (unitNorm_le_of_forall le_rfl fun t => by simp) (unitNorm_nonneg _)
  have hle := unitNorm_le_unitNorm_sum_towerMonomial hl hg ρ
  rwa [h, h0] at hle

end Tower

section Pullback

variable (w) in
/-- The pullback `g⁻¹(f(X + c))` of the series `f` by the translation pair `(g, c)`.

Not vacuous: for `g = id` and `c = 0` it is `f`, and for `f = X_m` it is `X_m + g⁻¹(c_m)`. -/
noncomputable def pairPullback (g : P ≃+* P) (c : Fin j → P) (f : MvPowerSeries (Fin j) P) :
    MvPowerSeries (Fin j) P :=
  MvPowerSeries.map (g.symm : P →+* P) (comp w (pointShift c) f)

/-- The pullback by `(g, c)` is `f'` exactly when `f(X + c) = g(f')`. -/
theorem pairPullback_eq_iff (g : P ≃+* P) (c : Fin j → P) (f f' : MvPowerSeries (Fin j) P) :
    pairPullback w g c f = f' ↔ comp w (pointShift c) f = MvPowerSeries.map (g : P →+* P) f' := by
  constructor
  · rintro rfl
    ext u
    simp [pairPullback]
  · intro h
    rw [pairPullback, h]
    ext u
    simp

/-- The pullback by the identity and the point `0` is the identity. -/
theorem pairPullback_refl_zero (f : MvPowerSeries (Fin j) P) :
    pairPullback w (RingEquiv.refl P) 0 f = f := by
  have h0 : pointShift (0 : Fin j → P) = fun m => X m := funext fun m => by simp [pointShift]
  rw [pairPullback, h0, comp_X]
  ext u
  simp

variable (hsc : IsSphericallyComplete w)
include hsc

/-- An isometric automorphism `g` moves the translation by `g(c)` to the translation by `c`:
`(g⁻¹ f)(X + c) = g⁻¹(f(X + g(c)))`. -/
theorem comp_pointShift_map_symm (g : P ≃+* P) (hg : ∀ x, w (g x) = w x) (c : Fin j → P)
    (f : MvPowerSeries (Fin j) P) :
    comp w (pointShift c) (MvPowerSeries.map (g.symm : P →+* P) f) =
      MvPowerSeries.map (g.symm : P →+* P) (comp w (pointShift fun i => g (c i)) f) := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  rw [comp_map (g.symm : P →+* P) hgs hsc]
  congr 1
  funext m
  simp [pointShift]

/-- Two translations compose to the translation by the sum: `f(X + c')(X + c) = f(X + c + c')`. -/
theorem comp_pointShift_comp_pointShift {c c' : Fin j → P} (hc : InOpenUnitPolydisc w c)
    (hc' : InOpenUnitPolydisc w c') {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    comp w (pointShift c) (comp w (pointShift c') f) =
      comp w (pointShift fun i => c i + c' i) f := by
  have h := isUnitPolydiscAutomorphism_pointShift hc
  have h' := isUnitPolydiscAutomorphism_pointShift hc'
  rw [← comp_compFamily (δ := pointShift c) (δ' := pointShift c') hsc h.1 h.2.1 h'.1 h'.2.1
      hf,
    compFamily_pointShift (δ := pointShift c) hsc h.1 h.2.1 c']
  congr 1
  funext m
  simp [pointShift, add_assoc]

/-- **(TP2) Composition of pullbacks.** The pullback by `(g₁, c₁)` after the pullback by
`(g₂, c₂)` is the pullback by `(g₂ g₁, g₂(c₁) + c₂)`. -/
theorem pairPullback_pairPullback {g₁ g₂ : P ≃+* P} (hg₂ : ∀ x, w (g₂ x) = w x)
    {c₁ c₂ : Fin j → P} (hc₁ : InOpenUnitPolydisc w c₁) (hc₂ : InOpenUnitPolydisc w c₂)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    pairPullback w g₁ c₁ (pairPullback w g₂ c₂ f) =
      pairPullback w (g₁.trans g₂) (fun i => g₂ (c₁ i) + c₂ i) f := by
  have hc₁' : InOpenUnitPolydisc w fun i => g₂ (c₁ i) := fun i => by
    show w (g₂ (c₁ i)) < 1
    rw [hg₂]
    exact hc₁ i
  simp only [pairPullback]
  rw [comp_pointShift_map_symm hsc g₂ hg₂, comp_pointShift_comp_pointShift hsc hc₁' hc₂ hf]
  ext u
  simp [coeff_map]

/-- **(TP2) The inverse pair.** The pullback by `(g⁻¹, -g⁻¹(c))` undoes the pullback by
`(g, c)`. -/
theorem pairPullback_symm_pairPullback {g : P ≃+* P} (hg : ∀ x, w (g x) = w x)
    {c : Fin j → P} (hc : InOpenUnitPolydisc w c) {f : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) :
    pairPullback w g.symm (fun i => -g.symm (c i)) (pairPullback w g c f) = f := by
  have hc' : InOpenUnitPolydisc w fun i => -g.symm (c i) := fun i => by
    show w (-g.symm (c i)) < 1
    rw [Valuation.map_neg, ← hg, RingEquiv.apply_symm_apply]
    exact hc i
  rw [pairPullback_pairPullback hsc hg hc' hc hf, RingEquiv.symm_trans_self,
    show (fun i => g (-g.symm (c i)) + c i) = 0 from funext fun i => by simp]
  exact pairPullback_refl_zero f

/-- **(TP2) The inverse pair, the other way.** The pullback by `(g, c)` undoes the pullback by
`(g⁻¹, -g⁻¹(c))`. -/
theorem pairPullback_pairPullback_symm {g : P ≃+* P} (hg : ∀ x, w (g x) = w x)
    {c : Fin j → P} (hc : InOpenUnitPolydisc w c) {f : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) :
    pairPullback w g c (pairPullback w g.symm (fun i => -g.symm (c i)) f) = f := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hc' : InOpenUnitPolydisc w fun i => -g.symm (c i) := fun i => by
    show w (-g.symm (c i)) < 1
    rw [Valuation.map_neg, hgs]
    exact hc i
  rw [pairPullback_pairPullback hsc hgs hc hc' hf, RingEquiv.self_trans_symm,
    show (fun i => g.symm (c i) + -g.symm (c i)) = 0 from funext fun i => by simp]
  exact pairPullback_refl_zero f

/-- **(TP3) Values of a pullback.** For a bounded series `f` and a point `y` of the open unit
polydisc, the value of the pullback by `(g, c)` at `y` is `g⁻¹` of the value of `f` at
`g(y) + c`. -/
theorem valueAt_pairPullback {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    {y : Fin j → P} (hy : InOpenUnitPolydisc w y) :
    valueAt w y (pairPullback w g c f) = g.symm (valueAt w (fun i => g (y i) + c i) f) := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hps := isUnitPolydiscAutomorphism_pointShift hc
  have hz : InOpenUnitPolydisc w fun i => g (y i) := fun i => by
    show w (g (y i)) < 1
    rw [hg]
    exact hy i
  obtain ⟨v, hv⟩ := exists_hasValueAt hsc (hf.comp (δ := pointShift c) hps.1) hz
  have h := hv.map (g.symm : P →+* P) hgs
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at h
  have hv' : (fun m => valueAt w (fun i => g (y i)) (pointShift c m)) = fun i => g (y i) + c i :=
    funext fun m => ((hasValueAt_X _ m).add (hasValueAt_C _ (c m))).valueAt_eq
  rw [pairPullback, h.valueAt_eq, ← hv.valueAt_eq,
    valueAt_comp (δ := pointShift c) hsc hps.1 hps.2.1 hf hz, hv']

end Pullback

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ)

/-- **(T) The tower of the quotient coordinates.** The quotient coordinates of level data are the
composite of an admissible tower whose Artin-Schreier steps have `π ≠ 0`. -/
theorem exists_tower (hp : p ≠ 0) :
    ∃ l : List (TowerStep P j), IsAdmissibleTower w l ∧
      (∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0) ∧ towerSubst p l = Y.W := by
  obtain ⟨r, hr⟩ := Y.isQuotientCoordinates.exists_isArtinSchreierTower
  obtain ⟨l, hl, hl0, -, hlW⟩ := hr.exists_towerSubst_ne_zero hp
  exact ⟨l, hl, hl0, hlW⟩

/-- The second large field of level data is perfect. -/
theorem perfectRing_P₀ [Fact p.Prime] [CharP Y.P₀ p] : PerfectRing Y.P₀ p :=
  PerfectRing.ofSurjective Y.P₀ p fun c => by
    have hc : Y.i₀ c ∈ Y.T.P₀ := by
      have h : Y.i₀ c ∈ (Y.T.P₀ : Set P) := by
        rw [Y.coe_P₀]
        exact ⟨c, rfl⟩
      exact h
    obtain ⟨y, hy, hyc⟩ := Y.T.exists_pow_eq _ hc
    have hy' : y ∈ (Y.T.P₀ : Set P) := hy
    rw [Y.coe_P₀] at hy'
    obtain ⟨d, rfl⟩ := hy'
    refine ⟨d, Y.i₀.toRingHom.injective ?_⟩
    rw [frobenius_def, map_pow]
    exact hyc

/-- **(TP4) Homogeneity pairs.** Every point `a` of the open unit polydisc is the translation part
of a pair `(g, a)` with `g` isometric and `b(X + a) = g(b)` for the base map `b`. -/
theorem exists_comp_pointShift_baseMap [Fact p.Prime] [CharP P p] {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    ∃ g : P ≃+* P, (∀ x, w (g x) = w x) ∧ ∀ m,
      comp w (pointShift a) (Y.S.baseMap hj m) =
        MvPowerSeries.map (g : P →+* P) (Y.S.baseMap hj m) := by
  have : CharP Y.P₀ p := RingHom.charP Y.i₀.toRingHom Y.i₀.toRingHom.injective p
  have := Y.perfectRing_P₀
  obtain ⟨g, hg, hgi⟩ :=
    Y.exists_algEquiv_translateAtj (BigIsometricExtension.self Y.T.isLarge) ha
  refine ⟨g.toRingEquiv, hg, fun m => ?_⟩
  have h := Y.comp_pointShift_baseMap (BigIsometricExtension.self Y.T.isLarge) ha
    (g := (g : _ →+* _)) hgi m
  exact h

/-- **(TP4) Homogeneity pairs, as pullbacks.** Every point `a` of the open unit polydisc is the
translation part of a pair `(g, a)` with `g` isometric whose pullback fixes the base map. -/
theorem exists_pairPullback_baseMap [Fact p.Prime] [CharP P p] {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    ∃ g : P ≃+* P, (∀ x, w (g x) = w x) ∧ ∀ m,
      pairPullback w g a (Y.S.baseMap hj m) = Y.S.baseMap hj m := by
  obtain ⟨g, hg, hb⟩ := Y.exists_comp_pointShift_baseMap ha
  exact ⟨g, hg, fun m => (pairPullback_eq_iff g a _ _).2 (hb m)⟩

end LevelData

end Model

end Singularity
