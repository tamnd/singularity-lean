/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPTower
import Singularity.Flows.Proof.Level.OrderPNilpotent
import Singularity.Flows.Proof.Level.DeckGroup
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# Descending automorphisms through an Artin-Schreier tower

This file is a step of Q6c of Lemma Q of the plan for Statement F (issue #1434). An automorphism `δ` of the closed unit polydisc descends through an Artin-Schreier tower `W` to `ε` when `W ∘ δ = ε(W)`, that is `comp w δ (W m) = subst W (ε m)` for every `m`. Descents are unique, they compose, and they act on every bounded series `g(W)`.

## Main results

* `Singularity.Polydisc.IsArtinSchreierTower.unitNorm_subst`: substitution into an Artin-Schreier tower keeps sup norms.
* `Singularity.Polydisc.IsArtinSchreierTower.subst_injective`: so it is injective on bounded series.
* `Singularity.Polydisc.IsArtinSchreierTower.comp_subst_of_descend`: `(g(W)) ∘ δ = (g ∘ ε)(W)`.
* `Singularity.Polydisc.IsArtinSchreierTower.descend_compFamily`: descents compose.
* `Singularity.Polydisc.IsArtinSchreierTower.descend_iterate`: the iterates of `δ` descend to the iterates of `ε`.
* `Singularity.Polydisc.IsArtinSchreierTower.step_subst`: `W(AS(V))` is a tower of height `r + 1`.
* `Singularity.Model.PowerSeriesModel.IsInvariantTower.X_mem`: the identity lies in the set `H` of a stage.
* `Singularity.Polydisc.IsArtinSchreierTower.invariant_step`: the invariant clause of a step of the towers of invariants.

## Proof

An Artin-Schreier tower is the composite of an admissible tower, whose substitution keeps sup norms, so the difference of two series with the same substitution has sup norm `0`. For a family `W` without constant terms, `subst W` is composition with `W`, and composition is associative for integral families over a spherically complete field: `(g ∘ W) ∘ δ = g ∘ (W ∘ δ) = g ∘ (ε ∘ W) = (g ∘ ε) ∘ W`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ} [Fact p.Prime] {r : ℕ}
  {W : Fin j → MvPowerSeries (Fin j) P}

/-- Substitution into an Artin-Schreier tower keeps the sup norm of a bounded series. -/
theorem IsArtinSchreierTower.unitNorm_subst (h : IsArtinSchreierTower w p r W)
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    unitNorm w (subst W g) = unitNorm w g := by
  obtain ⟨l, hl, -, rfl⟩ := h.exists_towerSubst (Fact.out : p.Prime).ne_zero
  exact unitNorm_subst_towerSubst hl hg

/-- Substitution into an Artin-Schreier tower is injective on bounded series. -/
theorem IsArtinSchreierTower.subst_injective (h : IsArtinSchreierTower w p r W)
    {g g' : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) (hg' : IsUnitBounded w g')
    (he : subst W g = subst W g') : g = g' := by
  have hs : HasSubst W :=
    hasSubst_of_constantCoeff_zero (h.constantCoeff_eq_zero (Fact.out : p.Prime).ne_zero)
  have hd : IsUnitBounded w (g - g') := ((⟨g, hg⟩ : unitBounded (Fin j) w) - (⟨g', hg'⟩ : unitBounded (Fin j) w)).2
  have h0 : unitNorm w (g - g') = 0 := by
    rw [← h.unitNorm_subst hd, subst_sub hs, he, sub_self]
    exact le_antisymm (unitNorm_le_of_forall le_rfl fun t => by simp) (unitNorm_nonneg _)
  refine sub_eq_zero.1 (MvPowerSeries.ext fun t => ?_)
  have ht := hd.coeff_le t
  rw [h0] at ht
  rw [map_zero]
  exact (Valuation.zero_iff w).1 (by exact_mod_cast le_antisymm ht (NNReal.coe_nonneg _))

variable (hsc : IsSphericallyComplete w)
include hsc

/-- **Descent acts on series in `W`.** If `W ∘ δ = ε(W)`, then `g(W) ∘ δ = (g ∘ ε)(W)` for every bounded series `g`. -/
theorem IsArtinSchreierTower.comp_subst_of_descend (h : IsArtinSchreierTower w p r W)
    {δ ε : Fin j → MvPowerSeries (Fin j) P} (hδ : IsUnitPolydiscAutomorphism w δ)
    (hε : IsUnitPolydiscAutomorphism w ε) (hd : ∀ m, comp w δ (W m) = subst W (ε m))
    {g : MvPowerSeries (Fin j) P} (hg : IsUnitBounded w g) :
    comp w δ (subst W g) = subst W (comp w ε g) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hW0 := h.constantCoeff_eq_zero hp
  have hWi := h.hasIntegralCoeffs hp
  have hW0' : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by
    rw [hW0 m, map_zero]
    exact zero_lt_one
  have hWs := comp_eq_subst (w := w) hW0
  have hfam : compFamily w δ W = compFamily w W ε :=
    funext fun k => (hd k).trans (hWs _).symm
  rw [← hWs, ← hWs, ← comp_compFamily hsc (fun k => hδ.1 k) hδ.2.1 hWi hW0' hg, hfam,
    comp_compFamily hsc hWi hW0' (fun k => hε.1 k) hε.2.1 hg]

/-- **Descents compose.** If `W ∘ δ₁ = ε₁(W)` and `W ∘ δ₂ = ε₂(W)`, then `W ∘ (δ₂ ∘ δ₁) = (ε₂ ∘ ε₁)(W)`. -/
theorem IsArtinSchreierTower.descend_compFamily (h : IsArtinSchreierTower w p r W)
    {δ₁ δ₂ ε₁ ε₂ : Fin j → MvPowerSeries (Fin j) P} (hδ₁ : IsUnitPolydiscAutomorphism w δ₁)
    (hδ₂ : IsUnitPolydiscAutomorphism w δ₂) (hε₁ : IsUnitPolydiscAutomorphism w ε₁)
    (hε₂ : IsUnitPolydiscAutomorphism w ε₂) (hd₁ : ∀ m, comp w δ₁ (W m) = subst W (ε₁ m))
    (hd₂ : ∀ m, comp w δ₂ (W m) = subst W (ε₂ m)) (m : Fin j) :
    comp w (compFamily w δ₁ δ₂) (W m) = subst W (compFamily w ε₁ ε₂ m) := by
  have hWi := h.hasIntegralCoeffs (Fact.out : p.Prime).ne_zero
  rw [comp_compFamily hsc (fun k => hδ₁.1 k) hδ₁.2.1 (fun k => hδ₂.1 k) hδ₂.2.1
    (hWi m).isUnitBounded, hd₂ m,
    h.comp_subst_of_descend hsc hδ₁ hε₁ hd₁ (HasIntegralCoeffs.isUnitBounded fun u => hε₂.1 m u)]
  rfl

/-- **Iterates descend.** If `W ∘ δ = ε(W)`, then `W ∘ δ^k = ε^k(W)`. -/
theorem IsArtinSchreierTower.descend_iterate (h : IsArtinSchreierTower w p r W)
    {δ ε : Fin j → MvPowerSeries (Fin j) P} (hδ : IsUnitPolydiscAutomorphism w δ)
    (hε : IsUnitPolydiscAutomorphism w ε) (hd : ∀ m, comp w δ (W m) = subst W (ε m)) (k : ℕ)
    (m : Fin j) :
    comp w ((compFamily w δ)^[k] fun i => X i) (W m) =
      subst W (((compFamily w ε)^[k] fun i => X i) m) := by
  induction k generalizing m with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, comp_X,
      subst_X (hasSubst_of_constantCoeff_zero
        (h.constantCoeff_eq_zero (Fact.out : p.Prime).ne_zero))]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.descend_compFamily hsc hδ (comp_iterate hsc hδ k).1 hε (comp_iterate hsc hε k).1 hd ih m

omit hsc in
/-- **The tower of a step.** If `W` is an Artin-Schreier tower of height `r` and `V` is an automorphism of the closed unit polydisc fixing the origin, then `m ↦ W(AS_m(V))` is an Artin-Schreier tower of height `r + 1`, where `AS_a₀ = X_a₀^p - π^(p-1) X_a₀` and `AS_m = X_m` for `m ≠ a₀`. -/
theorem IsArtinSchreierTower.step_subst (hsc : IsSphericallyComplete w) (h : IsArtinSchreierTower w p r W)
    {V : Fin j → MvPowerSeries (Fin j) P} (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) (a₀ : Fin j) {π : P} (hπ0 : π ≠ 0) (hπ1 : w π < 1) :
    IsArtinSchreierTower w p (r + 1) fun m => subst W (subst V (artinSchreierSubst p a₀ π m)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hWs : HasSubst W := hasSubst_of_constantCoeff_zero (h.constantCoeff_eq_zero hp)
  have hVs : HasSubst V := hasSubst_of_constantCoeff_zero hV0
  have hAs : HasSubst (artinSchreierSubst p a₀ π) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a₀ π)
  have h1 := IsArtinSchreierTower.step r _ a₀ π (fun m => X m) (h.subst_aut hsc hp hV hV0) hπ0 hπ1
    (isUnitPolydiscAutomorphism_X w) fun m => constantCoeff_X m
  convert h1 using 2 with m
  rw [subst_X hAs, subst_comp_subst_apply hVs hWs]

/-- **The invariants of a step** (step Q6c of Lemma Q). Let `W` be an Artin-Schreier tower whose bounded invariants under a set `H` are the series `g(W)` of the same sup norm, `c` an automorphism with `W ∘ c = c̄(W)`, and `V` coordinates with `c̄* V a₀ = V a₀ + π` and `c̄* V b = V b` for `b ≠ a₀`. Let `H'` be the set of the `h ∘ c^i` with `i < p` and `h ∈ H`. The bounded series fixed by `H'` are the series `g(W')` with `W' m = W(AS_m(V))` and `g` bounded of the same sup norm. -/
theorem IsArtinSchreierTower.invariant_step [CharP P p] {H : Set (Fin j → MvPowerSeries (Fin j) P)}
    (hWt : IsArtinSchreierTower w p r W) (hinv : ∀ f, IsUnitBounded w f →
      ((∀ δ ∈ H, comp w δ f = f) ↔
        ∃ g, IsUnitBounded w g ∧ f = subst W g ∧ unitNorm w g = unitNorm w f))
    (hH : ∀ h ∈ H, IsUnitPolydiscAutomorphism w h)
    (hXH : (fun m => X m) ∈ H) {c cb V : Fin j → MvPowerSeries (Fin j) P}
    (hc : IsUnitPolydiscAutomorphism w c) (hcb : IsUnitPolydiscAutomorphism w cb)
    (hdc : ∀ m, comp w c (W m) = subst W (cb m)) {a₀ : Fin j} {π : P} (hπ0 : π ≠ 0)
    (hπ1 : w π < 1) (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0)
    (hVa : comp w cb (V a₀) = V a₀ + C π) (hVb : ∀ b, b ≠ a₀ → comp w cb (V b) = V b)
    {H' : Set (Fin j → MvPowerSeries (Fin j) P)}
    (hH' : ∀ δ, δ ∈ H' ↔ ∃ i < p, ∃ h ∈ H, δ = compFamily w ((compFamily w c)^[i] fun m => X m) h)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    (∀ δ ∈ H', comp w δ f = f) ↔ ∃ g, IsUnitBounded w g ∧
      f = subst (fun m => subst W (subst V (artinSchreierSubst p a₀ π m))) g ∧
        unitNorm w g = unitNorm w f := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Wt : Fin j → MvPowerSeries (Fin j) P := fun m => subst V (artinSchreierSubst p a₀ π m)
    with hWt_def
  have hl : IsAdmissibleTower w [TowerStep.artinSchreier a₀ π, TowerStep.aut V] := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hπ1
    · exact ⟨hV, hV0⟩
  have hT : towerSubst p [TowerStep.artinSchreier a₀ π, TowerStep.aut V] = Wt :=
    towerSubst_artinSchreier_aut p a₀ π V
  have hWti : ∀ m, HasIntegralCoeffs w (Wt m) ∧ constantCoeff (Wt m) = 0 := fun m =>
    hT ▸ hasIntegralCoeffs_towerSubst hp hl m
  have hWtn : ∀ g, IsUnitBounded w g → unitNorm w (subst Wt g) = unitNorm w g := fun g hg =>
    hT ▸ unitNorm_subst_towerSubst hl hg
  have hWi : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0 := fun m =>
    ⟨hWt.hasIntegralCoeffs hp m, hWt.constantCoeff_eq_zero hp m⟩
  have hWb : ∀ g, IsUnitBounded w g → IsUnitBounded w (subst W g) := fun g hg =>
    (unitNorm_subst_le hWi hg).1
  have hWs : HasSubst W := hasSubst_of_constantCoeff_zero fun m => (hWi m).2
  have hWts : HasSubst Wt := hasSubst_of_constantCoeff_zero fun m => (hWti m).2
  have hassoc : ∀ g : MvPowerSeries (Fin j) P,
      subst W (subst Wt g) = subst (fun m => subst W (Wt m)) g := fun g =>
    subst_comp_subst_apply hWts hWs g
  have hHfix : ∀ g, IsUnitBounded w g → ∀ h ∈ H, comp w h (subst W g) = subst W g := fun g hg =>
    (hinv _ (hWb g hg)).2 ⟨g, hg, rfl, (hWt.unitNorm_subst hg).symm⟩
  have hcfix : ∀ g, IsUnitBounded w g → comp w cb g = g → comp w c (subst W g) = subst W g :=
    fun g hg he => by rw [hWt.comp_subst_of_descend hsc hc hcb hdc hg, he]
  constructor
  · intro hfix
    obtain ⟨g₁, hg₁, rfl, hn₁⟩ := (hinv f hf).1 fun h hh => hfix h
      ((hH' h).2 ⟨0, (Fact.out : p.Prime).pos, h, hh, by
        rw [Function.iterate_zero_apply, compFamily_X_left]⟩)
    have hc' := hfix c ((hH' c).2 ⟨1, (Fact.out : p.Prime).one_lt, _, hXH, by
      rw [Function.iterate_one, compFamily_X_right, compFamily_X_right]⟩)
    rw [hWt.comp_subst_of_descend hsc hc hcb hdc hg₁] at hc'
    have hcb₁ : comp w cb g₁ = g₁ := hWt.subst_injective (hg₁.comp hcb.1) hg₁ hc'
    obtain ⟨g₂, hg₂, rfl, hn₂⟩ :=
      (invariant_iff_of_orderP hsc hcb hπ0 hπ1 hV hV0 hVa hVb hg₁).1 hcb₁
    exact ⟨g₂, hg₂, hassoc g₂, hn₂.trans hn₁⟩
  · rintro ⟨g₂, hg₂, rfl, -⟩ δ hδ
    obtain ⟨i, -, h, hh, rfl⟩ := (hH' δ).1 hδ
    rw [← hassoc]
    have hg₁ : IsUnitBounded w (subst Wt g₂) := (unitNorm_subst_le hWti hg₂).1
    have hcb₁ : comp w cb (subst Wt g₂) = subst Wt g₂ :=
      (invariant_iff_of_orderP hsc hcb hπ0 hπ1 hV hV0 hVa hVb hg₁).2 ⟨g₂, hg₂, rfl, (hWtn g₂ hg₂).symm⟩
    have hci := comp_iterate hsc hc i
    rw [comp_compFamily hsc (fun m => hci.1.1 m) hci.1.2.1 (fun m => (hH h hh).1 m)
      (hH h hh).2.1 (hWb _ hg₁),
      hHfix _ hg₁ h hh, ← hci.2 _ (hWb _ hg₁)]
    exact Function.iterate_fixed (hcfix _ hg₁ hcb₁) i

end Polydisc

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} [Fact p.Prime] {r : ℕ}
  {H : Set (Fin j → MvPowerSeries (Fin j) P)} {W : Fin j → MvPowerSeries (Fin j) P}

/-- The members of `H` fix the coordinates `W` of a stage. -/
theorem IsInvariantTower.comp_eq (hW : S.IsInvariantTower hj H r W) {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : δ ∈ H) (m : Fin j) : comp w δ (W m) = W m := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs : HasSubst W := hasSubst_of_constantCoeff_zero (hW.tower.constantCoeff_eq_zero hp)
  have hX : IsUnitBounded w (X m : MvPowerSeries (Fin j) P) :=
    (hasIntegralCoeffs_X (w := w) m).isUnitBounded
  refine (hW.invariant (W m) (hW.tower.hasIntegralCoeffs hp m).isUnitBounded).2
    ⟨X m, hX, (subst_X hs m).symm, ?_⟩ δ hδ
  rw [← hW.tower.unitNorm_subst hX, subst_X hs m]

omit [Fact p.Prime] in
/-- The identity family lies in the set `H` of a stage of deck transformations. -/
theorem IsInvariantTower.X_mem (hP : IsLargeValuedField k w) (hD : S.DeckProperties hj)
    (hH : ∀ h ∈ H, S.IsDeckTransformation hj h) (hW : S.IsInvariantTower hj H r W) :
    (fun m => X m) ∈ H := by
  have h0 := inOpenUnitPolydisc_zero (w := w) (j := j)
  obtain ⟨δ, hδ, hδ0⟩ := (hW.fibre (BigIsometricExtension.self hP) 0 0 h0 h0).1 fun _ => rfl
  have e := hD.free 0 h0 δ _ (hH δ hδ) (isDeckTransformation_X S hj)
    (hδ0.symm.trans (funext fun m => (valueAt_X w 0 m).symm))
  exact e ▸ hδ

end PowerSeriesModel

end Model

end Singularity
