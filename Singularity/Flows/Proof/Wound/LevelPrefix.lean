/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Level.Isometric.TowerTranslate
import Singularity.Flows.Proof.Wound.LevelConj

/-!
# The automorphisms of all levels of a preserved tower

Part of item F41 of the plan for Statement F (issue #1434, Handbook Section 19.3). Let `(g, τ)`
preserve an admissible tower `l = [s_0, ..., s_(r-1)]` (`Singularity.Polydisc.PreservesTower`).
For each `i` the level `Ω_i` is the composite of `l.drop i`, and the prefix `Z_i` is the composite
of `l.take i`, so that the composite of `l` is `Z_i(Ω_i)`. This file chooses an automorphism `τ'_i`
of the closed unit polydisc at every level and shows that the prefixes are conjugated by them:
`Z_i ∘ τ'_i = τ'_0 ∘ g(Z_i)`.

## Main results

* `Singularity.Polydisc.towerSubst_take_succ`: `Z_(i+1) = Z_i(s_i)`.
* `Singularity.Polydisc.PreservesTower.exists_levels`: automorphisms `τ'_i` with
  `Ω_i ∘ τ = τ'_i ∘ g(Ω_i)`, `s_i ∘ τ'_(i+1) = τ'_i ∘ g(s_i)`, `Z_i ∘ τ'_i = τ'_0 ∘ g(Z_i)`, and
  `β ∘ τ'_0 = g(β)` when the base map is `β` of the composite.

## Proof

The automorphisms come from the level clause of `PreservesTower` at the tails `l.drop i`. The
relation for the steps is `Singularity.Polydisc.comp_family_of_conj`, applied to
`l.drop i = s_i :: l.drop (i + 1)`. The relation for the prefixes is proved by induction on `i`.
For `i = 0` both sides are `τ'_0`. For the step, by associativity of composition,
`Z_(i+1) ∘ τ'_(i+1) = Z_i ∘ (s_i ∘ τ'_(i+1)) = Z_i ∘ τ'_i ∘ g(s_i) = τ'_0 ∘ g(Z_i) ∘ g(s_i)`, and
`g(Z_i) ∘ g(s_i) = g(Z_(i+1))`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

/-- A suffix of an admissible tower is admissible. -/
theorem IsAdmissibleTower.of_suffix {l l' : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    (h : l' <:+ l) : IsAdmissibleTower w l' :=
  fun s hs => hl s (h.subset hs)

/-- A prefix of an admissible tower is admissible. -/
theorem IsAdmissibleTower.take {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) (i : ℕ) :
    IsAdmissibleTower w (l.take i) :=
  fun s hs => hl s (List.mem_of_mem_take hs)

/-- **One more step of the prefix.** The composite of `l.take (i + 1)` is the composite of
`l.take i` after the step `s_i`. -/
theorem towerSubst_take_succ (hp : p ≠ 0) {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {i : ℕ} (hi : i < l.length) (m : Fin j) :
    towerSubst p (l.take (i + 1)) m = subst (l[i].family p) (towerSubst p (l.take i) m) := by
  have hs : IsAdmissibleTower w [l[i]] := fun s hs => by
    rw [List.mem_singleton.1 hs]
    exact hl _ (List.getElem_mem hi)
  rw [List.take_succ_eq_append_getElem hi, towerSubst_append hp (hl.take i) hs]
  congr 1
  funext a
  exact subst_X_self _

/-- **The automorphisms of the levels.** If `(g, τ)` preserves the admissible tower `l` and the
base map `b = β(Ω)` for the composite `Ω` of `l`, there are automorphisms `τ'_i` of the closed unit
polydisc with `Ω_i ∘ τ = τ'_i ∘ g(Ω_i)` for the levels `Ω_i` (the composites of `l.drop i`),
`s_i ∘ τ'_(i+1) = τ'_i ∘ g(s_i)` for the steps, `Z_i ∘ τ'_i = τ'_0 ∘ g(Z_i)` for the prefixes
`Z_i` (the composites of `l.take i`), and `β ∘ τ'_0 = g(β)`. -/
theorem PreservesTower.exists_levels [Fact p.Prime] (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) {g : P ≃+* P}
    {τ b β : Fin j → MvPowerSeries (Fin j) P} (h : PreservesTower w p l b g τ)
    (hβ : ∀ m, IsUnitBounded w (β m)) (hb : ∀ m, b m = subst (towerSubst p l) (β m)) :
    ∃ τ' : ℕ → Fin j → MvPowerSeries (Fin j) P, (∀ i, IsUnitPolydiscAutomorphism w (τ' i)) ∧
      (∀ i m, comp w τ (towerSubst p (l.drop i) m) =
        comp w (fun a => map (g : P →+* P) (towerSubst p (l.drop i) a)) (τ' i m)) ∧
      (∀ i (hi : i < l.length) m, comp w (τ' (i + 1)) (l[i].family p m) =
        comp w (fun a => map (g : P →+* P) (l[i].family p a)) (τ' i m)) ∧
      (∀ i ≤ l.length, ∀ m, comp w (τ' i) (towerSubst p (l.take i) m) =
        comp w (fun a => map (g : P →+* P) (towerSubst p (l.take i) a)) (τ' 0 m)) ∧
      ∀ m, comp w (τ' 0) (β m) = map (g : P →+* P) (β m) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hm := fun i => (List.mem_tails _ _).2 (List.drop_suffix i l)
  obtain ⟨hg, hτ, hbτ, hlev⟩ := h
  choose τ' hτ' hc using fun i => hlev (l.drop i) (hm i)
  have hstep : ∀ i (hi : i < l.length) m, comp w (τ' (i + 1)) (l[i].family p m) =
      comp w (fun a => map (g : P →+* P) (l[i].family p a)) (τ' i m) := fun i hi m => by
    have e := List.drop_eq_getElem_cons hi
    have hl' : IsAdmissibleTower w (l[i] :: l.drop (i + 1)) :=
      e ▸ hl.of_suffix (List.drop_suffix i l)
    refine comp_family_of_conj hsc hl' g hg hτ (hτ' i) (hτ' (i + 1)) (fun m => ?_) (hc (i + 1)) m
    rw [← e]
    exact hc i m
  have key : ∀ i ≤ l.length, ∀ m, comp w (τ' i) (towerSubst p (l.take i) m) =
      comp w (fun a => map (g : P →+* P) (towerSubst p (l.take i) a)) (τ' 0 m) := by
    intro i
    induction i with
    | zero =>
      intro _ m
      show comp w (τ' 0) (X m) = comp w (fun a => map (g : P →+* P) (X a)) (τ' 0 m)
      rw [comp_X_apply, show (fun a => map (g : P →+* P) (X a : MvPowerSeries (Fin j) P)) =
        fun a => X a from funext fun a => map_X _ a, comp_X]
    | succ i ih =>
      intro hi m
      have hi' : i < l.length := hi
      have hS := TowerStep.hasIntegralCoeffs_family (w := w) hp (hl _ (List.getElem_mem hi'))
      have hgS := map_family_integral (g : P →+* P) hg hS
      have hZ := hasIntegralCoeffs_towerSubst (w := w) hp (hl.take i)
      have hgZ := map_family_integral (g : P →+* P) hg hZ
      have e : (fun a => map (g : P →+* P) (towerSubst p (l.take (i + 1)) a)) =
          compFamily w (fun a => map (g : P →+* P) (l[i].family p a))
            (fun a => map (g : P →+* P) (towerSubst p (l.take i) a)) := funext fun a => by
        show _ = comp w _ _
        rw [comp_eq_subst fun m => (hgS m).2, towerSubst_take_succ hp hl hi',
          map_subst (hasSubst_of_constantCoeff_zero fun m => (hS m).2)]
      rw [e, comp_compFamily hsc (fun a => (hgS a).1)
          (fun a => valuation_lt_one_of_eq_zero (hgS a).2) (fun a => (hgZ a).1)
          (fun a => valuation_lt_one_of_eq_zero (hgZ a).2)
          (HasIntegralCoeffs.isUnitBounded ((hτ' 0).1 m)),
        ← ih (by omega) m, ← comp_compFamily hsc (fun a => (hgS a).1)
          (fun a => valuation_lt_one_of_eq_zero (hgS a).2) (hτ' i).1 (hτ' i).2.1
          (hZ m).1.isUnitBounded,
        show compFamily w (fun a => map (g : P →+* P) (l[i].family p a)) (τ' i) =
          compFamily w (τ' (i + 1)) (l[i].family p) from (funext (hstep i hi')).symm,
        comp_compFamily hsc (hτ' (i + 1)).1 (hτ' (i + 1)).2.1 (fun a => (hS a).1)
          (fun a => valuation_lt_one_of_eq_zero (hS a).2) (hZ m).1.isUnitBounded,
        comp_eq_subst fun a => (hS a).2, towerSubst_take_succ hp hl hi']
  refine ⟨τ', hτ', hc, hstep, key, fun m => ?_⟩
  have hc0 := hc 0
  simp only [List.drop_zero] at hc0
  exact comp_factor_of_conj hsc hl g hg hτ (hτ' 0) hβ hb hbτ hc0 m

end Polydisc

end Singularity
