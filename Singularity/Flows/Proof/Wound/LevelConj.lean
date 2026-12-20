/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Transport
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Wound.LeafTower

/-!
# Conjugation of the levels of a tower

Part of item F41 of the plan for Statement F (issue #1434, Handbook Section 19.3). A pair `(g, τ)`
preserving a tower (`Singularity.Polydisc.PreservesTower`) comes with an automorphism `τ'` of the
closed unit polydisc at every level `Ω`, with `Ω ∘ τ = τ' ∘ g(Ω)`. This file cancels the levels:
the steps and the factor of the base map are conjugated by these automorphisms.

## Main results

* `Singularity.Polydisc.eq_of_subst_towerSubst_eq`: substituting the composite of an admissible
  tower is injective on bounded series.
* `Singularity.Polydisc.eq_of_subst_map_towerSubst_eq`: the same for the composite moved by an
  isometric automorphism `g`.
* `Singularity.Polydisc.comp_subst_of_conj`: if `Ω ∘ τ = τ' ∘ g(Ω)`, then
  `F(Ω) ∘ τ = (F ∘ τ')(g(Ω))` for every bounded `F`.
* `Singularity.Polydisc.comp_family_of_conj`: consecutive levels, `s ∘ τ'_1 = τ'_0 ∘ g(s)` for
  the step `s` between them.
* `Singularity.Polydisc.comp_factor_of_conj`,
  `Singularity.Polydisc.PreservesTower.exists_comp_factor`: if the base map is `β(Ω)` for the
  composite `Ω`, then `β ∘ τ' = g(β)` at the top level.

## Proof

Substituting the composite keeps the sup norm of a bounded series (W'1), so a bounded series
whose substitution is `0` is `0`. For the composite moved by `g`, apply `g⁻¹` first. The
composition rules are the associativity of composition, which holds for integral families with
constant terms in the open unit disc, and the fact that composition with a family without
constant terms is substitution. Then `F(Ω) ∘ τ = F ∘ (Ω ∘ τ) = F ∘ (τ' ∘ g(Ω)) = (F ∘ τ')(g(Ω))`.
For consecutive levels `Ω_0 = s(Ω_1)`, both sides of `Ω_0 ∘ τ` are a series in `g(Ω_1)`, namely
`(s ∘ τ'_1)(g(Ω_1))` and `(τ'_0 ∘ g(s))(g(Ω_1))`, and the cancellation gives the claim. For the
base map `b = β(Ω)`, `b ∘ τ = g(b)` gives `(β ∘ τ')(g(Ω)) = g(β)(g(Ω))`.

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

/-- **Cancellation of a tower.** Substituting the composite of an admissible tower is injective on
bounded series, since it keeps the sup norm. -/
theorem eq_of_subst_towerSubst_eq [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {f f' : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    (hf' : IsUnitBounded w f') (h : subst (towerSubst p l) f = subst (towerSubst p l) f') :
    f = f' := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs := hasSubst_towerSubst (w := w) hp hl
  have hd := hf.sub hf'
  have h0 : subst (towerSubst p l) (f - f') = 0 := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, h, sub_self]
  refine sub_eq_zero.1 (hd.eq_zero_of_unitNorm_eq_zero ?_)
  rw [← unitNorm_subst_towerSubst (p := p) hl hd, h0]
  exact le_antisymm (unitNorm_le_of_forall le_rfl fun u => by simp) (unitNorm_nonneg _)

/-- **Cancellation of a moved tower.** For an isometric automorphism `g`, substituting the
composite of an admissible tower with `g` applied to its coefficients is injective on bounded
series. -/
theorem eq_of_subst_map_towerSubst_eq [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (g : P ≃+* P) (hg : ∀ x, w (g x) = w x)
    {F F' : MvPowerSeries (Fin j) P} (hF : IsUnitBounded w F) (hF' : IsUnitBounded w F')
    (h : subst (fun a => map (g : P →+* P) (towerSubst p l a)) F =
      subst (fun a => map (g : P →+* P) (towerSubst p l a)) F') : F = F' := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs := hasSubst_towerSubst (w := w) hp hl
  have hg' : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, g.apply_symm_apply]
  have e : ∀ G : MvPowerSeries (Fin j) P,
      map (g.symm : P →+* P) (subst (fun a => map (g : P →+* P) (towerSubst p l a)) G) =
        subst (towerSubst p l) (map (g.symm : P →+* P) G) := fun G => by
    rw [map_subst (hs.map _)]
    congr 1
    funext a
    ext u
    simp
  have h1 := congrArg (map (g.symm : P →+* P)) h
  rw [e, e] at h1
  have h2 := eq_of_subst_towerSubst_eq (p := p) hl (hF.map _ hg') (hF'.map _ hg') h1
  ext u
  simpa [coeff_map] using congrArg (coeff u) (congrArg (map (g : P →+* P)) h2)

/-- The family `Ω` with `g` applied to its coefficients is again integral without constant
terms. -/
theorem map_family_integral (g : P →+* P) (hg : ∀ x, w (g x) = w x)
    {Ω : Fin j → MvPowerSeries (Fin j) P}
    (hΩ : ∀ m, HasIntegralCoeffs w (Ω m) ∧ constantCoeff (Ω m) = 0) (m : Fin j) :
    HasIntegralCoeffs w (map g (Ω m)) ∧ constantCoeff (map g (Ω m)) = 0 :=
  ⟨(hΩ m).1.map g hg, by rw [constantCoeff_map, (hΩ m).2, map_zero]⟩

theorem valuation_lt_one_of_eq_zero {x : P} (hx : x = 0) : w x < 1 := by
  rw [hx, map_zero]
  exact zero_lt_one

/-- Composition with `g(Ω)` followed by a family `δ` is composition with the family `δ(g(Ω))`,
for `Ω` integral without constant terms and `δ` integral with constant terms in the open unit
disc. -/
theorem comp_compFamily_map (hsc : IsSphericallyComplete w) (g : P →+* P)
    (hg : ∀ x, w (g x) = w x) {Ω δ : Fin j → MvPowerSeries (Fin j) P}
    (hΩ : ∀ m, HasIntegralCoeffs w (Ω m) ∧ constantCoeff (Ω m) = 0)
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    {F : MvPowerSeries (Fin j) P} (hF : IsUnitBounded w F) :
    comp w (compFamily w (fun a => map g (Ω a)) δ) F =
      subst (fun a => map g (Ω a)) (comp w δ F) := by
  have hgΩ := map_family_integral g hg hΩ
  rw [comp_compFamily hsc (fun m => (hgΩ m).1) (fun m => valuation_lt_one_of_eq_zero (hgΩ m).2)
    hδ hδ0 hF, comp_eq_subst fun m => (hgΩ m).2]

/-- **Conjugation through a level.** If `Ω ∘ τ = τ' ∘ g(Ω)` for automorphisms `τ` and `τ'` of the
closed unit polydisc and a family `Ω` integral without constant terms, then
`F(Ω) ∘ τ = (F ∘ τ')(g(Ω))` for every bounded series `F`. -/
theorem comp_subst_of_conj (hsc : IsSphericallyComplete w) (g : P →+* P)
    (hg : ∀ x, w (g x) = w x) {τ τ' Ω : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hτ' : IsUnitPolydiscAutomorphism w τ')
    (hΩ : ∀ m, HasIntegralCoeffs w (Ω m) ∧ constantCoeff (Ω m) = 0)
    (hc : ∀ m, comp w τ (Ω m) = comp w (fun a => map g (Ω a)) (τ' m))
    {F : MvPowerSeries (Fin j) P} (hF : IsUnitBounded w F) :
    comp w τ (subst Ω F) = subst (fun a => map g (Ω a)) (comp w τ' F) := by
  rw [← comp_eq_subst fun m => (hΩ m).2, ← comp_compFamily hsc hτ.1 hτ.2.1 (fun m => (hΩ m).1)
    (fun m => valuation_lt_one_of_eq_zero (hΩ m).2) hF,
    show compFamily w τ Ω = compFamily w (fun a => map g (Ω a)) τ' from funext hc,
    comp_compFamily_map hsc g hg hΩ hτ'.1 hτ'.2.1 hF]

/-- **Consecutive levels.** For an admissible tower `s :: l` and a pair `(g, τ)` with
automorphisms `τ₁` at the level `towerSubst p l` and `τ₀` at the level `towerSubst p (s :: l)`,
the step `s` is conjugated: `s ∘ τ₁ = τ₀ ∘ g(s)`. -/
theorem comp_family_of_conj [Fact p.Prime] (hsc : IsSphericallyComplete w)
    {s : TowerStep P j} {l : List (TowerStep P j)} (hl : IsAdmissibleTower w (s :: l))
    (g : P ≃+* P) (hg : ∀ x, w (g x) = w x) {τ τ₀ τ₁ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hτ₀ : IsUnitPolydiscAutomorphism w τ₀)
    (hτ₁ : IsUnitPolydiscAutomorphism w τ₁)
    (h₀ : ∀ m, comp w τ (towerSubst p (s :: l) m) =
      comp w (fun a => map (g : P →+* P) (towerSubst p (s :: l) a)) (τ₀ m))
    (h₁ : ∀ m, comp w τ (towerSubst p l m) =
      comp w (fun a => map (g : P →+* P) (towerSubst p l a)) (τ₁ m)) (m : Fin j) :
    comp w τ₁ (s.family p m) = comp w (fun a => map (g : P →+* P) (s.family p a)) (τ₀ m) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hΩ := hasIntegralCoeffs_towerSubst (w := w) hp hl.tail
  have hS := TowerStep.hasIntegralCoeffs_family (w := w) hp hl.head
  have hgS := map_family_integral (g : P →+* P) hg hS
  refine eq_of_subst_map_towerSubst_eq (p := p) hl.tail g hg ((hS m).1.isUnitBounded.comp hτ₁.1)
    ((HasIntegralCoeffs.isUnitBounded (hτ₀.1 m)).comp fun a => (hgS a).1) ?_
  have e : (fun a => map (g : P →+* P) (towerSubst p (s :: l) a)) =
      compFamily w (fun a => map (g : P →+* P) (towerSubst p l a))
        (fun a => map (g : P →+* P) (s.family p a)) := funext fun a => by
    show _ = comp w (fun a => map (g : P →+* P) (towerSubst p l a))
      (map (g : P →+* P) (s.family p a))
    rw [comp_eq_subst fun m => (map_family_integral (g : P →+* P) hg hΩ m).2]
    exact map_subst (hasSubst_towerSubst hp hl.tail) _
  rw [← comp_subst_of_conj hsc (g : P →+* P) hg hτ hτ₁ hΩ h₁ (hS m).1.isUnitBounded,
    ← comp_compFamily_map hsc (g : P →+* P) hg hΩ (fun a => (hgS a).1)
      (fun a => valuation_lt_one_of_eq_zero (hgS a).2) (HasIntegralCoeffs.isUnitBounded (hτ₀.1 m)),
    ← e]
  exact h₀ m

/-- **The factor of the base map at the top level.** If the base map is `b = β(Ω)` for the
composite `Ω` of an admissible tower, `b ∘ τ = g(b)`, and `Ω ∘ τ = τ' ∘ g(Ω)`, then
`β ∘ τ' = g(β)`. -/
theorem comp_factor_of_conj [Fact p.Prime] (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) (g : P ≃+* P)
    (hg : ∀ x, w (g x) = w x) {τ τ' b β : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) (hτ' : IsUnitPolydiscAutomorphism w τ')
    (hβ : ∀ m, IsUnitBounded w (β m)) (hb : ∀ m, b m = subst (towerSubst p l) (β m))
    (hbτ : ∀ m, comp w τ (b m) = map (g : P →+* P) (b m))
    (hc : ∀ m, comp w τ (towerSubst p l m) =
      comp w (fun a => map (g : P →+* P) (towerSubst p l a)) (τ' m)) (m : Fin j) :
    comp w τ' (β m) = map (g : P →+* P) (β m) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine eq_of_subst_map_towerSubst_eq (p := p) hl g hg ((hβ m).comp hτ'.1) ((hβ m).map _ hg) ?_
  rw [← comp_subst_of_conj hsc (g : P →+* P) hg hτ hτ' (hasIntegralCoeffs_towerSubst hp hl) hc
    (hβ m), ← hb, hbτ, hb, map_subst (hasSubst_towerSubst hp hl)]

/-- **The factor of the base map under a pair preserving the tower.** If `(g, τ)` preserves the
admissible tower `l` and the base map `b = β(Ω)` for the composite `Ω` of `l`, then the
automorphism `τ'` of the top level satisfies `β ∘ τ' = g(β)`. -/
theorem PreservesTower.exists_comp_factor [Fact p.Prime] (hsc : IsSphericallyComplete w)
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) {g : P ≃+* P}
    {τ b β : Fin j → MvPowerSeries (Fin j) P} (h : PreservesTower w p l b g τ)
    (hβ : ∀ m, IsUnitBounded w (β m)) (hb : ∀ m, b m = subst (towerSubst p l) (β m)) :
    ∃ τ', IsUnitPolydiscAutomorphism w τ' ∧
      (∀ m, comp w τ (towerSubst p l m) =
        comp w (fun a => map (g : P →+* P) (towerSubst p l a)) (τ' m)) ∧
      ∀ m, comp w τ' (β m) = map (g : P →+* P) (β m) := by
  obtain ⟨hg, hτ, hbτ, hlev⟩ := h
  obtain ⟨τ', hτ', hc⟩ := hlev l ((List.mem_tails l l).2 (List.suffix_refl l))
  exact ⟨τ', hτ', hc, comp_factor_of_conj hsc hl g hg hτ hτ' hβ hb hbτ hc⟩

end Polydisc

end Singularity
