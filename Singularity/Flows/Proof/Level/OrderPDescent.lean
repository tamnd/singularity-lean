/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.OrderPCoordsAt

/-!
# Descending automorphisms through Artin-Schreier coordinates

This file is step Q6a of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, let `V` be coordinates of the closed unit polydisc vanishing at the origin with `τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, and let `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise be the Artin-Schreier family, as in `Singularity.Polydisc.invariant_iff_of_orderP`. An automorphism `δ` of the closed unit polydisc that commutes with `τ` and has an inverse descends through `W`: there is an automorphism `ε` of the closed unit polydisc with `W ∘ δ = ε ∘ W`.

## Main results

* `Singularity.Polydisc.subst_artinSchreierSubst_injective`: substitution into `W` is injective on bounded series.
* `Singularity.Polydisc.comp_compFamily_artinSchreierSubst`: descents compose.
* `Singularity.Polydisc.exists_descend`: an automorphism commuting with `τ` descends through `W`.

## Proof

Substitution into `W` keeps sup norms, since `W` is the substitution of an admissible tower, so it is injective. If `δ` commutes with `τ`, the series `W m ∘ δ` is fixed by `τ`, so it is `ε m (W)` with `ε m` of the same sup norm, at most `1`, by `Singularity.Polydisc.invariant_iff_of_orderP`. The constant term of `ε m` is the value of `W m` at `δ(0)`, which is small. The inverse `δ'` commutes with `τ` too, and descends to `ε'`. Then `(ε' ∘ ε)(W) = W ∘ δ' ∘ δ = W`, so `ε' ∘ ε = X` by injectivity. The determinant of the linear part of `ε' ∘ ε` is close to `det L(ε) det L(ε')`, both of absolute value at most `1`, so both have absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

variable {p : ℕ} [Fact p.Prime]

/-- The Artin-Schreier family `W` is integral with constant terms `0`, and substitution into `W`
keeps sup norms. -/
theorem artinSchreierSubst_facts {V : Fin j → MvPowerSeries (Fin j) P} {a₀ : Fin j} {π : P}
    (hπ1 : w π < 1) (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0) :
    (∀ m, HasIntegralCoeffs w (subst V (artinSchreierSubst p a₀ π m)) ∧
      constantCoeff (subst V (artinSchreierSubst p a₀ π m)) = 0) ∧
    ∀ g, IsUnitBounded w g →
      unitNorm w (subst (fun m => subst V (artinSchreierSubst p a₀ π m)) g) = unitNorm w g := by
  have hl : IsAdmissibleTower w [TowerStep.artinSchreier a₀ π, TowerStep.aut V] := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hπ1
    · exact ⟨hV, hV0⟩
  have hW := towerSubst_artinSchreier_aut p a₀ π V
  refine ⟨fun m => ?_, fun g hg => ?_⟩
  · have h := hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl m
    rw [hW] at h
    exact h
  · rw [← hW]
    exact unitNorm_subst_towerSubst hl hg

/-- **Injectivity.** Substitution into the Artin-Schreier family `W` is injective on bounded
series. -/
theorem subst_artinSchreierSubst_injective {V : Fin j → MvPowerSeries (Fin j) P} {a₀ : Fin j}
    {π : P} (hπ1 : w π < 1) (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) {g g' : MvPowerSeries (Fin j) P}
    (hg : IsUnitBounded w g) (hg' : IsUnitBounded w g')
    (h : subst (fun m => subst V (artinSchreierSubst p a₀ π m)) g =
      subst (fun m => subst V (artinSchreierSubst p a₀ π m)) g') : g = g' := by
  obtain ⟨hWi, hWn⟩ := artinSchreierSubst_facts (p := p) (a₀ := a₀) hπ1 hV hV0
  have hs := hasSubst_of_constantCoeff_zero fun m => (hWi m).2
  have hd : IsUnitBounded w (g - g') := (unitBounded (Fin j) w).sub_mem hg hg'
  have h0 : unitNorm w (g - g') = 0 := by
    rw [← hWn _ hd, subst_sub hs, h, sub_self]
    exact le_antisymm (unitNorm_le_of_forall le_rfl fun t => by simp) (unitNorm_nonneg _)
  refine sub_eq_zero.1 (MvPowerSeries.ext fun t => ?_)
  have ht := hd.coeff_le t
  rw [h0] at ht
  rw [map_zero]
  exact (Valuation.zero_iff w).1 (by exact_mod_cast le_antisymm ht (NNReal.coe_nonneg _))

/-- **Descents compose.** If `W ∘ δ₁ = ε₁ ∘ W` and `W ∘ δ₂ = ε₂ ∘ W`, then
`W ∘ (δ₂ ∘ δ₁) = (ε₂ ∘ ε₁) ∘ W`. -/
theorem comp_compFamily_artinSchreierSubst (hsc : IsSphericallyComplete w)
    {V : Fin j → MvPowerSeries (Fin j) P} {a₀ : Fin j} {π : P} (hπ1 : w π < 1)
    (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0)
    {δ₁ δ₂ ε₁ ε₂ : Fin j → MvPowerSeries (Fin j) P} (hδ₁ : IsUnitPolydiscAutomorphism w δ₁)
    (hδ₂ : IsUnitPolydiscAutomorphism w δ₂)
    (hb₁ : ∀ m, HasIntegralCoeffs w (ε₁ m)) (hb₁0 : ∀ m, w (constantCoeff (ε₁ m)) < 1)
    (hb₂ : ∀ m, IsUnitBounded w (ε₂ m))
    (hd₁ : ∀ m, comp w δ₁ (subst V (artinSchreierSubst p a₀ π m)) =
      subst (fun m => subst V (artinSchreierSubst p a₀ π m)) (ε₁ m))
    (hd₂ : ∀ m, comp w δ₂ (subst V (artinSchreierSubst p a₀ π m)) =
      subst (fun m => subst V (artinSchreierSubst p a₀ π m)) (ε₂ m)) (m : Fin j) :
    comp w (compFamily w δ₁ δ₂) (subst V (artinSchreierSubst p a₀ π m)) =
      subst (fun m => subst V (artinSchreierSubst p a₀ π m)) (compFamily w ε₁ ε₂ m) := by
  set W : Fin j → MvPowerSeries (Fin j) P := fun m => subst V (artinSchreierSubst p a₀ π m)
    with hW
  obtain ⟨hWi, -⟩ := artinSchreierSubst_facts (p := p) (a₀ := a₀) hπ1 hV hV0
  have hW0 : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by
    rw [(hWi m).2, map_zero]
    exact zero_lt_one
  have hWs := comp_eq_subst (w := w) fun m => (hWi m).2
  have hfam : compFamily w δ₁ W = compFamily w W ε₁ :=
    funext fun k => (hd₁ k).trans (hWs _).symm
  calc comp w (compFamily w δ₁ δ₂) (W m) = comp w δ₁ (comp w δ₂ (W m)) :=
        comp_compFamily hsc (fun k => hδ₁.1 k) hδ₁.2.1 (fun k => hδ₂.1 k) hδ₂.2.1
          (hWi m).1.isUnitBounded
    _ = comp w δ₁ (comp w W (ε₂ m)) := by rw [hd₂ m, hWs]
    _ = comp w (compFamily w δ₁ W) (ε₂ m) :=
        (comp_compFamily hsc (fun k => hδ₁.1 k) hδ₁.2.1 (fun k => (hWi k).1) hW0 (hb₂ m)).symm
    _ = comp w (compFamily w W ε₁) (ε₂ m) := by rw [hfam]
    _ = comp w W (comp w ε₁ (ε₂ m)) :=
        comp_compFamily hsc (fun k => (hWi k).1) hW0 hb₁ hb₁0 (hb₂ m)
    _ = subst W (compFamily w ε₁ ε₂ m) := hWs _

variable [CharP P p]

/-- **Descent** (step Q6a of Lemma Q). Over a spherically complete field of characteristic `p`,
let `τ` and `V` be as in `Singularity.Polydisc.invariant_iff_of_orderP`, with the Artin-Schreier
family `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise. An automorphism `δ`
of the closed unit polydisc with an inverse automorphism `δ'` that commutes with `τ` descends
through `W`: there is an automorphism `ε` of the closed unit polydisc with `W ∘ δ = ε(W)`. -/
theorem exists_descend (hsc : IsSphericallyComplete w) {τ V : Fin j → MvPowerSeries (Fin j) P}
    (hτ : IsUnitPolydiscAutomorphism w τ) {a₀ : Fin j} {π : P} (hπ0 : π ≠ 0) (hπ1 : w π < 1)
    (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0)
    (hVa : comp w τ (V a₀) = V a₀ + C π) (hVb : ∀ b, b ≠ a₀ → comp w τ (V b) = V b)
    {δ δ' : Fin j → MvPowerSeries (Fin j) P} (hδ : IsUnitPolydiscAutomorphism w δ)
    (hδ' : IsUnitPolydiscAutomorphism w δ')
    (hδδ' : compFamily w δ δ' = (fun m => X m) ∧ compFamily w δ' δ = fun m => X m)
    (hc : compFamily w τ δ = compFamily w δ τ) :
    ∃ ε : Fin j → MvPowerSeries (Fin j) P, IsUnitPolydiscAutomorphism w ε ∧
      ∀ m, comp w δ (subst V (artinSchreierSubst p a₀ π m)) =
        subst (fun m => subst V (artinSchreierSubst p a₀ π m)) (ε m) := by
  classical
  set W : Fin j → MvPowerSeries (Fin j) P := fun m => subst V (artinSchreierSubst p a₀ π m)
    with hW
  obtain ⟨hWi, hWn⟩ := artinSchreierSubst_facts (p := p) (a₀ := a₀) hπ1 hV hV0
  have hW0 : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by
    rw [(hWi m).2, map_zero]
    exact zero_lt_one
  have hWs := comp_eq_subst (w := w) fun m => (hWi m).2
  have hWτ : ∀ m, comp w τ (W m) = W m :=
    comp_subst_artinSchreierSubst hsc hτ (fun m => hV.1 m) hV0 hVa hVb
  have hassoc : ∀ {α β : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w α →
      IsUnitPolydiscAutomorphism w β → ∀ {f}, IsUnitBounded w f →
        comp w (compFamily w α β) f = comp w α (comp w β f) := fun hα hβ _ hf =>
    comp_compFamily hsc (fun k => hα.1 k) hα.2.1 (fun k => hβ.1 k) hβ.2.1 hf
  have hb : ∀ {α : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w α →
      ∀ {f}, IsUnitBounded w f → IsUnitBounded w (comp w α f) := fun hα _ hf =>
    hf.comp fun k => hα.1 k
  have hWb : ∀ m, IsUnitBounded w (W m) := fun m => (hWi m).1.isUnitBounded
  -- an automorphism `α` with `τ`-invariant `W ∘ α` descends to an integral family `ᾱ`
  have hdesc : ∀ {α : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w α →
      (∀ m, comp w τ (comp w α (W m)) = comp w α (W m)) →
      ∃ ᾱ : Fin j → MvPowerSeries (Fin j) P, (∀ m, HasIntegralCoeffs w (ᾱ m)) ∧
        (∀ m, w (constantCoeff (ᾱ m)) < 1) ∧ ∀ m, comp w α (W m) = subst W (ᾱ m) := by
    intro α hα hinv
    have hαi : ∀ m, HasIntegralCoeffs w (comp w α (W m)) := fun m =>
      HasIntegralCoeffs.comp (fun k => hα.1 k) (hWi m).1
    choose g hg hfg hn using fun m => (invariant_iff_of_orderP hsc hτ hπ0 hπ1 hV hV0 hVa hVb
      (hαi m).isUnitBounded).1 (hinv m)
    refine ⟨g, fun m u => ?_, fun m => ?_, hfg⟩
    · have h1 : unitNorm w (comp w α (W m)) ≤ 1 :=
        unitNorm_le_of_forall zero_le_one fun t => by exact_mod_cast hαi m t
      exact_mod_cast ((hg m).coeff_le u).trans ((hn m).trans_le h1)
    · have hz : InOpenUnitPolydisc w fun k => constantCoeff (α k) := hα.2.1
      obtain ⟨r, hr1, hr⟩ := hz.exists_le
      have hg0 : constantCoeff (g m) = constantCoeff (comp w α (W m)) := by
        rw [hfg m, ← hWs, constantCoeff_comp hsc (fun k => (hWi k).1) hW0 (hg m)]
        simp only [(hWi _).2]
        exact ((hasValueAt_zero (w := w) (g m)).valueAt_eq).symm
      rw [hg0, constantCoeff_comp hsc (fun k => hα.1 k) hα.2.1 (hWb m)]
      exact ((hWi m).1.hasValueAt_valueAt hsc hz).valuation_le_of_constantCoeff_eq_zero (hWi m).1
        (hWi m).2 hr1.le hr |>.trans_lt hr1
  -- `δ` and `δ'` descend
  have hX := isUnitPolydiscAutomorphism_X (w := w) (j := j)
  have hδX : ∀ {f}, IsUnitBounded w f → comp w δ (comp w δ' f) = f := fun hf => by
    rw [← hassoc hδ hδ' hf, hδδ'.1, comp_X]
  have hδ'X : ∀ {f}, IsUnitBounded w f → comp w δ' (comp w δ f) = f := fun hf => by
    rw [← hassoc hδ' hδ hf, hδδ'.2, comp_X]
  have hτδ : ∀ {f}, IsUnitBounded w f → comp w τ (comp w δ f) = comp w δ (comp w τ f) :=
    fun hf => by rw [← hassoc hτ hδ hf, hc, hassoc hδ hτ hf]
  obtain ⟨ε, hi, h0, hd⟩ := hdesc hδ fun m => by rw [hτδ (hWb m), hWτ]
  obtain ⟨ε', hi', -, hd'⟩ := hdesc hδ' fun m => by
    have hg := hb hδ' (hWb m)
    rw [← hδ'X (hb hτ hg), ← hτδ hg, hδX (hWb m), hWτ]
  -- `ε' ∘ ε = X`
  have hcomp : compFamily w ε ε' = fun m => X m := funext fun m => by
    have h := comp_compFamily_artinSchreierSubst hsc hπ1 hV hV0 hδ hδ' hi h0
      (fun k => (hi' k).isUnitBounded) hd hd' m
    rw [hδδ'.1, comp_X] at h
    have h' : subst W (compFamily w ε ε' m) = subst W (X m : MvPowerSeries (Fin j) P) :=
      h.symm.trans (subst_X (hasSubst_of_constantCoeff_zero fun k => (hWi k).2) m).symm
    exact subst_artinSchreierSubst_injective (p := p) (a₀ := a₀) hπ1 hV hV0
      ((hi' m).isUnitBounded.comp hi) (hasIntegralCoeffs_X w m).isUnitBounded h'
  -- the linear part of `ε` has determinant of absolute value `1`
  have h1 : w (Matrix.of fun a b => coeff (Finsupp.single b 1) (compFamily w ε ε' a)).det = 1 := by
    rw [hcomp]
    exact hX.2.2
  have hprod : w ((Matrix.of fun a b => coeff (Finsupp.single b 1) (ε' a)).det *
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (ε a)).det) = 1 := by
    refine (Valuation.map_eq_of_sub_lt w ?_).trans h1
    rw [Valuation.map_sub_swap, h1]
    exact valuation_det_linear_compFamily_sub_lt hsc hi h0 hi'
  have hd1 := LineFlows.valuation_det_le_one w (A := Matrix.of fun a b =>
    coeff (Finsupp.single b 1) (ε a)) fun l k => hi l _
  have hd'1 := LineFlows.valuation_det_le_one w (A := Matrix.of fun a b =>
    coeff (Finsupp.single b 1) (ε' a)) fun l k => hi' l _
  refine ⟨ε, ⟨fun m u => hi m u, h0, le_antisymm hd1 ?_⟩, hd⟩
  rw [map_mul] at hprod
  calc (1 : ℝ≥0) = _ := hprod.symm
    _ ≤ 1 * _ := mul_le_mul hd'1 le_rfl zero_le zero_le
    _ = _ := one_mul _

end Polydisc

end Singularity
