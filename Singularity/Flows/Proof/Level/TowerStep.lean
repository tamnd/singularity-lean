/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.TowerDescent
import Singularity.Flows.Proof.Level.OrderPSeparate
import Singularity.Flows.Proof.Level.OrderPDescent

/-!
# One step of the towers of invariants of a finite group

This file is part of item F24 of the plan for Statement F (issue #1434). The quotient of the open unit polydisc by a finite set `G` of automorphisms of the closed unit polydisc is built one step at a time. A stage is a set `H ⊆ G` with an Artin-Schreier tower `W`: the bounded series fixed by `H` are the series in `W`, every member of `G` descends to the coordinates `W`, and over every big extension two points have the same value under `W` exactly when a member of `H` maps the first to the second. A step adds a member `c` of `G` that commutes with every member of `G` up to a member of `H`, through Artin-Schreier coordinates of the descent of `c`.

## Main definitions

* `Singularity.Polydisc.IsQuotientStage`: a stage of the quotient by `G`.

## Main results

* `Singularity.Polydisc.isQuotientStage_X`: the first stage, with `H = {X}` and `W = X`.
* `Singularity.Polydisc.IsQuotientStage.step`: a step from `H` to the set of the `h ∘ c^i`, `i < p`.

## Proof

The tower and invariant clauses are `IsArtinSchreierTower.step_subst` and `IsArtinSchreierTower.invariant_step`. For the descent clause, a member `δ` of `G` descends to `δ̄`. Since `c ∘ δ` and `h ∘ δ ∘ c` agree for some `h` fixing `W`, the descents `c̄` and `δ̄` commute, and `δ̄` is invertible with the descent of the inverse of `δ`. So `δ̄` descends through the Artin-Schreier coordinates of `c̄`.

For the fibre clause over a big extension, map every series to the extension. The value of `W(AS(V))` at a point `a` is the value of `AS(V)` at `W(a)`, so two points have the same values exactly when `W(a') = c̄^i(W(a))` for some `i < p`, by the separation of the orbits of `c̄`. Since `c̄^i(W(a)) = W(c^i(a))`, this holds exactly when `a' = h(c^i(a))` with `h ∈ H`, by the fibre clause of the stage.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

open Hull

section Map

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}
  (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x) {j : ℕ}

include hφ

/-- The value of the image of `f ∘ δ` at a point of the open unit polydisc of an isometric extension
is the value of the image of `f` at the image point of `δ`. -/
theorem valueAt_map_comp (hsc : IsSphericallyComplete w) (hsc' : IsSphericallyComplete w')
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f)
    {a : Fin j → Q} (ha : InOpenUnitPolydisc w' a) :
    valueAt w' a (MvPowerSeries.map φ (comp w δ f)) =
      valueAt w' (fun m => valueAt w' a (MvPowerSeries.map φ (δ m))) (MvPowerSeries.map φ f) := by
  rw [comp_map φ hφ hsc, valueAt_comp hsc' (fun m => (hδ m).map φ hφ) (fun m => by
    rw [constantCoeff_map, hφ]
    exact hδ0 m) (hf.map φ hφ) ha]

/-- The images of the iterates of `δ` are the iterates of the image of `δ`. -/
theorem iterate_compFamily_map (hsc : IsSphericallyComplete w) (δ : Fin j → MvPowerSeries (Fin j) P)
    (i : ℕ) : ((compFamily w' fun m => MvPowerSeries.map φ (δ m))^[i] fun m => X m) =
      fun m => MvPowerSeries.map φ (((compFamily w δ)^[i] fun m => X m) m) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      compFamily_map φ hφ hsc]

end Map

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {j p r : ℕ}

variable (k w p) in
/-- **A stage of the quotient by a set `G` of automorphisms.** The set `H` and the Artin-Schreier
tower `W` of height `r` form a stage:
* the bounded series fixed by every member of `H` are the series `g(W)` with `g` bounded, and then
  `g` has the sup norm of the series;
* every member `δ` of `G` descends to the coordinates `W`: `W ∘ δ = δ̄(W)` for an automorphism `δ̄`
  of the closed unit polydisc;
* over every big extension, two points of the open unit polydisc have the same value under `W`
  exactly when a member of `H` maps the first to the second. -/
structure IsQuotientStage (G H : Set (Fin j → MvPowerSeries (Fin j) P)) (r : ℕ)
    (W : Fin j → MvPowerSeries (Fin j) P) : Prop where
  tower : IsArtinSchreierTower w p r W
  invariant : ∀ f, IsUnitBounded w f → ((∀ δ ∈ H, comp w δ f = f) ↔
    ∃ g, IsUnitBounded w g ∧ f = subst W g ∧ unitNorm w g = unitNorm w f)
  descend : ∀ δ ∈ G, ∃ δ' : Fin j → MvPowerSeries (Fin j) P,
    IsUnitPolydiscAutomorphism w δ' ∧ ∀ m, comp w δ (W m) = subst W (δ' m)
  fibre : ∀ (E : BigIsometricExtension k w) (a a' : Fin j → E.Q), InOpenUnitPolydisc E.val a →
    InOpenUnitPolydisc E.val a' →
      ((∀ m, valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (W m)) =
          valueAt E.val a' (MvPowerSeries.map (E.i : P →+* E.Q) (W m))) ↔
        ∃ δ ∈ H, a' = fun m => valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (δ m)))

variable {G H : Set (Fin j → MvPowerSeries (Fin j) P)}

/-- **The first stage.** The identity family alone, with the tower `X` of height `0`, is a stage of
the quotient by a set of automorphisms of the closed unit polydisc. -/
theorem isQuotientStage_X (hG : ∀ δ ∈ G, IsUnitPolydiscAutomorphism w δ) :
    IsQuotientStage k w p G {fun m => X m} 0 fun m => X m where
  tower := .base _ (isUnitPolydiscAutomorphism_X w) fun m => constantCoeff_X m
  invariant f hf := by
    refine ⟨fun _ => ⟨f, hf, ?_, rfl⟩, fun _ δ hδ => ?_⟩
    · exact (congrFun (subst_self (R := P) (σ := Fin j)) f).symm
    · rw [Set.mem_singleton_iff.1 hδ]
      exact comp_X f
  descend δ hδ := ⟨δ, hG δ hδ, fun m => by
    rw [comp_X_apply]
    exact (congrFun (subst_self (R := P) (σ := Fin j)) (δ m)).symm⟩
  fibre E a a' _ _ := by
    simp only [map_X, valueAt_X, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h => (funext h).symm, fun h m => by rw [h]⟩

/-- The identity family alone is a stage of the quotient by itself. -/
example : IsQuotientStage k w p {fun m : Fin j => (X m : MvPowerSeries (Fin j) P)}
    {fun m => X m} 0 fun m => X m :=
  isQuotientStage_X fun _ hδ => (Set.mem_singleton_iff.1 hδ).symm ▸ isUnitPolydiscAutomorphism_X w

variable [Fact p.Prime] {W : Fin j → MvPowerSeries (Fin j) P}

/-- The members of `H` fix the coordinates `W` of a stage. -/
theorem IsQuotientStage.comp_eq (hW : IsQuotientStage k w p G H r W)
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : δ ∈ H) (m : Fin j) : comp w δ (W m) = W m := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hs : HasSubst W := hasSubst_of_constantCoeff_zero (hW.tower.constantCoeff_eq_zero hp)
  have hX : IsUnitBounded w (X m : MvPowerSeries (Fin j) P) :=
    (hasIntegralCoeffs_X (w := w) m).isUnitBounded
  refine (hW.invariant (W m) (hW.tower.hasIntegralCoeffs hp m).isUnitBounded).2
    ⟨X m, hX, (subst_X hs m).symm, ?_⟩ δ hδ
  rw [← hW.tower.unitNorm_subst hX, subst_X hs m]

variable [CharP P p]

/-- **A step of the quotient** (item F24). Let `(H, W)` be a stage of the quotient by `G`, where
the members of `G` are invertible in `G`, and let `c ∈ G` commute with every member of `G` up to a
member of `H`. Let `c̄` be the descent of `c` and `V` coordinates with `c̄* V a₀ = V a₀ + π` and
`c̄* V b = V b` for `b ≠ a₀`. Then the set `H'` of the `h ∘ c^i` with `i < p` and `h ∈ H`, with the
tower `W(AS(V))` of height `r + 1`, is a stage of the quotient by `G`. -/
theorem IsQuotientStage.step (hP : IsLargeValuedField k w) (hW : IsQuotientStage k w p G H r W)
    (hG : ∀ δ ∈ G, IsUnitPolydiscAutomorphism w δ)
    (hGinv : ∀ δ ∈ G, ∃ δ' ∈ G,
      compFamily w δ δ' = (fun m => X m) ∧ compFamily w δ' δ = fun m => X m)
    (hHG : H ⊆ G) (hXH : (fun m => X m) ∈ H) {c cb V : Fin j → MvPowerSeries (Fin j) P}
    (hc : c ∈ G) (hcb : IsUnitPolydiscAutomorphism w cb)
    (hdc : ∀ m, comp w c (W m) = subst W (cb m))
    (hcent : ∀ δ ∈ G, ∃ h ∈ H, compFamily w c δ = compFamily w (compFamily w δ c) h)
    {a₀ : Fin j} {π : P} (hπ0 : π ≠ 0) (hπ1 : w π < 1) (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) (hVa : comp w cb (V a₀) = V a₀ + C π)
    (hVb : ∀ b, b ≠ a₀ → comp w cb (V b) = V b) {H' : Set (Fin j → MvPowerSeries (Fin j) P)}
    (hH' : ∀ δ, δ ∈ H' ↔
      ∃ i < p, ∃ h ∈ H, δ = compFamily w ((compFamily w c)^[i] fun m => X m) h) :
    IsQuotientStage k w p G H' (r + 1)
      fun m => subst W (subst V (artinSchreierSubst p a₀ π m)) := by
  have hsc := hP.isSphericallyComplete
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hWi : ∀ m, HasIntegralCoeffs w (W m) := hW.tower.hasIntegralCoeffs hp
  have hW0 : ∀ m, constantCoeff (W m) = 0 := hW.tower.constantCoeff_eq_zero hp
  have hW0' : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by simp [hW0 m]
  have hWs : HasSubst W := hasSubst_of_constantCoeff_zero hW0
  set Wt : Fin j → MvPowerSeries (Fin j) P := fun m => subst V (artinSchreierSubst p a₀ π m)
  obtain ⟨hWt, -⟩ := artinSchreierSubst_facts (p := p) (a₀ := a₀) hπ1 hV hV0
  have hWts : HasSubst Wt := hasSubst_of_constantCoeff_zero fun m => (hWt m).2
  have hb : ∀ {δ : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w δ → ∀ m,
      IsUnitBounded w (δ m) := fun hδ m => HasIntegralCoeffs.isUnitBounded (hδ.1 m)
  -- descents of composites are composites of descents, and determine them
  have hdesc : ∀ {δ₁ δ₂ ε₁ ε₂ : Fin j → MvPowerSeries (Fin j) P},
      IsUnitPolydiscAutomorphism w δ₁ → IsUnitPolydiscAutomorphism w δ₂ →
      IsUnitPolydiscAutomorphism w ε₁ → IsUnitPolydiscAutomorphism w ε₂ →
      (∀ m, comp w δ₁ (W m) = subst W (ε₁ m)) → (∀ m, comp w δ₂ (W m) = subst W (ε₂ m)) →
      ∀ {ε : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w ε →
        (∀ m, comp w (compFamily w δ₁ δ₂) (W m) = subst W (ε m)) → compFamily w ε₁ ε₂ = ε :=
    fun h₁ h₂ e₁ e₂ d₁ d₂ _ he d => funext fun m => hW.tower.subst_injective
      (hb (e₁.compFamily hsc e₂) m) (hb he m)
      ((hW.tower.descend_compFamily hsc h₁ h₂ e₁ e₂ d₁ d₂ m).symm.trans (d m))
  refine ⟨hW.tower.step_subst hsc hV hV0 a₀ hπ0 hπ1, fun f hf =>
    IsArtinSchreierTower.invariant_step hsc hW.tower hW.invariant (fun h hh => hG h (hHG hh)) hXH
      (hG c hc) hcb hdc hπ0 hπ1 hV hV0 hVa hVb hH' hf, fun δ hδ => ?_, fun E a a' ha ha' => ?_⟩
  · -- the descent clause
    obtain ⟨δb, hδb, hdδ⟩ := hW.descend δ hδ
    obtain ⟨δi, hδi, hδδi, hδiδ⟩ := hGinv δ hδ
    obtain ⟨δib, hδib, hdδi⟩ := hW.descend δi hδi
    obtain ⟨h, hh, hch⟩ := hcent δ hδ
    have hdX : ∀ m, comp w (fun m => X m) (W m) = subst W (X m : MvPowerSeries (Fin j) P) :=
      fun m => by rw [comp_X, subst_X hWs]
    have hcomm : compFamily w cb δb = compFamily w δb cb := by
      refine hdesc (hG c hc) (hG δ hδ) hcb hδb hdc hdδ (hδb.compFamily hsc hcb) fun m => ?_
      have hδc := (hG δ hδ).compFamily hsc (hG c hc)
      rw [hch, IsUnitPolydiscAutomorphism.comp_compFamily hsc hδc (hG h (hHG hh))
        (hWi m).isUnitBounded, hW.comp_eq hh m]
      exact hW.tower.descend_compFamily hsc (hG δ hδ) (hG c hc) hδb hcb hdδ hdc m
    obtain ⟨ε, hε, hdε⟩ := exists_descend hsc hcb hπ0 hπ1 hV hV0 hVa hVb hδb hδib
      ⟨hdesc (hG δ hδ) (hG δi hδi) hδb hδib hdδ hdδi (isUnitPolydiscAutomorphism_X w)
        (hδδi ▸ hdX), hdesc (hG δi hδi) (hG δ hδ) hδib hδb hdδi hdδ
        (isUnitPolydiscAutomorphism_X w) (hδiδ ▸ hdX)⟩ hcomm
    refine ⟨ε, hε, fun m => ?_⟩
    rw [hW.tower.comp_subst_of_descend hsc (hG δ hδ) hδb hdδ (hWt m).1.isUnitBounded, hdε m,
      subst_comp_subst_apply hWts hWs]
  · -- the fibre clause over a big extension
    set φ : P →+* E.Q := (E.i : P →+* E.Q)
    have hφ : ∀ x, E.val (φ x) = w x := E.val_i
    have hscE := E.isLarge.isSphericallyComplete
    have : CharP E.Q p := charP_of_injective_ringHom φ.injective p
    have hφπ : E.val (φ π) < 1 := by rwa [hφ]
    -- the image of `W` at a point, and the image points of members of `G`
    have hWa : ∀ {x : Fin j → E.Q}, InOpenUnitPolydisc E.val x →
        InOpenUnitPolydisc E.val fun m => valueAt E.val x (MvPowerSeries.map φ (W m)) :=
      fun hx => inOpenUnitPolydisc_valueAt hscE (fun m => (hWi m).map φ hφ)
        (fun m => by simp [hW0 m]) hx
    have hδa : ∀ {δ : Fin j → MvPowerSeries (Fin j) P}, IsUnitPolydiscAutomorphism w δ →
        ∀ {x : Fin j → E.Q}, InOpenUnitPolydisc E.val x →
          InOpenUnitPolydisc E.val fun m => valueAt E.val x (MvPowerSeries.map φ (δ m)) :=
      fun hδ _ hx => inOpenUnitPolydisc_valueAt hscE (hδ.map φ hφ).1 (hδ.map φ hφ).2.1 hx
    -- a descent `W ∘ δ = δ̄(W)` holds at the image points
    have hpt : ∀ {δ ε : Fin j → MvPowerSeries (Fin j) P},
        IsUnitPolydiscAutomorphism w δ → IsUnitPolydiscAutomorphism w ε →
        (∀ m, comp w δ (W m) = subst W (ε m)) → ∀ {x : Fin j → E.Q}, InOpenUnitPolydisc E.val x →
          ∀ m, valueAt E.val (fun i => valueAt E.val x (MvPowerSeries.map φ (δ i)))
              (MvPowerSeries.map φ (W m)) =
            valueAt E.val (fun i => valueAt E.val x (MvPowerSeries.map φ (W i)))
              (MvPowerSeries.map φ (ε m)) := fun hδ hε hd x hx m => by
      rw [← valueAt_map_comp φ hφ hsc hscE hδ.1 hδ.2.1 (hWi m).isUnitBounded hx, hd m,
        ← comp_eq_subst hW0, valueAt_map_comp φ hφ hsc hscE hWi hW0' (hb hε m) hx]
    -- the separation of the orbits of the image of `c̄`
    have hVq := hV.map φ hφ
    have hVq0 : ∀ m, constantCoeff (MvPowerSeries.map φ (V m)) = 0 := fun m => by
      rw [constantCoeff_map, hV0, map_zero]
    have hsep := fun {x x'} hx hx' => valueAt_artinSchreierSubst_eq_iff (p := p) hscE
      (hcb.map φ hφ) (a₀ := a₀) ((map_ne_zero φ).2 hπ0) hφπ hVq hVq0
      (by rw [← comp_map φ hφ hsc, hVa, map_add, map_C]) (fun b hb' => by
        rw [← comp_map φ hφ hsc, hVb b hb']) (a := x) (a' := x') hx hx'
    -- values of the new tower are values of the Artin-Schreier family at the image of `W`
    have hval : ∀ {x : Fin j → E.Q}, InOpenUnitPolydisc E.val x → ∀ m,
        valueAt E.val x (MvPowerSeries.map φ (subst W (subst V (artinSchreierSubst p a₀ π m)))) =
          valueAt E.val (fun i => valueAt E.val x (MvPowerSeries.map φ (W i)))
            (subst (fun i => MvPowerSeries.map φ (V i)) (artinSchreierSubst p a₀ (φ π) m)) :=
      fun hx m => by
      rw [← comp_eq_subst hW0, valueAt_map_comp φ hφ hsc hscE hWi hW0' (hWt m).1.isUnitBounded hx,
        map_subst (hasSubst_of_constantCoeff_zero hV0)]
      congr 2
      unfold artinSchreierSubst
      split_ifs <;> simp
    simp only [hval ha, hval ha']
    rw [hsep (hWa ha) (hWa ha')]
    simp only [iterate_compFamily_map φ hφ hsc]
    have hci := fun i => comp_iterate hsc (hG c hc) i
    have hcbi := fun i => comp_iterate hsc hcb i
    have hdi := fun i => hW.tower.descend_iterate hsc (hG c hc) hcb hdc i
    simp only [← hpt (hci _).1 (hcbi _).1 (hdi _) ha]
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨h, hh, rfl⟩ := (hW.fibre E _ a' (hδa (hci i).1 ha) ha').1 fun m =>
        (congrFun he m).symm
      refine ⟨_, (hH' _).2 ⟨i, hi, h, hh, rfl⟩, funext fun m => ?_⟩
      exact (valueAt_map_comp φ hφ hsc hscE (hci i).1.1 (hci i).1.2.1
        (hb (hG h (hHG hh)) m) ha).symm
    · rintro ⟨δ, hδ, rfl⟩
      obtain ⟨i, hi, h, hh, rfl⟩ := (hH' δ).1 hδ
      refine ⟨i, hi, funext fun m => ?_⟩
      have e : (fun m => valueAt E.val a (MvPowerSeries.map φ
          (compFamily w ((compFamily w c)^[i] fun m => X m) h m))) =
          fun m => valueAt E.val (fun l => valueAt E.val a (MvPowerSeries.map φ
            (((compFamily w c)^[i] fun m => X m) l))) (MvPowerSeries.map φ (h m)) :=
        funext fun m => valueAt_map_comp φ hφ hsc hscE (hci i).1.1 (hci i).1.2.1
          (hb (hG h (hHG hh)) m) ha
      rw [e]
      exact ((hW.fibre E _ _ (hδa (hci i).1 ha) (hδa (hG h (hHG hh)) (hδa (hci i).1 ha))).2
        ⟨h, hh, rfl⟩ m).symm

end Polydisc

end Singularity
