/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.FrameSetting
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor

/-!
# Deck groups of a frame setting and their exhaustions

This file is a part of the frame setting adapter of item F31 of the plan for Statement F (issue
#1434). When the deck transformations of a level are infinite, they act on the ring `A` of the
frame setting (`Singularity.Arc.FrameSetting`) of the level. The flow of item F31 is built from an
exhaustion of this action by finite normal subgroups whose elements lift, compatibly with every
isometry fixing `η(K)`, to contracting automorphisms of the ring of bounded series in the Taylor
variables.

* Deck groups. A frame deck group is a subgroup `Γ` of the ring automorphisms of `A` whose elements
  keep absolute values, fix `η(K)`, map `K'` into itself and move it by a factor less than `1`, and
  such that every `γ ≠ 1` reaches `1` up to less than `1` by a bounded combination of the
  differences `γ(b) - b`.
* Contracting lifts. A ring automorphism `Δ` of the series bounded on the closed unit polydisc in
  the `n` Taylor variables lifts `γ` contractingly when it keeps the sup norm, carries
  `taylor(y)` to `taylor(γ(y))`, and carries each `base^*(f)` to some `base^*(f')` with
  `|f' - f| ≤ c |f|` for one `c < 1`.
* Exhaustions. A deck exhaustion is an infinite frame deck group with an increasing chain of finite
  normal subgroups covering it, such that every isometry fixing `η(K)` has an induced pair
  `(τ, σ)` along which each element of each subgroup of the chain is intertwined, through
  contracting lifts, with an element of the same subgroup.

The ring automorphism `Δ` lives on the bounded series and not on all series: the twist
`f ↦ τ^*(g(f))` of an induced pair keeps the bounded series
(`Singularity.Polydisc.unitNorm_subst_map_of_isUnitPolydiscAutomorphism`), so the intertwining
equation of an exhaustion makes sense for every bounded series.

## Main definitions

* `Singularity.Arc.FrameSetting.IsFrameDeckGroup`: a frame deck group.
* `Singularity.Arc.FrameSetting.IsContractingLift`: a contracting lift of a ring automorphism of
  the ring of the frame.
* `Singularity.Arc.FrameSetting.DeckExhaustion`: a deck exhaustion of a frame setting.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Arc

open Polydisc Hull Model

namespace FrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (U : FrameSetting k p v)

/-- The subgroup `Γ` of ring automorphisms of the ring `A` of a frame setting is a frame deck
group: its elements keep absolute values and fix `η(K)`; each of them maps `K'` into itself and
moves every `y ∈ K'` by at most `c |y|` for some `c < 1`; and for each `γ ≠ 1` there are `a_i, b_i`
in the unit ball of `A` with `|∑_i a_i (γ(b_i) - b_i) - 1| < 1`. -/
structure IsFrameDeckGroup (Γ : Subgroup (U.A ≃+* U.A)) : Prop where
  valuation_apply : ∀ γ ∈ Γ, ∀ y, U.w (γ y : U.P) = U.w y
  apply_η : ∀ γ ∈ Γ, ∀ g, γ ⟨U.η g, U.mem_A g⟩ = ⟨U.η g, U.mem_A g⟩
  contract_K' : ∀ γ ∈ Γ, ∃ c : ℝ≥0, c < 1 ∧ ∀ y : U.A, (y : U.P) ∈ U.K' →
    (γ y : U.P) ∈ U.K' ∧ U.w ((γ y : U.P) - y) ≤ c * U.w y
  exists_near_one : ∀ γ ∈ Γ, γ ≠ 1 → ∃ (s : ℕ) (a b : Fin s → U.A),
    (∀ i, U.w (a i) ≤ 1 ∧ U.w (b i) ≤ 1) ∧
      U.w (∑ i, (a i : U.P) * ((γ (b i) : U.P) - b i) - 1) < 1

/-- The ring automorphism `Δ` of the series bounded on the closed unit polydisc in the Taylor
variables is a contracting lift of the ring automorphism `γ` of `A`: it keeps the sup norm, it
carries `taylor(y)` to `taylor(γ(y))`, and there is `c < 1` such that for every bounded series `f`
in the base variables it carries `base^*(f)` to `base^*(f')` for some bounded `f'` with
`|f' - f| ≤ c |f|`. -/
def IsContractingLift (γ : U.A ≃+* U.A)
    (Δ : unitBoundedSubring (Fin U.n) U.w ≃+* unitBoundedSubring (Fin U.n) U.w) : Prop :=
  (∀ F, unitNorm U.w (Δ F : MvPowerSeries (Fin U.n) U.P) =
      unitNorm U.w (F : MvPowerSeries (Fin U.n) U.P)) ∧
    (∀ (y : U.A) (F : unitBoundedSubring (Fin U.n) U.w), (F : MvPowerSeries (Fin U.n) U.P) =
      U.taylor y → (Δ F : MvPowerSeries (Fin U.n) U.P) = U.taylor (γ y)) ∧
    ∃ c : ℝ≥0, c < 1 ∧ ∀ f : MvPowerSeries (Fin U.j) U.P, IsUnitBounded U.w f →
      ∀ F : unitBoundedSubring (Fin U.n) U.w, (F : MvPowerSeries (Fin U.n) U.P) = subst U.base f →
        ∃ f' : MvPowerSeries (Fin U.j) U.P, IsUnitBounded U.w f' ∧
          (Δ F : MvPowerSeries (Fin U.n) U.P) = subst U.base f' ∧
            unitNorm U.w (f' - f) ≤ c * unitNorm U.w f

/-- The isometry `g` acting through `τ` intertwines the subgroup `E` by contracting lifts: for each
`γ ∈ E` there are `γ' ∈ E` and contracting lifts `Δ` of `γ` and `Δ'` of `γ'` with
`Δ(τ^*(g(f))) = τ^*(g(Δ'(f)))` for every bounded series `f`. -/
def IntertwinesByLifts (E : Subgroup (U.A ≃+* U.A)) (g : U.P ≃ₐ[k] U.P)
    (τ : Fin U.n → MvPowerSeries (Fin U.n) U.P) : Prop :=
  ∀ γ ∈ E, ∃ γ' ∈ E, ∃ Δ Δ' : unitBoundedSubring (Fin U.n) U.w ≃+* unitBoundedSubring (Fin U.n) U.w,
    U.IsContractingLift γ Δ ∧ U.IsContractingLift γ' Δ' ∧
      ∀ f F F' : unitBoundedSubring (Fin U.n) U.w,
        (F : MvPowerSeries (Fin U.n) U.P) =
          subst τ (MvPowerSeries.map (g : U.P →+* U.P) (f : MvPowerSeries (Fin U.n) U.P)) →
        (F' : MvPowerSeries (Fin U.n) U.P) =
          subst τ (MvPowerSeries.map (g : U.P →+* U.P) (Δ' f : MvPowerSeries (Fin U.n) U.P)) →
        Δ F = F'

/-- A deck exhaustion of a frame setting: an infinite frame deck group `Γ` with an increasing
chain of finite subgroups `E m`, normal in `Γ` and covering it, such that every isometry fixing
`η(K)` has an induced pair `(τ, σ)` along which every `E m` is intertwined by contracting lifts. -/
structure DeckExhaustion where
  /-- The deck group. -/
  Γ : Subgroup (U.A ≃+* U.A)
  /-- The exhausting chain. -/
  E : ℕ → Subgroup (U.A ≃+* U.A)
  isFrameDeckGroup : U.IsFrameDeckGroup Γ
  infinite : (Γ : Set (U.A ≃+* U.A)).Infinite
  finite : ∀ m, (E m : Set (U.A ≃+* U.A)).Finite
  monotone : Monotone E
  le : ∀ m, E m ≤ Γ
  exists_mem : ∀ γ ∈ Γ, ∃ m, γ ∈ E m
  conj_mem : ∀ m, ∀ γ ∈ Γ, ∀ δ ∈ E m, γ * δ * γ⁻¹ ∈ E m
  act : U.ActsSatisfying fun g τ _ => ∀ m, U.IntertwinesByLifts (E m) g τ

end FrameSetting

end Arc

end Singularity
