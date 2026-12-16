/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ValuedField
import Singularity.Frames.DirectionData
import Singularity.Frames.Hartogs.Defs

/-!
# The direction conclusion

This file holds the definitions of the second half of step (G0) of item PC.7 of the plan for Statement P (issue #1432): the direction conclusion, clauses (D1) to (D5), that items PC.7f and PC.7g produce from direction data and item PC.7e reads.

## Main definitions

* `Singularity.PreservesRing β A` and `Singularity.MovesVisiblyIn β z B`: the shapes of (D4) and (D5) for one rescaled translation.
* `Singularity.HasDirectionChart`: (D2) to (D5) and the radius monomials at one centre.
* `Singularity.LinkFrame.CubeFrame.scaledFlowsOff C' N g`: the flows of the chain of `C'` other than the translations of the variables in `N`, each rescaled by `g` to the power of its level, the flows that (D3) reads.
* `Singularity.LinkFrame.CubeFrame.DirectionConclusion D` and `IsDirectionConclusion D`: radii `c`, the map `ℓ`, the visible set `F`, (D1), and (D2) to (D5) with the radius monomials at the centre of every Gauss extension `C'.gaussExtOf w ρ'` of `η₁` along new variables `ν` with radii `c`.

## The choices

Flows and translations are ring maps `K → K[[X]]`, the convention of `LinkFrame.flow`, since the function field of a frame carries no `k`-algebra instance. (D4) and (D5) are stated for one rescaled translation at a time, in the shapes of `Hartogs.PreservesSubring` and `CriterionB.MovesVisibly` with one variable, read in `K`, so that the outputs of step (G19) give them after reading the restricted series in `K`. The visibility set is the set of boundary sections of `ϖ ∏ v` in the chart ring. The multivariable map `ψ` of Criterion B (item PC.7c) is built from these by item PC.7e and is not stored here.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory
open Singularity.Charts.ValuedField (IsUnitIn)

universe u

namespace Singularity

section Ring

variable {K : Type*} [Field K]

/-- The shape of (D4): `β` preserves `A`, every coefficient of `β f`, `f ∈ A`, lies in `A`. It is `Hartogs.PreservesSubring` with one variable, for a ring map. -/
def PreservesRing (β : K →+* PowerSeries K) (A : Subring K) : Prop :=
  ∀ f ∈ A, ∀ e, PowerSeries.coeff e (β f) ∈ A

/-- The shape of (D5): `β` moves `z` visibly relative to the boundary factors in `B`, the condition `CriterionB.MovesVisibly` with one variable read in `K`: some coefficient `e ≥ 1` of `β` sends an element of `z` to a unit of `z` (`IsUnitIn` of `Charts.ValuedField`), or sends a boundary factor `m ∈ z ∩ B` to a unit multiple of `m`. -/
def MovesVisiblyIn (β : K →+* PowerSeries K) (z : Subring K) (B : Set K) : Prop :=
  ∃ e : ℕ, e ≠ 0 ∧ ((∃ f ∈ z, IsUnitIn (z : Set K) (PowerSeries.coeff e (β f))) ∨
    ∃ m ∈ z, m ∈ B ∧ ∃ c, IsUnitIn (z : Set K) c ∧ PowerSeries.coeff e (β m) = c * m)

/-- (D2) to (D5) and the radius monomials at the centre `R0`, for the boundary section `p = ϖ ∏ v`, the flows `P` with the semi-invariants `hom`, the rescaled translations `β`, the visible set `F` and the rescaling factors `v`.
* (D2): a chart `z` whose ring is a local ring of the normalized blowup of `R0` along `(F0)`, with `√(p z) = (∏ x) z` for the monomial coordinates `x` of `z`.
* (D3): every flow of `P` preserves `z` and the ideal `(F0)` of `R0`, and the generators `F0` are semi-invariant.
* (D4): every `β l` preserves `z`.
* (D5): every `β l`, `l ∈ F`, moves `z` visibly relative to the boundary sections of `p`.
* The radius monomial: `v_l x^{a₂} = c x^{a₁}` with `c` a unit of `z`. -/
def HasDirectionChart (R0 : LocalSubring K) (p : K) (P : Set (K →+* PowerSeries K))
    (hom : K → Prop) {ι : Type*} (β : ι → (K →+* PowerSeries K)) (F : Set ι) (v : ι → K) :
    Prop :=
  ∃ (F0 : Finset R0.toSubring) (j : R0.toSubring) (z : RingChart K),
    IsLocalRingOfNormalizedBlowup R0 F0 j z.ring ∧
    (∀ f ∈ z.ring.toSubring, (∃ n : ℕ, ∃ g ∈ z.ring.toSubring, f ^ n = g * p) ↔
      ∃ g ∈ z.ring.toSubring, f = g * z.mono 1) ∧
    (∀ f ∈ F0, hom f) ∧
    (∀ θ ∈ P, PreservesRing θ z.ring.toSubring ∧
      ∀ f ∈ Ideal.span (F0 : Set R0.toSubring), ∀ e,
        ∃ g ∈ Ideal.span (F0 : Set R0.toSubring), (g : K) = PowerSeries.coeff e (θ f)) ∧
    (∀ l, PreservesRing (β l) z.ring.toSubring) ∧
    (∀ l ∈ F, MovesVisiblyIn (β l) z.ring.toSubring
      {m | Hartogs.IsBoundarySection z.ring.toSubring p m}) ∧
    ∀ l, ∃ (a₁ a₂ : Fin z.d → ℕ) (c : z.ring.toSubring), IsUnit c ∧
      v l * z.mono a₂ = c * z.mono a₁

end Ring

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The coordinate `t_v` of the cube frame `C` as a rational function. -/
noncomputable def coordFn (C : A.CubeFrame S) (v : S) : C.frame.X.functionField :=
  C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)

/-- The flows of the chain of `C'` other than the translations of the variables in `N`. -/
def flowsOff (C' : A.CubeFrame S) (N : Set Patching.Var) :
    Set (C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField) :=
  {θ | ∃ i, θ = C'.frame.flow i ∧ ∀ v : S, (v : Patching.Var) ∈ N →
    i ≠ Fin.cast C'.chainLength_eq.symm (Fin.natAdd A.chainLength (C'.order v))}

/-- The flows of the chain of `C'` other than the translations of the variables in `N`, each rescaled by `g ^ N_i` for the level `N_i` of `θ_i` (`LinkFrame.level`): the maps `f ↦ Σ_m g^(N_i m) θ_{i,m}(f) T^m`. For a generator `g` of the boundary this is the scaling of `IsScaledIntegral`, under which a flow of level `N_i` keeps the local rings of the normalized blowups along stable ideals (`IsIntegralFlow.flow_lift`); the flows themselves need not keep them. -/
def scaledFlowsOff (C' : A.CubeFrame S) (N : Set Patching.Var) (g : C'.frame.X.functionField) :
    Set (C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField) :=
  {θ | ∃ i, θ = (PowerSeries.rescale (g ^ C'.frame.level i)).comp (C'.frame.flow i) ∧
    ∀ v : S, (v : Patching.Var) ∈ N →
      i ≠ Fin.cast C'.chainLength_eq.symm (Fin.natAdd A.chainLength (C'.order v))}

variable {C : A.CubeFrame S} {w : A.Link} {ρ : Patching.Var → ℝ}
  {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0}

/-- The direction conclusion for the data `D`: radii `c` in `(0, 1)`, a map `ℓ` from the directions to the new variables, and the visible set `F`, with (D1), and with (D2) to (D5) and the radius monomials at the centre of every Gauss extension `C'.gaussExtOf w ρ'` of `η₁` along new variables `ν` with radii `c`, for the rescaled translations `α'_{γ,l}(t_{ν(ℓ(γ,l))} X)`, where `α'` extends `α` and fixes the new variables, and for the flows of the chain of `C'` other than the new translations, each rescaled by a generator `g` of the boundary at the centre to the power of its level (`scaledFlowsOff`). -/
structure DirectionConclusion (D : C.DirectionData w ρ hρ) where
  /-- The number of new variables. -/
  s : ℕ
  /-- The radii. -/
  c : Fin s → ℝ
  c_pos : ∀ i, 0 < c i
  c_lt_one : ∀ i, c i < 1
  /-- The new variable of each direction. -/
  ℓ : (Σ γ, D.Dir γ) → Fin s
  /-- The visible directions. -/
  F : Set (Σ γ, D.Dir γ)
  D1 : ∀ γ, ∃ l, D.genuine γ l ∧ ⟨γ, l⟩ ∈ F ∧ D.D * c (ℓ ⟨γ, l⟩) ≤ 1 ∧
    ∀ l' ∉ F, D.D ^ 2 * c (ℓ ⟨γ, l⟩) ≤ c (ℓ l')
  chart : ∀ {S' : Finset Patching.Var} (C' : A.CubeFrame S') (q : C'.frame.X ⟶ C.frame.X)
    (_ : C'.Restricts C q) (κ : C.frame.X.functionField →+* C'.frame.X.functionField)
    (_ : ∀ x, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q x)) C.frame.X.functionField) =
      (algebraMap (C'.frame.X.presheaf.stalk x) C'.frame.X.functionField).comp (q.stalkMap x).hom)
    (ν : Fin s → S') (_ : Function.Injective ν) (_ : ∀ i, (ν i : Patching.Var) ∉ S)
    (_ : ∀ v : S', (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) (ρ' : Patching.Var → ℝ)
    (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0) (_ : ∀ v ∈ S, ρ' v = ρ v)
    (_ : ∀ i, ρ' (ν i) = Real.log (c i))
    (α' : (Σ γ, D.Dir γ) → (C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField))
    (_ : ∀ l g, α' l (κ g) = PowerSeries.map κ (D.α l.1 l.2 g))
    (_ : ∀ l i, α' l (C'.coordFn (ν i)) = PowerSeries.C (C'.coordFn (ν i))),
    ∃ g : C'.frame.X.presheaf.stalk (C'.gaussExtOf w ρ' hρ').centre,
      stalkIdeal C'.frame.boundary (C'.gaussExtOf w ρ' hρ').centre = Ideal.span {g} ∧
      HasDirectionChart (stalkRing (C'.gaussExtOf w ρ' hρ').centre)
        (κ (algebraMap _ _ D.ϖ) * ∏ i, C'.coordFn (ν i))
        (C'.scaledFlowsOff (Set.range fun i => (ν i : Patching.Var)) (algebraMap _ _ g))
        (fun f => ∃ ℓ, f ∈ C'.frame.weight ℓ)
        (fun l => (PowerSeries.rescale (C'.coordFn (ν (ℓ l)))).comp (α' l)) F
        (fun l => C'.coordFn (ν (ℓ l)))

/-- The direction conclusion holds for the data `D`. -/
def IsDirectionConclusion (D : C.DirectionData w ρ hρ) : Prop :=
  Nonempty (DirectionConclusion D)

end LinkFrame.CubeFrame

end Singularity
