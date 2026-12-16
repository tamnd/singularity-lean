/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.DirectionConclusion

/-!
# The direction conclusion by one push

This file holds the assembly of step (G20) of item PC.7 of the plan for Statement P (issue #1432): the direction conclusion at a Gauss point in case (b), where the ball of the chart `C♯` fixes the point on no polydisc, by one push along that ball at the radius `m = W/2`.

## Main definitions and results

* `Singularity.pushWindow h D` and `Singularity.pushCap h D m`: the window `W = min(h⁵/(4D²), h²/(4D³))` and the cap `4D² m/h²` of one push.
* `Singularity.pushWindow_spec`: for `m = W/2`, `0 < m < h²`, `0 < cap < h³`, `D cap ≤ 1` and `2m/h² < cap`.
* `Singularity.LinkFrame.CubeFrame.DirectionData.RadiiClauses`: the clauses on radii `c`, a map `ℓ` and a visible set `F` that the assembly reads, with (D1).
* `Singularity.LinkFrame.CubeFrame.DirectionData.HasConclusionCharts`: the chart clause of the direction conclusion for given `c`, `ℓ` and `F`.
* `Singularity.LinkFrame.CubeFrame.DirectionData.PushRadiiStep` and `PushDescentStep`: the radii at the pushed point and the descent of the charts, as named hypotheses, with a hand-off `V` between them.
* `Singularity.LinkFrame.CubeFrame.DirectionData.isDirectionConclusion_of_push`: the two steps give the direction conclusion.

## The choices

The steps before the assembly (the datum, the witness and Statement `C♭`-tight at the pushed point, and the descent along the push) are named hypotheses. Case (b) and Statement `C♭`-tight are hypotheses of those steps and not of the assembly. The hand-off `V` from the radii to the descent (the visibility of the translations in `F` at the pushed point) is a parameter, so its shape is not fixed here. The step `PushDescentStep` is false for a hand-off that is too weak, so it is only ever a hypothesis for a given `V`. The point enters only through `0 < h ≤ 1`, the value of the denominator at `η₁`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The window `W = min(h⁵/(4D²), h²/(4D³))` of one push (step 8.2.3 of item PC.7). -/
noncomputable def pushWindow (h D : ℝ) : ℝ :=
  min (h ^ 5 / (4 * D ^ 2)) (h ^ 2 / (4 * D ^ 3))

/-- The cap `4D² m/h²` of a push at radius `m`. -/
noncomputable def pushCap (h D m : ℝ) : ℝ :=
  4 * D ^ 2 * m / h ^ 2

/-- The constants of one push at `m = W/2`: `0 < m < h²`, `0 < cap < h³`, `D cap ≤ 1`, and the radius `2m/h²` is below the cap. -/
theorem pushWindow_spec {h D : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hD : 1 ≤ D) :
    0 < pushWindow h D / 2 ∧ pushWindow h D / 2 < h ^ 2 ∧
      0 < pushCap h D (pushWindow h D / 2) ∧ pushCap h D (pushWindow h D / 2) < h ^ 3 ∧
      D * pushCap h D (pushWindow h D / 2) ≤ 1 ∧
      2 * (pushWindow h D / 2) / h ^ 2 < pushCap h D (pushWindow h D / 2) := by
  have hD0 : 0 < D := one_pos.trans_le hD
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hW0 : 0 < pushWindow h D := lt_min (by positivity) (by positivity)
  have hW1 : pushWindow h D ≤ h ^ 5 / (4 * D ^ 2) := min_le_left _ _
  have hW2 : pushWindow h D ≤ h ^ 2 / (4 * D ^ 3) := min_le_right _ _
  set m := pushWindow h D / 2
  have hm0 : 0 < m := by positivity
  have hmW : m < pushWindow h D := by simp only [m]; linarith
  have hm1 : m * (4 * D ^ 2) < h ^ 5 := (lt_div_iff₀ (by positivity)).1 (hmW.trans_le hW1)
  have hm2 : m * (4 * D ^ 3) ≤ h ^ 2 := (le_div_iff₀ (by positivity)).1 (hmW.le.trans hW2)
  have hh2 : 0 < h ^ 2 := by positivity
  have h52 : h ^ 5 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  refine ⟨hm0, ?_, by unfold pushCap; positivity, ?_, ?_, ?_⟩
  · nlinarith
  · rw [pushCap, div_lt_iff₀ hh2]
    nlinarith
  · rw [pushCap, mul_div_assoc', div_le_one hh2]
    nlinarith
  · rw [pushCap]
    gcongr
    nlinarith

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  {C : A.CubeFrame S} {w : A.Link} {ρ : Patching.Var → ℝ}
  {hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0}

/-- The hand-offs from the radii to the descent: properties of a number `s` of new variables, radii `c`, a map `ℓ` and a visible set `F`. -/
abbrev DirectionData.Radii (D : C.DirectionData w ρ hρ) : Type :=
  (s : ℕ) → (Fin s → ℝ) → ((Σ γ, D.Dir γ) → Fin s) → Set (Σ γ, D.Dir γ) → Prop

/-- The clauses on the radii that the assembly reads: `0 < c ≤ cap`, `F` is the set of directions with radius below the cap, and (D1). -/
def DirectionData.RadiiClauses (D : C.DirectionData w ρ hρ) (cap : ℝ) (s : ℕ) (c : Fin s → ℝ)
    (ℓ : (Σ γ, D.Dir γ) → Fin s) (F : Set (Σ γ, D.Dir γ)) : Prop :=
  (∀ i, 0 < c i) ∧ (∀ i, c i ≤ cap) ∧ F = {l | c (ℓ l) < cap} ∧
    ∀ γ, ∃ l, D.genuine γ l ∧ ⟨γ, l⟩ ∈ F ∧ D.D * c (ℓ ⟨γ, l⟩) ≤ 1 ∧
      ∀ l' ∉ F, D.D ^ 2 * c (ℓ ⟨γ, l⟩) ≤ c (ℓ l')

/-- The chart clause of `DirectionConclusion D` for given `s`, `c`, `ℓ` and `F`: (D2) to (D5) and the radius monomials at the centre of every Gauss extension of `η₁` along new variables with radii `c`. -/
def DirectionData.HasConclusionCharts (D : C.DirectionData w ρ hρ) (s : ℕ) (c : Fin s → ℝ)
    (ℓ : (Σ γ, D.Dir γ) → Fin s) (F : Set (Σ γ, D.Dir γ)) : Prop :=
  ∀ {S' : Finset Patching.Var} (C' : A.CubeFrame S') (q : C'.frame.X ⟶ C.frame.X)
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

/-- The radii at the pushed point (steps G8 to G13 of item PC.7, with Statement `C♭`-tight at the pushed point), as a named hypothesis: radii, a map and a visible set with the clauses for the cap of the push at `m`, and the hand-off `V`. -/
def DirectionData.PushRadiiStep (D : C.DirectionData w ρ hρ) (h m : ℝ) (V : D.Radii) : Prop :=
  ∃ s c ℓ F, D.RadiiClauses (pushCap h D.D m) s c ℓ F ∧ V s c ℓ F

/-- The descent of the charts along the push (steps G14 to G19 of item PC.7), as a named hypothesis: radii with the clauses for the cap of the push at `m` and the hand-off `V` give the chart clause. -/
def DirectionData.PushDescentStep (D : C.DirectionData w ρ hρ) (h m : ℝ) (V : D.Radii) :
    Prop :=
  ∀ s c ℓ F, D.RadiiClauses (pushCap h D.D m) s c ℓ F → V s c ℓ F →
    D.HasConclusionCharts s c ℓ F

/-- **The direction conclusion by one push** (step G20 of item PC.7, issue #1432): if `0 < h ≤ 1` and, at `m = W/2`, the radii step and the descent step hold with a common hand-off `V`, then the direction conclusion holds. -/
theorem DirectionData.isDirectionConclusion_of_push (D : C.DirectionData w ρ hρ) (V : D.Radii)
    {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hA : D.PushRadiiStep h (pushWindow h D.D / 2) V)
    (hB : D.PushDescentStep h (pushWindow h D.D / 2) V) : IsDirectionConclusion D := by
  obtain ⟨s, c, ℓ, F, hR, hV⟩ := hA
  have hcap := (pushWindow_spec h0 h1 D.one_le_D).2.2.2.1
  have hh3 : h ^ 3 ≤ 1 := pow_le_one₀ h0.le h1
  obtain ⟨hc0, hc1, -, hD1⟩ := id hR
  exact ⟨{ s := s
           c := c
           c_pos := hc0
           c_lt_one := fun i => ((hc1 i).trans_lt hcap).trans_le hh3
           ℓ := ℓ
           F := F
           D1 := hD1
           chart := hB s c ℓ F hR hV }⟩

end LinkFrame.CubeFrame

end Singularity
