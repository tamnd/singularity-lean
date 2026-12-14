/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FlowGauss
import Singularity.Frames.FramePatching
import Singularity.Link.Tubes

/-!
# The Gauss point of a point of the link along the chain and the torus

This file continues item PC.8 of the route change for Statement P (issue #1432): P8, charts near the level fibre, at every point of the link. It reduces clause (R1) of property (R) at a point `w` of the link to the same clause at one point `ŵ` of the level fibre `Fib(w)`, the Gauss point of `w` along the chain and the torus.

## The level fibres

The level fibre `Fib(w)` is the set of points `w'` with `|J|_(w') = |J|_w` for every stable ideal `J`. These are the classes of an equivalence relation, so `Fib(w') = Fib(w)` for every `w' ∈ Fib(w)`. Each norm `w ↦ |J|_w` is continuous on the link, so the level fibres are closed. Clause (R1) at `w` mentions `w` only through `Fib(w)`: it asks, for every stable `J`, for a stable `I` that controls `J` on an open set around `Fib(w)`. So (R1) holds at `w` exactly when it holds at any point of `Fib(w)`.

## The Gauss point along the chain

Write `θ_0, ..., θ_(c-1)` for the flows of the chain. Starting from `w`, take the Gauss point along `θ_0`, then along `θ_1` and so on up to `θ_(c-1)` (`LinkFrame.flowGaussLink`), and finally the Gauss point along the torus (`LinkFrame.torusLink`, Lemma 8.4.4). Each step stays in the level fibre, so `ŵ` lies in `Fib(w)`. Proving (R1) at the points of this form is then enough for P8 at every point of `L_∅` (Proposition 11.4.1, `LinkFrame.FrameSystem.chartsNearFibreAt`).

## Main definitions

* `LinkFrame.flowsGaussLink w l`: the Gauss point of `w` along the flows of a list `l`, the head of the list applied last.
* `LinkFrame.chainGaussLink w`: the Gauss point `ŵ` of `w` along the whole chain and then the torus.

## Main results

* `LinkFrame.levelFibre_eq_of_mem`, `LinkFrame.isClosed_levelFibre`: level fibres are equivalence classes, and they are closed.
* `LinkFrame.chartNearFibreAt_congr`, `LinkFrame.chartNearFibreAt_iff_of_mem_levelFibre`: clause (R1) depends only on the level fibre.
* `LinkFrame.chainGaussLink_mem_levelFibre`, `LinkFrame.chartNearFibreAt_iff_chainGaussLink`: `ŵ ∈ Fib(w)`, so (R1) at `w` is (R1) at `ŵ`.
* `LinkFrame.FrameSystem.chartsNearFibreAt_of_chainGaussLink`: P8 at every point of `L_∅` from (R1) at every Gauss point `ŵ`.
-/

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

theorem mem_levelFibre_self (w : A.Link) : w ∈ A.levelFibre w :=
  fun _ _ => rfl

theorem mem_levelFibre_symm {w w' : A.Link} (h : w' ∈ A.levelFibre w) : w ∈ A.levelFibre w' :=
  fun J hJ => (h J hJ).symm

theorem mem_levelFibre_trans {w w' w'' : A.Link} (h₁ : w' ∈ A.levelFibre w)
    (h₂ : w'' ∈ A.levelFibre w') : w'' ∈ A.levelFibre w :=
  fun J hJ => (h₂ J hJ).trans (h₁ J hJ)

/-- Level fibres are the classes of an equivalence relation: `Fib(w') = Fib(w)` for `w' ∈ Fib(w)`. -/
theorem levelFibre_eq_of_mem {w w' : A.Link} (h : w' ∈ A.levelFibre w) :
    A.levelFibre w' = A.levelFibre w :=
  Set.ext fun _ => ⟨fun h' => mem_levelFibre_trans h h',
    fun h' => mem_levelFibre_trans (mem_levelFibre_symm h) h'⟩

/-- Level fibres are closed in the link, since every norm `w ↦ |J|_w` is continuous. -/
theorem isClosed_levelFibre (w : A.Link) : IsClosed (A.levelFibre w) := by
  have e : A.levelFibre w =
      ⋂ J, ⋂ (_ : A.IsStable J), {w' : A.Link | w'.idealNorm J = w.idealNorm J} := by
    ext w'
    simp [levelFibre]
  rw [e]
  exact isClosed_iInter fun J => isClosed_iInter fun _ =>
    isClosed_eq (LinkPoint.continuous_idealNorm J) continuous_const

/-- Clause (R1) at `w` depends on `w` only through its level fibre. -/
theorem chartNearFibreAt_congr {p : ℕ} {w w' : A.Link} (h : A.levelFibre w = A.levelFibre w') :
    A.ChartNearFibreAt p w ↔ A.ChartNearFibreAt p w' := by
  simp only [ChartNearFibreAt, h]

/-- Clause (R1) holds at `w` exactly when it holds at a point of the level fibre of `w`. -/
theorem chartNearFibreAt_iff_of_mem_levelFibre {p : ℕ} {w w' : A.Link}
    (h : w' ∈ A.levelFibre w) : A.ChartNearFibreAt p w ↔ A.ChartNearFibreAt p w' :=
  chartNearFibreAt_congr (levelFibre_eq_of_mem h).symm

/-- The Gauss point of `w` along the flows of a list, the head of the list applied last. -/
noncomputable def flowsGaussLink (w : A.Link) : List (Fin A.chainLength) → A.Link
  | [] => w
  | i :: l => flowGaussLink (flowsGaussLink w l) i

@[simp]
theorem flowsGaussLink_nil (w : A.Link) : flowsGaussLink w [] = w :=
  rfl

@[simp]
theorem flowsGaussLink_cons (w : A.Link) (i : Fin A.chainLength) (l : List (Fin A.chainLength)) :
    flowsGaussLink w (i :: l) = flowGaussLink (flowsGaussLink w l) i :=
  rfl

/-- The Gauss point `ŵ` of `w` along the flows `θ_0, ..., θ_(c-1)` of the chain and then the torus. -/
noncomputable def chainGaussLink (w : A.Link) : A.Link :=
  torusLink (flowsGaussLink w (List.finRange A.chainLength))

/-- The Gauss point along the flows of a list lies in the level fibre of `w`. -/
theorem flowsGaussLink_mem_levelFibre (w : A.Link) (l : List (Fin A.chainLength)) :
    flowsGaussLink w l ∈ A.levelFibre w := by
  induction l with
  | nil => exact mem_levelFibre_self w
  | cons i l ih => exact mem_levelFibre_trans ih (flowGaussLink_mem_levelFibre _ i)

/-- `ŵ ∈ Fib(w)`. -/
theorem chainGaussLink_mem_levelFibre (w : A.Link) : chainGaussLink w ∈ A.levelFibre w :=
  mem_levelFibre_trans (flowsGaussLink_mem_levelFibre w _) (torusLink_mem_levelFibre _)

/-- Clause (R1) at `w` is clause (R1) at the Gauss point `ŵ`. -/
theorem chartNearFibreAt_iff_chainGaussLink (p : ℕ) (w : A.Link) :
    A.ChartNearFibreAt p w ↔ A.ChartNearFibreAt p (chainGaussLink w) :=
  chartNearFibreAt_iff_of_mem_levelFibre (chainGaussLink_mem_levelFibre w)

/-- Proposition 11.4.1, P8 at every point of `L_∅`, from clause (R1) at every Gauss point `ŵ`. -/
theorem FrameSystem.chartsNearFibreAt_of_chainGaussLink {p : ℕ} (G : A.FrameSystem p)
    (h : ∀ w : A.Link, A.ChartNearFibreAt p (chainGaussLink w)) (z : G.sys.L ∅) :
    G.sys.ChartsNearFibreAt z :=
  G.chartsNearFibreAt ((chartNearFibreAt_iff_chainGaussLink p (G.link z)).2 (h _))

end LinkFrame

end Singularity
