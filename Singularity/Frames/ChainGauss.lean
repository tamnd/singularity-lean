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
* `LinkFrame.chartNearFibreAt_iff_eventually`: clause (R1) at `w` holds if and only if, for every stable `J`, one stable `I` controls `J` near each point of `Fib(w)`.
* `LinkFrame.isValuative_flowGaussLink`, `LinkFrame.isValuative_chainGaussLink`: the Gauss points of a valuative point are valuative.
* `LinkFrame.FrameSystem.chartsNearFibreAt_of_chainGaussLink_of_isValuative`: P8 at the valuative points of `L_∅` from (R1) at the Gauss points `ŵ` of valuative points `w`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- Clause (R1) at `w` in local form: for every stable `J` one stable `I` controls `J` on a neighbourhood of each point of the level fibre. The open set `N` is the interior of the set where `I ▷ J`. -/
theorem chartNearFibreAt_iff_eventually {p : ℕ} {w : A.Link} :
    A.ChartNearFibreAt p w ↔ ∀ J : A.X.IdealSheafData, A.IsStable J →
      ∃ I : A.X.IdealSheafData, A.IsStable I ∧ ∀ w' ∈ A.levelFibre w,
        ∀ᶠ w'' in nhds w', ControlsAt p A.boundary I J w''.toBethPoint := by
  refine forall₂_congr fun J _ => exists_congr fun I => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨N, hN, hfib, hc⟩ w' hw'
    exact Filter.mem_of_superset (hN.mem_nhds (hfib hw')) hc
  · intro h
    exact ⟨interior {w'' : A.Link | ControlsAt p A.boundary I J w''.toBethPoint},
      isOpen_interior, fun w' hw' => mem_interior_iff_mem_nhds.2 (h w' hw'),
      fun w'' hw'' => by
        have h : w'' ∈ {w'' : A.Link | ControlsAt p A.boundary I J w''.toBethPoint} :=
          interior_subset hw''
        exact h⟩

/-- The Gauss point `w_i` along a flow is valuative when `w` is: `|f|_w ≤ |f|_(w,i)` by the constant coefficient, so `|f|_(w,i) = 0` forces `|f|_w = 0`. -/
theorem isValuative_flowGaussLink {w : A.Link} (hw : w.IsValuative) (i : Fin A.chainLength) :
    (flowGaussLink w i).IsValuative :=
  BethPoint.isValuative_ofSeminorm _ _ _ fun f hf => by
    rw [flowSeminorm_apply] at hf
    exact AlgebraicGeometry.germ_injective_of_isIntegral A.X w.centre (A.mem_stableOpen w.centre)
      ((hw _ (le_antisymm ((seminorm_le_flowGaussValue w i _).trans hf.le)
        (apply_nonneg _ _))).trans (map_zero _).symm)

/-- The Gauss point of a valuative point along the flows of a list is valuative. -/
theorem isValuative_flowsGaussLink {w : A.Link} (hw : w.IsValuative) :
    ∀ l : List (Fin A.chainLength), (flowsGaussLink w l).IsValuative
  | [] => hw
  | i :: l => isValuative_flowGaussLink (isValuative_flowsGaussLink hw l) i

/-- The Gauss point `ŵ` of a valuative point `w` is valuative (Lemma 8.4.4(3) for the torus step). -/
theorem isValuative_chainGaussLink {w : A.Link} (hw : w.IsValuative) :
    (chainGaussLink w).IsValuative :=
  isValuative_torusLink (isValuative_flowsGaussLink hw _)

/-- P8 at the valuative points of `L_∅`, from clause (R1) at the Gauss points `ŵ` of the valuative points `w` of the link. The points that are not valuative are clause (d) of Statement P (Question 11.4.2). -/
theorem FrameSystem.chartsNearFibreAt_of_chainGaussLink_of_isValuative {p : ℕ}
    (G : A.FrameSystem p)
    (h : ∀ w : A.Link, w.IsValuative → A.ChartNearFibreAt p (chainGaussLink w))
    {z : G.sys.L ∅} (hz : (G.link z).IsValuative) : G.sys.ChartsNearFibreAt z :=
  G.chartsNearFibreAt ((chartNearFibreAt_iff_chainGaussLink p (G.link z)).2 (h _ hz))

end LinkFrame

end Singularity
