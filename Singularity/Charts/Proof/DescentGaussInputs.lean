/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentGaussQb
import Singularity.Charts.Proof.DescentStable

/-!
# Gauss inputs at the descent chart

The descent chart of a push is a chart of `K(u, b)`, where `(u, b)` are the later Gauss
variables, and its disc is read at the parameter `τ = s' / u` of the push. This file records the
two Gauss facts the ball criterion uses at that chart.

* `Charts.Descent.isGaussTuple_adjoin_ub`: `a` is Gauss of radius `1` over `K(u, b)`.
* `Charts.Descent.isGaussTuple_pushParam`: `τ` is Gauss of radius `r⁻¹` over `K(u, b)(a)`.

## The proof

The later variables `(u, b)` are Gauss over `K(a)` of radii `(r, rb)`, and `a` is Gauss of
radius `1` over `K`. By (G2) the tuple `(a, (u, b))` is Gauss over `K`; exchanging the two
blocks and reading (G2) the other way, `a` is Gauss over `K(u, b)`.

For `τ`, write `L = K(a)`. Over `L` the tuple `(u, s')` is Gauss of radii `(r, 1, …, 1)`, so
`(τ, u)` is Gauss of radii `(r⁻¹, …, r⁻¹, r)`, and `τ` is Gauss over `L(u)`. The field `L(u)(τ)`
lies in `L(u, s', c)`, over which `b` is Gauss. So `(τ, b)` is Gauss over `L(u)`, and after the
exchange `τ` is Gauss over `L(u)(b)`, which contains `K(u, b)(a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA} {P : PushView R} {G : LaterGauss P}

/-- **`a` over the later variables.** On a descent push with later Gauss variables `(u, b)`,
`a` is Gauss of radius `1` over `K(u, b)` when it is Gauss of radius `1` over `K`. -/
theorem isGaussTuple_adjoin_ub (hP : P.IsDescentPush) (ha : IsGaussTuple K a fun _ => 1)
    (hG : G.IsLater) : IsGaussTuple (adjoinTuple K G.ub) a fun _ => 1 :=
  (ha.sumElim (LaterGauss.isGaussTuple_ub hP.toIsPush hG)).sumElim_swap.of_sumElim

/-- **The push parameter over the later variables.** On a descent push with later Gauss
variables `(u, b)`, the parameter `τ = s' / u` is Gauss of radius `r⁻¹` over `K(u, b)(a)`. -/
theorem isGaussTuple_pushParam (hP : P.IsDescentPush) (hG : G.IsLater) :
    IsGaussTuple (adjoinTuple (adjoinTuple K G.ub) a) P.pushParam fun _ => P.r⁻¹ := by
  set L := adjoinTuple K a
  set M := adjoinTuple L P.tuple
  have hd := isGaussTuple_div_sumElim hP.r_pos hP.toIsPush.isPushCoreView.isGaussTuple_us
  have hτ : IsGaussTuple (adjoinTuple L ![P.u]) P.pushParam fun _ => P.r⁻¹ :=
    hd.sumElim_swap.of_sumElim
  have huM : P.u ∈ M := by
    have h0 := mem_adjoinTuple L P.tuple 0
    rwa [PushView.tuple, Fin.cons_zero] at h0
  have hsM (i : Fin R.e) : P.s' i ∈ M := by
    have hi := mem_adjoinTuple L P.tuple (Fin.castAdd R.e i).succ
    rwa [PushView.tuple, Fin.cons_succ, Fin.append_left] at hi
  -- `L(u)(τ)` lies in `L(u, s', c)`, over which `b` is Gauss.
  have hLu : adjoinTuple L ![P.u] ≤ M :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun _ hy => le_adjoinTuple L _ hy)
      (Set.range_subset_iff.2 fun i => by
        obtain rfl := Fin.fin_one_eq_zero i
        exact huM))
  have hle : adjoinTuple (adjoinTuple L ![P.u]) P.pushParam ≤ M ⊔ P.Q.fieldRange :=
    le_trans (IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun _ hy => hLu hy)
      (Set.range_subset_iff.2 fun i => div_mem (hsM i) huM))) le_sup_left
  have hτb := (hτ.sumElim (hG.gauss.mono hle)).sumElim_swap.of_sumElim
  -- `K(u, b)(a)` lies in `L(u)(b)`.
  refine hτb.mono (IntermediateField.adjoin_le_iff.2 (Set.union_subset ?_ ?_))
  · refine IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hy => le_adjoinTuple _ _ (le_adjoinTuple _ _ (le_adjoinTuple K a hy)))
      (Set.range_subset_iff.2 fun i => ?_))
    cases i using Fin.cases with
    | zero =>
      rw [G.ub_zero]
      exact le_adjoinTuple _ _ (mem_adjoinTuple L ![P.u] 0)
    | succ j =>
      rw [G.ub_succ]
      exact mem_adjoinTuple _ G.b j
  · exact Set.range_subset_iff.2 fun i =>
      le_adjoinTuple _ _ (le_adjoinTuple _ _ (mem_adjoinTuple K a i))

end Descent

end

end Singularity.Charts
