/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentPush

/-!
# The tuple `(a, c)` over the image of `K(u, b)`

Later Gauss variables `(u, b)` over a push come with an extension `Qb` of the push embedding `Q`
to `K(u, b)`. This file shows that `(a, c)` stays Gauss of radius `1` over the image of `Qb`,
the input the descent chart needs over `Qb(K(u, b))`.

* `Charts.Descent.LaterGauss.fieldRange_Qb_le`: the image of `Qb` lies in `Q(K)(u)(b)`.
* `Charts.Descent.LaterGauss.isGaussTuple_Qb`: `(a, c)` is Gauss of radius `1` over the image
  of `Qb`.

## The proof

`Qb` sends `K` to `Q(K)`, `u` to `u` and `b` to `b`, so its image lies in `Q(K)(u)(b)`. The
tuple `(a, c)` is Gauss of radius `1` over `Q(K)(u)` by the push, and `b` is Gauss over a field
that contains `Q(K)(u)(a, c)`. By (G2) the pair `((a, c), b)` is Gauss over `Q(K)(u)`; swapping
the two halves and reading (G2) backwards, `(a, c)` is Gauss of radius `1` over `Q(K)(u)(b)`, and
so over every subfield of it.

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
  {R : TowerData p K a FF ℓA}

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P)

/-- The first entry of `(u, b)` is `u`. -/
theorem ub_zero : G.ub 0 = P.u := by simp [ub]

/-- The later entries of `(u, b)` are `b`. -/
theorem ub_succ (j : Fin G.m) : G.ub j.succ = G.b j := by simp [ub]

variable {G}

/-- **The image of `Qb`.** `Qb` sends `K` to `Q(K)`, `u` to `u` and `b` to `b`, so its image lies
in `Q(K)(u)(b)`. -/
theorem fieldRange_Qb_le (hP : P.IsPush) (hG : G.IsLater) :
    G.Qb.fieldRange ≤ adjoinTuple (adjoinTuple P.field ![P.u]) G.b := by
  have hL : adjoinTuple P.field ![P.u] ≤ adjoinTuple (adjoinTuple P.field ![P.u]) G.b :=
    le_adjoinTuple _ _
  have key : ∀ {g : adjoinTuple K G.ub} {y : Ω}, G.Qb g = y →
      y ∈ adjoinTuple (adjoinTuple P.field ![P.u]) G.b →
        G.Qb g ∈ adjoinTuple (adjoinTuple P.field ![P.u]) G.b := fun e hy => e ▸ hy
  intro y hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  clear hy
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have h : x ∈ adjoinTuple K G.ub := IntermediateField.subset_adjoin k _ hx
    rcases hx with hx | ⟨i, rfl⟩
    · exact key (hG.Qb_Q ⟨x, le_adjoinTuple K ![P.u] hx⟩ ⟨x, h⟩ rfl)
        (hL (le_adjoinTuple _ _ (AlgHom.mem_fieldRange.2 ⟨⟨x, hx⟩, rfl⟩)))
    · cases i using Fin.cases with
      | zero =>
        exact key ((hG.Qb_Q (adjoinParam K P.u) ⟨G.ub 0, h⟩ (ub_zero G).symm).trans
          (hP.Q_u _ rfl)) (hL (IntermediateField.subset_adjoin k _ (Or.inr ⟨0, rfl⟩)))
      | succ j =>
        exact key (hG.Qb_b j ⟨G.ub j.succ, h⟩ (ub_succ G j))
          (IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩))
  | algebraMap c =>
    rw [show (⟨algebraMap k _ c, _⟩ : adjoinTuple K (Fin.cons P.u G.b)) = algebraMap k _ c
      from rfl, AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ c
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : adjoinTuple K (Fin.cons P.u G.b)) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
      map_add]
    exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : adjoinTuple K (Fin.cons P.u G.b)) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl,
      map_mul]
    exact mul_mem ihx ihy
  | inv x hx ihx =>
    rw [show (⟨x⁻¹, _⟩ : adjoinTuple K (Fin.cons P.u G.b)) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ihx

/-- **`(a, c)` over the image of `Qb`.** On a descent push, `(a, c)` is Gauss of radius `1` over
the image `Qb(K(u, b))` of later Gauss variables. -/
theorem isGaussTuple_Qb (hP : P.IsDescentPush) (hG : G.IsLater) :
    IsGaussTuple G.Qb.fieldRange (Fin.append a P.c) fun _ => 1 := by
  set M := adjoinTuple (adjoinTuple K a) P.tuple
  have hQ : adjoinTuple P.field ![P.u] ≤ P.Q.fieldRange :=
    hP.toIsPush.isPushCoreView.fieldRange_Q.ge
  have hLM : adjoinTuple (adjoinTuple P.field ![P.u]) (Fin.append a P.c) ≤
      M ⊔ P.Q.fieldRange := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun y hy => (le_sup_right : P.Q.fieldRange ≤ M ⊔ P.Q.fieldRange) (hQ hy))
      (Set.range_subset_iff.2 fun i => (le_sup_left : M ≤ M ⊔ P.Q.fieldRange) ?_))
    cases i using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact le_adjoinTuple _ _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩))
    | right j =>
      rw [Fin.append_right]
      refine IntermediateField.subset_adjoin k _ (Or.inr ⟨(Fin.natAdd R.e j).succ, ?_⟩)
      simp only [PushView.tuple, Fin.cons_succ, Fin.append_right]
  have hb := hG.gauss.mono hLM
  exact ((hP.gauss₁.sumElim hb).sumElim_swap.of_sumElim).mono (fieldRange_Qb_le hP.toIsPush hG)

end LaterGauss

end Descent

end

end Singularity.Charts
