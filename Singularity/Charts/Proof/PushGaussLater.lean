/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushChart
import Singularity.Charts.Proof.PushGauss

/-!
# The image of a push and its Gauss tuples

A push over a tower record `R` sends `K(u)` to `Q(K)(u)`. Over the image `Q(K)` of `K`, the new
variable `u` is Gauss of radius `r`, and over `Q(K)(u)` the tuple `(a, c)` is Gauss of radius `1`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.field_le_limitClosure`: every element of `Q(K)` is a
  limit from `K(s′ / u)`.
* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_u`: `u` is Gauss of radius `r` over `Q(K)`.
* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_later_adjoin`: `(a, c)` is Gauss of radius
  `1` over `Q(K)(u)`.
* `Charts.Descent.PushView.IsPushCoreView.fieldRange_Q`: `Q(K(u)) = Q(K)(u)`.

## The proofs

With `τ = s′ / u`, the pair `(τ, u)` is Gauss over `K`, so `u` is Gauss over `K(τ)` and then over
`Q(K)`, whose elements are limits from `K(τ)`. For `(a, c)`, the tuple `(u, τ)` is Gauss over
`K(a)`, so `a` is Gauss over `K(u, τ)`, and `c` is Gauss over `K(u, τ)(a)` since this field lies
in `K(a)(u, s′)`. Every element of `Q(K)(u)` is a limit from `K(u, τ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

namespace IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The pair `(u, s′)`.** On a push, `(u, s′)` is Gauss of radii `(r, 1, …, 1)` over `K(a)`. -/
theorem isGaussTuple_us : IsGaussTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s')
    (Fin.cons (α := fun _ => ℝ≥0) P.r 1) := by
  have h := (isGaussTuple_cons_append_split (u := P.u) (s := P.s') (c := P.c) hP.gauss).comp
    Sum.inl_injective
  rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h

/-- **`Q(K)` in the closure of `K(τ)`.** On a push, every element of `Q(K)` is a limit of elements
of `K(s′ / u)`. -/
theorem field_le_limitClosure : P.field ≤ limitClosure (adjoinTuple K fun i => P.s' i / P.u) := by
  intro f hf
  obtain ⟨x, rfl⟩ := (AlgHom.mem_fieldRange (f := P.QK)).1 hf
  have hτ := isGaussTuple_div hP.r_pos hP.isGaussTuple_us
  exact R.mem_limitClosure_of_top (τ := fun i => P.s' i / P.u) hP.r_pos hP.push
    (fun i => hτ.absVal_eq i) P.QK
    (fun y => hP.Q_top y (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (y : K)) rfl) x

/-- **The new variable over `Q(K)`.** On a push, `u` is Gauss of radius `r` over `Q(K)`. -/
theorem isGaussTuple_u : IsGaussTuple P.field ![P.u] fun _ => P.r :=
  (isGaussTuple_div_sumElim hP.r_pos (hP.isGaussTuple_us.mono (le_adjoinTuple K a))).of_sumElim
    |>.of_limit fun _ hf => hP.field_le_limitClosure hf

/-- **The later Gauss tuple over `Q(K)(u)`.** On a push, `(a, c)` is Gauss of radius `1` over
`Q(K)(u)` when `a` is Gauss of radius `1` over `K`. -/
theorem isGaussTuple_later_adjoin (ha : IsGaussTuple K a fun _ => 1) :
    IsGaussTuple (adjoinTuple P.field ![P.u]) (Fin.append a P.c) fun _ => 1 := by
  have h := isGaussTuple_cons_append_split (u := P.u) (s := P.s') (c := P.c) hP.gauss
  -- `(u, τ)` is Gauss over `K(a)`, so `a` is Gauss over `K(u, τ)`.
  have hw := isGaussTuple_cons_div hP.r_pos hP.isGaussTuple_us
  have hwa := (ha.sumElim hw).comp (f := Sum.swap) Sum.swap_leftInverse.injective
  rw [Sum.elim_swap, Sum.elim_swap] at hwa
  set w := Fin.cons (α := fun _ => Ω) P.u fun i => P.s' i / P.u with hw_def
  -- `c` is Gauss over `K(u, τ)(a)`, which lies in `K(a)(u, s′)`.
  have hle : adjoinTuple (adjoinTuple K w) a ≤
      adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') := by
    have hu : P.u ∈ adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') :=
      mem_adjoinTuple _ (Fin.cons (α := fun _ => Ω) P.u P.s') 0
    have hs (i : Fin R.e) :
        P.s' i ∈ adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') := by
      have hi := mem_adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') i.succ
      rwa [Fin.cons_succ] at hi
    refine (adjoinTuple_adjoinTuple K w a).le.trans
      (IntermediateField.adjoin_le_iff.2 (Set.union_subset
        (fun x hx => le_adjoinTuple _ _ (le_adjoinTuple K a hx)) ?_))
    rintro _ ⟨i | i, rfl⟩
    · induction i using Fin.cases with
      | zero => simpa [hw_def] using hu
      | succ i => simpa [hw_def] using div_mem (hs i) hu
    · exact le_adjoinTuple _ _ (mem_adjoinTuple K a i)
  have h4 := (hwa.of_sumElim.sumElim (h.of_sumElim.mono hle)).comp
    (f := finSumFinEquiv.symm) finSumFinEquiv.symm.injective
  have e1 : Sum.elim a P.c ∘ finSumFinEquiv.symm = Fin.append a P.c := by
    funext j
    induction j using Fin.addCases with
    | left i => simp
    | right i => simp
  have e2 : (Sum.elim (fun _ : Fin N => (1 : ℝ≥0)) fun _ : Fin R.e => (1 : ℝ≥0)) ∘
      finSumFinEquiv.symm = fun _ => 1 := by
    funext j
    induction j using Fin.addCases with
    | left i => simp
    | right i => simp
  rw [e1, e2] at h4
  -- Every element of `Q(K)(u)` is a limit from `K(u, τ)`.
  have huw : P.u ∈ adjoinTuple K w := by
    have h0 := mem_adjoinTuple K w 0
    rwa [hw_def, Fin.cons_zero] at h0
  have hτw : adjoinTuple K (fun i => P.s' i / P.u) ≤ adjoinTuple K w :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun _ hx => le_adjoinTuple K w hx) (by
      rintro _ ⟨i, rfl⟩
      have hi := mem_adjoinTuple K w i.succ
      rwa [hw_def, Fin.cons_succ] at hi))
  have hlim : adjoinTuple P.field ![P.u] ≤ limitClosure (adjoinTuple K w) :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hf => limitClosure_mono hτw (hP.field_le_limitClosure hf)) (by
        rintro _ ⟨i, rfl⟩
        obtain rfl := Fin.fin_one_eq_zero i
        exact le_limitClosure _ huw))
  exact h4.of_limit fun _ hf => hlim hf

/-- **The image of `K(u)`.** On a push, `Q(K(u)) = Q(K)(u)`. -/
theorem fieldRange_Q : P.Q.fieldRange = adjoinTuple P.field ![P.u] :=
  (fieldRange_eq_adjoinOne (Q := P.Q) (hP.Q_u (adjoinParam K P.u) rfl)).trans
    adjoinTuple_eq_adjoinOne.symm

end IsPushCoreView

end PushView

end Descent

end Singularity.Charts
