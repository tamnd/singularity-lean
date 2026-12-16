/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushQ
import Singularity.Charts.Proof.PushView
import Singularity.Charts.Proof.CorankDrop

/-!
# The later Gauss tuple of a push

A push over a tower record `R` comes with a Gauss tuple `(u, s′, c)` of radii `(r, 1, …, 1)` over
`K(a)`, where `a` is Gauss of radius `1` over `K`. The new tuple `(a, c)` is then Gauss of radius
`1` over the image `Q(K)` of the push.

## Main statements

* `Charts.isGaussTuple_cons_append_split`: the tuple `(u, s′, c)` split as `((u, s′), c)`.
* `Charts.Descent.PushView.isGaussTuple_append_c`: `(a, c)` is Gauss of radius `1` over `Q(K)`.
* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_later`: the same, read on a push.

## The proofs

With `τ = s′ / u`, the tuple `τ` is Gauss over `K(a)`, so `(a, τ)` and then `(τ, a)` are Gauss over
`K`, and `a` is Gauss over `K(τ)`. Since `K(τ)(a)` lies in `K(a)(u, s′)`, `c` is Gauss over it, so
`(a, c)` is Gauss over `K(τ)`. Every element of `Q(K)` is a limit from `K(τ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **Splitting the push tuple.** If `(u, s, c)` is a Gauss tuple of radii `(r, 1, …, 1)` over `F`,
then so is `((u, s), c)`, indexed by `Fin (e + 1) ⊕ Fin e`. -/
theorem isGaussTuple_cons_append_split {F : IntermediateField k Ω} {e : ℕ} {u : Ω}
    {s c : Fin e → Ω} {r : ℝ≥0}
    (h : IsGaussTuple F (Fin.cons (α := fun _ => Ω) u (Fin.append s c))
      (Fin.cons (α := fun _ => ℝ≥0) r 1)) :
    IsGaussTuple F (Sum.elim (Fin.cons (α := fun _ => Ω) u s) c)
      (Sum.elim (Fin.cons (α := fun _ => ℝ≥0) r 1) fun _ => 1) := by
  let j : Fin (e + 1) ⊕ Fin e → Fin (e + e + 1) :=
    Sum.elim (Fin.castLE (by omega)) fun i => (Fin.natAdd e i).succ
  have hj : Function.Injective j := by
    rintro (i | i) (i' | i') hii' <;> simp only [j, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_castLE, Fin.val_succ, Fin.val_natAdd, Sum.inl.injEq, Sum.inr.injEq] at hii' ⊢ <;>
      omega
  have hw : Fin.cons (α := fun _ => Ω) u (Fin.append s c) ∘ j =
      Sum.elim (Fin.cons (α := fun _ => Ω) u s) c := by
    funext x
    rcases x with i | i
    · induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Fin.cons (α := fun _ => Ω) u (Fin.append s c) (Fin.castAdd e i).succ = _
        simp [Fin.append_left]
    · change Fin.cons (α := fun _ => Ω) u (Fin.append s c) (Fin.natAdd e i).succ = c i
      rw [Fin.cons_succ, Fin.append_right]
  have hrad : Fin.cons (α := fun _ => ℝ≥0) r 1 ∘ j =
      Sum.elim (Fin.cons (α := fun _ => ℝ≥0) r 1) fun _ => 1 := by
    funext x
    rcases x with i | i
    · induction i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Fin.cons (α := fun _ => ℝ≥0) r 1 (Fin.castAdd e i).succ = _
        simp
    · simp [j]
  have h' := h.comp hj
  rw [hw, hrad] at h'
  exact h'

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

/-- **The later Gauss tuple.** Let `a` be Gauss of radius `1` over `K`, and `(u, s′, c)` Gauss of
radii `(r, 1, …, 1)` over `K(a)` with `1 < ρ r`. If `Q` is the top lift at `s′ / u` on the ring of
`C₃`, then `(a, c)` is Gauss of radius `1` over `Q(K)`. -/
theorem isGaussTuple_append_c (P : PushView R) (hr : 0 < P.r) (hρr : 1 < R.ρ * P.r)
    (hg : IsGaussTuple (adjoinTuple K a) P.tuple P.radii)
    (hQ : ∀ (f : chartSub K R.C₃) (g : adjoinTuple K ![P.u]), (g : Ω) = ((f : K) : Ω) →
      P.Q g = R.T₄ (extendPt (restrictPt K.val R.C₄)
        fun i => ((R.ν₄ : K) : Ω) * (P.s' i / P.u)) f)
    (ha : IsGaussTuple K a fun _ => 1) :
    IsGaussTuple P.field (Fin.append a P.c) fun _ => 1 := by
  have h := isGaussTuple_cons_append_split (u := P.u) (s := P.s') (c := P.c) (r := P.r) hg
  have hus := h.comp Sum.inl_injective
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at hus
  have hτ := isGaussTuple_div hr hus
  -- `a` is Gauss over `K(τ)`.
  have hτa := (ha.sumElim hτ).comp (f := Sum.swap) Sum.swap_leftInverse.injective
  rw [Sum.elim_swap, Sum.elim_swap] at hτa
  -- `c` is Gauss over `K(τ)(a)`, which lies in `K(a)(u, s′)`.
  have hle : adjoinTuple (adjoinTuple K fun i => P.s' i / P.u) a ≤
      adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') := by
    have hu : P.u ∈ adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') :=
      mem_adjoinTuple _ (Fin.cons (α := fun _ => Ω) P.u P.s') 0
    have hs (i : Fin R.e) :
        P.s' i ∈ adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') := by
      have hi := mem_adjoinTuple (adjoinTuple K a) (Fin.cons (α := fun _ => Ω) P.u P.s') i.succ
      rwa [Fin.cons_succ] at hi
    refine (adjoinTuple_adjoinTuple K (fun i => P.s' i / P.u) a).le.trans
      (IntermediateField.adjoin_le_iff.2 (Set.union_subset
        (fun x hx => le_adjoinTuple _ _ (le_adjoinTuple K a hx)) ?_))
    rintro _ ⟨i | i, rfl⟩
    · exact div_mem (hs i) hu
    · exact le_adjoinTuple _ _ (mem_adjoinTuple K a i)
  have h4 := (hτa.of_sumElim.sumElim (h.of_sumElim.mono hle)).comp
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
  -- Every element of `Q(K)` is a limit from `K(τ)`.
  refine h4.of_limit fun f hf ε hε => ?_
  obtain ⟨x, rfl⟩ := (AlgHom.mem_fieldRange (f := P.QK)).1 hf
  exact mem_limitClosure.1 (R.mem_limitClosure_of_top (τ := fun i => P.s' i / P.u) hr hρr
    (fun i => hτ.absVal_eq i) P.QK
    (fun y => hQ y (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) (y : K)) rfl) x) ε hε

/-- **The later Gauss tuple of a push.** On a push, `(a, c)` is Gauss of radius `1` over `Q(K)`
when `a` is Gauss of radius `1` over `K`. -/
theorem IsPushCoreView.isGaussTuple_later {P : PushView R} (hP : P.IsPushCoreView)
    (ha : IsGaussTuple K a fun _ => 1) : IsGaussTuple P.field (Fin.append a P.c) fun _ => 1 :=
  P.isGaussTuple_append_c hP.r_pos hP.push hP.gauss hP.Q_top ha

end PushView

end Descent

end Singularity.Charts
