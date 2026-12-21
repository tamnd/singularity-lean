/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentChart

/-!
# Flows over the extended field are stable at a descent chart

Step S15 of the corank step. A descent chart `C` of `K(u, b)` (`Charts.Descent.IsDescentChart`)
is stable under the isometries that act on `K(a)` as a family and fix `(u, b)`, and under the
torus moves along `(u, b)`. This file supplies such isometries from the flows of `K` and reads
off their stability, in the form the conclusion of a configuration asks for.

## Main results

* `Charts.Descent.LaterGauss.isGaussTuple_ub`: on a push, `(u, b)` is a Gauss tuple over `K(a)`
  of radii `(r, rb)`.
* `Charts.Descent.IsDescentChart.exists_extend_flow`: a generic flow over `(K, a)` that is the
  family `FF t` on `K(a)` extends to a generic flow over `(K(u, b), a)` that fixes `(u, b)` and
  is stable at the descent chart.
* `Charts.Descent.IsDescentChart.isStableAt_of_isTorusFlow`: a torus flow for an entry of
  `(u, b)` over `K` is stable at the descent chart.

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

/-- On a push, the later variables `(u, b)` form a Gauss tuple over `K(a)` of radii `(r, rb)`:
`u` is Gauss of radius `r` over `K(a)`, and `b` is Gauss over a field containing `K(a)(u)`. -/
theorem LaterGauss.isGaussTuple_ub (hP : P.IsPush) (hG : G.IsLater) :
    IsGaussTuple (adjoinTuple K a) G.ub (Fin.cons (α := fun _ => ℝ≥0) P.r G.rb) := by
  have hu : IsGaussTuple (adjoinTuple K a) (fun _ : Unit => P.u) fun _ => P.r := by
    have h := hP.gauss.comp (f := fun _ : Unit => (0 : Fin (R.e + R.e + 1)))
      fun _ _ _ => Subsingleton.elim _ _
    simpa [Function.comp_def, PushView.tuple, PushView.radii] using h
  have hle : adjoinTuple (adjoinTuple K a) (fun _ : Unit => P.u) ≤
      adjoinTuple (adjoinTuple K a) P.tuple ⊔ P.Q.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun _ hx => le_sup_left (a := adjoinTuple (adjoinTuple K a) P.tuple)
        (le_adjoinTuple _ P.tuple hx))
      (Set.range_subset_iff.2 fun _ =>
        le_sup_left (a := adjoinTuple (adjoinTuple K a) P.tuple) (mem_adjoinTuple _ P.tuple 0)))
  let e : Fin (G.m + 1) → Unit ⊕ Fin G.m :=
    Fin.cons (α := fun _ => Unit ⊕ Fin G.m) (.inl ()) .inr
  have he : Function.Injective e := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [e]
  have h := (hu.sumElim (hG.gauss.mono hle)).comp he
  have h1 : Sum.elim (fun _ : Unit => P.u) G.b ∘ e = G.ub := by
    funext i
    cases i using Fin.cases <;> simp [e, LaterGauss.ub]
  have h2 : Sum.elim (fun _ : Unit => P.r) G.rb ∘ e =
      Fin.cons (α := fun _ => ℝ≥0) P.r G.rb := by
    funext i
    cases i using Fin.cases <;> simp [e]
  rwa [h1, h2] at h

/-- **S15, families.** On a descent chart `C`, a generic flow `g` over `(K, a)` that acts on
`K(a)` as the family `FF t` extends to a generic flow over `(K(u, b), a)` that agrees with `g` on
`K(a)^h`, fixes `(u, b)` and is stable at `C`. -/
theorem IsDescentChart.exists_extend_flow {A₂ : Subalgebra k Ω} {Ψ : Finset Ω} {C : Chart k κ}
    (h : IsDescentChart R G A₂ Ψ C) (hP : P.IsPush) (hG : G.IsLater) (hk : IsLarge k κ)
    (hK : Algebra.trdeg k K ≤ Cardinal.aleph0) {Γ : (Ω ≃+* Ω) → Prop}
    (hΓiso : ∀ g, Γ g → IsIsometric g)
    (hΓ : ∀ g τ, Γ g → IsIsometric τ → FixesGround k τ → Γ (τ.trans g))
    (ha : IsGaussTuple K a fun _ => 1) {t : Fin n} {g : Ω ≃+* Ω}
    (hg : IsGenericFlow Γ K a g)
    (hgt : ∀ f ∈ adjoinTuple K a, g f = (FF t).g f) :
    ∃ g', IsGenericFlow Γ (adjoinTuple K G.ub) a g' ∧
      (∀ x ∈ henselization (adjoinTuple K a), g' x = g x) ∧
      (∀ i, g' (G.ub i) = G.ub i) ∧ IsStableAt C a g' := by
  have hc : ∀ i, 0 < (Fin.cons (α := fun _ => ℝ≥0) P.r G.rb : Fin (G.m + 1) → ℝ≥0) i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hP.r_pos
    | succ i => simpa using (hG.rb_mem i).1
  obtain ⟨g', hg', hgg, hgb⟩ :=
    hg.exists_extend_fixing hk hK hΓiso hΓ ha hc (LaterGauss.isGaussTuple_ub hP hG)
  have hK' : ∀ f ∈ adjoinTuple K a, g' f = (FF t).g f := fun f hf =>
    (hgg f (subset_henselization _ hf)).trans (hgt f hf)
  refine ⟨g', hg', hgg, hgb, h.stable_family t g' (hΓiso _ hg'.1) (fun c => ?_) hK' hgb⟩
  rw [hK' _ (IntermediateField.algebraMap_mem _ c)]
  exact (FF t).fixesGround c

/-- **S15, torus.** On a descent chart `C`, an isometry that fixes `a` and is a torus flow over
`K` for an entry of `(u, b)` is stable at `C`. -/
theorem IsDescentChart.isStableAt_of_isTorusFlow {A₂ : Subalgebra k Ω} {Ψ : Finset Ω}
    {C : Chart k κ} (h : IsDescentChart R G A₂ Ψ C) {g : Ω ≃+* Ω} (hg : IsIsometric g)
    (ha : ∀ i, g (a i) = a i) {i : Fin (G.m + 1)} (hT : IsTorusFlow K G.ub i a g) :
    IsStableAt C a g := by
  refine h.stable_torus g ⟨hg, ha, hT.1, fun i' => ?_⟩
  by_cases hi : i' = i
  · subst hi
    exact Or.inr hT.2.1
  · exact Or.inl (hT.2.2 i' hi)

end Descent

end

end Singularity.Charts
