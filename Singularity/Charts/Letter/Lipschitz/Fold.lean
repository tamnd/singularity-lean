/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Letter.Lipschitz.Compose

/-!
# Folds of Henselian point actions

Finitely many one-parameter Henselian point actions `ℓ i` that keep the leading terms, with
inverses `ℓi i` that keep them too, compose into one `e`-parameter action `Θ` with inverse `Θi`:
`Θ` acts by the `ℓ i` from the last to the first (a right fold over `Fin e`), and `Θi` by the
`ℓi i` from the first to the last (a left fold). Together with the equivariance and the Lipschitz
bound of `Singularity.Charts.Letter.Lipschitz.Action`, this proves
`Letter.ActionsEquivariantLipschitzComposable`.

## Main definitions

* `Letter.ActionsEquivariantLipschitzComposable`: item B3.5a of route R1 for Statement C.
* `Letter.HenselianPointAction.id`: the identity action.

## Main results

* `Letter.PreservesSameGraded.comp`, `Letter.IsInverseAction.comp`: composites keep the leading
  terms, and composites of inverse pairs, in the opposite order, are inverse.
* `Letter.exists_fold_of_isInverseAction`: the folds.
* `Letter.actionsEquivariantLipschitzComposable`.

This is item B3.5 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

/-- B3.5a (NEWCOMER). Henselian point actions on K ⊆ Ω are:
* equivariant under isometric automorphisms of Ω;
* θ-Lipschitz in the point and the parameter, for each θ < 1.
Also, finitely many same-graded inverse pairs of one-parameter letters compose into one e-parameter
same-graded inverse pair: Θ = foldr of the ℓ i, and Θi = foldl of the ℓi i. -/
def ActionsEquivariantLipschitzComposable : Prop := Bridge.StandingHypotheses₁.{u} fun k κ _ =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ),
    (∀ (e : ℕ) (ℓ : HenselianPointAction K e),
      IsAutEquivariant ℓ ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → IsLipschitzWith ℓ θ) ∧
    ∀ (e : ℕ) (ℓ ℓi : Fin e → HenselianPointAction K 1),
      (∀ i, PreservesSameGraded (ℓ i) ∧ PreservesSameGraded (ℓi i) ∧ IsInverseAction (ℓ i) (ℓi i)) →
      ∃ Θ Θi : HenselianPointAction K e, PreservesSameGraded Θ ∧ PreservesSameGraded Θi ∧
        IsInverseAction Θ Θi ∧ ∀ P s, IsPt P → (∀ i, absVal (s i) ≤ 1) →
          Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
          Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

namespace HenselianPointAction

variable (K) in
/-- The **identity action**: `act P s = P`, with factor the constant `1`. -/
noncomputable def id (e : ℕ) : HenselianPointAction K e where
  act P _ := P
  hens _ _ := ⟨1, by simp, fun _ => 1,
    (HenselFun.isHenselFun_apply (C 1)).congr fun π _ => by rw [C_1, map_one],
    fun _ _ _ _ => (mul_one _).symm⟩

theorem id_act (e : ℕ) (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ) :
    (id K e).act P s = P :=
  rfl

end HenselianPointAction

theorem PreservesSameGraded.id (e : ℕ) : PreservesSameGraded (HenselianPointAction.id K e) :=
  fun _ _ _ _ => HasSameLeadingTerms.refl _

theorem IsInverseAction.id (e : ℕ) :
    IsInverseAction (HenselianPointAction.id K e) (HenselianPointAction.id K e) :=
  fun _ _ _ _ => ⟨rfl, rfl⟩

variable {eA eB e : ℕ}

/-- **Composites keep the leading terms.** -/
theorem PreservesSameGraded.comp {ℓA : HenselianPointAction K eA}
    {ℓB : HenselianPointAction K eB} (hA : PreservesSameGraded ℓA) (hB : PreservesSameGraded ℓB)
    (σA : Fin eA → Fin e) (σB : Fin eB → Fin e) : PreservesSameGraded (ℓA.comp ℓB hA σA σB) :=
  fun P _ hP hs => HasSameLeadingTerms.trans (hA P _ hP fun i => hs (σA i))
    (hB _ _ (ℓA.isPt_act hP fun i => hs (σA i)) fun i => hs (σB i))

/-- **Composites of inverse pairs are inverse**: `ℓB` after `ℓA` is undone by `ℓAi` after
`ℓBi`. -/
theorem IsInverseAction.comp {ℓA ℓAi : HenselianPointAction K eA}
    {ℓB ℓBi : HenselianPointAction K eB} (hA : PreservesSameGraded ℓA)
    (hBi : PreservesSameGraded ℓBi) (σA : Fin eA → Fin e) (σB : Fin eB → Fin e)
    (hinvA : IsInverseAction ℓA ℓAi) (hinvB : IsInverseAction ℓB ℓBi) :
    IsInverseAction (ℓA.comp ℓB hA σA σB) (ℓBi.comp ℓAi hBi σB σA) := by
  intro P s hP hs
  have hsA : ∀ i, absVal ((s ∘ σA) i) ≤ 1 := fun i => hs (σA i)
  have hsB : ∀ i, absVal ((s ∘ σB) i) ≤ 1 := fun i => hs (σB i)
  refine ⟨?_, ?_⟩
  · show ℓAi.act (ℓBi.act (ℓB.act (ℓA.act P (s ∘ σA)) (s ∘ σB)) (s ∘ σB)) (s ∘ σA) = P
    rw [(hinvB _ _ (ℓA.isPt_act hP hsA) hsB).1, (hinvA P _ hP hsA).1]
  · show ℓB.act (ℓA.act (ℓAi.act (ℓBi.act P (s ∘ σB)) (s ∘ σA)) (s ∘ σA)) (s ∘ σB) = P
    rw [(hinvA _ _ (ℓBi.isPt_act hP hsB) hsA).2, (hinvB P _ hP hsB).2]

variable (K) in
/-- **The folds.** Same-graded inverse pairs `ℓ i`, `ℓi i` of one-parameter actions compose into
a same-graded inverse pair `Θ`, `Θi` of `e`-parameter actions, with `Θ` the right fold of the
`ℓ i` and `Θi` the left fold of the `ℓi i`. -/
theorem exists_fold_of_isInverseAction : ∀ (e : ℕ) (ℓ ℓi : Fin e → HenselianPointAction K 1),
    (∀ i, PreservesSameGraded (ℓ i) ∧ PreservesSameGraded (ℓi i) ∧ IsInverseAction (ℓ i) (ℓi i)) →
    ∃ Θ Θi : HenselianPointAction K e, PreservesSameGraded Θ ∧ PreservesSameGraded Θi ∧
      IsInverseAction Θ Θi ∧ ∀ P s, IsPt P → (∀ i, absVal (s i) ≤ 1) →
        Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P ∧
        Θi.act P s = (List.finRange e).foldl (fun Q i => (ℓi i).act Q ![s i]) P
  | 0, _, _, _ => ⟨HenselianPointAction.id K 0, HenselianPointAction.id K 0,
      PreservesSameGraded.id 0, PreservesSameGraded.id 0, IsInverseAction.id 0,
      fun P s _ _ => by simp [HenselianPointAction.id_act, List.finRange_zero]⟩
  | e + 1, ℓ, ℓi, h => by
    obtain ⟨Θ, Θi, hΘ, hΘi, hinv, hfold⟩ :=
      exists_fold_of_isInverseAction e (fun i => ℓ i.succ) (fun i => ℓi i.succ) fun i => h i.succ
    obtain ⟨h0, hi0, hinv0⟩ := h 0
    refine ⟨Θ.comp (ℓ 0) hΘ Fin.succ fun _ => 0, (ℓi 0).comp Θi hi0 (fun _ => 0) Fin.succ,
      hΘ.comp h0 _ _, hi0.comp hΘi _ _, hinv.comp hΘ hi0 _ _ hinv0, fun P s hP hs => ⟨?_, ?_⟩⟩
    · have h1 : (s ∘ fun _ : Fin 1 => (0 : Fin (e + 1))) = ![s 0] := funext fun i => by simp
      rw [HenselianPointAction.comp_act, (hfold P (s ∘ Fin.succ) hP fun i => hs i.succ).1, h1,
        List.finRange_succ, List.foldr_cons, List.foldr_map]
      rfl
    · have h1 : (s ∘ fun _ : Fin 1 => (0 : Fin (e + 1))) = ![s 0] := funext fun i => by simp
      have hs0 : ∀ i, absVal (![s 0] i) ≤ 1 := fun i => by simpa using hs 0
      rw [HenselianPointAction.comp_act, h1,
        (hfold _ (s ∘ Fin.succ) ((ℓi 0).isPt_act hP hs0) fun i => hs i.succ).2,
        List.finRange_succ, List.foldl_cons, List.foldl_map]
      rfl

/-- **Item B3.5a.** Henselian point actions are equivariant and `θ`-Lipschitz for `0 ≤ θ < 1`,
and same-graded inverse pairs of one-parameter actions fold into one `e`-parameter pair. -/
theorem actionsEquivariantLipschitzComposable : ActionsEquivariantLipschitzComposable := by
  intro k κ p _ _ _ _ _ _ _ _ _ K
  exact ⟨fun _ ℓ => ℓ.isAutEquivariant_and_isLipschitzWith, exists_fold_of_isInverseAction K⟩

end Singularity.Charts.Letter

