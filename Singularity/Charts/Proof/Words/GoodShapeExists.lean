/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.Absorbing
import Singularity.Charts.Proof.Words.BalancedShape
import Singularity.Charts.Proof.Words.ConjugateNilpotent
import Singularity.Charts.Proof.Words.ConjugateShapeRun
import Singularity.Charts.Proof.Words.GoodShape

/-!
# Good shapes exist

Block B3.2a of route R1 for Statement C, issue #1435. Let `W` be the generic conjugate subgroup
of the moves that keep the graded data, and `N` the one of the additive move.

If `N` is not inside the `m`-th term of the upper central series of `W`, then for `j + q = m`
there is a balanced commutator shape of depth `j` with a loop in `W` outside the `q`-th term. The
induction adds one slot at a time: a loop outside the `(q + 1)`-st term has a commutator outside
the `q`-th term with some generic conjugate loop, over a base that contains its block constants.

At `q = 0` the loop is nontrivial. When the iterated commutators of level `m` of `N` in `W` are
central, a commutator shape of depth `m` with a nontrivial loop is good: its runs are central
loops of `W`. Conjugating it by an absorbing word makes it stable under conjugation.

## Main results

* `Words.MoveSystem.exists_isBalanced_isCommutatorShape_hasNontrivialLoop`
* `Words.MoveSystem.IsCommutatorShape.isGoodShape`
* `Words.MoveSystem.isConjugationStable_conjugateShape`
* `Words.MoveSystem.exists_isBalanced_isGoodShape_isConjugationStable`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set
open scoped commutatorElement

namespace Singularity.Words

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ] {J J' : Type*} {N : ℕ} {B : Set κ}

/-- The two halves of a generic family on a sum, read from the right. -/
theorem isGenericFamilyOver_sum_iff_inr {α : J ⊕ J' → Fin N → κ} :
    IsGenericFamilyOver F B α ↔ IsGenericFamilyOver F B (fun j => α (.inr j)) ∧
      IsGenericFamilyOver F (B ∪ blockCoordinateRange fun j => α (.inr j))
        fun j => α (.inl j) := by
  rw [isGenericFamilyOver_sum_iff]
  exact ⟨fun ⟨ha, hb⟩ => ⟨hb.mono subset_union_left, IsGenericTupleOver.exchange ha hb⟩,
    fun ⟨hb, ha⟩ => ⟨ha.mono subset_union_left, IsGenericTupleOver.exchange hb ha⟩⟩

namespace MoveSystem

open Charts

variable {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {n : ℕ}
  {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- **The induction.** If `N` is not inside the `m`-th term of the upper central series of `W`,
then for `j + q = m` some balanced commutator shape of depth `j` has, at generic block constants,
a loop in `W` outside the `q`-th term. -/
theorem exists_isBalanced_isCommutatorShape_of_not_le [IsAlgClosed κ]
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i)
    (R : S.AdditiveFamily i₀ j₀) {y₀ : Y} {m : ℕ}
    (hm : ¬ genericConjugateSubgroup R {i₀} (S.grade y₀) ≤ upperCentralSeriesMap
      (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀)) m)
    (j q : ℕ) (e : j + q = m) :
    ∃ (J : Type) (_ : Fintype J) (sh : List (ShapeLetter I J)), IsBalanced sh ∧
      IsCommutatorShape R sh j ∧ ∃ α s γ,
        IsGenericFamilyOver F (S.defField (S.grade y₀) : Set κ) α ∧
        IsLegalLoop R (S.grade y₀) (sh.map (instantiate α s)) γ ∧
        γ ∈ genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀) ∧
        γ ∉ upperCentralSeriesMap
          (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀)) q := by
  have hξ : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure (S.defField (S.grade y₀)) :=
    (𝔸).subset_closure _ (subset_univ _)
  induction j generalizing q with
  | zero =>
    rw [show q = m by omega]
    have hsub : ¬ genericConjugateGenerators R {i₀} (S.grade y₀)
        (S.defField (S.grade y₀)) ⊆
          (upperCentralSeriesMap (genericConjugateSubgroup R {i | S.MovePreservesIndex i}
          (S.grade y₀)) m : Set (Equiv.Perm Y)) := fun h => hm ((Subgroup.closure_le _).2 h)
    obtain ⟨γ, hγ, hγq⟩ := not_subset.1 hsub
    have hγW := genericConjugateSubgroup_singleton_le (Subgroup.subset_closure hγ)
    obtain ⟨r, ℓ, _, rfl, a, b, ha, hb, hl⟩ := hγ
    have hz := algebraicIndependent_defField_runWord_conjugatingWord (R := R) (ℓ := ℓ) hξ ha hb
    obtain ⟨γ', hγ'⟩ :=
      exists_isLegalLoop_conjugateWord (R := R) (ℓ := ℓ) (t := .inr (b j₀)) ha trivial
        (R.rho_grade _ _)
    have hg : γ' = γ := hγ'.eq_of_runWord_base_eq hl (by
      rw [runWord_conjugateWord, runWord_conjugateWord]
      exact congrArg (runWord R (wordInv (conjugatingWord ℓ a))) (R.rho_mv _ _ hz).symm)
    refine ⟨Fin r, inferInstance, _, (isBalanced_inr true).sandwich _,
      isCommutatorShape_zero hinf ℓ, a, b j₀, γ, ha, ?_, hγW, hγq⟩
    simp only [List.map_append, map_instantiate_shapeInv, map_instantiate_blockWord, List.map_cons,
      List.map_nil]
    rw [← hg]
    exact hγ'
  | succ j ih =>
    obtain ⟨J, _, sh, hbal, hP, α, s, γ, hα, hl, hγW, hγq⟩ := ih (q + 1) (by omega)
    have hW := genericConjugateSubgroup_eq_closure (R := R)
      (T := {i | S.MovePreservesIndex i}) hinf (fun i hi => hi) hG
      ((S.defField_fin (S.grade y₀)).union (isRkFinite_blockCoordinateRange _ α))
      (subset_union_left.trans ((𝔸).subset_closure _ (subset_univ _)))
    obtain ⟨δ, hδ, hδq⟩ : ∃ δ ∈ genericConjugateGenerators R {i | S.MovePreservesIndex i}
        (S.grade y₀) ((S.defField (S.grade y₀) : Set κ) ∪ blockCoordinateRange α),
        ⁅γ, δ⁆ ∉ upperCentralSeriesMap
          (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀)) q := by
      by_contra! h
      exact hγq (mem_upperCentralSeriesMap_succ_of_commutator_mem hW hγW h)
    have hδW : δ ∈ genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀) := by
      rw [hW]
      exact Subgroup.subset_closure hδ
    obtain ⟨r, ℓ, i, hi, a, b, ha, hb, hδl⟩ := hδ
    refine ⟨J ⊕ (Fin r ⊕ Unit), inferInstance, commutatorShape sh ℓ i,
      isBalanced_commutatorShape sh ℓ i, isCommutatorShape_commutatorShape_succ hP hi,
      Sum.elim α (Sum.elim a fun _ => b), s, ⁅γ, δ⁆,
      isGenericFamilyOver_sum_iff.2 ⟨hα, isGenericFamilyOver_sum_iff.2
        ⟨ha, hb.comp (Prod.snd : Unit × Fin N → Fin N) Prod.snd_injective⟩⟩,
      isLegalLoop_commutatorShape hl hδl, ?_, hδq⟩
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hγW hδW) (inv_mem hγW)) (inv_mem hδW)

/-- **A nontrivial commutator shape.** If the moves compose and the connected subgroups are
nilpotent, then for some `m` the iterated commutators of level `m` of `N` in `W` are central, and
some balanced commutator shape of depth `m` has a nontrivial loop. -/
theorem exists_isBalanced_isCommutatorShape_hasNontrivialLoop [IsAlgClosed κ]
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i) (hN : S.ConnectedNilpotent)
    (R : S.AdditiveFamily i₀ j₀) :
    ∃ (m : ℕ) (J : Type) (_ : Fintype J) (sh : List (ShapeLetter I J)), IsBalanced sh ∧
      (∀ y, HasCentralIteratedCommutators (genericConjugateSubgroup R {i₀} (S.grade y))
        (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y)) m) ∧
      IsCommutatorShape R sh m ∧ HasNontrivialLoop R sh := by
  obtain ⟨-, y₀, -⟩ := R.rho_ne
  obtain ⟨m, hc, hm⟩ := exists_hasCentralIteratedCommutators_genericConjugateSubgroup (R := R)
    hinf hG hN y₀
  obtain ⟨J, _, sh, hbal, hP, α, s, γ, hα, hl, -, hγ⟩ :=
    exists_isBalanced_isCommutatorShape_of_not_le hinf hG R hm m 0 rfl
  exact ⟨m, J, inferInstance, sh, hbal, hc, hP,
    hasNontrivialLoop_of_ne_one hα hl fun h => hγ (h ▸ one_mem _)⟩

/-- **Central commutator shapes are good.** A commutator shape of depth `m` with a nontrivial loop
is good when the iterated commutators of level `m` of `N` in `W` are central: its runs are central
loops of `W`, and the moves that keep the graded data give loops of `W`. -/
theorem IsCommutatorShape.isGoodShape {sh : List (ShapeLetter I J)} {m : ℕ}
    (hc : ∀ y, HasCentralIteratedCommutators (genericConjugateSubgroup R {i₀} (S.grade y))
      (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y)) m)
    (hP : IsCommutatorShape R sh m) (hT : HasNontrivialLoop R sh) : IsGoodShape S R sh := by
  intro y α hα
  have run : ∀ {w γ}, IsLegalLoop R (S.grade y) w γ → ∀ {y'}, S.grade y' = S.grade y →
      runWord R w y' = γ y' ∧ S.grade (γ y') = S.grade y := fun {_ _} h {y'} q =>
    ⟨((h.1 y' q).2).symm, h.grade_apply q⟩
  obtain ⟨φ, zs, k1, k2, k3, k4, k5⟩ := hP y α hα
  obtain ⟨hcW, hcmul⟩ := hc y zs k1 k2
  refine ⟨fun t => ((k5 t).1 y rfl).1, fun t => ?_, fun s t => ?_, ?_, fun β hβ s t => ?_, ?_⟩
  · unfold evalShape
    rw [(run (k5 t) rfl).1]
    exact (run (k5 t) rfl).2
  · unfold evalShape
    rw [(run (k5 (s + t)) rfl).1, (run (k5 t) rfl).1, (run (k5 s) (run (k5 t) rfl).2).1, k4,
      hcmul _ (k3 s) _ (k3 t), Equiv.Perm.mul_apply]
  · obtain ⟨s, δ, hδ, hne⟩ := hT y α hα
    refine ⟨s, fun h => hne ?_⟩
    rw [hδ.eq_of_runWord_eq (k5 s) fun _ _ => rfl]
    refine Equiv.ext fun y' => ?_
    by_cases q : S.grade y' = S.grade y
    · obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' q.symm
      rw [Equiv.Perm.one_apply, ← (run (k5 s) q).1, ← (((k5 s).1 y rfl).1.smul_of_mem_Gp hg).2]
      exact congrArg (g • ·) h
    · exact (k5 s).2 y' q
  · obtain ⟨φ', zs', k1', k2', k3', -, k5'⟩ := hP y β hβ
    unfold evalShape
    rw [(run (k5' t) rfl).1, (run (k5 s) (run (k5' t) rfl).2).1, (run (k5 s) rfl).1,
      (run (k5' t) (run (k5 s) rfl).2).1, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
      ((hcW _ (k3 s)).2 _ ((hc y zs' k1' k2').1 _ (k3' t)).1).eq]
  · intro i hi b hb s
    have h1 : IsGenericFamilyOver F (S.defField (S.grade y) : Set κ)
        (Fin.elim0 : Fin 0 → Fin N → κ) := algebraicIndependent_empty_type
    have h2 : IsGenericTupleOver F ((S.defField (S.grade y) : Set κ) ∪
        blockCoordinateRange (Fin.elim0 : Fin 0 → Fin N → κ)) b := by
      refine (S.isLegal_iff_isGenericTupleOver.1 hb).of_subset_closure
        (union_subset ((𝔸).subset_closure _ (subset_univ _)) ?_)
      rintro _ ⟨⟨k, -⟩, -⟩
      exact k.elim0
    obtain ⟨δ, hδ⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R)
      (ℓ := Fin.elim0) (y₀ := y) hi ((𝔸).subset_closure _ (subset_univ _)) h1 h2
    have hδW : δ ∈ genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y) :=
      Subgroup.subset_closure ⟨0, Fin.elim0, i, hi, _, b, h1, h2, hδ⟩
    have hmv : ∀ {y'}, S.grade y' = S.grade y → δ y' = S.mv (i, true) b y' := fun q => by
      rw [← (run hδ q).1]
      simp only [conjugateWord, conjugatingWord_zero, wordInv_nil, List.nil_append,
        List.singleton_append, runWord_cons, runWord_nil, applyLetter]
    unfold evalShape
    rw [← hmv rfl, (run (k5 s) (run hδ rfl).2).1, (run (k5 s) rfl).1, ← hmv (run (k5 s) rfl).2,
      ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((hcW _ (k3 s)).2 _ hδW).eq]

/-- **Conjugating by an absorbing word.** The conjugate shape of a commutator shape by an
absorbing word is stable under conjugation. -/
theorem isConjugationStable_conjugateShape [Finite J] {u : List (I × Bool)}
    (hu : S.IsAbsorbingWord u) {sh : List (ShapeLetter I J)} {m : ℕ}
    (hP : IsCommutatorShape R sh m) : IsConjugationStable S R (conjugateShape u.get sh) := by
  intro B hB y hL i c hc hcB
  have h := fun β : J → Fin N → κ => hu i y c (B ∪ blockCoordinateRange β) hc
    (hB.union (isRkFinite_blockCoordinateRange _ β)) (hL.trans subset_union_left)
    (hcB.trans subset_union_left)
  have hw : ∀ (a : Fin u.length → Fin N → κ) (α : Fin u.length ⊕ J → Fin N → κ),
      (∀ y', S.grade y' = S.grade y → S.evalWord u a y' =
        S.evalWord u (fun k => α (.inl k)) (S.mv (i, true) c y')) →
      ∀ y', S.grade y' = S.grade y → runWord R (conjugatingWord u.get a) y' =
        runWord R (conjugatingWord u.get fun k => α (.inl k)) (S.mv (i, true) c y') :=
    fun a α h y' q => by
      rw [← evalWord_eq_runWord_conjugatingWord, ← evalWord_eq_runWord_conjugatingWord]
      exact h y' q
  refine ⟨fun α hα => ?_, fun α' hα' => ?_⟩
  · obtain ⟨hβ, ha⟩ := isGenericFamilyOver_sum_iff_inr.1 hα
    obtain ⟨a, ha', e⟩ := (h _).2 _ ha
    have hα' : IsGenericFamilyOver F B (Sum.elim a fun j => α (.inr j)) :=
      isGenericFamilyOver_sum_iff_inr.2 ⟨hβ, ha'⟩
    exact ⟨Sum.elim a fun j => α (.inr j), hα', fun s y' q =>
      evalShape_conjugateShape_mv hP hc hL hcB hα hα' rfl (hw a α e) s q⟩
  · obtain ⟨hβ, ha⟩ := isGenericFamilyOver_sum_iff_inr.1 hα'
    obtain ⟨a, ha', e⟩ := (h _).1 _ ha
    have hα : IsGenericFamilyOver F B (Sum.elim a fun j => α' (.inr j)) :=
      isGenericFamilyOver_sum_iff_inr.2 ⟨hβ, ha'⟩
    exact ⟨Sum.elim a fun j => α' (.inr j), hα, fun s y' q =>
      evalShape_conjugateShape_mv hP hc hL hcB hα hα' rfl
        (hw _ (Sum.elim a fun j => α' (.inr j)) e) s q⟩

/-- Renaming the block constants along a bijection keeps stability under conjugation. -/
theorem _root_.Singularity.Words.IsConjugationStable.map_reindex
    {sh : List (ShapeLetter I J)}
    (h : IsConjugationStable S R sh) (e : J ≃ J') :
    IsConjugationStable S R (sh.map (ShapeLetter.reindex e)) := by
  have hs : ∀ (α : J' → Fin N → κ) s y,
      evalShape R (sh.map (ShapeLetter.reindex e)) α s y =
        evalShape R sh (fun j => α (e j)) s y := fun α s y => by
    simp only [evalShape, map_instantiate_reindex]
  intro B hB y hL i c hc hcB
  obtain ⟨h1, h2⟩ := h B hB y hL i c hc hcB
  refine ⟨fun α hα => ?_, fun α' hα' => ?_⟩
  · obtain ⟨α', hα', h'⟩ := h1 _ (hα.comp e.injective)
    refine ⟨fun j => α' (e.symm j), hα'.comp e.symm.injective, fun s y' q => ?_⟩
    rw [hs, hs]
    simpa only [Equiv.symm_apply_apply] using h' s y' q
  · obtain ⟨α, hα, h'⟩ := h2 _ (hα'.comp e.injective)
    refine ⟨fun j => α (e.symm j), hα.comp e.symm.injective, fun s y' q => ?_⟩
    rw [hs, hs]
    simpa only [Equiv.symm_apply_apply] using h' s y' q

/-- **Good shapes exist.** If the moves compose and the connected subgroups are nilpotent, some
balanced shape is good and stable under conjugation. -/
theorem exists_isBalanced_isGoodShape_isConjugationStable [IsAlgClosed κ]
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i) (hN : S.ConnectedNilpotent)
    (R : S.AdditiveFamily i₀ j₀) :
    ∃ (M : ℕ) (sh : Shape I M),
      IsBalanced sh ∧ IsGoodShape S R sh ∧ IsConjugationStable S R sh := by
  obtain ⟨m, J, _, sh, hbal, hc, hP, hT⟩ :=
    exists_isBalanced_isCommutatorShape_hasNontrivialLoop hinf hG hN R
  obtain ⟨u, hu⟩ := S.exists_isAbsorbingWord hinf hG
  obtain ⟨hP', hT'⟩ := isCommutatorShape_conjugateShape hinf hG hP hT u.get
  let e := Fintype.equivFin (Fin u.length ⊕ J)
  obtain ⟨hP'', hT''⟩ := isCommutatorShape_and_hasNontrivialLoop_reindex hP' hT' e
  exact ⟨_, _, (hbal.conjugateShape u.get).map_reindex e, hP''.isGoodShape hc hT'',
    (isConjugationStable_conjugateShape hu hP).map_reindex e⟩

end MoveSystem

end Singularity.Words
