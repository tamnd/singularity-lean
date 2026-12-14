/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.FiberAction

/-!
# Running words of letters, and the loops they give

Item Θ2e-1 of issue #1435. Fix an additive family `R` behind the letter `(i₀, true)`. A letter
`(l, c)` moves a class by `mv l c`, a letter `ρ t` moves it by `R.rho t`, and a word applies its
letters from left to right. A word is legal at `y` when each move letter meets a legal tuple at
the class it is applied to.

Legality and the run see only the fibre of `grade`. An element of `Gp` carries a legal word to a
legal word and commutes with its run, and any group element does the same once the parameters are
moved by `res`. Reading the inverse letters backwards undoes a legal word.

A legal loop at `x : Ξ` is a permutation of `Y` that runs one legal word on every class over `x`
and fixes all other classes. Concatenating words multiplies loops (in reverse order, since words
run left to right), the inverse word gives the inverse loop, and conjugating by a word conjugates
the loop.

## Main definitions

* `Words.MoveSystem.applyLetter`, `Words.MoveSystem.runWord`: a letter, and a word, acting on
  classes.
* `Words.MoveSystem.IsLegalLetter`, `Words.MoveSystem.IsLegalWord`: legality.
* `Words.MoveSystem.AgreesOnFiber`: the permutation `P` runs `w` on the fibre through `y₀`.
* `Words.MoveSystem.IsLegalLoop`: legal loops at graded data `x`.
* `Words.MoveSystem.permConj`: the map `γ ↦ g γ g⁻¹` on permutations of the classes.

## Main results

* `Words.MoveSystem.IsLegalWord.smul`, `Words.MoveSystem.IsLegalWord.of_grade_eq`: equivariance,
  and independence of the starting class within a fibre.
* `Words.MoveSystem.IsLegalWord.wordInv`: the inverse word undoes a legal word.
* `Words.MoveSystem.exists_isLegalLoop`: a legal word whose run stays in its fibre has a legal
  loop.
* `Words.MoveSystem.IsLegalLoop.append`, `.inv`, `.conj`, `.smul`: loops of concatenated,
  inverse, conjugated and moved words.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words.MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

/-- Under its letter `(i₀, true)`, an additive family keeps the graded data. -/
theorem movePreservesIndex_of_additiveFamily (R : S.AdditiveFamily i₀ j₀) :
    S.MovePreservesIndex i₀ := by
  intro y c hc
  rw [R.rho_mv y c hc]
  exact R.rho_grade (c j₀) y

/-- One letter acting on classes: `(l, c)` by the move `mv l c`, and `ρ t` by `R.rho t`. -/
def applyLetter (R : S.AdditiveFamily i₀ j₀) : Letter I κ N → Y → Y
  | .inl (l, b), x => S.mv l b x
  | .inr a, x => R.rho a x

/-- Legality of one letter at a class: a move letter needs a legal tuple there, and an additive
letter is always legal. -/
def IsLegalLetter (S : MoveSystem F κ 𝒜 Y Ξ I N n) : Letter I κ N → Y → Prop
  | .inl (_, b), x => S.IsLegal x b
  | .inr _, _ => True

/-- Running a word on a class. The first letter acts first. -/
def runWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Y
  | [], x => x
  | a :: v, x => runWord R v (applyLetter R a x)

/-- Legality of a word at a class: every letter is legal at the class the run has reached when
that letter acts. -/
def IsLegalWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Prop
  | [], _ => True
  | a :: v, x => IsLegalLetter S a x ∧ IsLegalWord R v (applyLetter R a x)

variable {R : S.AdditiveFamily i₀ j₀} {w w' u : List (Letter I κ N)} {y y' y₀ : Y}
  {t : Letter I κ N} {x : Ξ} {γ γ' P : Equiv.Perm Y}

theorem runWord_nil (y : Y) : runWord R [] y = y :=
  rfl

theorem runWord_cons (t : Letter I κ N) (w : List (Letter I κ N)) (y : Y) :
    runWord R (t :: w) y = runWord R w (applyLetter R t y) :=
  rfl

theorem runWord_append (w w' : List (Letter I κ N)) (y : Y) :
    runWord R (w ++ w') y = runWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => exact rfl
  | cons a v ih => exact ih (applyLetter R a y)

theorem isLegalWord_append :
    IsLegalWord R (w ++ w') y ↔ IsLegalWord R w y ∧ IsLegalWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => simp only [List.nil_append, IsLegalWord, runWord_nil, true_and]
  | cons a v ih => simp only [List.cons_append, IsLegalWord, runWord_cons, ih, and_assoc]

theorem applyLetter_smul (g : 𝒜) (h : IsLegalLetter S t y) :
    IsLegalLetter S (t.map (S.res g)) (g • y) ∧
      g • applyLetter R t y = applyLetter R (t.map (S.res g)) (g • y) := by
  match t, h with
  | .inl (l, b), hb => exact ⟨IsLegal.smul hb g, S.mv_smul g l b y hb⟩
  | .inr a, _ => exact ⟨trivial, R.rho_smul g a y⟩

/-- Moving the class by `g` and the parameters by `res g` keeps a word legal and commutes with
its run. -/
theorem IsLegalWord.smul (g : 𝒜) (h : IsLegalWord R w y) :
    IsLegalWord R (w.map (Letter.map (S.res g))) (g • y) ∧
      g • runWord R w y = runWord R (w.map (Letter.map (S.res g))) (g • y) := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons a v ih =>
    have hl := applyLetter_smul (R := R) g h.1
    have hv := ih h.2
    rw [hl.2] at hv
    simp only [List.map_cons, IsLegalWord, runWord_cons]
    exact ⟨⟨hl.1, hv.1⟩, hv.2⟩

theorem IsLegalWord.smul_of_mem_Gp {g : 𝒜} (hg : g ∈ S.Gp) (h : IsLegalWord R w y) :
    IsLegalWord R w (g • y) ∧ g • runWord R w y = runWord R w (g • y) := by
  have hw : w.map (Letter.map (S.res g)) = w := by
    rw [S.Gp_res g hg]
    exact (List.map_congr_left fun a _ => Letter.map_one a).trans (List.map_id w)
  simpa only [hw] using h.smul g

/-- A word legal at one class is legal at every class of its fibre, and the runs from that fibre
end in a single fibre. -/
theorem IsLegalWord.of_grade_eq (h : IsLegalWord R w y) (e : S.grade y' = S.grade y) :
    IsLegalWord R w y' ∧ S.grade (runWord R w y') = S.grade (runWord R w y) := by
  obtain ⟨g, hg, hy⟩ := S.Gp_trans y y' e.symm
  have key := h.smul_of_mem_Gp hg
  rw [hy] at key
  refine ⟨key.1, ?_⟩
  rw [← key.2]
  exact S.grade_smul_of_mem_Gp hg _

theorem applyLetter_inv (h : IsLegalLetter S t y) :
    IsLegalLetter S t.inv (applyLetter R t y) ∧ applyLetter R t.inv (applyLetter R t y) = y := by
  match t, h with
  | .inl ((i, ε), b), hb => exact ⟨S.legal_mv (i, ε) b y hb, S.mv_inv i ε b y hb⟩
  | .inr a, _ =>
    refine ⟨trivial, ?_⟩
    show R.rho (-a) (R.rho a y) = y
    rw [← R.rho_add, neg_add_cancel, R.rho_zero]

/-- After a legal word, the inverse word is legal and brings the class back. -/
theorem IsLegalWord.wordInv (h : IsLegalWord R w y) :
    IsLegalWord R (Words.wordInv w) (runWord R w y) ∧
      runWord R (Words.wordInv w) (runWord R w y) = y := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons a v ih =>
    obtain ⟨hv1, hv2⟩ := ih h.2
    obtain ⟨hl1, hl2⟩ := applyLetter_inv (R := R) h.1
    rw [wordInv_cons, isLegalWord_append, runWord_append]
    simp only [runWord_cons, runWord_nil, IsLegalWord, hv2, and_true]
    exact ⟨⟨hv1, hl1⟩, hl2⟩

theorem IsLegalWord.wordInv_of_grade_eq (h : IsLegalWord R w y)
    (e : S.grade y' = S.grade (runWord R w y)) :
    IsLegalWord R (Words.wordInv w) y' ∧ S.grade (runWord R (Words.wordInv w) y') = S.grade y ∧
      runWord R w (runWord R (Words.wordInv w) y') = y' := by
  have hinv := h.wordInv
  obtain ⟨hl, hg⟩ := hinv.1.of_grade_eq e
  refine ⟨hl, ?_, ?_⟩
  · rw [hg, hinv.2]
  · simpa only [wordInv_wordInv] using hl.wordInv.2

/-- `P` agrees with the run of `w` at every class in the fibre of `grade` through `y₀`. -/
def AgreesOnFiber (R : S.AdditiveFamily i₀ j₀) (w : List (Letter I κ N)) (y₀ : Y)
    (P : Equiv.Perm Y) : Prop :=
  ∀ y, S.grade y = S.grade y₀ → P y = runWord R w y

theorem exists_agreesOnFiber (h : IsLegalWord R w y₀) : ∃ P, AgreesOnFiber R w y₀ P ∧
    ∀ y, S.grade y ≠ S.grade y₀ → S.grade y ≠ S.grade (runWord R w y₀) → P y = y := by
  classical
  have fwd : ∀ y, S.grade y = S.grade y₀ →
      S.grade (runWord R w y) = S.grade (runWord R w y₀) ∧
        runWord R (Words.wordInv w) (runWord R w y) = y := fun y e =>
    ⟨(h.of_grade_eq e).2, (h.of_grade_eq e).1.wordInv.2⟩
  have bwd : ∀ y, S.grade y = S.grade (runWord R w y₀) →
      S.grade (runWord R (Words.wordInv w) y) = S.grade y₀ ∧
        runWord R w (runWord R (Words.wordInv w) y) = y := fun y e =>
    ⟨(h.wordInv_of_grade_eq e).2.1, (h.wordInv_of_grade_eq e).2.2⟩
  -- forward: run `w` on the source fibre, and its inverse on the target fibre
  let f : Y → Y := fun y => if S.grade y = S.grade y₀ then runWord R w y
    else if S.grade y = S.grade (runWord R w y₀) then runWord R (Words.wordInv w) y else y
  -- backward: the same two runs, testing the target fibre first
  let f' : Y → Y := fun y => if S.grade y = S.grade (runWord R w y₀) then
      runWord R (Words.wordInv w) y
    else if S.grade y = S.grade y₀ then runWord R w y else y
  have hf'f : ∀ y, f' (f y) = y := by
    intro y
    by_cases e : S.grade y = S.grade y₀
    · obtain ⟨h1, h2⟩ := fwd y e
      simp only [f, f', ite_eq_left e, ite_eq_left h1, h2]
    · by_cases e' : S.grade y = S.grade (runWord R w y₀)
      · obtain ⟨h1, h2⟩ := bwd y e'
        have hne : S.grade (runWord R (Words.wordInv w) y) ≠ S.grade (runWord R w y₀) :=
          fun q => e (e'.trans (q.symm.trans h1))
        simp only [f, f', ite_eq_right e, ite_eq_left e', ite_eq_right hne, ite_eq_left h1, h2]
      · simp only [f, f', ite_eq_right e, ite_eq_right e']
  have hff' : ∀ y, f (f' y) = y := by
    intro y
    by_cases e' : S.grade y = S.grade (runWord R w y₀)
    · obtain ⟨h1, h2⟩ := bwd y e'
      simp only [f, f', ite_eq_left e', ite_eq_left h1, h2]
    · by_cases e : S.grade y = S.grade y₀
      · obtain ⟨h1, h2⟩ := fwd y e
        have hne : S.grade (runWord R w y) ≠ S.grade y₀ :=
          fun q => e' (e.trans (q.symm.trans h1))
        simp only [f, f', ite_eq_right e', ite_eq_left e, ite_eq_right hne, ite_eq_left h1, h2]
      · simp only [f, f', ite_eq_right e', ite_eq_right e]
  refine ⟨⟨f, f', hf'f, hff'⟩, fun y e => ite_eq_left e, fun y e e' => ?_⟩
  show f y = y
  simp only [f, ite_eq_right e, ite_eq_right e']

theorem AgreesOnFiber.wordInv (h : IsLegalWord R w y₀) (hP : AgreesOnFiber R w y₀ P) :
    AgreesOnFiber R (Words.wordInv w) (runWord R w y₀) P⁻¹ := fun y e => by
  obtain ⟨-, hy, hrun⟩ := h.wordInv_of_grade_eq e
  rw [Equiv.Perm.inv_eq_iff_eq, hP _ hy, hrun]

/-- `γ` is a legal loop at `x` for the word `w`: at each class over `x` the word is legal and `γ`
is its run, and `γ` fixes every class over other graded data. -/
def IsLegalLoop (R : S.AdditiveFamily i₀ j₀) (x : Ξ) (w : List (Letter I κ N))
    (γ : Equiv.Perm Y) : Prop :=
  (∀ y, S.grade y = x → IsLegalWord R w y ∧ γ y = runWord R w y) ∧
    ∀ y, S.grade y ≠ x → γ y = y

theorem IsLegalLoop.grade_apply (h : IsLegalLoop R x w γ) (e : S.grade y = x) :
    S.grade (γ y) = x := by
  by_contra hne
  have hfix := h.2 (γ y) hne
  rw [γ.injective hfix] at hne
  exact hne e

/-- A legal word whose run comes back to its own fibre gives a legal loop. -/
theorem exists_isLegalLoop (h : IsLegalWord R w y₀) (e : S.grade (runWord R w y₀) = S.grade y₀) :
    ∃ γ, IsLegalLoop R (S.grade y₀) w γ := by
  obtain ⟨P, hP, hfix⟩ := exists_agreesOnFiber h
  refine ⟨P, fun y q => ⟨(h.of_grade_eq q).1, hP y q⟩, fun y q => hfix y q ?_⟩
  rwa [e]

theorem IsLegalLoop.eq_of_runWord_eq (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ')
    (e : ∀ y, S.grade y = x → runWord R w y = runWord R w' y) : γ = γ' := by
  refine Equiv.ext fun y => ?_
  by_cases q : S.grade y = x
  · rw [(h.1 y q).2, e y q, (h'.1 y q).2]
  · rw [h.2 y q, h'.2 y q]

theorem IsLegalLoop.eq_of_runWord_base_eq (h : IsLegalLoop R (S.grade y₀) w γ)
    (h' : IsLegalLoop R (S.grade y₀) w' γ') (e : runWord R w y₀ = runWord R w' y₀) : γ = γ' := by
  apply h.eq_of_runWord_eq h'
  intro y q
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y₀ y q.symm
  have h1 := ((h.1 y₀ rfl).1.smul_of_mem_Gp hg).2
  have h2 := ((h'.1 y₀ rfl).1.smul_of_mem_Gp hg).2
  rw [← h1, ← h2, e]

theorem IsLegalLoop.append (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ') :
    IsLegalLoop R x (w ++ w') (γ' * γ) := by
  constructor
  · intro y q
    obtain ⟨hw, hγ⟩ := h.1 y q
    obtain ⟨hw', hγ'⟩ := h'.1 (γ y) (h.grade_apply q)
    rw [hγ] at hw' hγ'
    refine ⟨isLegalWord_append.2 ⟨hw, hw'⟩, ?_⟩
    rw [Equiv.Perm.mul_apply, hγ, hγ', runWord_append]
  · intro y q
    rw [Equiv.Perm.mul_apply, h.2 y q, h'.2 y q]

theorem IsLegalLoop.inv (h : IsLegalLoop R x w γ) : IsLegalLoop R x (Words.wordInv w) γ⁻¹ := by
  constructor
  · intro y q
    obtain ⟨hw, hγ⟩ := h.1 y q
    have e : S.grade y = S.grade (runWord R w y) := by rw [← hγ, h.grade_apply q, q]
    have hfib : AgreesOnFiber R w y γ := fun z hz => (h.1 z (hz.trans q)).2
    exact ⟨(hw.wordInv_of_grade_eq e).1, AgreesOnFiber.wordInv hw hfib y e⟩
  · intro y q
    rw [Equiv.Perm.inv_eq_iff_eq, h.2 y q]

theorem IsLegalLoop.conj (hu : IsLegalWord R u y₀) (hP : AgreesOnFiber R u y₀ P)
    (h : IsLegalLoop R (S.grade (runWord R u y₀)) w γ) :
    IsLegalLoop R (S.grade y₀) (u ++ (w ++ Words.wordInv u)) (P⁻¹ * γ * P) := by
  have hback := AgreesOnFiber.wordInv hu hP
  constructor
  · intro y q
    obtain ⟨hu', hgr⟩ := hu.of_grade_eq q
    obtain ⟨hw, hγ⟩ := h.1 _ hgr
    have hγgr := h.grade_apply hgr
    have hinv := hu.wordInv_of_grade_eq hγgr
    rw [isLegalWord_append, isLegalWord_append, runWord_append, runWord_append, ← hγ,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hP y q]
    exact ⟨⟨hu', hw, hinv.1⟩, hback _ hγgr⟩
  · intro y q
    have hne : S.grade (P y) ≠ S.grade (runWord R u y₀) := by
      intro e
      apply q
      have hy := hback (P y) e
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hy
      rw [hy]
      exact (hu.wordInv_of_grade_eq e).2.1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.2 _ hne, ← Equiv.Perm.mul_apply,
      inv_mul_cancel, Equiv.Perm.one_apply]

/-- Conjugation by a group element, on permutations of the classes. -/
def permConj (g : 𝒜) : Equiv.Perm Y ≃* Equiv.Perm Y :=
  MulAut.conj (MulAction.toPermHom 𝒜 Y g)

theorem permConj_apply (g : 𝒜) (γ : Equiv.Perm Y) (y : Y) : permConj g γ y = g • γ (g⁻¹ • y) :=
  rfl

theorem permConj_permConj_inv (g : 𝒜) (γ : Equiv.Perm Y) : permConj g (permConj g⁻¹ γ) = γ := by
  refine Equiv.ext fun y => ?_
  rw [permConj_apply, permConj_apply, inv_inv, smul_inv_smul, smul_inv_smul]

/-- Moving the graded data by `g`, the parameters by `res g` and the loop by conjugation gives
a legal loop again. -/
theorem IsLegalLoop.smul (g : 𝒜) (h : IsLegalLoop R x w γ) :
    IsLegalLoop R (g • x) (w.map (Letter.map (S.res g))) (permConj g γ) := by
  constructor
  · intro y q
    have q' : S.grade (g⁻¹ • y) = x := by rw [S.grade_smul, q, inv_smul_smul]
    obtain ⟨hw, hγ⟩ := h.1 _ q'
    obtain ⟨hw', hrun⟩ := hw.smul g
    rw [smul_inv_smul] at hw' hrun
    exact ⟨hw', by rw [permConj_apply, hγ, hrun]⟩
  · intro y q
    have q' : S.grade (g⁻¹ • y) ≠ x := fun e => q (by rw [← e, ← S.grade_smul, smul_inv_smul])
    rw [permConj_apply, h.2 _ q', smul_inv_smul]

end Singularity.Words.MoveSystem
