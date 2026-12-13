/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.FiberAction

/-!
# Legal words and legal loops

Item Θ2e-1 of issue #1435. A word of letters runs on classes: a move letter acts by `mv`, and an additive letter `ρ t` acts by the additive family. A word is legal at `y` when every move letter has a legal tuple at the class it acts on. A legal word runs the same way on every class of a fibre of `grade`, its inverse word undoes it, and the group moves legal words. A legal loop at graded data `x` is a permutation of the classes that is the run of a legal word on the classes over `x` and the identity elsewhere. Legal loops compose, invert and conjugate as words do.

## Main definitions

* `Words.MoveSystem.runWord`, `Words.MoveSystem.IsLegalWord`: the run of a word and legal words.
* `Words.MoveSystem.AgreesOnFiber`: a permutation that is the run of a word on the fibre through a class.
* `Words.MoveSystem.IsLegalLoop`: a legal loop at graded data `x`.
* `Words.MoveSystem.permConj`: conjugation of permutations of the classes by the group.

## Main results

* `Words.MoveSystem.IsLegalWord.smul`, `Words.MoveSystem.IsLegalWord.of_grade_eq`: the group moves legal words, and a legal word is legal on the whole fibre.
* `Words.MoveSystem.IsLegalWord.wordInv`: the inverse word undoes a legal word.
* `Words.MoveSystem.exists_isLegalLoop`: a legal word that returns to its fibre gives a legal loop.
* `Words.MoveSystem.IsLegalLoop.append`, `Words.MoveSystem.IsLegalLoop.inv`, `Words.MoveSystem.IsLegalLoop.conj`, `Words.MoveSystem.IsLegalLoop.smul`: legal loops compose, invert, conjugate and move.
-/

open Set

namespace Singularity.Words.MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}

/-- The move `(i₀, true)` of an additive family keeps the graded data. -/
theorem movePreservesIndex_of_additiveFamily (R : S.AdditiveFamily i₀ j₀) : S.MovePreservesIndex i₀ :=
  fun y c h => by rw [R.rho_mv y c h, R.rho_grade]

/-- The action of a letter: a move letter acts by `mv`, and `ρ t` by the additive family. -/
def applyLetter (R : S.AdditiveFamily i₀ j₀) : Letter I κ N → Y → Y
  | .inl (l, c), y => S.mv l c y
  | .inr t, y => R.rho t y

/-- A letter is legal at `y` when it is an additive letter, or a move letter with a legal tuple. -/
def IsLegalLetter (S : MoveSystem F κ 𝒜 Y Ξ I N n) : Letter I κ N → Y → Prop
  | .inl (_, c), y => S.IsLegal y c
  | .inr _, _ => True

/-- The run of a word, from left to right. -/
def runWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Y
  | [], y => y
  | t :: w, y => runWord R w (applyLetter R t y)

/-- A word is legal at `y` when each letter is legal at the class it acts on. -/
def IsLegalWord (R : S.AdditiveFamily i₀ j₀) : List (Letter I κ N) → Y → Prop
  | [], _ => True
  | t :: w, y => IsLegalLetter S t y ∧ IsLegalWord R w (applyLetter R t y)

variable {R : S.AdditiveFamily i₀ j₀} {w w' u : List (Letter I κ N)} {y y' y₀ : Y} {t : Letter I κ N}
  {x : Ξ} {γ γ' P : Equiv.Perm Y}

theorem runWord_nil (y : Y) : runWord R [] y = y :=
  rfl

theorem runWord_cons (t : Letter I κ N) (w : List (Letter I κ N)) (y : Y) :
    runWord R (t :: w) y = runWord R w (applyLetter R t y) :=
  rfl

theorem runWord_append (w w' : List (Letter I κ N)) (y : Y) :
    runWord R (w ++ w') y = runWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => rfl
  | cons t w ih => exact ih _

theorem isLegalWord_append :
    IsLegalWord R (w ++ w') y ↔ IsLegalWord R w y ∧ IsLegalWord R w' (runWord R w y) := by
  induction w generalizing y with
  | nil => simp [IsLegalWord, runWord]
  | cons t w ih => simp [IsLegalWord, runWord, ih, and_assoc]

theorem applyLetter_smul (g : 𝒜) (h : IsLegalLetter S t y) :
    IsLegalLetter S (t.map (S.res g)) (g • y) ∧
      g • applyLetter R t y = applyLetter R (t.map (S.res g)) (g • y) := by
  rcases t with ⟨l, c⟩ | t
  · exact ⟨IsLegal.smul h g, S.mv_smul g l c y h⟩
  · exact ⟨trivial, R.rho_smul g t y⟩

/-- The group moves legal words. -/
theorem IsLegalWord.smul (g : 𝒜) (h : IsLegalWord R w y) :
    IsLegalWord R (w.map (Letter.map (S.res g))) (g • y) ∧
      g • runWord R w y = runWord R (w.map (Letter.map (S.res g))) (g • y) := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := applyLetter_smul (R := R) g h.1
    obtain ⟨h3, h4⟩ := ih h.2
    simp only [List.map_cons, IsLegalWord, runWord, ← h2]
    exact ⟨⟨h1, h3⟩, h4⟩

theorem IsLegalWord.smul_of_mem_Gp {g : 𝒜} (hg : g ∈ S.Gp) (h : IsLegalWord R w y) :
    IsLegalWord R w (g • y) ∧ g • runWord R w y = runWord R w (g • y) := by
  have := h.smul g
  rwa [S.Gp_res g hg, show Letter.map (1 : κ ≃ₐ[F] κ) = (id : Letter I κ N → Letter I κ N) from
    funext Letter.map_one, List.map_id] at this

/-- A legal word is legal on the whole fibre of `grade`, and ends in one fibre. -/
theorem IsLegalWord.of_grade_eq (h : IsLegalWord R w y) (e : S.grade y' = S.grade y) :
    IsLegalWord R w y' ∧ S.grade (runWord R w y') = S.grade (runWord R w y) := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' e.symm
  obtain ⟨h1, h2⟩ := h.smul_of_mem_Gp hg
  exact ⟨h1, by rw [← h2, S.grade_smul_of_mem_Gp hg]⟩

theorem applyLetter_inv (h : IsLegalLetter S t y) :
    IsLegalLetter S t.inv (applyLetter R t y) ∧ applyLetter R t.inv (applyLetter R t y) = y := by
  rcases t with ⟨⟨i, ε⟩, c⟩ | t
  · exact ⟨S.legal_mv _ c y h, S.mv_inv i ε c y h⟩
  · refine ⟨trivial, ?_⟩
    change R.rho (-t) (R.rho t y) = y
    rw [← R.rho_add, neg_add_cancel, R.rho_zero]

/-- The inverse word undoes a legal word. -/
theorem IsLegalWord.wordInv (h : IsLegalWord R w y) :
    IsLegalWord R (Words.wordInv w) (runWord R w y) ∧ runWord R (Words.wordInv w) (runWord R w y) = y := by
  induction w generalizing y with
  | nil => exact ⟨trivial, rfl⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := applyLetter_inv (R := R) h.1
    obtain ⟨h3, h4⟩ := ih h.2
    simp only [wordInv_cons, isLegalWord_append, runWord_append, IsLegalWord, runWord, h4]
    exact ⟨⟨h3, h1, trivial⟩, h2⟩

theorem IsLegalWord.wordInv_of_grade_eq (h : IsLegalWord R w y) (e : S.grade y' = S.grade (runWord R w y)) :
    IsLegalWord R (Words.wordInv w) y' ∧ S.grade (runWord R (Words.wordInv w) y') = S.grade y ∧
      runWord R w (runWord R (Words.wordInv w) y') = y' := by
  obtain ⟨h1, h2⟩ := h.wordInv.1.of_grade_eq e
  have := h1.wordInv.2
  rw [wordInv_wordInv] at this
  exact ⟨h1, by rw [h2, h.wordInv.2], this⟩

/-- The permutation `P` is the run of `w` on the fibre of `grade` through `y₀`. -/
def AgreesOnFiber (R : S.AdditiveFamily i₀ j₀) (w : List (Letter I κ N)) (y₀ : Y) (P : Equiv.Perm Y) :
    Prop :=
  ∀ y, S.grade y = S.grade y₀ → P y = runWord R w y

theorem exists_agreesOnFiber (h : IsLegalWord R w y₀) : ∃ P, AgreesOnFiber R w y₀ P ∧
    ∀ y, S.grade y ≠ S.grade y₀ → S.grade y ≠ S.grade (runWord R w y₀) → P y = y := by
  classical
  refine ⟨⟨fun y => if S.grade y = S.grade y₀ then runWord R w y else
      if S.grade y = S.grade (runWord R w y₀) then runWord R (Words.wordInv w) y else y,
    fun y => if S.grade y = S.grade (runWord R w y₀) then runWord R (Words.wordInv w) y else
      if S.grade y = S.grade y₀ then runWord R w y else y, fun y => ?_, fun y => ?_⟩,
    fun y e => ite_eq_left e, fun y e e' => (ite_eq_right e).trans (ite_eq_right e')⟩
  · by_cases e : S.grade y = S.grade y₀
    · simp only [ite_eq_left e, ite_eq_left (h.of_grade_eq e).2, (h.of_grade_eq e).1.wordInv.2]
    · by_cases e' : S.grade y = S.grade (runWord R w y₀)
      · obtain ⟨-, h2, h3⟩ := h.wordInv_of_grade_eq e'
        have : ¬ S.grade (runWord R (Words.wordInv w) y) = S.grade (runWord R w y₀) :=
          fun q => e (by rw [e', ← q, h2])
        simp only [ite_eq_right e, ite_eq_left e', ite_eq_right this, ite_eq_left h2, h3]
      · simp only [ite_eq_right e, ite_eq_right e']
  · by_cases e' : S.grade y = S.grade (runWord R w y₀)
    · obtain ⟨-, h2, h3⟩ := h.wordInv_of_grade_eq e'
      simp only [ite_eq_left e', ite_eq_left h2, h3]
    · by_cases e : S.grade y = S.grade y₀
      · have : ¬ S.grade (runWord R w y) = S.grade y₀ := fun q => e' (by rw [e, ← q, (h.of_grade_eq e).2])
        simp only [ite_eq_right e', ite_eq_left e, ite_eq_right this, ite_eq_left (h.of_grade_eq e).2,
          (h.of_grade_eq e).1.wordInv.2]
      · simp only [ite_eq_right e, ite_eq_right e']

theorem AgreesOnFiber.wordInv (h : IsLegalWord R w y₀) (hP : AgreesOnFiber R w y₀ P) :
    AgreesOnFiber R (Words.wordInv w) (runWord R w y₀) P⁻¹ := by
  intro y e
  obtain ⟨-, h2, h3⟩ := h.wordInv_of_grade_eq e
  rw [Equiv.Perm.inv_eq_iff_eq, hP _ h2, h3]

/-- A legal loop at `x`: the run of the legal word `w` on the classes over `x`, and the identity on the other classes. -/
def IsLegalLoop (R : S.AdditiveFamily i₀ j₀) (x : Ξ) (w : List (Letter I κ N)) (γ : Equiv.Perm Y) : Prop :=
  (∀ y, S.grade y = x → IsLegalWord R w y ∧ γ y = runWord R w y) ∧ ∀ y, S.grade y ≠ x → γ y = y

theorem IsLegalLoop.grade_apply (h : IsLegalLoop R x w γ) (e : S.grade y = x) : S.grade (γ y) = x := by
  by_contra q
  exact q (by rw [γ.injective (h.2 _ q), e])

/-- A legal word that returns to its fibre gives a legal loop. -/
theorem exists_isLegalLoop (h : IsLegalWord R w y₀) (e : S.grade (runWord R w y₀) = S.grade y₀) :
    ∃ γ, IsLegalLoop R (S.grade y₀) w γ := by
  obtain ⟨P, h1, h2⟩ := exists_agreesOnFiber h
  exact ⟨P, fun y q => ⟨(h.of_grade_eq q).1, h1 y q⟩, fun y q => h2 y q (e ▸ q)⟩

theorem IsLegalLoop.eq_of_runWord_eq (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ')
    (e : ∀ y, S.grade y = x → runWord R w y = runWord R w' y) : γ = γ' := by
  ext y
  by_cases q : S.grade y = x
  · rw [(h.1 y q).2, (h'.1 y q).2, e y q]
  · rw [h.2 y q, h'.2 y q]

theorem IsLegalLoop.eq_of_runWord_base_eq (h : IsLegalLoop R (S.grade y₀) w γ)
    (h' : IsLegalLoop R (S.grade y₀) w' γ') (e : runWord R w y₀ = runWord R w' y₀) : γ = γ' := by
  refine h.eq_of_runWord_eq h' fun y q => ?_
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y₀ y q.symm
  rw [← ((h.1 y₀ rfl).1.smul_of_mem_Gp hg).2, ← ((h'.1 y₀ rfl).1.smul_of_mem_Gp hg).2, e]

theorem IsLegalLoop.append (h : IsLegalLoop R x w γ) (h' : IsLegalLoop R x w' γ') :
    IsLegalLoop R x (w ++ w') (γ' * γ) := by
  refine ⟨fun y q => ?_, fun y q => by rw [Equiv.Perm.mul_apply, h.2 y q, h'.2 y q]⟩
  obtain ⟨h1, h2⟩ := h.1 y q
  obtain ⟨h3, h4⟩ := h'.1 _ (h.grade_apply q)
  rw [isLegalWord_append, runWord_append, ← h2]
  exact ⟨⟨h1, h3⟩, h4⟩

theorem IsLegalLoop.inv (h : IsLegalLoop R x w γ) : IsLegalLoop R x (Words.wordInv w) γ⁻¹ := by
  refine ⟨fun y q => ?_, fun y q => by rw [Equiv.Perm.inv_eq_iff_eq, h.2 y q]⟩
  obtain ⟨h1, h2⟩ := h.1 y q
  have e : S.grade y = S.grade (runWord R w y) := by rw [← h2, h.grade_apply q, q]
  exact ⟨(h1.wordInv_of_grade_eq e).1, AgreesOnFiber.wordInv h1 (fun z hz => (h.1 z (hz.trans q)).2) y e⟩

theorem IsLegalLoop.conj (hu : IsLegalWord R u y₀) (hP : AgreesOnFiber R u y₀ P)
    (h : IsLegalLoop R (S.grade (runWord R u y₀)) w γ) :
    IsLegalLoop R (S.grade y₀) (u ++ (w ++ Words.wordInv u)) (P⁻¹ * γ * P) := by
  refine ⟨fun y q => ?_, fun y q => ?_⟩
  · obtain ⟨h1, h2⟩ := hu.of_grade_eq q
    obtain ⟨h3, h4⟩ := h.1 _ h2
    have h5 := h.grade_apply h2
    simp only [isLegalWord_append, runWord_append, Equiv.Perm.mul_apply, hP y q, ← h4]
    exact ⟨⟨h1, h3, (hu.wordInv_of_grade_eq h5).1⟩, hP.wordInv hu _ h5⟩
  · have : S.grade (P y) ≠ S.grade (runWord R u y₀) := fun e => q (by
      have := hP.wordInv hu _ e
      simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
      rw [this, (hu.wordInv_of_grade_eq e).2.1])
    simp [h.2 _ this]

/-- Conjugation of permutations of the classes by an element of the group. -/
def permConj (g : 𝒜) : Equiv.Perm Y ≃* Equiv.Perm Y :=
  MulAut.conj (MulAction.toPermHom 𝒜 Y g)

theorem permConj_apply (g : 𝒜) (γ : Equiv.Perm Y) (y : Y) : permConj g γ y = g • γ (g⁻¹ • y) :=
  rfl

theorem permConj_permConj_inv (g : 𝒜) (γ : Equiv.Perm Y) : permConj g (permConj g⁻¹ γ) = γ := by
  ext y
  simp [permConj_apply]

/-- The group moves legal loops. -/
theorem IsLegalLoop.smul (g : 𝒜) (h : IsLegalLoop R x w γ) :
    IsLegalLoop R (g • x) (w.map (Letter.map (S.res g))) (permConj g γ) := by
  refine ⟨fun y q => ?_, fun y q => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 (g⁻¹ • y) (by rw [S.grade_smul, q, inv_smul_smul])
    have := h1.smul g
    rw [smul_inv_smul] at this
    rw [permConj_apply, h2]
    exact this
  · rw [permConj_apply, h.2, smul_inv_smul]
    intro q'
    exact q (by rw [← q', ← S.grade_smul, smul_inv_smul])

end Singularity.Words.MoveSystem
