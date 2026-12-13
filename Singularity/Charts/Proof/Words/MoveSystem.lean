/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Algebra.Dimension.AlgebraicMatroid
import Singularity.Algebra.Dimension.Connected
import Singularity.Charts.Proof.Words.Shape

/-!
# Abstract move systems

Item Θ2e-1 of issue #1435. A move system is the abstract frame of the moves on classes of points: a group `𝒜` acts on a set `Y` of classes and on a set `Ξ` of graded data, every class `y` has graded data `grade y` and a defining field `defField (grade y)` of finite rank over the base field `F`, and a move `mv (i, ε) c` acts on `Y` for each tuple `c` of parameters. A tuple is legal at `y` when it is algebraically independent over the defining field of `y`; off the legal locus `mv` is junk. The group acts on the parameters through `res : 𝒜 →* (κ ≃ₐ[F] κ)`, and the subgroup `Gp` of graded-trivial elements acts transitively on each fibre of `grade`. The instance over point classes is in item Θ2e-5; this file mentions no valued field.

## Main definitions

* `Words.MoveSystem`: the move system.
* `Words.MoveSystem.IsLegal`, `Words.MoveSystem.MovesCompose`, `Words.MoveSystem.MovePreservesIndex` and `Words.MoveSystem.AdditiveFamily`: legal tuples, a family of moves that is a group law, a move that keeps the graded data, and a family `ρ` that acts additively.
* `Words.MoveSystem.Stab`, `Words.MoveSystem.Fiber`: the stabilizer of a class, which acts on `κ` through `res`, and the fibre of `grade` through a class.
* `Words.MoveSystem.finiteRankSupportSubgroup`: the permutations of the fibre that commute with `Gp` and with the elements of the stabilizer fixing a set of finite rank. The stabilizer acts on it by conjugation.
* `Words.MoveSystem.ConnectedNilpotent`: connected subgroups of these groups are nilpotent (the abstract form of item Θ2d).
* `Words.MoveSystem.evalWord`: the action of a word of moves with a list of parameters.
-/

open Set

namespace Singularity.Words

/-- A move system over the base field `F`, with parameters in `κ`, group `𝒜`, classes `Y`, graded data `Ξ` and move indices `I`; a move has `N` parameters, and `n` bounds the rank of supports. -/
structure MoveSystem (F κ 𝒜 Y Ξ I : Type*) [Field F] [Field κ] [Algebra F κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ) where
  /-- The action on parameters. -/
  res : 𝒜 →* (κ ≃ₐ[F] κ)
  /-- The graded data of a class. -/
  grade : Y → Ξ
  /-- The defining field of graded data. -/
  defField : Ξ → IntermediateField F κ
  /-- The graded-trivial elements. -/
  Gp : Subgroup 𝒜
  /-- The moves, total, and junk off the legal locus. -/
  mv : I × Bool → (Fin N → κ) → Y → Y
  grade_smul : ∀ (g : 𝒜) y, grade (g • y) = g • grade y
  defField_smul : ∀ (g : 𝒜) x c, c ∈ defField x → res g c ∈ defField (g • x)
  defField_fin : ∀ x, (AlgebraicIndependent.matroid F κ).IsRkFinite (defField x)
  res_fix : ∀ (g : 𝒜) x, g • x = x → ∀ c ∈ defField x, res g c = c
  Gp_normal : Gp.Normal
  Gp_res : ∀ g ∈ Gp, res g = 1
  Gp_grade : ∀ g ∈ Gp, ∀ x : Ξ, g • x = x
  Gp_trans : ∀ y y', grade y = grade y' → ∃ g ∈ Gp, g • y = y'
  trans : ∀ y y' : Y, ∃ g : 𝒜, g • y = y'
  lift : ∀ y (τ : κ ≃ₐ[F] κ), (∀ c ∈ defField (grade y), τ c = c) → ∃ g : 𝒜, g • y = y ∧ res g = τ
  mv_smul : ∀ (g : 𝒜) l c y, AlgebraicIndependent (defField (grade y)) c →
    g • mv l c y = mv l (fun j => res g (c j)) (g • y)
  legal_mv : ∀ l c y, AlgebraicIndependent (defField (grade y)) c →
    AlgebraicIndependent (defField (grade (mv l c y))) c
  defField_mv : ∀ l c y, AlgebraicIndependent (defField (grade y)) c →
    defField (grade (mv l c y)) ≤ defField (grade y) ⊔ IntermediateField.adjoin F (range c)
  mv_inv : ∀ i ε c y, AlgebraicIndependent (defField (grade y)) c → mv (i, !ε) c (mv (i, ε) c y) = y
  bound : ∀ (y₀ y : Y) (S : Set κ), (AlgebraicIndependent.matroid F κ).IsRkFinite S →
    (∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S, res g c = c) → g • y = y) →
    ∃ S' : Set κ, (AlgebraicIndependent.matroid (defField (grade y₀)) κ).IsFlat S' ∧
      (AlgebraicIndependent.matroid (defField (grade y₀)) κ).eRk S' ≤ n ∧
      ∀ g : 𝒜, g • y₀ = y₀ → (∀ c ∈ S', res g c = c) → g • y = y

namespace MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem F κ 𝒜 Y Ξ I N n)

/-- A tuple of parameters is legal at `y` when it is algebraically independent over the defining field of `y`. -/
def IsLegal (y : Y) (c : Fin N → κ) : Prop :=
  AlgebraicIndependent (S.defField (S.grade y)) c

/-- The moves `(i, true)` compose as a group law on jointly legal parameters. -/
def MovesCompose (i : I) : Prop :=
  ∀ y (c c' : Fin N → κ), AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c c') →
    ∃ m : Fin N → κ,
      (∀ j, m j ∈ S.defField (S.grade y) ⊔ IntermediateField.adjoin F (range c ∪ range c')) ∧
      AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c m) ∧
      S.mv (i, true) c' (S.mv (i, true) c y) = S.mv (i, true) m y

/-- The move `(i, true)` keeps the graded data on the legal locus. -/
def MovePreservesIndex (i : I) : Prop :=
  ∀ y c, S.IsLegal y c → S.grade (S.mv (i, true) c y) = S.grade y

/-- The letter `(i₀, true)` acts through the coordinate `j₀` only, and exactly additively on `Y`. -/
structure AdditiveFamily (i₀ : I) (j₀ : Fin N) where
  /-- The additive family. -/
  rho : κ → Y → Y
  rho_mv : ∀ y c, S.IsLegal y c → S.mv (i₀, true) c y = rho (c j₀) y
  rho_grade : ∀ s y, S.grade (rho s y) = S.grade y
  rho_zero : ∀ y, rho 0 y = y
  rho_add : ∀ s t y, rho (s + t) y = rho s (rho t y)
  rho_smul : ∀ (g : 𝒜) s y, g • rho s y = rho (S.res g s) (g • y)
  rho_ne : ∃ s y, rho s y ≠ y

/-! ### Basic properties -/

@[simp]
theorem res_inv_apply (g : 𝒜) (c : κ) : S.res g⁻¹ (S.res g c) = c := by
  rw [← AlgEquiv.mul_apply, ← map_mul]; simp

@[simp]
theorem res_apply_inv (g : 𝒜) (c : κ) : S.res g (S.res g⁻¹ c) = c := by
  rw [← AlgEquiv.mul_apply, ← map_mul]; simp

theorem coe_defField_smul (g : 𝒜) (x : Ξ) : (S.defField (g • x) : Set κ) = S.res g '' S.defField x := by
  apply subset_antisymm
  · intro c hc
    exact ⟨S.res g⁻¹ c, by simpa using S.defField_smul g⁻¹ _ c hc, S.res_apply_inv g c⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact S.defField_smul g x c hc

theorem grade_smul_of_mem_Gp {g : 𝒜} (hg : g ∈ S.Gp) (y : Y) : S.grade (g • y) = S.grade y := by
  rw [S.grade_smul, S.Gp_grade g hg]

theorem res_eq_of_smul_eq {g : 𝒜} {y : Y} (h : g • y = y) :
    ∀ c ∈ S.defField (S.grade y), S.res g c = c :=
  S.res_fix g _ (by rw [← S.grade_smul, h])

variable {S}

theorem IsLegal.move {y : Y} {c : Fin N → κ} (h : S.IsLegal y c) (l : I × Bool) :
    S.IsLegal (S.mv l c y) c :=
  S.legal_mv l c y h

theorem IsLegal.of_grade_eq {y y' : Y} {c : Fin N → κ} (h : S.IsLegal y c)
    (e : S.grade y' = S.grade y) : S.IsLegal y' c := by
  rwa [IsLegal, e]

variable (S)

theorem move_not_move (i : I) (ε : Bool) {c : Fin N → κ} {y : Y} (h : S.IsLegal y c) :
    S.mv (i, !ε) c (S.mv (i, ε) c y) = y :=
  S.mv_inv i ε c y h

theorem move_move_not (i : I) (ε : Bool) {c : Fin N → κ} {y : Y} (h : S.IsLegal y c) :
    S.mv (i, ε) c (S.mv (i, !ε) c y) = y := by
  simpa using S.mv_inv i (!ε) c y h

theorem smul_move_of_res_eq {g : 𝒜} (l : I × Bool) {c : Fin N → κ} {y : Y} (h : S.IsLegal y c)
    (hg : ∀ j, S.res g (c j) = c j) : g • S.mv l c y = S.mv l c (g • y) := by
  rw [S.mv_smul g l c y h, funext hg]

theorem smul_move_of_mem_Gp {g : 𝒜} (hg : g ∈ S.Gp) (l : I × Bool) {c : Fin N → κ} {y : Y}
    (h : S.IsLegal y c) : g • S.mv l c y = S.mv l c (g • y) :=
  S.smul_move_of_res_eq l h fun j => by simp [S.Gp_res g hg]

theorem grade_move_congr (l : I × Bool) {c : Fin N → κ} {y y' : Y} (h : S.IsLegal y c)
    (e : S.grade y' = S.grade y) : S.grade (S.mv l c y') = S.grade (S.mv l c y) := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' e.symm
  rw [← S.smul_move_of_mem_Gp hg l h, S.grade_smul_of_mem_Gp hg]

theorem move_injective (l : I × Bool) {c : Fin N → κ} {y y' : Y} (h : S.IsLegal y c)
    (h' : S.IsLegal y' c) (e : S.mv l c y = S.mv l c y') : y = y' := by
  rw [← S.move_not_move l.1 l.2 h, ← S.move_not_move l.1 l.2 h']
  exact congrArg _ e

/-! ### The stabilizer and the fibre of a class -/

/-- The stabilizer of `y₀` in `𝒜`, as a type, so that it acts on `κ` through `res`. -/
def Stab (_S : MoveSystem F κ 𝒜 Y Ξ I N n) (y₀ : Y) : Type _ :=
  MulAction.stabilizer 𝒜 y₀

instance instGroupStab (y₀ : Y) : Group (S.Stab y₀) :=
  inferInstanceAs (Group (MulAction.stabilizer 𝒜 y₀))

/-- The underlying element of `𝒜`. -/
def Stab.val {S : MoveSystem F κ 𝒜 Y Ξ I N n} {y₀ : Y} (g : S.Stab y₀) : 𝒜 :=
  (show MulAction.stabilizer 𝒜 y₀ from g).1

instance instMulActionStab (y₀ : Y) : MulAction (S.Stab y₀) κ where
  smul g c := S.res g.val c
  one_smul c := by
    change S.res 1 c = c
    simp
  mul_smul a b c := by
    change S.res (a.val * b.val) c = S.res a.val (S.res b.val c)
    simp

/-- The fibre of `grade` through `y₀`. -/
def Fiber (y₀ : Y) : Type _ :=
  {y : Y // S.grade y = S.grade y₀}

theorem Stab.val_smul_eq {y₀ : Y} (g : S.Stab y₀) : g.val • y₀ = y₀ :=
  (show MulAction.stabilizer 𝒜 y₀ from g).2

instance instMulActionStabFiber (y₀ : Y) : MulAction (S.Stab y₀) (S.Fiber y₀) where
  smul g y := ⟨g.val • y.1, by rw [S.grade_smul, y.2, ← S.grade_smul, Stab.val_smul_eq]⟩
  one_smul y := Subtype.ext (one_smul 𝒜 y.1)
  mul_smul a b y := Subtype.ext (mul_smul a.val b.val y.1)

/-- The element of the stabilizer given by `g` with `g • y₀ = y₀`. -/
def Stab.mk {y₀ : Y} (g : 𝒜) (h : g • y₀ = y₀) : S.Stab y₀ :=
  (⟨g, h⟩ : MulAction.stabilizer 𝒜 y₀)

variable {S}

@[simp] theorem Stab.val_mk {y₀ : Y} (g : 𝒜) (h : g • y₀ = y₀) : (Stab.mk S g h).val = g := rfl
@[simp] theorem Stab.val_one {y₀ : Y} : (1 : S.Stab y₀).val = 1 := rfl
@[simp] theorem Stab.val_mul {y₀ : Y} (g h : S.Stab y₀) : (g * h).val = g.val * h.val := rfl
@[simp] theorem Stab.val_inv {y₀ : Y} (g : S.Stab y₀) : g⁻¹.val = g.val⁻¹ := rfl
theorem Stab.smul_def {y₀ : Y} (g : S.Stab y₀) (c : κ) : g • c = S.res g.val c := rfl
theorem Stab.coe_smul {y₀ : Y} (g : S.Stab y₀) (y : S.Fiber y₀) : (g • y).1 = g.val • y.1 := rfl

variable (S)

/-- The permutations of the fibre of `y₀` that commute with `Gp` and with the elements of the stabilizer whose action on `κ` fixes a set `T` of finite rank. -/
def finiteRankSupportSubgroup (y₀ : Y) : Subgroup (Equiv.Perm (S.Fiber y₀)) where
  carrier := {γ | (∀ g ∈ S.Gp, ∀ y y' : S.Fiber y₀, y'.1 = g • y.1 → (γ y').1 = g • (γ y).1) ∧
    ∃ T : Set κ, (AlgebraicIndependent.matroid F κ).IsRkFinite T ∧
      ∀ g : S.Stab y₀, (∀ c ∈ T, g • c = c) → ∀ y, γ (g • y) = g • γ y}
  one_mem' := ⟨fun _ _ _ _ h => h, ∅, Matroid.isRkFinite_of_finite _ finite_empty, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, T, fT, hT⟩ ⟨hb, U, fU, hU⟩
    refine ⟨fun g hg y y' h => ha g hg _ _ (hb g hg y y' h), T ∪ U, fT.union fU, fun g hg y => ?_⟩
    rw [Equiv.Perm.mul_apply, hU g (fun c hc => hg c (Or.inr hc)),
      hT g (fun c hc => hg c (Or.inl hc)), Equiv.Perm.mul_apply]
  inv_mem' := by
    rintro a ⟨ha, T, fT, hT⟩
    refine ⟨fun g hg y y' h => ?_, T, fT, fun g hg y => ?_⟩
    · let z : S.Fiber y₀ := ⟨g • (a⁻¹ y).1, by rw [S.grade_smul_of_mem_Gp hg, (a⁻¹ y).2]⟩
      have h1 := ha g hg (a⁻¹ y) z rfl
      have h2 : a z = y' := Subtype.ext (by rw [h1, h]; simp)
      have h3 : a⁻¹ y' = z := by rw [← h2]; simp
      rw [h3]
    · apply a.injective
      rw [hT g hg]
      simp

instance instMulDistribMulActionStab (y₀ : Y) :
    MulDistribMulAction (S.Stab y₀) (S.finiteRankSupportSubgroup y₀) where
  smul g γ := ⟨MulAction.toPerm g * (γ : Equiv.Perm (S.Fiber y₀)) * (MulAction.toPerm g)⁻¹, by
    obtain ⟨γ, hγ, T, fT, hT⟩ := γ
    refine ⟨fun h hh y y' e => ?_, S.res g.val '' T, ?_, fun h hh y => ?_⟩
    · have h1 := hγ (g.val⁻¹ * h * g.val) (by simpa using S.Gp_normal.conj_mem h hh g.val⁻¹)
        (g⁻¹ • y) (g⁻¹ • y') (by
          change g.val⁻¹ • y'.1 = (g.val⁻¹ * h * g.val) • g.val⁻¹ • y.1
          rw [e]; simp [mul_smul])
      change g.val • (γ (g⁻¹ • y')).1 = h • g.val • (γ (g⁻¹ • y)).1
      rw [h1]; simp [mul_smul]
    · rw [← Matroid.eRk_lt_top_iff] at fT ⊢
      exact (Dimension.eRk_image_of_injective (S.res g.val).toAlgHom (S.res g.val).injective T).trans_lt fT
    · have h1 := hT (g⁻¹ * h * g) (fun c hc => by
        have h2 : h • g • c = g • c := hh _ ⟨c, hc, rfl⟩
        rw [mul_smul, mul_smul, h2, inv_smul_smul]) (g⁻¹ • y)
      change g • γ (g⁻¹ • h • y) = h • g • γ (g⁻¹ • y)
      simp only [mul_smul, smul_inv_smul] at h1
      rw [h1, smul_inv_smul]⟩
  one_smul γ := Subtype.ext (Equiv.ext fun y => by
    change (1 : S.Stab y₀) • γ.1 ((1 : S.Stab y₀)⁻¹ • y) = γ.1 y
    simp)
  mul_smul a b γ := Subtype.ext (Equiv.ext fun y => by
    change (a * b) • γ.1 ((a * b)⁻¹ • y) = a • b • γ.1 (b⁻¹ • a⁻¹ • y)
    simp [mul_smul])
  smul_mul a γ δ := Subtype.ext (Equiv.ext fun y => by
    change a • γ.1 (δ.1 (a⁻¹ • y)) = a • γ.1 (a⁻¹ • a • δ.1 (a⁻¹ • y))
    simp)
  smul_one a := Subtype.ext (Equiv.ext fun y => by
    change a • a⁻¹ • y = y
    simp)

/-- The abstract form of item Θ2d: at every class `y₀`, the connected subgroups of the finite-rank-support group, for the stabilizer acting on the algebraic matroid over the defining field of `y₀`, are nilpotent. -/
def ConnectedNilpotent : Prop :=
  ∀ (y₀ : Y) (H : Subgroup (S.finiteRankSupportSubgroup y₀)),
    Dimension.IsConnectedSubgroup (S.Stab y₀)
      (AlgebraicIndependent.matroid (S.defField (S.grade y₀)) κ) H → Group.IsNilpotent H

/-! ### Words of moves -/

/-- The action of a word `u` of moves, with the parameters `a j` for its `j`-th letter. -/
def evalWord : (u : List (I × Bool)) → (Fin u.length → Fin N → κ) → Y → Y
  | [], _, y => y
  | l :: u, a, y => evalWord u (fun j => a j.succ) (S.mv l (a ⟨0, Nat.succ_pos _⟩) y)

theorem evalWord_nil (a : Fin ([] : List (I × Bool)).length → Fin N → κ) (y : Y) :
    S.evalWord [] a y = y :=
  rfl

theorem evalWord_cons (l : I × Bool) (u : List (I × Bool)) (a : Fin (u.length + 1) → Fin N → κ)
    (y : Y) : S.evalWord (l :: u) a y = S.evalWord u (fun j => a j.succ) (S.mv l (a 0) y) :=
  rfl

end MoveSystem

end Singularity.Words
