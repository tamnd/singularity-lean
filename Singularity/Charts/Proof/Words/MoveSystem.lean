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

Item Θ2e-1 of issue #1435. This file sets up the bookkeeping that the producer of Θ2 runs on, with
no valued field in sight. There is a set `Y` of classes and a set `Ξ` of graded data, both acted
on by a group `𝒜`. Each class `y` has graded data `grade y`, and graded data `ξ` has a defining
field `defField ξ`, an intermediate field of `κ / F` of finite rank.

A move is indexed by `(i, ε) : I × Bool` and takes `N` parameters in `κ`. We only care about a
move at `y` when its parameters are algebraically independent over the defining field of `y`
(the tuple is *legal*); elsewhere `mv` may do anything. The group reaches the parameters through
`res : 𝒜 →* (κ ≃ₐ[F] κ)`. The normal subgroup `Gp` acts trivially on parameters and on graded
data, and it is transitive on each fibre of `grade`. Point classes give an instance (item Θ2e-5).

## Main definitions

* `Words.MoveSystem`: the structure.
* `Words.MoveSystem.IsLegal`: legal parameter tuples.
* `Words.MoveSystem.MovesCompose`: the moves `(i, true)` form a group law on legal tuples.
* `Words.MoveSystem.MovePreservesIndex`: the move `(i, true)` keeps the graded data.
* `Words.MoveSystem.AdditiveFamily`: an additive one-parameter family `ρ` behind a letter.
* `Words.MoveSystem.Stab`, `Words.MoveSystem.Fiber`: the stabilizer of a class, acting on `κ`
  through `res`, and the fibre of `grade` through a class.
* `Words.MoveSystem.finiteRankSupportSubgroup`: permutations of a fibre that commute with `Gp`,
  and with every stabilizer element fixing some set of finite rank. The stabilizer acts on it
  by conjugation.
* `Words.MoveSystem.ConnectedNilpotent`: connected subgroups of these groups are nilpotent; this
  is item Θ2d in abstract form.
* `Words.MoveSystem.evalWord`: run a word of moves with one parameter tuple per letter.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

/-- A move system over `F`: parameters in `κ`, a group `𝒜`, classes `Y`, graded data `Ξ` and
move indices `I`. Each move takes `N` parameters, and `n` bounds the rank of supports. -/
structure MoveSystem (F κ 𝒜 Y Ξ I : Type*) [Field F] [Field κ] [Algebra F κ] [Group 𝒜]
    [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ) where
  /-- The graded data of a class. -/
  grade : Y → Ξ
  /-- The defining field of graded data. -/
  defField : Ξ → IntermediateField F κ
  /-- How the group moves parameters. -/
  res : 𝒜 →* (κ ≃ₐ[F] κ)
  /-- The graded-trivial subgroup. -/
  Gp : Subgroup 𝒜
  /-- The moves. Only their values at legal tuples matter. -/
  mv : (I × Bool) → (Fin N → κ) → Y → Y
  grade_smul : ∀ (σ : 𝒜) (x : Y), grade (σ • x) = σ • grade x
  trans : ∀ x z : Y, ∃ σ : 𝒜, σ • x = z
  defField_fin : ∀ ξ, (AlgebraicIndependent.matroid F κ).IsRkFinite (defField ξ)
  defField_smul : ∀ (σ : 𝒜) ξ t, t ∈ defField ξ → res σ t ∈ defField (σ • ξ)
  res_fix : ∀ (σ : 𝒜) ξ, σ • ξ = ξ → ∀ t ∈ defField ξ, res σ t = t
  lift : ∀ x (τ : κ ≃ₐ[F] κ), (∀ t ∈ defField (grade x), τ t = t) →
    ∃ σ : 𝒜, σ • x = x ∧ res σ = τ
  Gp_normal : Gp.Normal
  Gp_res : ∀ σ ∈ Gp, res σ = 1
  Gp_grade : ∀ σ ∈ Gp, ∀ ξ : Ξ, σ • ξ = ξ
  Gp_trans : ∀ x z, grade x = grade z → ∃ σ ∈ Gp, σ • x = z
  mv_smul : ∀ (σ : 𝒜) l b x, AlgebraicIndependent (defField (grade x)) b →
    σ • mv l b x = mv l (fun j => res σ (b j)) (σ • x)
  legal_mv : ∀ l b x, AlgebraicIndependent (defField (grade x)) b →
    AlgebraicIndependent (defField (grade (mv l b x))) b
  defField_mv : ∀ l b x, AlgebraicIndependent (defField (grade x)) b →
    defField (grade (mv l b x)) ≤ defField (grade x) ⊔ IntermediateField.adjoin F (range b)
  mv_inv : ∀ i ε b x, AlgebraicIndependent (defField (grade x)) b →
    mv (i, !ε) b (mv (i, ε) b x) = x
  bound : ∀ (x₀ x : Y) (Z : Set κ), (AlgebraicIndependent.matroid F κ).IsRkFinite Z →
    (∀ σ : 𝒜, σ • x₀ = x₀ → (∀ t ∈ Z, res σ t = t) → σ • x = x) →
    ∃ Z' : Set κ, (AlgebraicIndependent.matroid (defField (grade x₀)) κ).IsFlat Z' ∧
      (AlgebraicIndependent.matroid (defField (grade x₀)) κ).eRk Z' ≤ n ∧
      ∀ σ : 𝒜, σ • x₀ = x₀ → (∀ t ∈ Z', res σ t = t) → σ • x = x

namespace MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} (S : MoveSystem F κ 𝒜 Y Ξ I N n)

/-- A parameter tuple is legal at `y` when it is algebraically independent over the defining
field of `y`. -/
def IsLegal (y : Y) (c : Fin N → κ) : Prop :=
  AlgebraicIndependent (S.defField (S.grade y)) c

/-- Running `(i, true)` twice on jointly legal tuples is one run of `(i, true)`, with a tuple
defined over the old field and the two tuples, and jointly legal with the first. -/
def MovesCompose (i : I) : Prop :=
  ∀ y (c c' : Fin N → κ), AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c c') →
    ∃ m : Fin N → κ,
      (∀ j, m j ∈ S.defField (S.grade y) ⊔ IntermediateField.adjoin F (range c ∪ range c')) ∧
      AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c m) ∧
      S.mv (i, true) c' (S.mv (i, true) c y) = S.mv (i, true) m y

/-- On legal tuples, the move `(i, true)` does not change the graded data. -/
def MovePreservesIndex (i : I) : Prop :=
  ∀ y c, S.IsLegal y c → S.grade (S.mv (i, true) c y) = S.grade y

/-- The letter `(i₀, true)` only sees the coordinate `j₀` of its tuple, and acts there through an
exactly additive, equivariant and nontrivial family `rho`. -/
structure AdditiveFamily (i₀ : I) (j₀ : Fin N) where
  /-- The additive family. -/
  rho : κ → Y → Y
  rho_mv : ∀ y c, S.IsLegal y c → S.mv (i₀, true) c y = rho (c j₀) y
  rho_grade : ∀ a y, S.grade (rho a y) = S.grade y
  rho_zero : ∀ x, rho 0 x = x
  rho_add : ∀ a b x, rho (a + b) x = rho a (rho b x)
  rho_smul : ∀ (σ : 𝒜) a x, σ • rho a x = rho (S.res σ a) (σ • x)
  rho_ne : ∃ a x, rho a x ≠ x

/-! ### First consequences of the axioms -/

@[simp]
theorem res_inv_apply (g : 𝒜) (c : κ) : S.res g⁻¹ (S.res g c) = c := by
  rw [map_inv]
  exact (S.res g).symm_apply_apply c

@[simp]
theorem res_apply_inv (g : 𝒜) (c : κ) : S.res g (S.res g⁻¹ c) = c := by
  rw [map_inv]
  exact (S.res g).apply_symm_apply c

theorem coe_defField_smul (g : 𝒜) (x : Ξ) :
    (S.defField (g • x) : Set κ) = S.res g '' S.defField x := by
  ext t
  constructor
  · intro ht
    have hback := S.defField_smul g⁻¹ (g • x) t ht
    rw [inv_smul_smul] at hback
    exact ⟨_, hback, S.res_apply_inv g t⟩
  · rintro ⟨u, hu, rfl⟩
    exact S.defField_smul g x u hu

theorem grade_smul_of_mem_Gp {g : 𝒜} (hg : g ∈ S.Gp) (y : Y) : S.grade (g • y) = S.grade y :=
  (S.grade_smul g y).trans (S.Gp_grade g hg (S.grade y))

theorem res_eq_of_smul_eq {g : 𝒜} {y : Y} (h : g • y = y) :
    ∀ c ∈ S.defField (S.grade y), S.res g c = c := by
  have e := S.grade_smul g y
  rw [h] at e
  exact S.res_fix g _ e.symm

variable {S}

theorem IsLegal.move {y : Y} {c : Fin N → κ} (h : S.IsLegal y c) (l : I × Bool) :
    S.IsLegal (S.mv l c y) c :=
  S.legal_mv _ _ _ h

theorem IsLegal.of_grade_eq {y y' : Y} {c : Fin N → κ} (h : S.IsLegal y c)
    (e : S.grade y' = S.grade y) : S.IsLegal y' c := by
  unfold IsLegal
  rw [e]
  exact h

variable (S)

theorem move_not_move (i : I) (ε : Bool) {c : Fin N → κ} {y : Y} (h : S.IsLegal y c) :
    S.mv (i, !ε) c (S.mv (i, ε) c y) = y :=
  S.mv_inv _ _ _ _ h

theorem move_move_not (i : I) (ε : Bool) {c : Fin N → κ} {y : Y} (h : S.IsLegal y c) :
    S.mv (i, ε) c (S.mv (i, !ε) c y) = y := by
  have key := S.mv_inv i (!ε) c y h
  rwa [Bool.not_not] at key

theorem smul_move_of_res_eq {g : 𝒜} (l : I × Bool) {c : Fin N → κ} {y : Y} (h : S.IsLegal y c)
    (hg : ∀ j, S.res g (c j) = c j) : g • S.mv l c y = S.mv l c (g • y) := by
  have hc : (fun j => S.res g (c j)) = c := funext hg
  rw [S.mv_smul g l c y h, hc]

theorem smul_move_of_mem_Gp {g : 𝒜} (hg : g ∈ S.Gp) (l : I × Bool) {c : Fin N → κ} {y : Y}
    (h : S.IsLegal y c) : g • S.mv l c y = S.mv l c (g • y) := by
  refine S.smul_move_of_res_eq l h fun j => ?_
  rw [S.Gp_res g hg, AlgEquiv.one_apply]

theorem grade_move_congr (l : I × Bool) {c : Fin N → κ} {y y' : Y} (h : S.IsLegal y c)
    (e : S.grade y' = S.grade y) : S.grade (S.mv l c y') = S.grade (S.mv l c y) := by
  obtain ⟨g, hg, hy⟩ := S.Gp_trans y y' e.symm
  subst hy
  calc S.grade (S.mv l c (g • y)) = S.grade (g • S.mv l c y) := by
        rw [S.smul_move_of_mem_Gp hg l h]
    _ = S.grade (S.mv l c y) := S.grade_smul_of_mem_Gp hg _

theorem move_injective (l : I × Bool) {c : Fin N → κ} {y y' : Y} (h : S.IsLegal y c)
    (h' : S.IsLegal y' c) (e : S.mv l c y = S.mv l c y') : y = y' := by
  obtain ⟨i, ε⟩ := l
  have back := congrArg (S.mv (i, !ε) c) e
  rwa [S.move_not_move i ε h, S.move_not_move i ε h'] at back

/-! ### Stabilizers and fibres -/

/-- The stabilizer of `y₀` in `𝒜`, made a type so that it can act on `κ` through `res`. -/
def Stab (_S : MoveSystem F κ 𝒜 Y Ξ I N n) (y₀ : Y) : Type _ :=
  MulAction.stabilizer 𝒜 y₀

instance instGroupStab (y₀ : Y) : Group (S.Stab y₀) :=
  inferInstanceAs (Group (MulAction.stabilizer 𝒜 y₀))

/-- The element of `𝒜` underlying a stabilizer element. -/
def Stab.val {S : MoveSystem F κ 𝒜 Y Ξ I N n} {y₀ : Y} (g : S.Stab y₀) : 𝒜 :=
  Subtype.val (p := (· ∈ MulAction.stabilizer 𝒜 y₀)) g

instance instMulActionStab (y₀ : Y) : MulAction (S.Stab y₀) κ :=
  MulAction.compHom κ (S.res.comp (MulAction.stabilizer 𝒜 y₀).subtype)

/-- The fibre of `grade` through `y₀`. -/
def Fiber (y₀ : Y) : Type _ :=
  {y : Y // S.grade y = S.grade y₀}

theorem Stab.val_smul_eq {y₀ : Y} (g : S.Stab y₀) : g.val • y₀ = y₀ :=
  Subtype.property (p := (· ∈ MulAction.stabilizer 𝒜 y₀)) g

instance instMulActionStabFiber (y₀ : Y) : MulAction (S.Stab y₀) (S.Fiber y₀) where
  smul g x := ⟨g.val • x.1, by
    calc S.grade (g.val • x.1) = g.val • S.grade y₀ := by rw [S.grade_smul, x.2]
      _ = S.grade (g.val • y₀) := (S.grade_smul _ _).symm
      _ = S.grade y₀ := by rw [Stab.val_smul_eq]⟩
  one_smul x := by
    apply Subtype.ext
    exact one_smul 𝒜 x.1
  mul_smul g h x := by
    apply Subtype.ext
    exact mul_smul g.val h.val x.1

/-- The stabilizer element given by some `g` fixing `y₀`. -/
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

/-- The permutations of the fibre of `y₀` that commute with `Gp`, and that commute with every
stabilizer element whose action on `κ` fixes a set `T` of finite rank. -/
def finiteRankSupportSubgroup (y₀ : Y) : Subgroup (Equiv.Perm (S.Fiber y₀)) where
  carrier := {γ | (∀ σ ∈ S.Gp, ∀ x x' : S.Fiber y₀, x'.1 = σ • x.1 → (γ x').1 = σ • (γ x).1) ∧
    ∃ Z : Set κ, (AlgebraicIndependent.matroid F κ).IsRkFinite Z ∧
      ∀ σ : S.Stab y₀, (∀ t ∈ Z, σ • t = t) → ∀ x, γ (σ • x) = σ • γ x}
  one_mem' := by
    refine ⟨fun σ _ x x' hx => hx, ∅, Matroid.isRkFinite_of_finite _ finite_empty, ?_⟩
    intro σ _ x
    rfl
  mul_mem' := by
    rintro a b ⟨haG, Z, hZ, haZ⟩ ⟨hbG, W, hW, hbW⟩
    constructor
    · intro σ hσ x x' hx
      exact haG σ hσ (b x) (b x') (hbG σ hσ x x' hx)
    · refine ⟨Z ∪ W, hZ.union hW, fun σ hσ x => ?_⟩
      have hσZ : ∀ t ∈ Z, σ • t = t := fun t ht => hσ t (mem_union_left W ht)
      have hσW : ∀ t ∈ W, σ • t = t := fun t ht => hσ t (mem_union_right Z ht)
      simp only [Equiv.Perm.mul_apply, hbW σ hσW, haZ σ hσZ]
  inv_mem' := by
    rintro a ⟨haG, Z, hZ, haZ⟩
    constructor
    · intro σ hσ x x' hx
      obtain ⟨w, rfl⟩ : ∃ w, a w = x := ⟨a⁻¹ x, a.apply_symm_apply x⟩
      obtain ⟨z, hz⟩ : ∃ z : S.Fiber y₀, z.1 = σ • w.1 :=
        ⟨⟨σ • w.1, (S.grade_smul_of_mem_Gp hσ _).trans w.2⟩, rfl⟩
      have key : a⁻¹ x' = z := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact Subtype.ext (hx.trans (haG σ hσ w z hz).symm)
      rw [key, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact hz
    · refine ⟨Z, hZ, fun σ hσ x => ?_⟩
      rw [Equiv.Perm.inv_eq_iff_eq, haZ σ hσ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

instance instMulDistribMulActionStab (y₀ : Y) :
    MulDistribMulAction (S.Stab y₀) (S.finiteRankSupportSubgroup y₀) where
  smul σ γ := ⟨MulAction.toPerm σ * (γ : Equiv.Perm (S.Fiber y₀)) * (MulAction.toPerm σ)⁻¹, by
    obtain ⟨hγG, Z, hZ, hγZ⟩ := γ.2
    have conj : ∀ x, ((MulAction.toPerm σ * (γ : Equiv.Perm (S.Fiber y₀)) *
        (MulAction.toPerm σ)⁻¹ : Equiv.Perm (S.Fiber y₀)) x) =
          σ • (γ : Equiv.Perm (S.Fiber y₀)) (σ⁻¹ • x) := fun _ => rfl
    refine ⟨?_, S.res σ.val '' Z, ?_, ?_⟩
    · intro τ hτ x x' hx
      have hmem : σ.val⁻¹ * τ * σ.val ∈ S.Gp := by
        simpa using S.Gp_normal.conj_mem τ hτ σ.val⁻¹
      have key := hγG _ hmem (σ⁻¹ • x) (σ⁻¹ • x') (by
        rw [Stab.coe_smul, Stab.coe_smul, Stab.val_inv, hx, mul_smul, mul_smul, smul_inv_smul])
      rw [conj, conj, Stab.coe_smul, Stab.coe_smul, key, mul_smul, mul_smul, smul_inv_smul]
    · have hlt := (Dimension.eRk_image_of_injective (S.res σ.val).toAlgHom
        (S.res σ.val).injective Z).trans_lt (Matroid.eRk_lt_top_iff.2 hZ)
      exact Matroid.eRk_lt_top_iff.1 hlt
    · intro τ hτ x
      have hfix : ∀ t ∈ Z, (σ⁻¹ * τ * σ) • t = t := by
        intro t ht
        have h2 : τ • σ • t = σ • t := hτ _ ⟨t, ht, rfl⟩
        rw [mul_smul, mul_smul, h2, inv_smul_smul]
      have key := hγZ _ hfix (σ⁻¹ • x)
      simp only [mul_smul, smul_inv_smul] at key
      rw [conj, conj, key, smul_inv_smul]⟩
  one_smul γ := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    show (1 : S.Stab y₀) • γ.1 ((1 : S.Stab y₀)⁻¹ • x) = γ.1 x
    rw [inv_one, one_smul, one_smul]
  mul_smul σ τ γ := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    show (σ * τ) • γ.1 ((σ * τ)⁻¹ • x) = σ • τ • γ.1 (τ⁻¹ • σ⁻¹ • x)
    simp only [mul_inv_rev, mul_smul]
  smul_mul σ γ δ := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    show σ • γ.1 (δ.1 (σ⁻¹ • x)) = σ • γ.1 (σ⁻¹ • σ • δ.1 (σ⁻¹ • x))
    rw [inv_smul_smul]
  smul_one σ := by
    refine Subtype.ext (Equiv.ext fun x => ?_)
    show σ • σ⁻¹ • x = x
    exact smul_inv_smul σ x

/-- Item Θ2d in abstract form: at every class `y₀`, every connected subgroup of the
finite-rank-support group is nilpotent. Connectedness is for the stabilizer acting on the
algebraic matroid over the defining field of `y₀`. -/
def ConnectedNilpotent : Prop :=
  ∀ (y₀ : Y) (H : Subgroup (S.finiteRankSupportSubgroup y₀)),
    Dimension.IsConnectedSubgroup (S.Stab y₀)
      (AlgebraicIndependent.matroid (S.defField (S.grade y₀)) κ) H → Group.IsNilpotent H

/-! ### Running a word of moves -/

/-- Run the word `u` from `y`, feeding its `j`-th letter the tuple `a j`. -/
def evalWord : (u : List (I × Bool)) → (Fin u.length → Fin N → κ) → Y → Y
  | [], _, x => x
  | l :: w, b, x => evalWord w (fun k => b k.succ) (S.mv l (b ⟨0, Nat.zero_lt_succ _⟩) x)

theorem evalWord_nil (a : Fin ([] : List (I × Bool)).length → Fin N → κ) (y : Y) :
    S.evalWord [] a y = y :=
  rfl

theorem evalWord_cons (l : I × Bool) (u : List (I × Bool)) (a : Fin (u.length + 1) → Fin N → κ)
    (y : Y) : S.evalWord (l :: u) a y = S.evalWord u (fun j => a j.succ) (S.mv l (a 0) y) :=
  rfl

end MoveSystem

end Singularity.Words
