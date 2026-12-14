/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicHomogeneous
import Singularity.Algebra.Dimension.SetRelRank
import Singularity.Charts.Proof.Words.FiberAction

/-!
# The absorbing word

Item Θ2e-3 of issue #1435. Let `S` be a move system whose field of parameters `κ` is algebraically closed of infinite rank over the base field `F`, and whose moves compose (`MovesCompose`). Then some word `u` absorbs every legal start move: for a legal move `(i, true) c` and generic parameters, `u` read after the move reaches the same classes as `u` read before it with other generic parameters, on the whole fibre of `grade` (`Words.MoveSystem.exists_isAbsorbingWord`).

A support of a word `u` at a class `y` over a base `B` is a set `T` such that every element of the stabilizer of `y` whose action on `κ` fixes `B ∪ T` also fixes the class reached by `u` with parameters generic over `B`. We take `u` with the largest least rank of a support over its base (`minWordSupportRelRank`, measured by `relRkNat`). The key lemma `exists_smul_evalWord_eq_evalWord_move` compares a support of `(i, true) :: u` with supports of `u` before and after the move, and the stationarity of the homogeneous action of the automorphisms of `κ` over `F` gives the element of the stabilizer that matches the two sides.

## Main definitions

* `Words.MoveSystem.SupportsUnderStabilizer`, `Words.MoveSystem.HasWordSupportOfRelRank`: supports of a class and of a word.
* `Words.MoveSystem.minWordSupportRelRank`: the least rank of a support of a word over its base.
* `Words.MoveSystem.IsAbsorbingWord`: a word that absorbs every legal start move.

## Main results

* `Words.IsGenericTupleOver.union_of_indepOver_of_subset_closure`: a generic tuple stays generic after adding a base independent of everything in sight.
* `Words.MoveSystem.exists_smul_evalWord_eq_evalWord_move`: the key lemma, for a word of largest least support rank.
* `Words.MoveSystem.exists_isAbsorbingWord`: absorbing words exist.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Pointwise

namespace Singularity.Words

open Dimension

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ]

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- A tuple generic over `A` stays generic over `A ∪ B₀` when `B₀` is independent over a base `L₀ ⊆ cl(A)` of a set `E` such that `A` and the tuple lie in the closure of `L₀ ∪ E`. -/
theorem IsGenericTupleOver.union_of_indepOver_of_subset_closure {J : Type*} [Finite J]
    {B₀ L₀ E A : Set κ} {x : J → κ} (hx : IsGenericTupleOver F A x) (f0 : (𝔸).IsRkFinite B₀)
    (fL : (𝔸).IsRkFinite L₀) (fE : (𝔸).IsRkFinite E) (hi : IndepOver 𝔸 B₀ L₀ E)
    (h1 : L₀ ⊆ (𝔸).closure A) (h2 : A ⊆ (𝔸).closure (L₀ ∪ E))
    (h3 : range x ⊆ (𝔸).closure (L₀ ∪ E)) : IsGenericTupleOver F (A ∪ B₀) x := by
  have fA : (𝔸).IsRkFinite A := (fL.union fE).closure.subset h2
  have fx : (𝔸).IsRkFinite (range x) := (𝔸).isRkFinite_of_finite (finite_range x)
  have k1 : IndepOver 𝔸 B₀ (L₀ ∪ A) (E ∪ (A ∪ range x)) :=
    (hi.union_closure_right (union_subset h2 h3)).mono_base
      (subset_union_left.trans subset_union_right) ((f0.union fL).union (fE.union (fA.union fx)))
  have e : (𝔸).closure (L₀ ∪ A) = (𝔸).closure A :=
    subset_antisymm ((𝔸).closure_subset_closure_of_subset_closure
      (union_subset h1 ((𝔸).subset_closure A (subset_univ _))))
      ((𝔸).closure_subset_closure subset_union_right)
  have k2 := indepOver_closure_base.2 k1
  rw [e] at k2
  have k3 : IndepOver 𝔸 B₀ A (range x) := (indepOver_closure_base.1 k2).mono_right
    (subset_union_right.trans subset_union_right) ((f0.union fA).union (fE.union (fA.union fx)))
  exact hx.union_of_indepOver fA f0 k3.symm

namespace MoveSystem

variable {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ}
  (S : MoveSystem F κ 𝒜 Y Ξ I N n)

/-! ### Supports of words -/

/-- The class `z` is fixed by every element of the stabilizer of `y` whose action on `κ` fixes `D`. -/
def SupportsUnderStabilizer (y : Y) (D : Set κ) (z : Y) : Prop :=
  ∀ g : 𝒜, g • y = y → (∀ c ∈ D, S.res g c = c) → g • z = z

/-- The word `u` has at `y` a support `T` over the base `B` of rank `r` over `B`: `B` has finite rank and contains the defining field of `y`, and for some parameters generic over `B`, the set `B ∪ T` supports the class reached by `u`. -/
def HasWordSupportOfRelRank (u : List (I × Bool)) (r : ℕ) (y : Y) (B : Set κ) : Prop :=
  (𝔸).IsRkFinite B ∧ (S.defField (S.grade y) : Set κ) ⊆ B ∧
    ∃ (a : Fin u.length → Fin N → κ) (T : Set κ), IsGenericFamilyOver F B a ∧ (𝔸).IsRkFinite T ∧
      S.SupportsUnderStabilizer y (B ∪ T) (S.evalWord u a y) ∧ relRkNat 𝔸 T B = r

/-- The least rank of a support of the word `u` over its base, over all classes and bases. -/
noncomputable def minWordSupportRelRank (u : List (I × Bool)) : ℕ :=
  sInf {r | ∃ (y : Y) (B : Set κ), S.HasWordSupportOfRelRank u r y B}

/-- The word `u` absorbs legal start moves: for a legal move `(i, true) c` at `y` and a base `B` of finite rank containing the defining field of `y` and the entries of `c`, every family of parameters generic over `B` on one side of the move has a partner on the other side, so that `u` reaches the same classes on the whole fibre of `grade` through `y`. -/
def IsAbsorbingWord (u : List (I × Bool)) : Prop :=
  ∀ (i : I) (y : Y) (c : Fin N → κ) (B : Set κ), S.IsLegal y c → (𝔸).IsRkFinite B →
    (S.defField (S.grade y) : Set κ) ⊆ B → range c ⊆ B →
    (∀ a : Fin u.length → Fin N → κ, IsGenericFamilyOver F B a →
      ∃ a' : Fin u.length → Fin N → κ, IsGenericFamilyOver F B a' ∧
        ∀ y' : Y, S.grade y' = S.grade y → S.evalWord u a y' = S.evalWord u a' (S.mv (i, true) c y')) ∧
    (∀ a' : Fin u.length → Fin N → κ, IsGenericFamilyOver F B a' →
      ∃ a : Fin u.length → Fin N → κ, IsGenericFamilyOver F B a ∧
        ∀ y' : Y, S.grade y' = S.grade y → S.evalWord u a y' = S.evalWord u a' (S.mv (i, true) c y'))

variable {S}

theorem SupportsUnderStabilizer.smul {y z : Y} {D : Set κ} (h : S.SupportsUnderStabilizer y D z)
    (g : 𝒜) : S.SupportsUnderStabilizer (g • y) (S.res g '' D) (g • z) := by
  intro s hs hD
  have := h (g⁻¹ * s * g) (by rw [mul_smul, mul_smul, hs, inv_smul_smul]) fun c hc => by
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hD _ ⟨c, hc, rfl⟩,
      S.res_inv_apply]
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this

/-- An element of the stabilizer of `y` that fixes the closure of `B` moves a support `B ∪ T` to the support `B ∪ g(T)` of the moved class, of the same rank over `B`. -/
theorem SupportsUnderStabilizer.union_image_res {y z : Y} {B T : Set κ}
    (h : S.SupportsUnderStabilizer y (B ∪ T) z) {g : 𝒜} (hg : g • y = y)
    (hB : ∀ c ∈ (𝔸).closure B, S.res g c = c) :
    S.SupportsUnderStabilizer y (B ∪ S.res g '' T) (g • z) ∧
      relRkNat 𝔸 (S.res g '' T) B = relRkNat 𝔸 T B := by
  have e : S.res g '' B = B := by
    rw [image_congr fun c hc => hB c ((𝔸).subset_closure B (subset_univ _) hc), image_id']
  have h1 := h.smul g
  have h2 := relRkNat_image_algEquiv (S.res g) T B
  rw [image_union, hg, e] at h1
  rw [e] at h2
  exact ⟨h1, h2⟩

theorem HasWordSupportOfRelRank.smul {u : List (I × Bool)} {r : ℕ} {y : Y} {B : Set κ}
    (h : S.HasWordSupportOfRelRank u r y B) (g : 𝒜) :
    S.HasWordSupportOfRelRank u r (g • y) (S.res g '' B) := by
  obtain ⟨fB, hL, a, T, ha, fT, hs, hr⟩ := h
  refine ⟨isRkFinite_image_algEquiv _ fB, ?_, _, S.res g '' T, ha.image (S.res g),
    isRkFinite_image_algEquiv _ fT, ?_, by rw [relRkNat_image_algEquiv, hr]⟩
  · rw [S.grade_smul, S.coe_defField_smul]
    exact image_mono hL
  · rw [← image_union, ← S.smul_evalWord g u a y (ha.mono hL)]
    exact hs.smul g

variable (S)

theorem minWordSupportRelRank_le {u : List (I × Bool)} {r : ℕ} {y : Y} {B : Set κ}
    (h : S.HasWordSupportOfRelRank u r y B) : S.minWordSupportRelRank u ≤ r :=
  Nat.sInf_le ⟨y, B, h⟩

/-- By the axiom `bound`, every word has at every class a support of rank at most `n` over the defining field. -/
theorem exists_hasWordSupportOfRelRank_defField (hinf : ¬ (𝔸).IsRkFinite univ)
    (u : List (I × Bool)) (y : Y) :
    ∃ r ≤ n, S.HasWordSupportOfRelRank u r y (S.defField (S.grade y)) := by
  obtain ⟨a, ha⟩ := exists_isGenericFamilyOver_of_not_isRkFinite hinf (S.defField_fin (S.grade y))
    (Fin u.length) N
  obtain ⟨T, -, h2, h3⟩ := S.bound y (S.evalWord u a y) (blockCoordinateRange a)
    (isRkFinite_blockCoordinateRange _ a) fun g hg hc => by
      rw [S.smul_evalWord_of_res_eq u ha fun i j =>
        hc _ (range_subset_blockCoordinateRange a i ⟨j, rfl⟩), hg]
  have fT' : (AlgebraicIndependent.matroid (S.defField (S.grade y)) κ).IsRkFinite T :=
    Matroid.eRk_lt_top_iff.1 (h2.trans_lt (ENat.natCast_lt_top n))
  have fT := (isRkFinite_intermediateField_iff (S.defField_fin _)).1 fT'
  refine ⟨_, ?_, S.defField_fin _, subset_rfl, a, T, ha, fT,
    fun g hg hc => h3 g hg fun c h => hc c (Or.inr h), rfl⟩
  rw [eRk_intermediateField_eq_relRkNat (S.defField_fin _) fT] at h2
  exact_mod_cast h2

/-- Some word has the largest least support rank. -/
theorem exists_forall_minWordSupportRelRank_le (hinf : ¬ (𝔸).IsRkFinite univ) (y : Y) :
    ∃ u : List (I × Bool), ∀ u' : List (I × Bool),
      S.minWordSupportRelRank u' ≤ S.minWordSupportRelRank u := by
  have hb : BddAbove (range S.minWordSupportRelRank) := ⟨n, by
    rintro _ ⟨u, rfl⟩
    obtain ⟨r, h1, h2⟩ := S.exists_hasWordSupportOfRelRank_defField hinf u y
    exact (S.minWordSupportRelRank_le h2).trans h1⟩
  obtain ⟨u, hu⟩ := Nat.sSup_mem (range_nonempty S.minWordSupportRelRank) hb
  exact ⟨u, fun u' => hu ▸ le_csSup hb ⟨u', rfl⟩⟩

/-- The least support rank of a word is attained at every class, by the transitivity of the action, with a base independent of a given set `E` of finite rank over the defining field, by `lift` and the freeness of the homogeneous action. -/
theorem exists_hasWordSupportOfRelRank_indepOver [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ)
    (u : List (I × Bool)) (y : Y) {E : Set κ} (fE : (𝔸).IsRkFinite E) :
    ∃ B : Set κ, S.HasWordSupportOfRelRank u (S.minWordSupportRelRank u) y B ∧
      IndepOver 𝔸 B (S.defField (S.grade y)) E := by
  obtain ⟨r, -, hr⟩ := S.exists_hasWordSupportOfRelRank_defField hinf u y
  obtain ⟨y₁, B₁, h₁⟩ : S.minWordSupportRelRank u ∈
      {r | ∃ (y : Y) (B : Set κ), S.HasWordSupportOfRelRank u r y B} :=
    Nat.sInf_mem ⟨r, y, _, hr⟩
  obtain ⟨g, rfl⟩ := S.trans y₁ y
  have h₂ := h₁.smul g
  obtain ⟨σ, h1, h2⟩ := (isHomogeneousAction_algebraicMatroid hinf).exists_indepOver _ E _
    (S.defField_fin (S.grade (g • y₁))) fE h₂.1
  obtain ⟨s, hs, rfl⟩ := S.lift (g • y₁) σ fun c hc => (mem_fixingSubgroup_iff _).1 h1 c hc
  have h₃ := h₂.smul s
  rw [hs] at h₃
  exact ⟨_, h₃, h2⟩

/-- Two families of parameters generic over a base `B` containing the defining field of `y` are matched, on the classes reached by a word, by an element of the stabilizer of `y` fixing the closure of `B`. -/
theorem exists_smul_evalWord_eq_of_isGenericFamilyOver [IsAlgClosed κ] (u : List (I × Bool))
    {y : Y} {B : Set κ} (hL : (S.defField (S.grade y) : Set κ) ⊆ B)
    {α β : Fin u.length → Fin N → κ} (hα : IsGenericFamilyOver F B α)
    (hβ : IsGenericFamilyOver F B β) :
    ∃ g : 𝒜, g • y = y ∧ (∀ c ∈ (𝔸).closure B, S.res g c = c) ∧
      g • S.evalWord u α y = S.evalWord u β y := by
  obtain ⟨τ, h1, h2⟩ := hα.exists_algEquiv_map_eq hβ
  obtain ⟨g, hg, rfl⟩ := S.lift y τ fun c hc =>
    h1 c ((𝔸).subset_closure B (subset_univ _) (hL hc))
  refine ⟨g, hg, h1, ?_⟩
  rw [S.smul_evalWord g u α y (hα.mono hL), hg]
  simp only [h2]

/-- An element fixing the parameters of a legal move and the class it reaches fixes the class it starts from. -/
theorem smul_eq_of_smul_move_eq {g : 𝒜} (i : I) (b : Bool) {a : Fin N → κ} {y : Y}
    (h : S.IsLegal y a) (hg : ∀ j, S.res g (a j) = a j)
    (e : g • S.mv (i, b) a y = S.mv (i, b) a y) : g • y = y := by
  have := S.smul_move_of_res_eq (i, !b) (h.move (i, b)) hg
  rwa [e, S.move_not_move i b h] at this

/-- **The key lemma.** For a word `u` of largest least support rank and a legal move `(i, true) c` at `y`, there is a base `B₃ ⊇ B` of finite rank over which the given family `a₁` stays generic, such that any two families generic over `B₃` before and after the move are matched by an element of the stabilizer of `y` fixing `B₃`. -/
theorem exists_smul_evalWord_eq_evalWord_move [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ)
    (hG : ∀ i : I, S.MovesCompose i) {u : List (I × Bool)}
    (hmax : ∀ u' : List (I × Bool), S.minWordSupportRelRank u' ≤ S.minWordSupportRelRank u)
    (i : I) {y : Y} {c : Fin N → κ} {B : Set κ} (hc : S.IsLegal y c) (fB : (𝔸).IsRkFinite B)
    (hL : (S.defField (S.grade y) : Set κ) ⊆ B) (hcB : range c ⊆ B)
    {a₁ : Fin u.length → Fin N → κ} (ha₁ : IsGenericFamilyOver F B a₁) :
    ∃ B₃ : Set κ, B ⊆ B₃ ∧ (𝔸).IsRkFinite B₃ ∧ IsGenericFamilyOver F B₃ a₁ ∧
      ∀ a a' : Fin u.length → Fin N → κ, IsGenericFamilyOver F B₃ a →
        IsGenericFamilyOver F B₃ a' → ∃ g : 𝒜, g • y = y ∧ (∀ x ∈ B₃, S.res g x = x) ∧
          g • S.evalWord u a y = S.evalWord u a' (S.mv (i, true) c y) := by
  have scl : ∀ X : Set κ, X ⊆ (𝔸).closure X := fun X => (𝔸).subset_closure X (subset_univ _)
  have fa₁ := isRkFinite_blockCoordinateRange 𝔸 a₁
  obtain ⟨b, hb⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf (fB.union fa₁) (Fin N)
  have fb : (𝔸).IsRkFinite (range b) := (𝔸).isRkFinite_of_finite (finite_range b)
  have lb : S.IsLegal y b :=
    S.isLegal_iff_isGenericTupleOver.2 (hb.mono (hL.trans subset_union_left))
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, y₀ = S.mv (i, false) b y := ⟨_, rfl⟩
  have lb₀ : S.IsLegal y₀ b := by
    rw [hy₀]
    exact lb.move _
  have ey : S.mv (i, true) b y₀ = y := by
    rw [hy₀]
    exact S.move_not_move i false lb
  have fL₀ := S.defField_fin (S.grade y₀)
  have hL₀ : (S.defField (S.grade y₀) : Set κ) ⊆
      (𝔸).closure ((S.defField (S.grade y) : Set κ) ∪ range b) := by
    rw [hy₀]
    exact S.defField_move_subset_closure _ lb
  have hL₀' : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure (B ∪ range b) :=
    hL₀.trans ((𝔸).closure_subset_closure (union_subset_union_left (range b) hL))
  have gc : IsGenericTupleOver F ((S.defField (S.grade y) : Set κ) ∪ range b) c :=
    IsGenericTupleOver.exchange (S.isLegal_iff_isGenericTupleOver.1 hc)
      (hb.mono ((union_subset hL hcB).trans subset_union_left))
  have gbc : IsGenericTupleOver F (S.defField (S.grade y₀) : Set κ) (Sum.elim b c) :=
    isGenericTupleOver_sumElim_iff.2 ⟨S.isLegal_iff_isGenericTupleOver.1 lb₀,
      gc.of_subset_closure (union_subset hL₀ (subset_union_right.trans (scl _)))⟩
  obtain ⟨m, hm, gm, em⟩ := hG i y₀ b c ((isGenericTupleOver_intermediateField_iff _).1 gbc)
  rw [ey] at em
  have gm' : IsGenericTupleOver F (S.defField (S.grade y₀) : Set κ) m :=
    ((isGenericTupleOver_intermediateField_iff _).2 gm).comp Sum.inr Sum.inr_injective
  have hm' : range m ⊆ (𝔸).closure (B ∪ range b) := by
    rintro _ ⟨j, rfl⟩
    exact (𝔸).closure_subset_closure_of_subset_closure (union_subset hL₀'
      (union_subset (subset_union_right.trans (scl _)) ((hcB.trans subset_union_left).trans (scl _))))
      (coe_sup_adjoin_subset_closure _ _ (hm j))
  have fE := (fB.union fb).union fa₁
  obtain ⟨B₀, ⟨f0, hB₀, a₀, T₀, ha₀, fT₀, s₀, r₀⟩, hi⟩ :=
    S.exists_hasWordSupportOfRelRank_indepOver hinf ((i, true) :: u) y₀ fE
  have sE : B ∪ range b ⊆ (S.defField (S.grade y₀) : Set κ) ∪ (B ∪ range b ∪ blockCoordinateRange a₁) :=
    subset_union_left.trans subset_union_right
  have g0 : ∀ x : Fin N → κ, IsGenericTupleOver F (S.defField (S.grade y₀) : Set κ) x →
      range x ⊆ (𝔸).closure (B ∪ range b) → IsGenericTupleOver F B₀ x := fun x h1 h2 =>
    (h1.union_of_indepOver_of_subset_closure f0 fL₀ fE hi (scl _) (subset_union_left.trans (scl _))
      (h2.trans ((𝔸).closure_subset_closure sE))).mono subset_union_right
  have f3 := (fB.union fb).union f0
  refine ⟨B ∪ range b ∪ B₀, subset_union_left.trans subset_union_left, f3, ?_,
    fun a a' ha ha' => ?_⟩
  · exact (IsGenericTupleOver.exchange ha₁ hb).union_of_indepOver_of_subset_closure f0 fL₀ fE hi
      hL₀' (sE.trans (scl _)) ((subset_union_right.trans subset_union_right).trans (scl _))
  have cons : ∀ (x : Fin N → κ) (a : Fin u.length → Fin N → κ),
      IsGenericTupleOver F (S.defField (S.grade y₀) : Set κ) x →
      range x ⊆ (𝔸).closure (B ∪ range b) → IsGenericFamilyOver F (B ∪ range b ∪ B₀) a →
      IsGenericFamilyOver F B₀ (Fin.cons x a : Fin (u.length + 1) → Fin N → κ) :=
    fun x a h1 h2 h3 => isGenericFamilyOver_succ_iff.2 ⟨g0 x h1 h2, h3.of_subset_closure
      (union_subset (subset_union_right.trans (scl _))
        (h2.trans ((𝔸).closure_subset_closure subset_union_left)))⟩
  have hα := cons b a (S.isLegal_iff_isGenericTupleOver.1 lb₀) (subset_union_right.trans (scl _)) ha
  have hβ := cons m a' gm' hm' ha'
  obtain ⟨g₀, y0, c0, e0⟩ := S.exists_smul_evalWord_eq_of_isGenericFamilyOver ((i, true) :: u) hB₀ ha₀ hα
  obtain ⟨g₁, y1, c1, e1⟩ := S.exists_smul_evalWord_eq_of_isGenericFamilyOver ((i, true) :: u) hB₀ hα hβ
  obtain ⟨s, r⟩ := s₀.union_image_res y0 c0
  have fT := isRkFinite_image_algEquiv (S.res g₀) fT₀
  rw [r₀] at r
  rw [e0] at s
  generalize S.res g₀ '' T₀ = T at s r fT
  obtain ⟨s', r'⟩ := s.union_image_res y1 c1
  rw [e1] at s'
  have fT' := isRkFinite_image_algEquiv (S.res g₁) fT
  have z1 : S.evalWord ((i, true) :: u) (Fin.cons b a : Fin (u.length + 1) → Fin N → κ) y₀ =
      S.evalWord u a y := by
    rw [← ey]
    rfl
  have z2 : S.evalWord ((i, true) :: u) (Fin.cons m a' : Fin (u.length + 1) → Fin N → κ) y₀ =
      S.evalWord u a' (S.mv (i, true) c y) := by
    rw [em]
    rfl
  rw [z1] at s e1
  rw [z2] at s' e1
  have fixy₀ : ∀ g : 𝒜, g • y = y → (∀ x ∈ B ∪ range b ∪ B₀, S.res g x = x) → g • y₀ = y₀ :=
    fun g h1 h2 => S.smul_eq_of_smul_move_eq i true lb₀ (fun j => h2 _ (Or.inl (Or.inr ⟨j, rfl⟩)))
      (by rwa [ey])
  have low : S.minWordSupportRelRank u ≤ relRkNat 𝔸 T (B ∪ range b ∪ B₀) :=
    S.minWordSupportRelRank_le (y := y) ⟨f3, hL.trans (subset_union_left.trans subset_union_left),
      a, T, ha, fT, fun g h1 h2 => s g (fixy₀ g h1 fun x hx => h2 x (Or.inl hx)) fun x hx =>
        h2 x (hx.imp_left Or.inr), rfl⟩
  have sc : B ∪ range b ∪ B₀ ⊆ (𝔸).closure (B ∪ range b ∪ B₀) := scl _
  have low' : S.minWordSupportRelRank u ≤ relRkNat 𝔸 (S.res g₁ '' T) (B ∪ range b ∪ B₀) := by
    rw [← relRkNat_closure_right]
    refine S.minWordSupportRelRank_le (y := S.mv (i, true) c y) ⟨f3.closure,
      (S.defField_move_subset_closure _ hc).trans ((𝔸).closure_subset_closure
        ((union_subset hL hcB).trans (subset_union_left.trans subset_union_left))), a', _,
      ha'.of_subset_closure subset_rfl, fT', fun g h1 h2 => ?_, rfl⟩
    have h3 := S.smul_eq_of_smul_move_eq i true hc
      (fun j => h2 _ (Or.inl (sc (Or.inl (Or.inl (hcB ⟨j, rfl⟩)))))) h1
    exact s' g (fixy₀ g h3 fun x hx => h2 x (Or.inl (sc hx))) fun x hx =>
      h2 x (hx.imp_left fun h => sc (Or.inr h))
  have ind : ∀ T : Set κ, (𝔸).IsRkFinite T →
      relRkNat 𝔸 T B₀ = S.minWordSupportRelRank ((i, true) :: u) →
      S.minWordSupportRelRank u ≤ relRkNat 𝔸 T (B ∪ range b ∪ B₀) →
      IndepOver 𝔸 T ((𝔸).closure B₀) (B ∪ range b ∪ B₀) := fun T h1 h2 h3 => by
    rw [indepOver_closure_base, indepOver_iff_relRkNat_le h1 f0 f3,
      union_eq_self_of_subset_left subset_union_right, h2]
    exact (hmax _).trans h3
  obtain ⟨τ, t1, t2⟩ := (isHomogeneousAction_algebraicMatroid hinf).stationary _ _ T (S.res g₁)
    (isFinFlat_closure f0) f3 fT ((mem_fixingSubgroup_iff _).2 c1) (ind T fT r low)
    (ind _ fT' (r'.trans r) low')
  have t3 : ∀ x ∈ B ∪ range b ∪ B₀, τ x = x := fun x hx =>
    (mem_fixingSubgroup_iff _).1 t1 x (Or.inr hx)
  obtain ⟨g, hg, rfl⟩ := S.lift y τ fun x hx => t3 x (Or.inl (Or.inl (hL hx)))
  refine ⟨g, hg, t3, ?_⟩
  have := s (g₁⁻¹ * g) (by rw [mul_smul, fixy₀ g hg t3, inv_smul_eq_iff, y1]) (by
    intro x hx
    have : S.res g x = S.res g₁ x := by
      rcases hx with hx | hx
      · rw [t3 x (Or.inr hx), c1 x (scl _ hx)]
      · exact t2 x hx
    rw [map_mul, AlgEquiv.mul_apply, this, S.res_inv_apply])
  rwa [mul_smul, inv_smul_eq_iff, e1] at this

/-- An equality of words before and after a legal move at `y` spreads to the fibre of `grade` through `y`, by the graded-trivial elements. -/
theorem evalWord_eq_evalWord_move_of_grade_eq {u : List (I × Bool)} {l : I × Bool} {y : Y}
    {c : Fin N → κ} {B : Set κ} (hc : S.IsLegal y c) (hL : (S.defField (S.grade y) : Set κ) ⊆ B)
    (hcB : range c ⊆ B) {a a' : Fin u.length → Fin N → κ} (ha : IsGenericFamilyOver F B a)
    (ha' : IsGenericFamilyOver F B a') (e : S.evalWord u a y = S.evalWord u a' (S.mv l c y))
    (y' : Y) (h : S.grade y' = S.grade y) : S.evalWord u a y' = S.evalWord u a' (S.mv l c y') := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' h.symm
  rw [← S.smul_evalWord_of_mem_Gp hg u (ha.mono hL), ← S.smul_move_of_mem_Gp hg l hc,
    ← S.smul_evalWord_of_mem_Gp hg u (ha'.of_subset_closure ((S.defField_move_subset_closure l hc).trans
      ((𝔸).closure_subset_closure (union_subset hL hcB)))), e]

/-- **Absorbing words exist** when `κ` is algebraically closed of infinite rank over `F` and the moves compose. -/
theorem exists_isAbsorbingWord [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ)
    (hG : ∀ i : I, S.MovesCompose i) : ∃ u : List (I × Bool), S.IsAbsorbingWord u := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₁⟩⟩
  · exact ⟨[], fun _ y => hY.elim y⟩
  obtain ⟨u, hmax⟩ := S.exists_forall_minWordSupportRelRank_le hinf y₁
  refine ⟨u, fun i y c B hc fB hL hcB => ⟨fun a ha => ?_, fun a' ha' => ?_⟩⟩
  · obtain ⟨B₃, hB, -, h1, h2⟩ := S.exists_smul_evalWord_eq_evalWord_move hinf hG hmax i hc fB hL hcB ha
    obtain ⟨g, g1, g2, g3⟩ := h2 a a h1 h1
    have g2' : ∀ x ∈ B, S.res g⁻¹ x = x := fun x hx => by
      have := S.res_inv_apply g x
      rwa [g2 x (hB hx)] at this
    have h3 := ha.map_of_fixes _ g2'
    refine ⟨_, h3, S.evalWord_eq_evalWord_move_of_grade_eq hc hL hcB ha h3 ?_⟩
    have h4 := S.smul_evalWord g⁻¹ u a _ (ha.of_subset_closure
      ((S.defField_move_subset_closure (i, true) hc).trans
        ((𝔸).closure_subset_closure (union_subset hL hcB))))
    rw [S.smul_move_of_res_eq _ hc fun j => g2' _ (hcB ⟨j, rfl⟩), ← g3, inv_smul_smul,
      (inv_smul_eq_iff.2 g1.symm : g⁻¹ • y = y)] at h4
    exact h4
  · obtain ⟨B₃, hB, -, h1, h2⟩ := S.exists_smul_evalWord_eq_evalWord_move hinf hG hmax i hc fB hL hcB ha'
    obtain ⟨g, g1, g2, g3⟩ := h2 a' a' h1 h1
    have h3 := ha'.map_of_fixes _ fun x hx => g2 x (hB hx)
    refine ⟨_, h3, S.evalWord_eq_evalWord_move_of_grade_eq hc hL hcB h3 ha' ?_⟩
    rw [← g3, S.smul_evalWord g u a' y (ha'.mono hL), g1]

end MoveSystem

end Singularity.Words
