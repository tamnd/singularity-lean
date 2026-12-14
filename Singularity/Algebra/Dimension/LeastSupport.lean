/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.GroupAction.Support
import Singularity.Algebra.Dimension.IndepOver

/-!
# Least supports

This file continues the dimension theory of the folder (issue #1435, item Θ2c). A group `Γ` acts on a set `κ` with a matroid `M`, homogeneously in the sense of `IsHomogeneousAction`, and on a second set `Y`. A set `A ⊆ κ` supports `y : Y` when every element of `Γ` that fixes `A` pointwise fixes `y` (`MulAction.Supports`). In the application `Y` is a group of matrices over an algebraically closed field `κ` and the support of a matrix is the closure of its entries.

The main result is that an element with a support of finite rank has a least one. The proof is extremal: among the flats of least rank that support `y`, a pair with the largest relative rank has relative rank zero, by freeness, canonicity and stationarity of the action, so the flat of least rank is unique, and freeness again shows that it lies in the closure of every support of finite rank.

* `Singularity.Dimension.leastSupport`: the intersection of all flats of finite rank that support `y`, with `isFinFlat_leastSupport`, `supports_leastSupport`, `leastSupport_subset`, `leastSupport_subset_closure`, `eRk_leastSupport_le`, `leastSupport_smul` and `supports_inter` (the intersection of two supporting flats of finite rank supports `y`).
* `Singularity.Dimension.HasBoundedSupport`: every element has a supporting flat of rank at most `n`.
* Relative rank of sets: `eRk_union_tsub_le`, `eRk_union_tsub_anti`, `eRk_union_tsub_eq_zero_iff` and `eRk_smul_union_tsub_of_mem`, used again in `Dimension/RelRank.lean`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Pointwise Matroid

/-- Proves an inclusion between unions and intersections of sets by propositional logic. -/
local macro "set_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢; tauto))

/-- Proves an equality between unions and intersections of sets by propositional logic. -/
local macro "set_eq" : tactic =>
  `(tactic| (ext x; simp only [Set.mem_union, Set.mem_inter_iff]; tauto))

variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ}
  {A B C D S T X : Set κ}

/-! ### Relative rank of sets

The difference `M.eRk (S ∪ A) - M.eRk A` is the rank of `S` over `A`. -/

private lemma exists_eRk_eq_natCast (h : M.IsRkFinite X) (hT : T ⊆ X) :
    ∃ n : ℕ, M.eRk T = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (h.subset hT).eRk_lt_top.ne
  exact ⟨n, hn.symm⟩

theorem eRk_union_tsub_le (S A : Set κ) : M.eRk (S ∪ A) - M.eRk A ≤ M.eRk S :=
  tsub_le_iff_right.2 (le_add_self.trans (M.eRk_inter_add_eRk_union_le S A))

theorem eRk_union_tsub_anti (h : M.IsRkFinite (S ∪ B)) (hAB : A ⊆ B) :
    M.eRk (S ∪ B) - M.eRk B ≤ M.eRk (S ∪ A) - M.eRk A := by
  have hs := M.eRk_inter_add_eRk_union_le (S ∪ A) B
  rw [show S ∪ A ∪ B = S ∪ B by set_eq] at hs
  have hi : M.eRk A ≤ M.eRk ((S ∪ A) ∩ B) := M.eRk_mono (by set_sub)
  have h1 : M.eRk A ≤ M.eRk (S ∪ A) := M.eRk_mono subset_union_right
  have h2 : M.eRk B ≤ M.eRk (S ∪ B) := M.eRk_mono subset_union_right
  obtain ⟨sb, hsb⟩ := exists_eRk_eq_natCast h subset_rfl
  obtain ⟨b, hb⟩ := exists_eRk_eq_natCast h subset_union_right
  obtain ⟨sa, hsa⟩ := exists_eRk_eq_natCast h (show S ∪ A ⊆ S ∪ B by set_sub)
  obtain ⟨a, ha⟩ := exists_eRk_eq_natCast h (show A ⊆ S ∪ B by set_sub)
  obtain ⟨i, hi'⟩ := exists_eRk_eq_natCast h (show (S ∪ A) ∩ B ⊆ S ∪ B by set_sub)
  simp only [hsb, hb, hsa, ha, hi'] at hs hi h1 h2 ⊢
  norm_cast at hs hi h1 h2 ⊢
  omega

theorem eRk_union_tsub_eq_zero_iff (hE : M.E = univ) (h : M.IsRkFinite (S ∪ A)) :
    M.eRk (S ∪ A) - M.eRk A = 0 ↔ S ⊆ M.closure A := by
  refine ⟨fun h0 => ?_, fun hS => ?_⟩
  · rw [(h.subset subset_union_right).closure_eq_closure_of_subset_of_eRk_ge_eRk
      subset_union_right (tsub_eq_zero_iff_le.1 h0)]
    exact M.subset_closure_of_subset' subset_union_left (by rw [hE]; exact subset_univ _)
  · rw [union_comm, eRk_union_eq_of_subset_closure hS, tsub_self]

private lemma indepOver_iff_relRk (h : M.IsRkFinite (C ∪ A ∪ B)) :
    IndepOver M C A B ↔ M.eRk (C ∪ (A ∪ B)) - M.eRk (A ∪ B) = M.eRk (C ∪ A) - M.eRk A := by
  unfold IndepOver
  rw [← union_assoc]
  have h1 : M.eRk A ≤ M.eRk (C ∪ A) := M.eRk_mono subset_union_right
  have h2 : M.eRk (A ∪ B) ≤ M.eRk (C ∪ A ∪ B) := M.eRk_mono (by set_sub)
  obtain ⟨u, hu⟩ := exists_eRk_eq_natCast h subset_rfl
  obtain ⟨ab, hab⟩ := exists_eRk_eq_natCast h (show A ∪ B ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨ca, hca⟩ := exists_eRk_eq_natCast h (show C ∪ A ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨a, ha⟩ := exists_eRk_eq_natCast h (show A ⊆ C ∪ A ∪ B by set_sub)
  simp only [hu, hab, hca, ha] at h1 h2 ⊢
  norm_cast at h1 h2 ⊢
  constructor <;> intro h' <;> omega

private lemma exists_relRk_eq (h : M.IsRkFinite (S ∪ A)) :
    ∃ k : ℕ, M.eRk (S ∪ A) - M.eRk A = k := by
  obtain ⟨s, hs⟩ := exists_eRk_eq_natCast h subset_rfl
  obtain ⟨a, ha⟩ := exists_eRk_eq_natCast h subset_union_right
  exact ⟨s - a, by rw [hs, ha]; norm_cast⟩

theorem mem_fixingSubgroup_of_subset {σ : Γ} (hσ : σ ∈ fixingSubgroup Γ B) (h : A ⊆ B) :
    σ ∈ fixingSubgroup Γ A :=
  (mem_fixingSubgroup_iff Γ).2 fun a ha => (mem_fixingSubgroup_iff Γ).1 hσ a (h ha)

theorem eRk_smul_union_tsub_of_mem (hG : IsHomogeneousAction Γ M) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ A) (S : Set κ) :
    M.eRk (σ • S ∪ A) - M.eRk A = M.eRk (S ∪ A) - M.eRk A := by
  have e : σ • S ∪ A = σ • (S ∪ A) := by rw [smul_set_union, smul_eq_of_mem_fixingSubgroup hσ]
  rw [e, hG.eRk_smul]

theorem IsHomogeneousAction.subset_ground (hG : IsHomogeneousAction Γ M) (X : Set κ) : X ⊆ M.E := by
  rw [hG.ground_eq]
  exact subset_univ X

/-! ### Supports -/

variable (Γ M)

/-- Every element of `Y` has a supporting flat of rank at most `n`. -/
def HasBoundedSupport (Y : Type*) [MulAction Γ Y] (n : ℕ) : Prop :=
  ∀ y : Y, ∃ A : Set κ, M.IsFlat A ∧ M.eRk A ≤ n ∧ MulAction.Supports Γ A y

variable {Y : Type*} [MulAction Γ Y]

/-- The least support of `y`: the intersection of all flats of finite rank that support `y`. -/
def leastSupport (y : Y) : Set κ :=
  ⋂₀ {A | IsFinFlat M A ∧ MulAction.Supports Γ A y}

variable {Γ M} {n : ℕ} {x y z : Y}

theorem supports_iff_fixingSubgroup :
    MulAction.Supports Γ A y ↔ ∀ σ ∈ fixingSubgroup Γ A, σ • y = y :=
  ⟨fun h σ hσ => h σ fun a ha => (mem_fixingSubgroup_iff Γ).1 hσ a ha,
    fun h σ hσ => h σ ((mem_fixingSubgroup_iff Γ).2 fun _ ha => hσ ha)⟩

/-- Moving a support of `y` by `σ` gives a support of `σ • y`. -/
theorem supports_smul (σ : Γ) (h : MulAction.Supports Γ A y) :
    MulAction.Supports Γ (σ • A) (σ • y) := by
  intro g hg
  have e : (σ⁻¹ * g * σ) • y = y := h _ fun a ha => by
    rw [mul_smul, mul_smul, hg (smul_mem_smul_set ha), inv_smul_smul]
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at e

theorem leastSupport_subset (hA : IsFinFlat M A) (h : MulAction.Supports Γ A y) :
    leastSupport Γ M y ⊆ A :=
  sInter_subset_of_mem ⟨hA, h⟩

theorem HasBoundedSupport.exists_isFinFlat (hF : HasBoundedSupport Γ M Y n) (y : Y) :
    ∃ A, IsFinFlat M A ∧ MulAction.Supports Γ A y :=
  let ⟨A, h1, h2, h3⟩ := hF y
  ⟨A, ⟨h1, eRk_lt_top_iff.1 (h2.trans_lt (ENat.natCast_lt_top n))⟩, h3⟩

/-! ### Existence of the least support -/

/-- If moving `B` over `A` never gives a larger relative rank, then `A ∩ B` supports `y`. -/
private lemma supports_inter_of_le (hG : IsHomogeneousAction Γ M) (hA : IsFinFlat M A)
    (hB : IsFinFlat M B) (sA : MulAction.Supports Γ A y) (sB : MulAction.Supports Γ B y)
    (hmax : ∀ σ ∈ fixingSubgroup Γ A, M.eRk (σ • B ∪ B) - M.eRk B ≤ M.eRk (B ∪ A) - M.eRk A) :
    MulAction.Supports Γ (A ∩ B) y := by
  have fA := hA.2
  have fB := hB.2
  have hC := hA.inter hB
  -- a copy of `B` over `A` that is independent of `B`
  obtain ⟨σ, hσ, hi⟩ := hG.exists_indepOver A B B fA fB fB
  have fσB : M.IsRkFinite (σ • B) := (hG.isRkFinite_smul σ B).2 fB
  have h1 : M.eRk (σ • B ∪ (A ∪ B)) - M.eRk (A ∪ B) = M.eRk (B ∪ A) - M.eRk A := by
    rw [(indepOver_iff_relRk ((fσB.union fA).union fB)).1 hi, eRk_smul_union_tsub_of_mem hG hσ B]
  have iA : IndepOver M (σ • B) A (A ∪ B) := indepOver_union_base.2 hi
  have iB : IndepOver M (σ • B) B (A ∪ B) := by
    rw [indepOver_iff_relRk ((fσB.union fB).union (fA.union fB)),
      show B ∪ (A ∪ B) = A ∪ B by set_eq]
    refine le_antisymm (eRk_union_tsub_anti (fσB.union (fA.union fB)) subset_union_right) ?_
    rw [h1]
    exact hmax σ hσ
  have iC := hG.indepOver_inter A B (A ∪ B) (σ • B) hA hB subset_union_left subset_union_right
    (fA.union fB) fσB iA iB
  have h2 : M.eRk (B ∪ (A ∩ B)) - M.eRk (A ∩ B) = M.eRk (B ∪ A) - M.eRk A := by
    rw [indepOver_iff_relRk ((fσB.union hC.2).union (fA.union fB)),
      show A ∩ B ∪ (A ∪ B) = A ∪ B by set_eq, h1,
      eRk_smul_union_tsub_of_mem hG (mem_fixingSubgroup_of_subset hσ inter_subset_left) B] at iC
    exact iC.symm
  -- an element fixing `A ∩ B` fixes `y`
  rw [supports_iff_fixingSubgroup] at sA ⊢
  intro τ hτ
  have fτA : M.IsRkFinite (τ • A) := (hG.isRkFinite_smul τ A).2 fA
  obtain ⟨σ', hσ', hi'⟩ := hG.exists_indepOver A (τ • A) B fA fτA fB
  have fσ'B : M.IsRkFinite (σ' • B) := (hG.isRkFinite_smul σ' B).2 fB
  have sσ'B : MulAction.Supports Γ (σ' • B) y := by
    have e := supports_smul σ' sB
    rwa [sA σ' hσ'] at e
  have i3 : IndepOver M (σ' • B) (A ∩ B) (A ∪ τ • A) := by
    rw [indepOver_iff_relRk ((fσ'B.union hC.2).union (fA.union fτA)),
      show A ∩ B ∪ (A ∪ τ • A) = A ∪ τ • A by set_eq,
      (indepOver_iff_relRk ((fσ'B.union fA).union fτA)).1 hi', eRk_smul_union_tsub_of_mem hG hσ' B,
      eRk_smul_union_tsub_of_mem hG (mem_fixingSubgroup_of_subset hσ' inter_subset_left) B, h2]
  have fU : M.IsRkFinite (A ∪ τ • A ∪ A ∩ B ∪ σ' • B) :=
    ((fA.union fτA).union hC.2).union fσ'B
  obtain ⟨ρ, hρ, e⟩ := hG.stationary (A ∩ B) (σ' • B) A τ hC fσ'B fA hτ
    (i3.symm.mono_left subset_union_left fU) (i3.symm.mono_left subset_union_right fU)
  have e1 : ρ • y = y :=
    supports_iff_fixingSubgroup.1 sσ'B ρ (mem_fixingSubgroup_of_subset hρ subset_union_right)
  have e2 : (ρ⁻¹ * τ) • y = y :=
    sA _ ((mem_fixingSubgroup_iff Γ).2 fun a ha => by rw [mul_smul, ← e a ha, inv_smul_smul])
  rwa [mul_smul, inv_smul_eq_iff, e1] at e2

/-- A supporting flat of finite rank of least rank is unique. -/
private lemma exists_unique_minRank (hG : IsHomogeneousAction Γ M)
    (h : ∃ A, IsFinFlat M A ∧ MulAction.Supports Γ A y) :
    ∃ A, IsFinFlat M A ∧ MulAction.Supports Γ A y ∧
      ∀ B, IsFinFlat M B → MulAction.Supports Γ B y → M.eRk B = M.eRk A → B = A := by
  classical
  have hex : ∃ e : ℕ, ∃ A, IsFinFlat M A ∧ MulAction.Supports Γ A y ∧ M.eRk A = e := by
    obtain ⟨A, bA, sA⟩ := h
    obtain ⟨e, he⟩ := exists_eRk_eq_natCast bA.2 subset_rfl
    exact ⟨e, A, bA, sA, he⟩
  set e := Nat.find hex with he
  have hmin : ∀ A, IsFinFlat M A → MulAction.Supports Γ A y → (e : ℕ∞) ≤ M.eRk A := by
    intro A bA sA
    obtain ⟨k, hk⟩ := exists_eRk_eq_natCast bA.2 subset_rfl
    rw [hk]
    exact_mod_cast Nat.find_min' hex ⟨A, bA, sA, hk⟩
  obtain ⟨A₀, b₀, s₀, r₀⟩ := Nat.find_spec hex
  rw [← he] at r₀
  let P : ℕ → Prop := fun k => ∃ A B, IsFinFlat M A ∧ IsFinFlat M B ∧
    MulAction.Supports Γ A y ∧ MulAction.Supports Γ B y ∧ M.eRk A = e ∧ M.eRk B = e ∧
    M.eRk (B ∪ A) - M.eRk A = k
  have hP : ∀ k, P k → k ≤ e := by
    rintro k ⟨A, B, -, -, -, -, -, rB, hk⟩
    have := eRk_union_tsub_le (M := M) B A
    rw [hk, rB] at this
    exact_mod_cast this
  have hP0 : P 0 := ⟨A₀, A₀, b₀, b₀, s₀, s₀, r₀, r₀, by simp⟩
  have hle : ∀ k, P k → k ≤ Nat.findGreatest P e := fun k hk => Nat.le_findGreatest (hP k hk) hk
  -- any pair of least rank has relative rank at most the greatest one
  have hpair : ∀ A B, IsFinFlat M A → IsFinFlat M B → MulAction.Supports Γ A y →
      MulAction.Supports Γ B y → M.eRk A = e → M.eRk B = e →
      M.eRk (B ∪ A) - M.eRk A ≤ (Nat.findGreatest P e : ℕ∞) := by
    intro A B bA bB sA sB rA rB
    obtain ⟨k, hk⟩ := exists_relRk_eq (bB.2.union bA.2)
    rw [hk]
    exact_mod_cast hle k ⟨A, B, bA, bB, sA, sB, rA, rB, hk⟩
  obtain ⟨A, B, bA, bB, sA, sB, rA, rB, hf⟩ := Nat.findGreatest_spec (Nat.zero_le e) hP0
  have sC : MulAction.Supports Γ (A ∩ B) y := by
    refine supports_inter_of_le hG bA bB sA sB fun σ hσ => ?_
    rw [hf]
    have sσB := supports_smul σ sB
    rw [supports_iff_fixingSubgroup.1 sA σ hσ] at sσB
    exact hpair B (σ • B) bB ((hG.isFinFlat_smul σ B).2 bB) sB sσB rB (by rw [hG.eRk_smul, rB])
  have bC := bA.inter bB
  have h0 : M.eRk (B ∪ A ∩ B) - M.eRk (A ∩ B) = 0 := by
    rw [union_eq_self_of_subset_right inter_subset_right]
    refine tsub_eq_zero_of_le ?_
    rw [rB]
    exact hmin _ bC sC
  have hf0 : Nat.findGreatest P e = 0 := by
    have := eRk_union_tsub_anti (bB.2.union bA.2) (inter_subset_left (t := B))
    rw [h0, hf, nonpos_iff_eq_zero] at this
    exact_mod_cast this
  have key : ∀ A B, IsFinFlat M A → IsFinFlat M B → MulAction.Supports Γ A y →
      MulAction.Supports Γ B y → M.eRk A = e → M.eRk B = e → B ⊆ A := by
    intro A B bA bB sA sB rA rB
    have := hpair A B bA bB sA sB rA rB
    rw [hf0, Nat.cast_zero, nonpos_iff_eq_zero,
      eRk_union_tsub_eq_zero_iff hG.ground_eq (bB.2.union bA.2), bA.1.closure] at this
    exact this
  exact ⟨A₀, b₀, s₀, fun B bB sB rB => subset_antisymm
    (key _ _ b₀ bB s₀ sB r₀ (rB.trans r₀)) (key _ _ bB b₀ sB s₀ (rB.trans r₀) r₀)⟩

private lemma leastSupport_spec (hG : IsHomogeneousAction Γ M)
    (h : ∃ A, IsFinFlat M A ∧ MulAction.Supports Γ A y) :
    IsFinFlat M (leastSupport Γ M y) ∧ MulAction.Supports Γ (leastSupport Γ M y) y ∧
      ∀ S : Set κ, M.IsRkFinite S → MulAction.Supports Γ S y →
        leastSupport Γ M y ⊆ M.closure S := by
  obtain ⟨A, bA, sA, hu⟩ := exists_unique_minRank hG h
  have key : ∀ S : Set κ, M.IsRkFinite S → MulAction.Supports Γ S y → A ⊆ M.closure S := by
    intro S fS sS
    obtain ⟨σ, hσ, hi⟩ := hG.exists_indepOver S A A fS bA.2 bA.2
    have sσA := supports_smul σ sA
    rw [supports_iff_fixingSubgroup.1 sS σ hσ] at sσA
    rw [hu _ ((hG.isFinFlat_smul σ A).2 bA) sσA (hG.eRk_smul σ A)] at hi
    exact hi.subset_closure_of_self (bA.2.union fS) (hG.subset_ground A)
  have e : leastSupport Γ M y = A := subset_antisymm (leastSupport_subset bA sA)
    (subset_sInter fun B hB => (key B hB.1.2 hB.2).trans hB.1.1.closure.subset)
  rw [e]
  exact ⟨bA, sA, key⟩

/-! ### Properties of the least support -/

theorem isFinFlat_leastSupport (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M Y n)
    (y : Y) : IsFinFlat M (leastSupport Γ M y) :=
  (leastSupport_spec hG (hF.exists_isFinFlat y)).1

theorem supports_leastSupport (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M Y n)
    (y : Y) : MulAction.Supports Γ (leastSupport Γ M y) y :=
  (leastSupport_spec hG (hF.exists_isFinFlat y)).2.1

/-- The least support lies in the closure of every support of finite rank. -/
theorem leastSupport_subset_closure (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M Y n) (hS : M.IsRkFinite S) (h : MulAction.Supports Γ S y) :
    leastSupport Γ M y ⊆ M.closure S :=
  (leastSupport_spec hG (hF.exists_isFinFlat y)).2.2 S hS h

theorem eRk_leastSupport_le (hF : HasBoundedSupport Γ M Y n) (y : Y) :
    M.eRk (leastSupport Γ M y) ≤ n := by
  obtain ⟨A, h1, h2, h3⟩ := hF y
  exact (M.eRk_mono (leastSupport_subset
    ⟨h1, eRk_lt_top_iff.1 (h2.trans_lt (ENat.natCast_lt_top n))⟩ h3)).trans h2

/-- An element of `Γ` that fixes a set containing the least support of `y` fixes `y`. -/
theorem smul_eq_of_leastSupport_subset (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M Y n) {σ : Γ} (hσ : σ ∈ fixingSubgroup Γ D)
    (h : leastSupport Γ M y ⊆ D) : σ • y = y :=
  supports_iff_fixingSubgroup.1 (supports_leastSupport hG hF y) σ
    (mem_fixingSubgroup_of_subset hσ h)

/-- The intersection of two supporting flats of finite rank is a support. -/
theorem supports_inter (hG : IsHomogeneousAction Γ M) (hA : IsFinFlat M A) (hB : IsFinFlat M B)
    (sA : MulAction.Supports Γ A y) (sB : MulAction.Supports Γ B y) :
    MulAction.Supports Γ (A ∩ B) y :=
  (leastSupport_spec hG ⟨A, hA, sA⟩).2.1.mono
    (subset_inter (leastSupport_subset hA sA) (leastSupport_subset hB sB))

private lemma leastSupport_smul_subset (hG : IsHomogeneousAction Γ M) (σ : Γ) (y : Y) :
    leastSupport Γ M (σ • y) ⊆ σ • leastSupport Γ M y := by
  intro a ha
  rw [mem_smul_set_iff_inv_smul_mem, leastSupport, mem_sInter]
  intro B hB
  rw [leastSupport, mem_sInter] at ha
  exact mem_smul_set_iff_inv_smul_mem.1
    (ha _ ⟨(hG.isFinFlat_smul σ B).2 hB.1, supports_smul σ hB.2⟩)

theorem leastSupport_smul (hG : IsHomogeneousAction Γ M) (σ : Γ) (y : Y) :
    leastSupport Γ M (σ • y) = σ • leastSupport Γ M y := by
  refine subset_antisymm (leastSupport_smul_subset hG σ y) ?_
  have h := leastSupport_smul_subset hG σ⁻¹ (σ • y)
  rw [inv_smul_smul] at h
  exact smul_set_subset_iff_subset_inv_smul_set.2 h

end Singularity.Dimension
