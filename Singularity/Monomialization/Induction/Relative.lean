/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.FinTrdeg
import Singularity.Monomialization.Abhyankar.Inequality
import Singularity.Monomialization.Induction.State
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Terminal pairs, states and the relative statement

Sections 14.2 and 14.3 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`: a field with a terminal pair has positive corank (Lemma 14.2.2), the variable of a terminal pair adds neither values nor residues (Lemma 14.2.3), it can be normalized to have absolute value less than `1` (Lemma 14.2.4), so a terminal pair gives a state (Lemma 14.3.4), and the relative statement, Proposition 14.3.5(b), in the direction that is used.

## Main definitions

* `HenselizationInvariance k κ`: the statement of Theorem 13.3.7 in `Ω`, LM depends only on the henselization.

## Main results

* `IsTerminalPair.corank_add_one`, `IsTerminalPair.corank_pos`: Lemma 14.2.2. For a terminal pair `(l, T)` for `K`, `cork(l) = cork(K) - 1`, so `cork(K) ≥ 1`.
* `IsTerminalPair.transcendental`, `IsTerminalPair.ratRank_adjoinOne`, `IsTerminalPair.residueTrdeg_adjoinOne`: Lemma 14.2.3. For a terminal pair `(l, T)`, `T` is transcendental over `l`, and `l(T)` has the rational rank and the residue transcendence degree of `l`.
* `IsTerminalPair.exists_isState`: Lemmas 14.2.4 and 14.3.4. A terminal pair `(l, T)` gives a state `(l, U)` with `|U| < 1` and `l(U) = l(T)`.
* `oneVariableProperty_of_states`: Proposition 14.3.5(b), the direction "if", given Theorem 13.3.7.

## The proof

Lemma 14.2.2 is the book's computation: `cork(l) = trdeg_k l - rr(l) - s(l) = trdeg_k K - 1 - rr(K) - s(K)`, and Abhyankar's inequality for `l` (`ratRank_add_residueTrdeg_le`) makes the subtractions of natural numbers exact.

The book reads Lemma 14.2.3 off the fact that the henselization is an immediate extension (H1). The proof here uses less. Every element of `K` is separable algebraic over `l(T)`, and every element of `l(T)` over `K`, because `K^h = l(T)^h` and a henselization is algebraic. An algebraic extension does not change the transcendence degree, the rational rank or the residue transcendence degree, and these three only grow with the field. So `trdeg_k K ≤ trdeg_k l(T)`, which forces `T` to be transcendental over `l`, and `rr(l) ≤ rr(l(T)) ≤ rr(K) = rr(l)`, and the same for `s`.

The henselization here is `Singularity.Charts.henselization` of Definition 20.2.5 (a). For `Ω` algebraically closed it is the henselization `henselizationIn` of Definition 4.5.1, by `Singularity.Charts.henselization_eq_henselizationIn`.

## What is not proved

Theorem 13.3.7 is proved for `Ω` algebraically closed as `henselizationInvariance` in `Chart/HenselizationInvariance.lean`, which imports this file. Proposition 14.3.5(a) and the direction "only if" of Proposition 14.3.5(b) are not stated.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k]

section Algebraic

variable {E : Type*} [Field E] [Algebra k E] {F G : IntermediateField k E}

/-- The transcendence degree grows with the field. -/
theorem trdeg_le_of_le (h : F ≤ G) : Algebra.trdeg k F ≤ Algebra.trdeg k G :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

/-- If every element of `G` is algebraic over `F`, then `F` and `G` lie in a field `H` algebraic over `F`. -/
theorem exists_isAlgebraic_le (hG : ∀ y ∈ G, IsAlgebraic F y) :
    ∃ H : IntermediateField k E, F ≤ H ∧ G ≤ H ∧ ∀ y ∈ H, IsAlgebraic F y := by
  refine ⟨IntermediateField.adjoin k ((F : Set E) ∪ G),
    fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx),
    fun x hx => IntermediateField.subset_adjoin k _ (Or.inr hx), fun y hy => ?_⟩
  refine isAlgebraic_of_mem_adjoin ?_ hy
  rintro t (ht | ht)
  · exact isAlgebraic_algebraMap (⟨t, ht⟩ : F)
  · exact hG t ht

/-- If every element of `G` is algebraic over `F`, then `trdeg_k G ≤ trdeg_k F`. -/
theorem trdeg_le_of_isAlgebraic (hG : ∀ y ∈ G, IsAlgebraic F y) :
    Algebra.trdeg k G ≤ Algebra.trdeg k F := by
  obtain ⟨H, hFH, hGH, hH⟩ := exists_isAlgebraic_le hG
  exact (trdeg_le_of_le hGH).trans (trdeg_eq_of_isAlgebraic hFH hH).le

end Algebraic

variable {κ : Type u} [Field κ] [Algebra k κ]

section Invariants

variable {F G : IntermediateField k (HahnSeries ℝ κ)}

/-- The rational rank grows with the field. -/
theorem ratRank_mono (h : F ≤ G) : ratRank F ≤ ratRank G :=
  Submodule.rank_mono (Submodule.span_mono fun _ ⟨f, hf, h0, hx⟩ => ⟨f, h hf, h0, hx⟩)

/-- The residue transcendence degree grows with the field. -/
theorem residueTrdeg_mono (h : F ≤ G) : residueTrdeg F ≤ residueTrdeg G :=
  trdeg_le_of_le (IntermediateField.adjoin.mono k _ _
    (Set.image_mono fun _ hf => ⟨h hf.1, hf.2⟩))

/-- If every element of `G` is algebraic over `F`, then `rr(G) ≤ rr(F)`. -/
theorem ratRank_le_of_isAlgebraic (hG : ∀ y ∈ G, IsAlgebraic F y) : ratRank G ≤ ratRank F := by
  obtain ⟨H, hFH, hGH, hH⟩ := exists_isAlgebraic_le hG
  exact (ratRank_mono hGH).trans (ratRank_eq_of_isAlgebraic hFH hH).le

/-- If every element of `G` is algebraic over `F`, then `s(G) ≤ s(F)`. -/
theorem residueTrdeg_le_of_isAlgebraic (hG : ∀ y ∈ G, IsAlgebraic F y) :
    residueTrdeg G ≤ residueTrdeg F := by
  obtain ⟨H, hFH, hGH, hH⟩ := exists_isAlgebraic_le hG
  exact (residueTrdeg_mono hGH).trans (residueTrdeg_eq_of_isAlgebraic hFH hH).le

/-- A subfield lies in its henselization. -/
theorem mem_henselization {x : HahnSeries ℝ κ} (hx : x ∈ F) : x ∈ henselization F :=
  ⟨isSeparable_algebraMap (⟨x, hx⟩ : F), fun ε hε => ⟨x, hx, by rwa [sub_self, map_zero]⟩⟩

/-- The henselization is algebraic. -/
theorem isAlgebraic_of_mem_henselization {x : HahnSeries ℝ κ} (hx : x ∈ henselization F) :
    IsAlgebraic F x :=
  hx.1.isIntegral.isAlgebraic

/-- Two subfields with the same henselization are algebraic over each other. -/
theorem isAlgebraic_of_henselization_eq (h : henselization F = henselization G)
    {x : HahnSeries ℝ κ} (hx : x ∈ G) : IsAlgebraic F x := by
  refine isAlgebraic_of_mem_henselization ?_
  rw [h]
  exact mem_henselization hx

end Invariants

/-- The field `L(aU)` is `L(U)` for a nonzero `a ∈ L`. -/
theorem adjoinOne_mul_eq {L : IntermediateField k (HahnSeries ℝ κ)} {a U : HahnSeries ℝ κ}
    (ha : a ∈ L) (ha0 : a ≠ 0) : adjoinOne L (a * U) = adjoinOne L U := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro t (ht | ⟨_, rfl⟩)
    · exact le_adjoinOne L U ht
    · exact mul_mem (le_adjoinOne L U ha) mem_adjoinOne_self
  · rintro t (ht | ⟨_, rfl⟩)
    · exact le_adjoinOne L _ ht
    · have := mul_mem (le_adjoinOne L (a * U) (inv_mem ha)) (mem_adjoinOne_self (L := L))
      rwa [inv_mul_cancel_left₀ ha0] at this

variable {K l : IntermediateField k (HahnSeries ℝ κ)} {T : HahnSeries ℝ κ}

namespace IsTerminalPair

/-- **Lemma 14.2.2**: for a terminal pair `(l, T)` for `K`, `cork(l) = cork(K) - 1`, that is `cork(l) + 1 = cork(K)`. -/
theorem corank_add_one (hlT : IsTerminalPair K l T) : corank l + 1 = corank K := by
  have hl := hlT.isFunctionFieldIn.1
  obtain ⟨-, -, hle⟩ := ratRank_add_residueTrdeg_le hl
  have hK : (Algebra.trdeg k K).toNat = (Algebra.trdeg k l).toNat + 1 := by
    rw [← hlT.trdeg_add_one, Cardinal.toNat_add (trdeg_lt_aleph0_of_fg hl) Cardinal.one_lt_aleph0,
      Cardinal.one_toNat]
  unfold corank
  rw [hK, ← hlT.ratRank_eq, ← hlT.residueTrdeg_eq]
  omega

/-- **Lemma 14.2.2**: a field `K` with a terminal pair has positive corank, `cork(K) ≥ 1`. -/
theorem corank_pos (hlT : IsTerminalPair K l T) : 0 < corank K :=
  hlT.corank_add_one ▸ Nat.succ_pos _

/-- Lemma 14.2.3: the variable `T` of a terminal pair `(l, T)` is transcendental over `l`. -/
theorem transcendental (hlT : IsTerminalPair K l T) : Transcendental l T := by
  intro ha
  have h1 : Algebra.trdeg k K ≤ Algebra.trdeg k (adjoinOne l T) :=
    trdeg_le_of_isAlgebraic fun _ hy => isAlgebraic_of_henselization_eq hlT.henselization_eq hy
  rw [trdeg_adjoinOne_of_isAlgebraic ha, ← hlT.trdeg_add_one] at h1
  have : Algebra.EssFiniteType k l := IntermediateField.essFiniteType_iff.2 hlT.isFunctionFieldIn.1
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k l)
  rw [hn] at h1
  have h2 : ((n + 1 : ℕ) : Cardinal.{u}) ≤ n := by exact_mod_cast h1
  exact absurd (Nat.cast_le.1 h2) (by omega)

/-- Lemma 14.2.3: for a terminal pair `(l, T)`, `rr(l(T)) = rr(l)`. -/
theorem ratRank_adjoinOne (hlT : IsTerminalPair K l T) : ratRank (adjoinOne l T) = ratRank l :=
  le_antisymm ((ratRank_le_of_isAlgebraic fun _ hy =>
      isAlgebraic_of_henselization_eq hlT.henselization_eq.symm hy).trans hlT.ratRank_eq.ge)
    (ratRank_mono (le_adjoinOne l T))

/-- Lemma 14.2.3: for a terminal pair `(l, T)`, `s(l(T)) = s(l)`. -/
theorem residueTrdeg_adjoinOne (hlT : IsTerminalPair K l T) :
    residueTrdeg (adjoinOne l T) = residueTrdeg l :=
  le_antisymm ((residueTrdeg_le_of_isAlgebraic fun _ hy =>
      isAlgebraic_of_henselization_eq hlT.henselization_eq.symm hy).trans
        hlT.residueTrdeg_eq.ge)
    (residueTrdeg_mono (le_adjoinOne l T))

/-- Lemmas 14.2.4 and 14.3.4: a terminal pair `(l, T)` gives a state `(l, U)` with `|U| < 1` and `l(U) = l(T)`, namely `U = c^N T` for `c ∈ l` with `0 < |c| < 1` and `N` large. -/
theorem exists_isState (hlT : IsTerminalPair K l T) :
    ∃ U, IsState l U ∧ absVal U < 1 ∧ adjoinOne l U = adjoinOne l T := by
  have hl := hlT.isFunctionFieldIn
  -- An element `c ∈ l` with `0 < |c| < 1`.
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c ∈ l, c ≠ 0 ∧ absVal c < 1 := by
    obtain ⟨f, hf, h0, h1⟩ := hl.2
    have hf0 : f ≠ 0 := fun h => h0 (by rw [h, map_zero])
    rcases h1.lt_or_gt with h1 | h1
    · exact ⟨f, hf, hf0, h1⟩
    · exact ⟨f⁻¹, inv_mem hf, inv_ne_zero hf0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1⟩
  have hT0 : T ≠ 0 := fun h => hlT.transcendental (h ▸ isAlgebraic_zero)
  have hT : 0 < absVal T := pos_iff_ne_zero.2 ((map_ne_zero _).2 hT0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hT) hc1
  have hmem : c ^ N ∈ l := pow_mem hc N
  have heq := adjoinOne_mul_eq (U := T) hmem (pow_ne_zero N hc0)
  refine ⟨c ^ N * T, ⟨hl, fun ha => hlT.transcendental ?_, ?_, ?_, Or.inl ?_⟩, ?_, heq⟩
  · exact isAlgebraic_of_mem_adjoinOne ha (by rw [heq]; exact mem_adjoinOne_self)
  · rw [heq, hlT.ratRank_adjoinOne]
  · rw [heq, hlT.residueTrdeg_adjoinOne]
  all_goals
    rw [map_mul, map_pow]
    exact (mul_lt_mul_of_pos_right hN hT).trans_eq (inv_mul_cancel₀ hT.ne')

end IsTerminalPair

variable (k κ) in
/-- Theorem 13.3.7, henselization invariance, in the big field `Ω = κ((t^ℝ))`: let `K` and `K'` be function fields in `Ω` with `K^h = K'^h`. If `K` has LM, then `K'` has LM. For `Ω` algebraically closed it is proved as `henselizationInvariance` in `Chart/HenselizationInvariance.lean`. -/
def HenselizationInvariance : Prop :=
  ∀ K K' : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn K → IsFunctionFieldIn K' →
    henselization K = henselization K' → HasLM K → HasLM K'

/-- Proposition 14.3.5(b), the direction that is used, in the big field `Ω = κ((t^ℝ))`, given Theorem 13.3.7: fix `d`. If, under `LM_d(Ω)`, the field `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`, then `OV_d` holds. -/
theorem oneVariableProperty_of_states (h : HenselizationInvariance k κ) {d : ℕ}
    (hS : LMInDim k κ d → ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ),
      IsState l U → Algebra.trdeg k l = d → absVal U < 1 → HasLM (adjoinOne l U)) :
    OneVariableProperty k κ d := by
  rintro hLM K hK ⟨l, T, hlT, hd⟩
  obtain ⟨U, hU, hU1, heq⟩ := hlT.exists_isState
  refine h (adjoinOne l U) K (isFunctionFieldIn_adjoinOne hlT.isFunctionFieldIn U) hK ?_
    (hS hLM l U hU hd hU1)
  rw [heq]
  exact hlT.henselization_eq

end Singularity.Monomialization
