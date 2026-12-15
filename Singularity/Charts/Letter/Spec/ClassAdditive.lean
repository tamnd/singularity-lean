/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.WordOnClasses
import Singularity.Charts.Proof.Words.GoodShape
import Singularity.Monomialization.Chart.Refinement

/-!
# Additivity of the class map

Part G3a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Two hypotheses on a word transport base: at constants generic over the defining
field the class map is the run of the shape word (`GenericClassMap`), and an equality of two words
of class maps at a tuple passes to its specializations (`WordSpecialization`). Under both, and for
a good shape, the class map is additive in the last constant wherever the reduced denominator does
not vanish.

## Main definitions

* `WordTransportBase.GenericClassMap`: the class map is the shape word at generic constants.
* `WordTransportBase.WordSpecialization`: equalities of words of class maps specialize.

## Main results

* `WordTransportBase.isGenericTupleOver_snoc_units_smul_add`: adding `± t + c` to a generic tuple,
  with `t` generic over the tuple and `c`, keeps it generic.
* `WordTransportBase.isGenericFamilyOver_blocks_of_snoc`: the blocks of a generic tuple.
* `WordTransportBase.reducedDenominator_ne_zero`: the reduced denominator is never zero.
* `WordTransportBase.classMap_add`: additivity of the class map.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial Singularity.Dimension

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
  {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  (hc : IsAttachedSystem T S) (St : WordTransportBase S R sh)

local notation "𝔸" => AlgebraicIndependent.matroid k κ

private theorem isGenericTupleOver_single_iff {B : Set κ} {v : κ} :
    Words.IsGenericTupleOver k B ![v] ↔ v ∉ (𝔸).closure B := by
  rw [Words.isGenericTupleOver_iff]
  refine ⟨fun h => by simpa using h.2 0,
    fun h => ⟨fun i j _ => Subsingleton.elim i j, fun i => ?_⟩⟩
  rw [Fin.fin_one_eq_zero i]
  simpa using h

namespace WordTransportBase

/-- At parameters generic over the defining field, the class map is the shape word. -/
def GenericClassMap : Prop :=
  ∀ (y : PointClassOver K) (α : Fin (M * N) → κ) (s : κ),
    Words.IsGenericTupleOver k (S.defField (S.grade y) : Set κ)
      (Fin.snoc (α := fun _ => κ) α s) →
    St.classMap hc α s y =
      Words.MoveSystem.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s y

/-- An equality of two words of class maps at `x` passes to every `x'` at which each relation of
`x` over the defining field vanishes and no letter hits the zero set of the denominator. -/
def WordSpecialization : Prop :=
  ∀ {ι : Type} [Fintype ι] (Λ₁ Λ₂ : List (ParameterLetter ι (M * N))) (x x' : ι → κ)
    (y : PointClassOver K),
    (∀ f : MvPolynomial ι (S.defField (S.grade y)), aeval x f = 0 → aeval x' f = 0) →
    (∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    (∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    St.wordOnClasses hc Λ₁ x y = St.wordOnClasses hc Λ₂ x y →
    St.wordOnClasses hc Λ₁ x' y = St.wordOnClasses hc Λ₂ x' y

/-- If `a` is generic over `B` and `t` is generic over `B`, `c` and the entries of `a`, then
`a` followed by `ε • t + c` is generic over `B`, for a sign `ε`. -/
theorem isGenericTupleOver_snoc_units_smul_add {m : ℕ} {B : Set κ} {a : Fin m → κ} {t c : κ}
    (ha : Words.IsGenericTupleOver k B a)
    (ht : Words.IsGenericTupleOver k (B ∪ {c} ∪ Set.range a) ![t]) (ε : ℤˣ) :
    Words.IsGenericTupleOver k B (Fin.snoc (α := fun _ => κ) a ((ε : ℤ) • t + c)) := by
  have e : Sum.elim a ![(ε : ℤ) • t + c] ∘ finSumFinEquiv.symm =
      Fin.snoc (α := fun _ => κ) a ((ε : ℤ) • t + c) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [finSumFinEquiv_symm_last]
    | cast i => simp [finSumFinEquiv_symm_apply_castSucc]
  rw [← e]
  refine (Words.isGenericTupleOver_sumElim_iff.2 ⟨ha, ?_⟩).comp finSumFinEquiv.symm
    finSumFinEquiv.symm.injective
  rw [isGenericTupleOver_single_iff] at ht ⊢
  refine fun hv => ht ?_
  have hL := coe_closureField (κ₀ := k) (B ∪ {c} ∪ Set.range a)
  have h₁ : (ε : ℤ) • t + c ∈ closureField k (B ∪ {c} ∪ Set.range a) := by
    rw [← SetLike.mem_coe, hL]
    exact (𝔸).closure_subset_closure (Set.union_subset_union_left _ Set.subset_union_left) hv
  have h₂ : c ∈ closureField k (B ∪ {c} ∪ Set.range a) := by
    rw [← SetLike.mem_coe, hL]
    exact (𝔸).subset_closure _ (Set.subset_univ _) (Or.inl (Or.inr rfl))
  have h₃ := zsmul_mem (sub_mem h₁ h₂) (ε : ℤ)
  rwa [add_sub_cancel_right, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul, ← SetLike.mem_coe, hL] at h₃

/-- The blocks of the constants of a generic tuple `(α, s)` form a generic family. -/
theorem isGenericFamilyOver_blocks_of_snoc {B : Set κ} {α : Fin (M * N) → κ} {s : κ}
    (h : Words.IsGenericTupleOver k B (Fin.snoc (α := fun _ => κ) α s)) :
    Words.IsGenericFamilyOver k B (fun (i : Fin M) (j : Fin N) => α (finProdFinEquiv (i, j))) := by
  have h₁ := h.comp Fin.castSucc (Fin.castSucc_injective _)
  rw [Fin.snoc_comp_castSucc] at h₁
  exact h₁.comp finProdFinEquiv finProdFinEquiv.injective

/-- **The reduced denominator is not zero.** At the class of the base point its value at the base
constants is the residue of a unit; a move carries this to every class. -/
theorem reducedDenominator_ne_zero (y : PointClassOver K) : St.reducedDenominator hc y ≠ 0 := by
  obtain ⟨g, rfl⟩ := S.trans (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩) y
  have hne : aeval St.α₀ (St.reducedDenominator hc (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩)) ≠ 0 := by
    rw [← St.residue_evalAt_constParams hc St.hP₀ rfl St.α₀ St.t₀, ← St.hc₀]
    exact Monomialization.residue_ne_zero_of_absVal_eq_one St.B.adm.abs_eval
  intro h
  have h₁ := St.aeval_reducedDenominator_smul hc g (mkPointClassOver ⟨St.B.P₀, St.hP₀⟩) St.α₀
  rw [h, map_zero] at h₁
  exact (map_ne_zero _).2 hne h₁.symm

/-- **Additivity of the class map.** For a good shape, where the reduced denominator does not
vanish at `α`, the class map at `s + t` is the class map at `t` followed by the class map at `s`. -/
theorem classMap_add (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    {y : PointClassOver K} {α : Fin (M * N) → κ}
    (hα : aeval α (St.reducedDenominator hc y) ≠ 0) (s t : κ) :
    St.classMap hc α (s + t) y = St.classMap hc α s (St.classMap hc α t y) := by
  -- A tuple `x = (a, x₀, x₁)` generic over the defining field of `y`.
  obtain ⟨x, hx⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.defField_fin (S.grade y)) (Fin (M * N) ⊕ Fin 2)
  have ha := hx.comp Sum.inl Sum.inl_injective
  have hxi := (Words.isGenericTupleOver_iff.1 hx).2
  have hone (j : Fin 2) (c : κ)
      (hc' : c ∈ (𝔸).closure ((S.defField (S.grade y) : Set κ) ∪ (Set.range x \ {x (.inr j)}))) :
      Words.IsGenericTupleOver k
        ((S.defField (S.grade y) : Set κ) ∪ {c} ∪ Set.range (x ∘ Sum.inl)) ![x (.inr j)] := by
    rw [isGenericTupleOver_single_iff]
    refine fun h => hxi (.inr j) ((𝔸).closure_subset_closure_of_subset_closure ?_ h)
    rintro z ((hz | rfl) | ⟨i, rfl⟩)
    · exact (𝔸).subset_closure _ (Set.subset_univ _) (Or.inl hz)
    · exact hc'
    · exact (𝔸).subset_closure _ (Set.subset_univ _) (Or.inr ⟨Set.mem_range_self (Sum.inl i),
        fun h => Sum.inl_ne_inr (hx.injective (a₁ := Sum.inl i) (a₂ := Sum.inr j) h)⟩)
  have h0 (j : Fin 2) :
      (0 : κ) ∈ (𝔸).closure ((S.defField (S.grade y) : Set κ) ∪ (Set.range x \ {x (.inr j)})) := by
    rw [← coe_closureField (κ₀ := k)]
    exact zero_mem _
  have hT (t' c : κ) (h : Words.IsGenericTupleOver k
      ((S.defField (S.grade y) : Set κ) ∪ {c} ∪ Set.range (x ∘ Sum.inl)) ![t']) :
      Words.IsGenericTupleOver k (S.defField (S.grade y) : Set κ)
        (Fin.snoc (α := fun _ => κ) (x ∘ Sum.inl) (t' + c)) := by
    have := isGenericTupleOver_snoc_units_smul_add ha h 1
    rwa [Units.val_one, one_smul] at this
  have g₀₁ := hT _ _ (hone 0 (x (.inr 1)) ((𝔸).subset_closure _ (Set.subset_univ _)
    (Or.inr ⟨Set.mem_range_self _, fun h => absurd (hx.injective h) (by simp)⟩)))
  have g₀ := hT _ _ (hone 0 0 (h0 0))
  have g₁ := hT _ _ (hone 1 0 (h0 1))
  rw [add_zero] at g₀ g₁
  have hgood := hsh y _ (isGenericFamilyOver_blocks_of_snoc g₁)
  have hden : aeval (x ∘ Sum.inl) (St.reducedDenominator hc y) ≠ 0 := fun h =>
    St.reducedDenominator_ne_zero hc y
      (((Words.isGenericTupleOver_intermediateField_iff _).1 ha).eq_zero_of_aeval_eq_zero _ h)
  -- The words `[(a, x₀ + x₁)]` and `[(a, x₀), (a, x₁)]` agree at `x`, hence at `(α, s, t)`.
  have hmem : ∀ l ∈ [((Sum.inl, X (.inr 0) + X (.inr 1)) :
      ParameterLetter (Fin (M * N) ⊕ Fin 2) (M * N))] ++ [(Sum.inl, X (.inr 0)),
        (Sum.inl, X (.inr 1))], l.1 = Sum.inl := by
    simp
  have key := @hW (Fin (M * N) ⊕ Fin 2) _ [(Sum.inl, X (.inr 0) + X (.inr 1))]
    [(Sum.inl, X (.inr 0)), (Sum.inl, X (.inr 1))] x (Sum.elim α ![s, t]) y
    (fun f hf => by
      rw [((Words.isGenericTupleOver_intermediateField_iff _).1 hx).eq_zero_of_aeval_eq_zero f hf,
        map_zero])
    (fun l hl => by rw [hmem l hl]; exact hden)
    (fun l hl => by rw [hmem l hl, Sum.elim_comp_inl]; exact hα) ?_
  · simpa [wordOnClasses_cons, wordOnClasses_nil] using key
  simp only [wordOnClasses_cons, wordOnClasses_nil, map_add, aeval_X]
  rw [hG y _ _ g₁, hG (Words.MoveSystem.evalShape R sh
      (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (x (.inr 1)) y) (x ∘ Sum.inl)
      (x (.inr 0)) (by rw [hgood.grade_evalShape]; exact g₀), hG y _ _ g₀₁]
  exact hgood.isAdditiveAt _ _

end WordTransportBase

end Singularity.Charts.Letter
