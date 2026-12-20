/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.ClassZero

/-!
# The class map in the finite-rank-support group, and the letters of a value word

Part G3c of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). The permutation of a fibre of `grade` given by the class map commutes with the
graded-trivial subgroup, and with every stabilizer element fixing the constants, so it lies in the
finite-rank-support group. Its inverse, powers and integer powers are the class maps at `-s`,
`m • s` and `m • s`. Words of class maps compose along lists, and the value word with exponents
`ε` has a list of letters over the affine point, one block of `|ε j|` letters for each `j`.

## Main definitions

* `WordTransportBase.classMapElement`: the class map as an element of the finite-rank-support
  group of a fibre.
* `WordTransportBase.factorLetter` and `WordTransportBase.wordLetters`: the letters of a value
  word over the affine point, blocks in the order of `List.finRange`.

## Main results

* `WordTransportBase.classMapPerm_mem_finiteRankSupportSubgroup`.
* `WordTransportBase.classMapElement_apply`, `WordTransportBase.classMapElement_inv_apply`,
  `WordTransportBase.classMapElement_pow_apply` and `WordTransportBase.classMapElement_zpow_apply`.
* `WordTransportBase.wordOnClasses_append` and `WordTransportBase.wordOnClasses_replicate`.
* `WordTransportBase.exists_eq_factorLetter_of_mem_wordLetters`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n M : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

namespace WordTransportBase

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {sh : Words.Shape I M}
  (St : WordTransportBase S R sh)

/-- **The class map lies in the finite-rank-support group.** It commutes with the graded-trivial
subgroup, whose residue maps are trivial, and with every stabilizer element fixing the constants
`α` and `s`, by equivariance of the class map. -/
theorem classMapPerm_mem_finiteRankSupportSubgroup (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) :
    St.classMapPerm hc hinf hsh hG hW y₀ α s ∈ S.finiteRankSupportSubgroup y₀ := by
  have key : ∀ g : isometricAut k κ, (∀ i, S.res g (α i) = α i) → S.res g s = s →
      ∀ y, St.classMap hc α s (g • y) = g • St.classMap hc α s y := fun g hα hs y => by
    rw [St.classMap_smul hc St.B.sameGradedTransport St.B.pointNearTransport St.B.transportComp
      (admissibleAtComp _) g α s y, hs, show (fun i => S.res g (α i)) = α from funext hα]
  refine ⟨fun σ hσ x x' hx => ?_, Set.range α ∪ {s},
    (AlgebraicIndependent.matroid k κ).isRkFinite_of_finite
      ((Set.finite_range α).union (Set.finite_singleton s)), fun σ hσ x => Subtype.ext ?_⟩
  · change St.classMap hc α s x'.1 = σ • St.classMap hc α s x.1
    rw [hx]
    exact key σ (fun i => by rw [S.Gp_res σ hσ, AlgEquiv.one_apply])
      (by rw [S.Gp_res σ hσ, AlgEquiv.one_apply]) x.1
  · change St.classMap hc α s (σ.val • x.1) = σ.val • St.classMap hc α s x.1
    exact key σ.val (fun i => hσ _ (Or.inl ⟨i, rfl⟩)) (hσ _ (Or.inr rfl)) x.1

/-- The class map at `(α, s)` as an element of the finite-rank-support group of the fibre of
`grade` through `y₀`. -/
noncomputable def classMapElement (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) : S.finiteRankSupportSubgroup y₀ :=
  ⟨St.classMapPerm hc hinf hsh hG hW y₀ α s,
    St.classMapPerm_mem_finiteRankSupportSubgroup hc hinf hsh hG hW y₀ α s⟩

theorem classMapElement_apply (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) (y : S.Fiber y₀) :
    ((St.classMapElement hc hinf hsh hG hW y₀ α s : Equiv.Perm (S.Fiber y₀)) y).1 =
      St.classMap hc α s y.1 :=
  rfl

theorem classMapElement_inv_apply (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hinf hsh hG hW y₀ α s)⁻¹ : Equiv.Perm (S.Fiber y₀)) y).1 =
      St.classMap hc α (-s) y.1 :=
  rfl

/-- **Powers of the class map.** Where the reduced denominator vanishes every class map is the
identity; elsewhere this is additivity and the class map at `0`. -/
theorem classMapElement_pow_apply (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) (m : ℕ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hinf hsh hG hW y₀ α s) ^ m : Equiv.Perm (S.Fiber y₀)) y).1 =
      St.classMap hc α (m • s) y.1 := by
  induction m generalizing y with
  | zero =>
    rw [pow_zero, Equiv.Perm.one_apply, zero_smul]
    by_cases h : aeval α (St.reducedDenominator hc y.1) = 0
    · exact (St.classMap_of_eq_zero hc 0 h).symm
    · exact (St.classMap_zero hc hinf hsh hG hW h).symm
  | succ m ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, classMapElement_apply, succ_nsmul]
    by_cases h : aeval α (St.reducedDenominator hc y.1) = 0
    · rw [St.classMap_of_eq_zero hc s h, St.classMap_of_eq_zero hc _ h,
        St.classMap_of_eq_zero hc _ h]
    · rw [St.classMap_add hc hinf hsh hG hW h]

theorem classMapElement_zpow_apply (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) (m : ℤ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hinf hsh hG hW y₀ α s) ^ m : Equiv.Perm (S.Fiber y₀)) y).1 =
      St.classMap hc α (m • s) y.1 := by
  have hinv : (St.classMapElement hc hinf hsh hG hW y₀ α s : Equiv.Perm (S.Fiber y₀))⁻¹ =
      St.classMapElement hc hinf hsh hG hW y₀ α (-s) :=
    Equiv.ext fun y => Subtype.ext (by rw [classMapElement_inv_apply, classMapElement_apply])
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, classMapElement_pow_apply, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, hinv, classMapElement_pow_apply, neg_zsmul,
      natCast_zsmul, smul_neg]

/-! ### Words of letters -/

theorem wordOnClasses_append (hc : IsAttachedSystem T S) {ι : Type*}
    (Λ₁ Λ₂ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : PointClassOver K) :
    St.wordOnClasses hc (Λ₁ ++ Λ₂) x y = St.wordOnClasses hc Λ₁ x (St.wordOnClasses hc Λ₂ x y) := by
  induction Λ₁ with
  | nil => rfl
  | cons l Λ ih => rw [List.cons_append, wordOnClasses_cons, wordOnClasses_cons, ih]

theorem wordOnClasses_replicate (hc : IsAttachedSystem T S) {ι : Type*} (m : ℕ)
    (l : ParameterLetter ι (M * N)) (x : ι → κ) (y : PointClassOver K) :
    St.wordOnClasses hc (List.replicate m l) x y =
      (St.classMap hc (x ∘ l.1) (aeval x l.2))^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, wordOnClasses_cons, ih, Function.iterate_succ_apply']

/-- The letter of the factor `j` of a value word: the constants are the block `j` of the affine
point, and the last constant is `s j`, or `-s j` when `ε j` is negative. -/
noncomputable def factorLetter {m L : ℕ} (ε : Fin m → ℤ) (j : Fin m) :
    ParameterLetter ((Fin m × Fin L) ⊕ Fin m) L :=
  (fun i => Sum.inl (j, i), if ε j < 0 then -X (Sum.inr j) else X (Sum.inr j))

/-- The letters of a value word: `|ε j|` copies of the letter of the factor `j`, with the blocks
in the order of `List.finRange m`, so that the first block acts last. -/
noncomputable def wordLetters {m L : ℕ} (ε : Fin m → ℤ) :
    List (ParameterLetter ((Fin m × Fin L) ⊕ Fin m) L) :=
  (List.finRange m).flatMap fun j => List.replicate (ε j).natAbs (factorLetter ε j)

theorem exists_eq_factorLetter_of_mem_wordLetters {m L : ℕ} {ε : Fin m → ℤ}
    {l : ParameterLetter ((Fin m × Fin L) ⊕ Fin m) L} (hl : l ∈ wordLetters ε) :
    ∃ j, l = factorLetter ε j := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hl
  exact ⟨j, List.eq_of_mem_replicate hj⟩

end WordTransportBase

end Singularity.Charts.Letter
