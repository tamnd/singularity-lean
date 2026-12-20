/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.ClassAdditive
import Singularity.Charts.Letter.Spec.TransportFacts

/-!
# The class map at zero, its inverse, and the class map on a fibre

Part G3b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). The four transport properties named on classes hold for every transport base. For
a good shape, under the two hypotheses of part G3a, the class map at `0` is the identity where the
reduced denominator does not vanish, the class map at `-s` undoes the class map at `s`, and the
class map is the run of the shape word at every `s` once the block constants alone are
independent. So the class maps at `s` and `-s` give a permutation of each fibre of `grade`.

## Main definitions

* `WordTransportBase.classMapPerm`: the class map as a permutation of a fibre of `grade`.

## Main results

* `Words.MoveSystem.evalShape_zero_of_isGoodShapeAt`: the run at `0` of a good shape is trivial.
* `TransportBase.sameGradedTransport`, `TransportBase.pointNearTransport`,
  `TransportBase.transportComp`, `admissibleAtComp`: the transport properties on classes.
* `WordTransportBase.classMap_zero`: the class map at `0` is the identity.
* `WordTransportBase.classMap_neg_classMap`: the class map at `-s` undoes the one at `s`.
* `WordTransportBase.classMap_eq_evalShape_of_algebraicIndependent`: the class map is the shape
  word at every `s` for independent block constants.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

/-! ## Item 0, namespace Singularity.Words.MoveSystem -/

namespace Singularity.Words.MoveSystem

variable {F κ 𝒜 Y Ξ I J : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {sh : List (ShapeLetter I J)} {α : J → Fin N → κ} {y : Y}

/-- The run at `0` of a shape good at `y` is the identity: the runs at `0` from `y` and from its
image agree, and the inverse word undoes both. -/
theorem evalShape_zero_of_isGoodShapeAt (h : IsGoodShapeAt S R sh y α) :
    evalShape R sh α 0 y = y := by
  have hy := (h.isLegalShape 0).wordInv
  have he := ((h.isLegalShape 0).of_grade_eq (h.grade_evalShape 0)).1.wordInv
  have hadd := h.isAdditiveAt 0 0
  rw [add_zero] at hadd
  rw [← evalShape_eq_runWord, ← hadd, evalShape_eq_runWord] at he
  exact he.2.symm.trans hy.2

end Singularity.Words.MoveSystem

/-! ## Items 2 to 5, namespace Singularity.Charts.Letter.WordTransportBase -/

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n M : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

local notation "𝔸" => AlgebraicIndependent.matroid k κ

/-- Every transport has the leading terms of its point. -/
theorem TransportBase.sameGradedTransport {m : ℕ} {U : MvPolynomial (Fin m) K}
    (B : TransportBase K U) : B.SameGradedTransport :=
  fun _ _ h => B.sameGraded_transport h

/-- Near admissible pairs have near transports. -/
theorem TransportBase.pointNearTransport {m : ℕ} {U : MvPolynomial (Fin m) K}
    (B : TransportBase K U) : B.PointNearTransport :=
  fun _ _ _ _ h h' _ hQ hc => B.pointNear_transport h h' hQ hc

/-- The transport commutes with isometric automorphisms. -/
theorem TransportBase.transportComp {m : ℕ} {U : MvPolynomial (Fin m) K}
    (B : TransportBase K U) : B.TransportComp :=
  fun g _ _ h h' => B.transport_comp h g h'

/-- Isometric automorphisms keep admissibility. -/
theorem admissibleAtComp {m : ℕ} (U : MvPolynomial (Fin m) K) : AdmissibleAtComp U :=
  fun g _ _ h => h.comp g

namespace WordTransportBase

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {sh : Words.Shape I M}
  (St : WordTransportBase S R sh)

/-- **The class map at `0` is the identity** where the reduced denominator does not vanish. At
constants `a` generic over the defining field, write `0 = t + (-t)` with `t` generic over `a`;
additivity and the generic class map reduce to the run at `0`. Then the words `[(a, 0)]` and `[]`
agree at `a`, and so at `α`. -/
theorem classMap_zero (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    {y : PointClassOver K} {α : Fin (M * N) → κ}
    (hα : aeval α (St.reducedDenominator hc y) ≠ 0) :
    St.classMap hc α 0 y = y := by
  obtain ⟨a, ha⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf
    (S.defField_fin (S.grade y)) (Fin (M * N))
  obtain ⟨u, hu⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf
    (((S.defField_fin (S.grade y)).union ((𝔸).isRkFinite_of_finite (Set.finite_singleton 0))).union
      ((𝔸).isRkFinite_of_finite (Set.finite_range a))) (Fin 1)
  have ht : Words.IsGenericTupleOver k
      ((S.defField (S.grade y) : Set κ) ∪ {0} ∪ Set.range a) ![u 0] := by
    rwa [show ![u 0] = u from funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl]
  have gp := isGenericTupleOver_snoc_units_smul_add ha ht 1
  have gm := isGenericTupleOver_snoc_units_smul_add ha ht (-1)
  rw [Units.val_one, one_smul, add_zero] at gp
  rw [Units.val_neg, Units.val_one, neg_smul, one_smul, add_zero] at gm
  have hgood := hsh y _ (isGenericFamilyOver_blocks_of_snoc gp)
  have hia := (Words.isGenericTupleOver_intermediateField_iff _).1 ha
  have hden : aeval a (St.reducedDenominator hc y) ≠ 0 := fun h =>
    St.reducedDenominator_ne_zero hc y (hia.eq_zero_of_aeval_eq_zero _ h)
  have hgen : St.classMap hc a 0 y = y := by
    rw [← add_neg_cancel (u 0), St.classMap_add hc hinf hsh hG hW hden,
      hG (St.classMap hc a (-u 0) y) a (u 0)
        (by rw [St.grade_classMap hc St.B.sameGradedTransport]; exact gp),
      hG y a (-u 0) gm, ← hgood.isAdditiveAt (u 0) (-u 0), add_neg_cancel]
    exact Words.MoveSystem.evalShape_zero_of_isGoodShapeAt hgood
  have hmem : ∀ l ∈ ([(id, 0)] : List (ParameterLetter (Fin (M * N)) (M * N))) ++ [],
      l = (id, 0) := by
    simp
  have key := @hW (Fin (M * N)) _ [(id, 0)] [] a α y
    (fun f hf => by rw [hia.eq_zero_of_aeval_eq_zero f hf, map_zero])
    (fun l hl => by rw [hmem l hl]; exact hden)
    (fun l hl => by rw [hmem l hl]; exact hα)
    (by simpa [wordOnClasses_cons, wordOnClasses_nil] using hgen)
  simpa [wordOnClasses_cons, wordOnClasses_nil] using key

/-- **The class map at `-s` undoes the class map at `s`.** Where the reduced denominator vanishes
both are the identity; elsewhere this is additivity at `(-s, s)` and the class map at `0`. -/
theorem classMap_neg_classMap (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    {y : PointClassOver K} {α : Fin (M * N) → κ} (s : κ) :
    St.classMap hc α (-s) (St.classMap hc α s y) = y := by
  by_cases h : aeval α (St.reducedDenominator hc y) = 0
  · rw [St.classMap_of_eq_zero hc s h, St.classMap_of_eq_zero hc (-s) h]
  rw [← St.classMap_add hc hinf hsh hG hW h, neg_add_cancel, St.classMap_zero hc hinf hsh hG hW h]

/-- **The class map is the shape word at every `s`** once the block constants are independent
over the defining field: write `s = t + (-t + s)` with `t` generic over `α` and `s`, so that both
summands are generic, and use additivity on both sides. -/
theorem classMap_eq_evalShape_of_algebraicIndependent (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    {y : PointClassOver K} {α : Fin (M * N) → κ}
    (hα : AlgebraicIndependent (S.defField (S.grade y)) α) (s : κ) :
    St.classMap hc α s y =
      Words.MoveSystem.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s y := by
  have ha : Words.IsGenericTupleOver k (S.defField (S.grade y) : Set κ) α :=
    (Words.isGenericTupleOver_intermediateField_iff _).2 hα
  have hden : aeval α (St.reducedDenominator hc y) ≠ 0 := fun h =>
    St.reducedDenominator_ne_zero hc y (hα.eq_zero_of_aeval_eq_zero _ h)
  obtain ⟨u, hu⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf
    ((((S.defField_fin (S.grade y)).union
      ((𝔸).isRkFinite_of_finite (Set.finite_singleton 0))).union
      ((𝔸).isRkFinite_of_finite (Set.finite_singleton s))).union
      ((𝔸).isRkFinite_of_finite (Set.finite_range α))) (Fin 1)
  rw [show u = ![u 0] from funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl] at hu
  have h₀ : Words.IsGenericTupleOver k
      ((S.defField (S.grade y) : Set κ) ∪ {0} ∪ Set.range α) ![u 0] :=
    hu.mono fun z hz => by
      simp only [Set.mem_union, Set.mem_singleton_iff] at hz ⊢
      tauto
  have hs : Words.IsGenericTupleOver k
      ((S.defField (S.grade y) : Set κ) ∪ {s} ∪ Set.range α) ![u 0] :=
    hu.mono fun z hz => by
      simp only [Set.mem_union, Set.mem_singleton_iff] at hz ⊢
      tauto
  have g₁ := isGenericTupleOver_snoc_units_smul_add ha h₀ 1
  have g₂ := isGenericTupleOver_snoc_units_smul_add ha hs (-1)
  rw [Units.val_one, one_smul, add_zero] at g₁
  rw [Units.val_neg, Units.val_one, neg_smul, one_smul] at g₂
  have hgood := hsh y _ (isGenericFamilyOver_blocks_of_snoc g₁)
  rw [← add_neg_cancel_left (u 0) s, St.classMap_add hc hinf hsh hG hW hden,
    hG (St.classMap hc α (-u 0 + s) y) α (u 0)
      (by rw [St.grade_classMap hc St.B.sameGradedTransport]; exact g₁),
    hG y α _ g₂, ← hgood.isAdditiveAt (u 0) (-u 0 + s)]

/-- The class map at `s` as a permutation of the fibre of `grade` through `y₀`, with inverse the
class map at `-s`. -/
noncomputable def classMapPerm (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) : Equiv.Perm (S.Fiber y₀) where
  toFun y := ⟨St.classMap hc α s y.1,
    (St.grade_classMap hc St.B.sameGradedTransport α s y.1).trans y.2⟩
  invFun y := ⟨St.classMap hc α (-s) y.1,
    (St.grade_classMap hc St.B.sameGradedTransport α (-s) y.1).trans y.2⟩
  left_inv y := Subtype.ext (St.classMap_neg_classMap hc hinf hsh hG hW (y := y.1) (α := α) s)
  right_inv y := Subtype.ext (by
    have h := St.classMap_neg_classMap hc hinf hsh hG hW (y := y.1) (α := α) (-s)
    rwa [neg_neg] at h)

theorem classMapPerm_apply (hc : IsAttachedSystem T S)
    (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hsh : Words.IsGoodShape S R sh) (hG : St.GenericClassMap hc) (hW : St.WordSpecialization hc)
    (y₀ : PointClassOver K) (α : Fin (M * N) → κ) (s : κ) (y : S.Fiber y₀) :
    (St.classMapPerm hc hinf hsh hG hW y₀ α s y).1 = St.classMap hc α s y.1 :=
  rfl

end WordTransportBase

end Singularity.Charts.Letter
