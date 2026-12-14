/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.ClassMap

/-!
# Words of class maps

Part G1b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). A parameter letter picks coordinates of a tuple `x` and an integer polynomial in
`x`; it acts on classes by the class map at those constants. A word of letters acts on classes,
and, through the transport, on points. Where the reduced denominator does not vanish along the
word, the word on the class of a point is the class of the word at the point.

Words are folded from the right: in `wordOnClasses (l :: Λ) x y` the letter `l` acts last, after
the word `Λ`. This is the order of a product of permutations read left to right, as in
`valueWord`; `Words.MoveSystem.runWord` uses the other order, with its first letter acting first.

## Main definitions

* `AdmissibleAtComp` and `TransportBase.TransportComp`: an isometric automorphism keeps
  admissibility, and the transport commutes with it. Part D2b proves both.
* `ParameterLetter`, `WordTransportBase.wordOnClasses`, `WordTransportBase.applyAtPoint` and
  `WordTransportBase.wordAtPoint`.

## Main results

* `WordTransportBase.aeval_reducedDenominator_smul` and `WordTransportBase.classMap_smul`: the
  reduced denominator and the class map move with the group through its residue map.
* `WordTransportBase.grade_classMap`: the class map keeps the graded data.
* `WordTransportBase.wordOnClasses_eq_mk_wordAtPoint`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal Singularity.Monomialization

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Isometric automorphisms -/

/-- An isometric automorphism `g` keeps admissibility: `(g ∘ Q, g ∘ c)` is admissible with `(Q, c)`
(`IsAdmissibleAt.comp` of part D2b). -/
def AdmissibleAtComp {m : ℕ} (U : MvPolynomial (Fin m) K) : Prop :=
  ∀ (g : isometricAut k κ) ⦃Q : K →ₐ[k] Ω⦄ ⦃c : Fin m → Ω⦄, IsAdmissibleAt U Q c →
    IsAdmissibleAt U (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q) (fun i => (g : Ω ≃ₐ[k] Ω) (c i))

/-- The transport commutes with isometric automorphisms (`TransportBase.transport_comp` of part
D2b). -/
def TransportBase.TransportComp {m : ℕ} {U : MvPolynomial (Fin m) K} (B : TransportBase K U) :
    Prop :=
  ∀ (g : isometricAut k κ) ⦃Q : K →ₐ[k] Ω⦄ ⦃c : Fin m → Ω⦄ (h : IsAdmissibleAt U Q c)
    (h' : IsAdmissibleAt U (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp Q)
      (fun i => (g : Ω ≃ₐ[k] Ω) (c i))),
    B.transport h' = ((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (B.transport h)

/-- A parameter letter over `ι`: the coordinates of a tuple `x : ι → κ` that give the constants
`α`, and an integer polynomial whose value at `x` gives the last constant. -/
abbrev ParameterLetter (ι : Type*) (n : ℕ) : Type _ := (Fin n → ι) × MvPolynomial ι ℤ

variable {I : Type*} {N n M : ℕ} {E : I → IntermediateField k (HahnSeries ℝ κ)}
  {T : ∀ i, GaussFamily (E i) K N}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}

private theorem grade_mk_eq_of_sameGraded (hc : IsAttachedSystem T S) {P Q : K →ₐ[k] Ω}
    (hP : P ∈ pointsOver K) (hQ : Q ∈ pointsOver K) (h : SameGraded P Q) :
    S.grade (mkPointClassOver ⟨P, hP⟩) = S.grade (mkPointClassOver ⟨Q, hQ⟩) := by
  rw [hc.1, hc.1]
  exact Subtype.ext (IsoPoint.gcls_eq_gcls.2 h)

namespace WordTransportBase

variable {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {sh : Words.Shape I M}
  (St : WordTransportBase S R sh)

/-! ### The class map and the group -/

/-- The reduced denominator takes the same values at two classes with the same graded data. -/
theorem aeval_reducedDenominator_eq_of_grade_eq (hc : IsAttachedSystem T S)
    {y₀ y₁ : PointClassOver K} (h : S.grade y₀ = S.grade y₁) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc y₀) = aeval α (St.reducedDenominator hc y₁) := by
  have h₀ := congrArg S.grade (mkPointClassOver_representative y₀)
  rw [← St.residue_evalAt_constParams hc (representative_mem_pointsOver y₀) h₀ α 0,
    St.residue_evalAt_constParams hc (representative_mem_pointsOver y₀) (h₀.trans h) α 0]

/-- The reduced denominator at `g • y`, at the image of `α` by the residue map of `g`, is the image
of its value at `y` and `α`. -/
theorem aeval_reducedDenominator_smul (hc : IsAttachedSystem T S) (g : isometricAut k κ)
    (y : PointClassOver K) (α : Fin (M * N) → κ) :
    aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) =
      S.res g (aeval α (St.reducedDenominator hc y)) := by
  have hy : mkPointClassOver ⟨_, comp_mem_pointsOver g (representative_mem_pointsOver y)⟩ =
      g • y := (smul_mkPointClassOver g _).symm.trans
    (congrArg (g • ·) (mkPointClassOver_representative y))
  rw [← St.residue_evalAt_constParams hc _ (congrArg S.grade hy) _ 0, St.evalAt_constParams,
    St.aeval_reducedDenominator, residue_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd : absVal (representative y (St.Ũ.coeff d)) ≤ 1 :=
    ((mem_pointsOver.1 (representative_mem_pointsOver y)) _).trans_le (St.absVal_coeff_le_one d)
  have hgd : absVal (((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) (representative y (St.Ũ.coeff d))) ≤ 1 :=
    (g.2 _).trans_le hd
  rw [AlgHom.comp_apply, residue_mul hgd (absVal_C_le_one _), residue_C, map_mul, map_prod,
    hc.2.2.2.1 g _ hd]
  simp only [map_pow]
  rfl

/-- The class map keeps the graded data. -/
theorem grade_classMap (hc : IsAttachedSystem T S) (H1 : St.B.SameGradedTransport)
    (α : Fin (M * N) → κ) (s : κ) (y : PointClassOver K) :
    S.grade (St.classMap hc α s y) = S.grade y := by
  unfold classMap
  split_ifs with h hp
  · exact (grade_mk_eq_of_sameGraded hc (representative_mem_pointsOver y) hp (H1 _)).symm.trans
      (congrArg S.grade (mkPointClassOver_representative y))
  all_goals rfl

/-- The class map is equivariant: `g` moves the constants by its residue map. -/
theorem classMap_smul (hc : IsAttachedSystem T S) (H1 : St.B.SameGradedTransport)
    (H2 : St.B.PointNearTransport) (H3 : St.B.TransportComp)
    (HA : AdmissibleAtComp (rename Fin.castSucc St.Ũ)) (g : isometricAut k κ)
    (α : Fin (M * N) → κ) (s : κ) (y : PointClassOver K) :
    g • St.classMap hc α s y = St.classMap hc (fun i => S.res g (α i)) (S.res g s) (g • y) := by
  by_cases h : aeval α (St.reducedDenominator hc y) = 0
  · rw [St.classMap_of_eq_zero hc s h, St.classMap_of_eq_zero hc _
      (by rw [St.aeval_reducedDenominator_smul hc g y α, h, map_zero])]
  have hP := representative_mem_pointsOver y
  have hy := mkPointClassOver_representative y
  have hgy : mkPointClassOver ⟨_, comp_mem_pointsOver g hP⟩ = g • y :=
    (smul_mkPointClassOver g _).symm.trans (congrArg (g • ·) hy)
  have h' : aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) ≠ 0 := by
    rw [St.aeval_reducedDenominator_smul hc g y α]
    exact (map_ne_zero _).2 h
  have hA := St.isAdmissibleAt_constParams hc hP (congrArg S.grade hy) h s
  have hB := St.isAdmissibleAt_constParams hc (comp_mem_pointsOver g hP) (congrArg S.grade hgy)
    h' (S.res g s)
  have key : ∀ a : κ, absVal (HahnSeries.C (S.res g a) -
      (g : Ω ≃ₐ[k] Ω) (HahnSeries.C a)) < 1 := fun a => by
    have h1 : absVal ((g : Ω ≃ₐ[k] Ω) (HahnSeries.C a) -
        HahnSeries.C (residue ((g : Ω ≃ₐ[k] Ω) (HahnSeries.C a)))) < 1 :=
      absVal_sub_C_residue_lt_one ((g.2 _).trans_le (absVal_C_le_one a))
    rwa [← hc.2.2.2.1 g _ (absVal_C_le_one a), residue_C, Valuation.map_sub_swap] at h1
  have hlt : ∀ i, absVal (constParams (fun i => S.res g (α i)) (S.res g s) i -
      (g : Ω ≃ₐ[k] Ω) (constParams α s i)) < 1 := fun i => by
    induction i using Fin.lastCases with
    | last => rw [constParams_last, constParams_last]; exact key s
    | cast i => rw [constParams_castSucc, constParams_castSucc]; exact key (α i)
  rw [St.classMap_eq_mk_transport hc H1 H2 hP hy h s,
    St.classMap_eq_mk_transport hc H1 H2 (comp_mem_pointsOver g hP) hgy h' (S.res g s),
    smul_mkPointClassOver, mkPointClassOver_eq_iff]
  change IsNear K ((((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (St.B.transport hA) : K →ₐ[k] Ω) :
    K →+* Ω) (St.B.transport hB)
  rw [← H3 g hA (HA g hA)]
  refine ⟨Finset.univ.sup fun i => absVal (constParams (fun i => S.res g (α i)) (S.res g s) i -
      (g : Ω ≃ₐ[k] Ω) (constParams α s i)),
    (Finset.sup_lt_iff (by simp)).2 fun i _ => hlt i,
    H2 (HA g hA) hB _ (fun f => by simp) fun i => Finset.le_sup (f := fun i =>
      absVal (constParams (fun i => S.res g (α i)) (S.res g s) i -
        (g : Ω ≃ₐ[k] Ω) (constParams α s i))) (Finset.mem_univ i)⟩

/-! ### Words on classes -/

/-- The word `Λ` of class maps at the tuple `x`: the letter `l` is the class map at the constants
`x ∘ l.1` and `aeval x l.2`, and the first letter acts last. -/
noncomputable def wordOnClasses (hc : IsAttachedSystem T S) {ι : Type*}
    (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : PointClassOver K) :
    PointClassOver K :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem wordOnClasses_nil (hc : IsAttachedSystem T S) {ι : Type*} (x : ι → κ)
    (y : PointClassOver K) : St.wordOnClasses hc [] x y = y :=
  rfl

theorem wordOnClasses_cons (hc : IsAttachedSystem T S) {ι : Type*}
    (l : ParameterLetter ι (M * N)) (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ)
    (y : PointClassOver K) :
    St.wordOnClasses hc (l :: Λ) x y =
      St.classMap hc (x ∘ l.1) (aeval x l.2) (St.wordOnClasses hc Λ x y) :=
  rfl

/-- A word of class maps keeps the graded data. -/
theorem grade_wordOnClasses (hc : IsAttachedSystem T S) (H1 : St.B.SameGradedTransport)
    {ι : Type*} (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : PointClassOver K) :
    S.grade (St.wordOnClasses hc Λ x y) = S.grade y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [wordOnClasses_cons, St.grade_classMap hc H1, ih]

/-- A word of class maps is equivariant: `g` moves the tuple by its residue map. -/
theorem wordOnClasses_smul (hc : IsAttachedSystem T S) (H1 : St.B.SameGradedTransport)
    (H2 : St.B.PointNearTransport) (H3 : St.B.TransportComp)
    (HA : AdmissibleAtComp (rename Fin.castSucc St.Ũ)) (g : isometricAut k κ) {ι : Type*}
    (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (y : PointClassOver K) :
    g • St.wordOnClasses hc Λ x y = St.wordOnClasses hc Λ (fun i => S.res g (x i)) (g • y) := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    have e : S.res g (aeval x l.2) = aeval (fun i => S.res g (x i)) l.2 :=
      MvPolynomial.comp_aeval_apply x ((S.res g : κ →+* κ).toIntAlgHom) l.2
    rw [wordOnClasses_cons, wordOnClasses_cons, St.classMap_smul hc H1 H2 H3 HA, ih, e]
    rfl

/-! ### Words at points -/

open Classical in
/-- One letter at a point: the transport at the constants `(α, s)` where the point is admissible
with them, and the point elsewhere. -/
noncomputable def applyAtPoint (α : Fin (M * N) → κ) (s : κ) (Q : K →ₐ[k] Ω) : K →ₐ[k] Ω :=
  if h : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q (constParams α s) then St.B.transport h
  else Q

theorem applyAtPoint_of_isAdmissibleAt {α : Fin (M * N) → κ} {s : κ} {Q : K →ₐ[k] Ω}
    (h : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q (constParams α s)) :
    St.applyAtPoint α s Q = St.B.transport h := by
  rw [applyAtPoint]
  split_ifs with h'
  · rfl
  · exact absurd h h'

/-- The word `Λ` at the tuple `x`, applied to the point `Q`; the first letter acts last. -/
noncomputable def wordAtPoint {ι : Type*} (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] Ω) : K →ₐ[k] Ω :=
  Λ.foldr (fun l P => St.applyAtPoint (x ∘ l.1) (aeval x l.2) P) Q

theorem wordAtPoint_nil {ι : Type*} (x : ι → κ) (Q : K →ₐ[k] Ω) : St.wordAtPoint [] x Q = Q :=
  rfl

theorem wordAtPoint_cons {ι : Type*} (l : ParameterLetter ι (M * N))
    (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Ω) :
    St.wordAtPoint (l :: Λ) x Q =
      St.applyAtPoint (x ∘ l.1) (aeval x l.2) (St.wordAtPoint Λ x Q) :=
  rfl

/-- A word at a point keeps the leading terms of the point. -/
theorem sameGraded_wordAtPoint (H1 : St.B.SameGradedTransport) {ι : Type*}
    (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Ω) :
    SameGraded Q (St.wordAtPoint Λ x Q) := by
  induction Λ with
  | nil => exact HasSameLeadingTerms.refl _
  | cons l Λ ih =>
    rw [wordAtPoint_cons, applyAtPoint]
    split_ifs with h
    · exact HasSameLeadingTerms.trans ih (H1 h)
    · exact ih

theorem wordAtPoint_mem_pointsOver (H1 : St.B.SameGradedTransport) {ι : Type*}
    (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Ω}
    (hQ : Q ∈ pointsOver K) : St.wordAtPoint Λ x Q ∈ pointsOver K :=
  mem_pointsOver.2 fun f =>
    (HasSameLeadingTerms.absVal_eq (St.sameGraded_wordAtPoint H1 Λ x Q) f).trans
      (mem_pointsOver.1 hQ f)

/-- Where the reduced denominator does not vanish at any letter, the word on the class of a point
is the class of the word at the point. -/
theorem wordOnClasses_eq_mk_wordAtPoint (hc : IsAttachedSystem T S)
    (H1 : St.B.SameGradedTransport) (H2 : St.B.PointNearTransport) {ι : Type*}
    (Λ : List (ParameterLetter ι (M * N))) (x : ι → κ) {y : PointClassOver K}
    {P : K →ₐ[k] Ω} (hP : P ∈ pointsOver K) (hy : mkPointClassOver ⟨P, hP⟩ = y)
    (hΛ : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) :
    St.wordOnClasses hc Λ x y =
      mkPointClassOver ⟨St.wordAtPoint Λ x P, St.wordAtPoint_mem_pointsOver H1 Λ x hP⟩ := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    have hW := St.wordAtPoint_mem_pointsOver H1 Λ x hP
    have ih := ih fun l' hl' => hΛ l' (List.mem_cons.2 (Or.inr hl'))
    have hl : aeval (x ∘ l.1) (St.reducedDenominator hc (mkPointClassOver ⟨_, hW⟩)) ≠ 0 := by
      rw [← ih,
        St.aeval_reducedDenominator_eq_of_grade_eq hc (St.grade_wordOnClasses hc H1 Λ x y)]
      exact hΛ l (List.mem_cons.2 (Or.inl rfl))
    rw [wordOnClasses_cons, ih, St.classMap_eq_mk_transport hc H1 H2 hW rfl hl]
    refine congrArg mkPointClassOver (Subtype.ext ?_)
    exact (St.applyAtPoint_of_isAdmissibleAt
      (St.isAdmissibleAt_constParams hc hW rfl hl (aeval x l.2))).symm

end WordTransportBase

end Singularity.Charts.Letter
