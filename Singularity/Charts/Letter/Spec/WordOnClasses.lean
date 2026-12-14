/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.ClassMap

/-!
# The class map and the group

Part G1b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). An isometric automorphism `g` acts on classes and, through its residue map, on the
constants. Where the transport commutes with `g` and `g` keeps admissibility, the class map at the
constants moved by `g` sends `g • y` to `g` applied to the class map at `y`.

## Main definitions

* `AdmissibleAtComp` and `TransportBase.TransportComp`: an isometric automorphism keeps
  admissibility, and the transport commutes with it. Part D2b proves both.
* `ParameterLetter`: the coordinates and the integer polynomial that give the constants of a letter.

## Main results

* `WordTransportBase.aeval_reducedDenominator_smul` and `WordTransportBase.classMap_smul`: the
  reduced denominator and the class map move with the group through its residue map.
* `WordTransportBase.grade_classMap`: the class map keeps the graded data.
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

end WordTransportBase

end Singularity.Charts.Letter
