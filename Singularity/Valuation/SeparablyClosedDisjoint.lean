/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Linear disjointness over a separably closed subfield, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Section 9.16 of the handbook. It proves two general facts of field theory. They do not refer to the field `F_ex`.

Let `Ω` be an algebraically closed field and let `K` be a field with an algebra map `K → Ω`.

## Main results

* `coeff_minpoly_mem`: let `E` be an intermediate field of `Ω/K` and let `α ∈ Ω` be algebraic over `K`. If a subfield `S` of `Ω` over `K` contains all roots of the minimal polynomial of `α` over `K`, then `S` contains all coefficients of the minimal polynomial of `α` over `E`.
* `mem_bot_of_mem_adjoin_simple`: if `t` is transcendental over `K`, then `K` is algebraically closed in `K(t)`.
* `isSeparable_of_isSeparable_adjoin_transcendental`: if `t` is transcendental over `K` and `z` is algebraic over `K` and separable over `K(t)`, then `z` is separable over `K`. This is the step "`F = U(t₁)` is separable over `U`" of the proof of Theorem 9.16.2, part 1, of the handbook.
* `isSeparable_of_forall_mem`: separability over `E` gives separability over each larger field.
* `linearIndependent_of_separablyClosed`: Lemma 9.16.1, part 2, of the handbook ([Lan02]). If `K` is separably closed in `E`, then a family of elements of `Ω` that are separable over `K` and linearly independent over `K` stays linearly independent over `E`.
-/

namespace Singularity.SeparablyClosedDisjoint

open Polynomial IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- An elementary symmetric function of a multiset of elements of a subfield lies in the subfield. -/
theorem esymm_mem (S : IntermediateField K Ω) {s : Multiset Ω} (hs : ∀ x ∈ s, x ∈ S) (n : ℕ) :
    s.esymm n ∈ S := by
  unfold Multiset.esymm
  refine multiset_sum_mem _ fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  refine multiset_prod_mem _ fun x hx => hs x ?_
  exact Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hx

/-- **The coefficients of the minimal polynomial over a larger field.** Let `E` be an intermediate field of `Ω/K` and let `α ∈ Ω` be integral over `K`. If the subfield `S` contains all roots in `Ω` of the minimal polynomial of `α` over `K`, then `S` contains all coefficients of the minimal polynomial of `α` over `E`. The proof uses the formulas of Vieta. -/
theorem coeff_minpoly_mem [IsAlgClosed Ω] (E : IntermediateField K Ω) {α : Ω}
    (hα : IsIntegral K α) (S : IntermediateField K Ω)
    (hS : ∀ x : Ω, aeval x (minpoly K α) = 0 → x ∈ S) (i : ℕ) :
    ((minpoly E α).coeff i : Ω) ∈ S := by
  have hαE : IsIntegral E α := hα.tower_top
  have hmon : (minpoly E α).Monic := minpoly.monic hαE
  set G : Polynomial Ω := (minpoly E α).map (algebraMap E Ω) with hG
  have hGmon : G.Monic := hmon.map _
  have hG0 : G ≠ 0 := hGmon.ne_zero
  have hcoeff : G.coeff i = ((minpoly E α).coeff i : Ω) := by
    rw [hG, coeff_map]; rfl
  rw [← hcoeff]
  have hroots : ∀ x ∈ G.roots, x ∈ S := by
    intro x hx
    apply hS
    have hx' : aeval x (minpoly E α) = 0 := by
      have := (mem_roots hG0).1 hx
      rwa [IsRoot, hG, eval_map_algebraMap] at this
    obtain ⟨h, hh⟩ := minpoly.dvd_map_of_isScalarTower K E α
    rw [← aeval_map_algebraMap E x (minpoly K α), hh, map_mul, hx', zero_mul]
  by_cases hi : i ≤ G.natDegree
  · rw [coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hi, hGmon.leadingCoeff,
      one_mul]
    exact S.toSubfield.mul_mem (S.toSubfield.pow_mem (S.toSubfield.neg_mem S.toSubfield.one_mem) _)
      (esymm_mem S hroots _)
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
    exact S.zero_mem

/-- The coefficients of the minimal polynomial over `E` of an element `α` that is algebraic over `K` are algebraic over `K`. -/
theorem isAlgebraic_coeff_minpoly [IsAlgClosed Ω] (E : IntermediateField K Ω) {α : Ω}
    (hα : IsIntegral K α) (i : ℕ) : IsAlgebraic K ((minpoly E α).coeff i : Ω) := by
  refine mem_algebraicClosure_iff.1 (coeff_minpoly_mem E hα (algebraicClosure K Ω) ?_ i)
  intro x hx
  exact mem_algebraicClosure_iff.2 ⟨minpoly K α, minpoly.ne_zero hα, hx⟩

/-- The coefficients of the minimal polynomial over `E` of an element `α` that is separable over `K` are separable over `K`. -/
theorem isSeparable_coeff_minpoly [IsAlgClosed Ω] (E : IntermediateField K Ω) {α : Ω}
    (hα : IsSeparable K α) (i : ℕ) : IsSeparable K ((minpoly E α).coeff i : Ω) := by
  refine mem_separableClosure_iff.1 (coeff_minpoly_mem E hα.isIntegral (separableClosure K Ω) ?_ i)
  intro x hx
  exact mem_separableClosure_iff.2 (Separable.of_dvd hα (minpoly.dvd K x hx))

/-- If all coefficients of the minimal polynomial of `α` over `E` lie in `K`, then this polynomial comes from a monic polynomial over `K` with the same degree that has `α` as a root. -/
theorem exists_lift_minpoly (E : IntermediateField K Ω) {α : Ω} (hα : IsIntegral E α)
    (h : ∀ i, ((minpoly E α).coeff i : Ω) ∈ (⊥ : IntermediateField K Ω)) :
    ∃ q : Polynomial K, q.map (algebraMap K E) = minpoly E α ∧
      q.natDegree = (minpoly E α).natDegree ∧ q.Monic ∧ aeval α q = 0 := by
  have hlifts : minpoly E α ∈ lifts (algebraMap K E) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    obtain ⟨a, ha⟩ := mem_bot.1 (h n)
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨q, hq, hdeg, hmon⟩ := lifts_and_natDegree_eq_and_monic hlifts (minpoly.monic hα)
  refine ⟨q, hq, hdeg, hmon, ?_⟩
  rw [← aeval_map_algebraMap E α q, hq, minpoly.aeval]

/-- **`K` is algebraically closed in `K(t)`.** If `t ∈ Ω` is transcendental over `K` and `c ∈ K(t)` is algebraic over `K`, then `c ∈ K`. -/
theorem mem_bot_of_mem_adjoin_simple {t c : Ω} (ht : Transcendental K t) (hc : c ∈ K⟮t⟯)
    (halg : IsAlgebraic K c) : c ∈ (⊥ : IntermediateField K Ω) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff K c).1 hc
  by_cases hs : aeval t s = 0
  · rw [hs, div_zero]
    exact zero_mem _
  set A := algebraicClosure K Ω
  have htA : Transcendental A t := ht.algebraicClosure
  have hcA : aeval t r / aeval t s ∈ A := mem_algebraicClosure_iff.2 halg
  set c' : A := ⟨_, hcA⟩
  set P : Polynomial A := r.map (algebraMap K A) - C c' * s.map (algebraMap K A) with hP
  have hev : aeval t P = 0 := by
    rw [hP, map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap]
    change aeval t r - aeval t r / aeval t s * aeval t s = 0
    rw [div_mul_cancel₀ _ hs, sub_self]
  have hP0 : P = 0 := by
    by_contra hne
    exact htA ⟨P, hne, hev⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  obtain ⟨i, hi⟩ : ∃ i, s.coeff i ≠ 0 := by
    have := mt Polynomial.ext_iff.2 hs0
    simpa using this
  have hcoeff := congrArg (fun Q : Polynomial A => ((Q.coeff i : A) : Ω)) hP0
  simp only [hP, coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at hcoeff
  change algebraMap K Ω (r.coeff i) - aeval t r / aeval t s * algebraMap K Ω (s.coeff i) = 0
    at hcoeff
  have hsi : algebraMap K Ω (s.coeff i) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K Ω).injective).2 hi
  have heq : aeval t r / aeval t s = algebraMap K Ω (r.coeff i / s.coeff i) := by
    rw [map_div₀, eq_div_iff hsi]
    exact (sub_eq_zero.1 hcoeff).symm
  rw [heq]
  exact IntermediateField.algebraMap_mem _ _

/-- **Separable over `K(t)` and algebraic over `K` gives separable over `K`** (the step "`F = U(t₁)` is separable over `U`" of the proof of Theorem 9.16.2, part 1, of the handbook). Let `t ∈ Ω` be transcendental over `K`. If `z ∈ Ω` is algebraic over `K` and separable over `K(t)`, then `z` is separable over `K`. -/
theorem isSeparable_of_isSeparable_adjoin_transcendental [IsAlgClosed Ω] {t z : Ω}
    (ht : Transcendental K t) (hz : IsIntegral K z) (hsep : IsSeparable K⟮t⟯ z) :
    IsSeparable K z := by
  have hbot : ∀ i, ((minpoly K⟮t⟯ z).coeff i : Ω) ∈ (⊥ : IntermediateField K Ω) := fun i =>
    mem_bot_of_mem_adjoin_simple ht ((minpoly K⟮t⟯ z).coeff i).2
      (isAlgebraic_coeff_minpoly K⟮t⟯ hz i)
  obtain ⟨q, hq, -, -, hroot⟩ := exists_lift_minpoly K⟮t⟯ hz.tower_top hbot
  have hqsep : q.Separable := by
    have : (q.map (algebraMap K K⟮t⟯)).Separable := by rw [hq]; exact hsep
    exact (separable_map _).1 this
  exact hqsep.of_dvd (minpoly.dvd K z hroot)

/-- Separability moves up to a larger field. Let `E` be an intermediate field of `Ω/K` and let `M` be an intermediate field of `Ω/L` that contains `E`. If `x` is separable over `E`, then `x` is separable over `M`. -/
theorem isSeparable_of_forall_mem {L : Type*} [Field L] [Algebra L Ω] {E : IntermediateField K Ω}
    {M : IntermediateField L Ω} (h : ∀ e ∈ E, e ∈ M) {x : Ω} (hx : IsSeparable E x) :
    IsSeparable M x := by
  let φ : E →+* M :=
    { toFun := fun e => ⟨e, h e e.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : (algebraMap M Ω).comp φ = algebraMap E Ω := RingHom.ext fun _ => rfl
  refine Separable.of_dvd (Separable.map (p := minpoly E x) hx (f := φ)) (minpoly.dvd M x ?_)
  rw [aeval_def, eval₂_map, hφ, ← aeval_def, minpoly.aeval]

/-- The degree of `α` over `E` is at least the degree of `α` over `K`, if `α` is separable over `K` and `K` is separably closed in `E`. -/
theorem natDegree_minpoly_le [IsAlgClosed Ω] (E : IntermediateField K Ω)
    (hE : ∀ e ∈ E, IsSeparable K e → e ∈ (⊥ : IntermediateField K Ω)) {α : Ω}
    (hα : IsSeparable K α) : (minpoly K α).natDegree ≤ (minpoly E α).natDegree := by
  have hbot : ∀ i, ((minpoly E α).coeff i : Ω) ∈ (⊥ : IntermediateField K Ω) := fun i =>
    hE _ ((minpoly E α).coeff i).2 (isSeparable_coeff_minpoly E hα i)
  obtain ⟨q, -, hdeg, hmon, hroot⟩ := exists_lift_minpoly E hα.isIntegral.tower_top hbot
  rw [← hdeg]
  exact natDegree_le_of_dvd (minpoly.dvd K α hroot) hmon.ne_zero

/-- **Lemma 9.16.1, part 2, of the handbook** ([Lan02]). Let `E` be an intermediate field of `Ω/K` such that `K` is separably closed in `E`: each element of `E` that is separable over `K` lies in `K`. Then a family of elements of `Ω` that are separable over `K` and linearly independent over `K` is linearly independent over `E`. In other words, a separable algebraic extension of `K` and `E` are linearly disjoint over `K`. -/
theorem linearIndependent_of_separablyClosed [IsAlgClosed Ω] (E : IntermediateField K Ω)
    (hE : ∀ e ∈ E, IsSeparable K e → e ∈ (⊥ : IntermediateField K Ω)) {ι : Type*}
    (f : ι → Ω) (hsep : ∀ i, IsSeparable K (f i)) (hli : LinearIndependent K f) :
    LinearIndependent E f := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  set A : IntermediateField K Ω := adjoin K (Set.range (f ∘ (Subtype.val : s → ι)))
  have hfin : Finite (Set.range (f ∘ (Subtype.val : s → ι))) := Set.finite_range _
  have : FiniteDimensional K A := finiteDimensional_adjoin fun x hx => by
    obtain ⟨j, rfl⟩ := hx
    exact (hsep _).isIntegral
  have : Algebra.IsSeparable K A := (isSeparable_adjoin_iff_isSeparable K _).2 fun x hx => by
    obtain ⟨j, rfl⟩ := hx
    exact hsep _
  let pb : PowerBasis K A := Field.powerBasisOfFiniteOfSeparable K A
  have hgen : IsSeparable K (pb.gen : Ω) :=
    (Algebra.IsSeparable.isSeparable K pb.gen).map (f := A.val) A.val.injective
  have hmin : (minpoly K (pb.gen : Ω)) = minpoly K pb.gen :=
    minpoly.algHom_eq A.val A.val.injective pb.gen
  have hle : pb.dim ≤ (minpoly E (pb.gen : Ω)).natDegree := by
    rw [← pb.natDegree_minpoly, ← hmin]
    exact natDegree_minpoly_le E hE hgen
  have hpow : LinearIndependent E (A.val ∘ pb.basis) := by
    have h1 := (linearIndependent_pow (K := E) (pb.gen : Ω)).comp (Fin.castLE hle)
      (Fin.castLE_injective hle)
    convert h1 using 1
    ext j
    simp [pb.coe_basis]
  have hdisj : A.LinearDisjoint E := LinearDisjoint.of_basis_left pb.basis hpow
  let a : s → A := fun j => ⟨f j, subset_adjoin K _ ⟨j, rfl⟩⟩
  have ha : LinearIndependent K a := LinearIndependent.of_comp A.val.toLinearMap (hli.comp _ Subtype.val_injective)
  exact hdisj.linearIndependent_left ha

end Singularity.SeparablyClosedDisjoint
