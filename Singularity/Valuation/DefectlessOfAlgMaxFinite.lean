/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.GroupTheory.Sylow
import Singularity.Valuation.T2UnionLevels
import Singularity.Valuation.T1HenselExtension

/-!
# A henselian field whose finite extensions are algebraically maximal is defectless

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box L2, module M1. It proves Lemma 5.11.7, part 2, of Volume 9 of the handbook in the case that box L2 needs: the residue field of the valued field `Ω` is the residue field of `N`. This is Remark 5.11.8 of Volume 9. The proof follows that remark and does not use the theorem of Ostrowski.

## The setting

Let `Ω` be an algebraically closed field with a valuation subring `V`. All fields are subfields of `Ω`, with the restriction of the valuation of `V`. The value group of a subfield `S` is `UnionLevels.valueGroup V S`, and the degree of `E` over `B` is `Subfield.relfinrank B E`.

## Main results

* `DegreeBound`: a function `e` on pairs of subfields that is multiplicative in towers, nonzero on finite steps and at most the degree.
* `eq_relfinrank_of_isGalois`, `eq_relfinrank_of_pow_mem`, `eq_relfinrank_of_finite`: if `e` is the degree on each step of prime degree above `A`, then `e` is the degree on each finite step above `A`. The proof uses the theorems of Sylow for the Galois part and a chain of steps of degree `p` for the purely inseparable part.
* `pow_mem_valueGroup_of_relfinrank_eq`: over a henselian field `F`, if `[F' : F] = q`, then `q Γ_{F'} ⊆ Γ_F`. All conjugates of an element have the same value.
* `relIndex_eq_of_prime`: over a henselian field `F` that is algebraically maximal, with the residue field of `Ω`, a step of prime degree `q` has the ramification index `q`.
* `isDefectlessIn_of_isAlgebraicallyMaximalIn`: Lemma 5.11.7, part 2, in the form of Remark 5.11.8. Let `N` be henselian with the residue field of `Ω`, such that each finite extension of `N` in `Ω` is algebraically maximal. Then `N` is defectless.

## The proof

Let `F'/F` have prime degree `q`. Each `x ∈ F'` has a degree `d` that divides `q`, and its conjugates have the value of `x`, because `F` is henselian. The constant term of the minimal polynomial gives `d v(x) ∈ Γ_F`. So `q Γ_{F'} ⊆ Γ_F`, and the index `e = (Γ_{F'} : Γ_F)` is `1` or `q`. If `e = 1`, then `F'/F` is immediate, because the residue field does not grow. Algebraic maximality then gives `F' = F`, which is false. So `e = q`.

Let `M/A` be finite Galois with group `G` of order `n`. For a prime `q`, a chain of subgroups of orders `1, q, q^2, ...` (`Sylow.exists_subgroup_card_pow_succ`) gives a chain of fixed fields with steps of degree `q`, so `q^a` divides `e(A, M)` for the largest power `q^a` that divides `n`. So `n` divides `e(A, M)`, and `e(A, M) ≤ n` gives equality. A finite purely inseparable extension is a chain of steps of degree `p`, which are steps `A ⊆ A(x)` with `x^p ∈ A`. For a finite extension `E/A`, let `S` be the separable closure of `A` in `E`, and let `M` be the normal closure of `S` in `Ω`. Then `M/A` is Galois, `e(A, S)` is the degree because `e(A, M)` is, and `E/S` is purely inseparable.

## The scope

* The results use no quoted literature and no named hypothesis.
* The residue field hypothesis says that each element of value `1` of `Ω` is congruent to an element of `N`. In Corollary 5.12.4 of the handbook, the residue field of `Ω` is the algebraically closed field `k`.

## References

* The handbook, Volume 9, Section 5.11: Remark 5.11.8, Lemma 5.11.7, part 2, Proposition 5.11.6, Theorem 5.11.9, part 1, and Section 5.12: Corollary 5.12.4, first sentence. Volume 9, Theorem 4.2.10 (the fundamental inequality) and Theorem 4.2.11, part 4. Volume 9, fact (V5) of Section 6.23 (the chains of subgroups of a finite `p`-group).
-/

open Polynomial Module IntermediateField

namespace Singularity

namespace DefectlessOfAlgMaxFinite

open UnionLevels

section Degree

variable {Ω : Type*} [Field Ω]

/-- For an intermediate field `M` of `Ω` over a subfield `A`, the degree of `M` over `A` as subfields of `Ω` is the degree `[M : A]`. -/
theorem le_toSubfield {A : Subfield Ω} (M : IntermediateField A Ω) : A ≤ M.toSubfield :=
  fun x hx => M.algebraMap_mem ⟨x, hx⟩

theorem relfinrank_toSubfield {A : Subfield Ω} (M : IntermediateField A Ω) :
    A.relfinrank M.toSubfield = finrank A M := by
  rw [Subfield.relfinrank_eq_finrank_of_le (le_toSubfield M)]
  have h : Subfield.extendScalars (le_toSubfield M) = M :=
    IntermediateField.toSubfield_injective (Subfield.extendScalars_toSubfield _)
  rw [h]

/-- **A bound for the degree.** A function `e` on pairs of subfields of `Ω` that is multiplicative in towers, and that is nonzero and at most the degree on each finite step. The ramification index `(Γ_E : Γ_B)` is such a function (`degreeBound_relIndex`). -/
structure DegreeBound (e : Subfield Ω → Subfield Ω → ℕ) : Prop where
  mul : ∀ {A B C : Subfield Ω}, A ≤ B → B ≤ C → e A C = e A B * e B C
  le : ∀ {A B : Subfield Ω}, A ≤ B → A.relfinrank B ≠ 0 → e A B ≤ A.relfinrank B
  ne_zero : ∀ {A B : Subfield Ω}, A ≤ B → A.relfinrank B ≠ 0 → e A B ≠ 0

variable {e : Subfield Ω → Subfield Ω → ℕ}

theorem DegreeBound.eq_one (hd : DegreeBound e) (A : Subfield Ω) : e A A = 1 := by
  have h1 := hd.le (le_refl A) (by rw [Subfield.relfinrank_self]; exact one_ne_zero)
  have h2 := hd.ne_zero (le_refl A) (by rw [Subfield.relfinrank_self]; exact one_ne_zero)
  rw [Subfield.relfinrank_self] at h1
  omega

/-- **Equality passes up a tower.** -/
theorem DegreeBound.eq_trans (hd : DegreeBound e) {A B C : Subfield Ω} (hAB : A ≤ B) (hBC : B ≤ C)
    (h1 : e A B = A.relfinrank B) (h2 : e B C = B.relfinrank C) : e A C = A.relfinrank C := by
  rw [hd.mul hAB hBC, h1, h2, Subfield.relfinrank_mul_relfinrank hAB hBC]

/-- **Equality passes down to the two steps of a tower.** If `e(A, C)` is the degree `[C : A]`, then `e(A, B) = [B : A]` and `e(B, C) = [C : B]`. -/
theorem DegreeBound.eq_of_le (hd : DegreeBound e) {A B C : Subfield Ω} (hAB : A ≤ B) (hBC : B ≤ C)
    (hfin : A.relfinrank C ≠ 0) (h : e A C = A.relfinrank C) :
    e A B = A.relfinrank B ∧ e B C = B.relfinrank C := by
  have htow := Subfield.relfinrank_mul_relfinrank hAB hBC
  have hn1 : A.relfinrank B ≠ 0 := fun h0 => hfin (by rw [← htow, h0, zero_mul])
  have hn2 : B.relfinrank C ≠ 0 := fun h0 => hfin (by rw [← htow, h0, mul_zero])
  have he1 := hd.le hAB hn1
  have he2 := hd.le hBC hn2
  have hz1 := hd.ne_zero hAB hn1
  have hz2 := hd.ne_zero hBC hn2
  rw [hd.mul hAB hBC, ← htow] at h
  constructor
  · by_contra hne
    have hlt : e A B < A.relfinrank B := lt_of_le_of_ne he1 hne
    have : e A B * e B C < A.relfinrank B * B.relfinrank C :=
      Nat.mul_lt_mul_of_lt_of_le hlt he2 (Nat.pos_of_ne_zero hn2)
    omega
  · by_contra hne
    have hlt : e B C < B.relfinrank C := lt_of_le_of_ne he2 hne
    have : e A B * e B C < A.relfinrank B * B.relfinrank C :=
      Nat.mul_lt_mul_of_le_of_lt he1 hlt (Nat.pos_of_ne_zero hn1)
    omega

variable (e) in
/-- **The hypotheses of the degree argument.** `P` is a class of subfields that is closed under finite extensions, and `e` is the degree on each step of prime degree above a field of `P`. -/
structure PrimeStep (P : Subfield Ω → Prop) : Prop where
  closed : ∀ {A B : Subfield Ω}, P A → A ≤ B → A.relfinrank B ≠ 0 → P B
  prime : ∀ {A B : Subfield Ω}, P A → A ≤ B → (A.relfinrank B).Prime → e A B = A.relfinrank B

variable {P : Subfield Ω → Prop}

section Galois

variable {A : Subfield Ω} (M : IntermediateField A Ω)

/-- The fixed field of a subgroup of the Galois group of `M/A`, as a subfield of `Ω`. -/
noncomputable def fixSub (H : Subgroup (M ≃ₐ[A] M)) : Subfield Ω :=
  ((fixedField H).map M.val).toSubfield

theorem le_fixSub (H : Subgroup (M ≃ₐ[A] M)) : A ≤ fixSub M H :=
  le_toSubfield _

theorem fixSub_le (H : Subgroup (M ≃ₐ[A] M)) : fixSub M H ≤ M.toSubfield := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

theorem fixSub_anti {H H' : Subgroup (M ≃ₐ[A] M)} (h : H ≤ H') : fixSub M H' ≤ fixSub M H := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, fixedField_le h hy, rfl⟩

theorem relfinrank_fixSub [FiniteDimensional A M] (H : Subgroup (M ≃ₐ[A] M)) :
    (fixSub M H).relfinrank M.toSubfield = Nat.card H := by
  have h1 : (fixSub M H).relfinrank M.toSubfield =
      IntermediateField.relfinrank ((fixedField H).map M.val) ((⊤ : IntermediateField A M).map
        M.val) := by
    rw [IntermediateField.relfinrank]
    congr 1
    rw [← IntermediateField.lift, IntermediateField.lift_top]
  rw [h1, IntermediateField.relfinrank_map_map, IntermediateField.relfinrank_top_right,
    finrank_fixedField_eq_card]

theorem fixSub_bot : fixSub M ⊥ = M.toSubfield := by
  rw [fixSub, fixedField_bot, ← IntermediateField.lift, IntermediateField.lift_top]

/-- **The chain of a prime `q`.** For each `j` with `q ^ j` dividing the order of the Galois group, there is a subgroup `H` of order `q ^ j` with `e(Fix H, M) = q ^ j`. The subgroups of the chain have the orders `1, q, q ^ 2, ...`, and each step of the chain of fixed fields has degree `q`. -/
theorem exists_subgroup_eq_pow (hd : DegreeBound e) (hP : PrimeStep e P) (hA : P A)
    [FiniteDimensional A M] (q : ℕ) [hq : Fact q.Prime] (j : ℕ)
    (hj : q ^ j ∣ Nat.card (M ≃ₐ[A] M)) :
    ∃ H : Subgroup (M ≃ₐ[A] M), Nat.card H = q ^ j ∧ e (fixSub M H) M.toSubfield = q ^ j := by
  have hAM : A.relfinrank M.toSubfield ≠ 0 := by
    rw [relfinrank_toSubfield]
    exact Module.finrank_pos.ne'
  induction j with
  | zero =>
    refine ⟨⊥, by simp, ?_⟩
    rw [fixSub_bot, hd.eq_one, pow_zero]
  | succ j ih =>
    obtain ⟨H, hH, he⟩ := ih ((pow_dvd_pow q (Nat.le_succ j)).trans hj)
    obtain ⟨K, hK, hHK⟩ := Sylow.exists_subgroup_card_pow_succ hj hH
    have hKH := fixSub_anti M hHK
    have hHM := fixSub_le M H
    have htow := Subfield.relfinrank_mul_relfinrank hKH hHM
    rw [relfinrank_fixSub, relfinrank_fixSub, hK, hH, pow_succ] at htow
    have hstep : (fixSub M K).relfinrank (fixSub M H) = q := by
      have hpos : 0 < q ^ j := pow_pos hq.out.pos j
      have := htow.symm
      rw [mul_comm (q ^ j) q] at this
      exact Nat.eq_of_mul_eq_mul_right hpos this.symm
    have hPK : P (fixSub M K) := by
      refine hP.closed hA (le_fixSub M K) ?_
      intro h0
      apply hAM
      rw [← Subfield.relfinrank_mul_relfinrank (le_fixSub M K) (fixSub_le M K), h0, zero_mul]
    have heK := hP.prime hPK hKH (by rw [hstep]; exact hq.out)
    refine ⟨K, hK, ?_⟩
    rw [hd.mul hKH hHM, heK, hstep, he, pow_succ, mul_comm]

/-- **The Galois case** (Volume 9, Remark 5.11.8, step (b), of the handbook). Let `M/A` be finite Galois, with `A` in the class `P`. Then `e(A, M) = [M : A]`. -/
theorem eq_relfinrank_of_isGalois (hd : DegreeBound e) (hP : PrimeStep e P) (hA : P A)
    [FiniteDimensional A M] [IsGalois A M] :
    e A M.toSubfield = A.relfinrank M.toSubfield := by
  have hn : A.relfinrank M.toSubfield = Nat.card (M ≃ₐ[A] M) := by
    rw [relfinrank_toSubfield, IsGalois.card_aut_eq_finrank]
  have hn0 : A.relfinrank M.toSubfield ≠ 0 := by
    rw [relfinrank_toSubfield]
    exact Module.finrank_pos.ne'
  have hle := hd.le (le_toSubfield M) hn0
  have he0 := hd.ne_zero (le_toSubfield M) hn0
  have hdvd : A.relfinrank M.toSubfield ∣ e A M.toSubfield := by
    refine (Nat.factorization_prime_le_iff_dvd hn0 he0).1 fun q hq => ?_
    have : Fact q.Prime := ⟨hq⟩
    set a := (A.relfinrank M.toSubfield).factorization q
    have hqa : q ^ a ∣ Nat.card (M ≃ₐ[A] M) := hn ▸ Nat.ordProj_dvd _ q
    obtain ⟨H, -, he⟩ := exists_subgroup_eq_pow M hd hP hA q a hqa
    rw [← hq.pow_dvd_iff_le_factorization he0, hd.mul (le_fixSub M H) (fixSub_le M H), he]
    exact Dvd.intro_left _ rfl
  exact le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd)

end Galois

section Inseparable

/-- **The purely inseparable case** (Volume 9, Remark 5.11.8, step (c), of the handbook). Let `Ω` have exponential characteristic `q`, let `A` be in the class `P`, and let `B` be finite over `A` with `x ^ (q ^ k) ∈ A` for each `x ∈ B` and some `k`. Then `e(A, B) = [B : A]`. The extension is a chain of steps `A ⊆ A(x)` with `x ∉ A` and `x ^ q ∈ A`, of degree `q`. -/
theorem eq_relfinrank_of_pow_mem (hd : DegreeBound e) (hP : PrimeStep e P) (q : ℕ)
    [ExpChar Ω q] (n : ℕ) :
    ∀ {A B : Subfield Ω}, P A → A ≤ B → A.relfinrank B = n → n ≠ 0 →
      (∀ x ∈ B, ∃ k : ℕ, x ^ q ^ k ∈ A) → e A B = A.relfinrank B := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hA hAB hn hn0 hpow
  by_cases hBA : B ≤ A
  · have hAB' : A = B := le_antisymm hAB hBA
    subst hAB'
    rw [hd.eq_one, Subfield.relfinrank_self]
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.1 hBA
  have hex : ∃ k : ℕ, y ^ q ^ k ∈ A := hpow y hyB
  set k₀ := Nat.find hex with hk₀
  have hk₀0 : k₀ ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [← hk₀, h0, pow_zero, pow_one] at this
    exact hyA this
  set x := y ^ q ^ (k₀ - 1) with hx
  have hxA : x ∉ A := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk₀0) one_pos)
  have hxq : x ^ q ∈ A := by
    have := Nat.find_spec hex
    rw [← hk₀] at this
    rw [hx, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀0)]
    exact this
  have hxB : x ∈ B := B.pow_mem hyB _
  have hq1 : q ≠ 1 := by
    rintro rfl
    rw [pow_one] at hxq
    exact hxA hxq
  have hqp : q.Prime := (expChar_is_prime_or_one Ω q).resolve_right hq1
  -- The step `A ⊆ A(x)` has degree `q`.
  set a : A := ⟨x ^ q, hxq⟩
  have hirr : Irreducible (X ^ q - C a : A[X]) := by
    refine X_pow_sub_C_irreducible_of_prime hqp fun b hb => hxA ?_
    have hb' : (b : Ω) ^ q = x ^ q := by
      have := congrArg (fun c : A => (c : Ω)) hb
      simpa [a] using this
    have : (b : Ω) = x := frobenius_inj Ω q hb'
    rw [← this]
    exact b.2
  have hmin : minpoly A x = X ^ q - C a := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C a hqp.ne_zero)).symm
    simp [a, Subfield.algebraMap_ofSubfield]
  have hxint : IsIntegral A x := by
    by_contra hni
    rw [minpoly.eq_zero hni] at hmin
    have := congrArg natDegree hmin
    rw [natDegree_zero, natDegree_X_pow_sub_C] at this
    exact hqp.ne_zero this.symm
  set A₁ := (A⟮x⟯).toSubfield with hA₁
  have hAA₁ : A ≤ A₁ := le_toSubfield _
  have hdeg : A.relfinrank A₁ = q := by
    rw [hA₁, relfinrank_toSubfield, IntermediateField.adjoin.finrank hxint, hmin,
      natDegree_X_pow_sub_C]
  have hA₁B : A₁ ≤ B := by
    have : A⟮x⟯ ≤ Subfield.extendScalars hAB :=
      IntermediateField.adjoin_simple_le_iff.2 hxB
    intro z hz
    exact this hz
  have htow := Subfield.relfinrank_mul_relfinrank hAA₁ hA₁B
  rw [hdeg, hn] at htow
  have hn1 : A₁.relfinrank B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htow
    exact hn0 htow.symm
  have hlt : A₁.relfinrank B < n := by
    rw [← htow]
    exact lt_mul_left (Nat.pos_of_ne_zero hn1) hqp.one_lt
  have hPA₁ : P A₁ := hP.closed hA hAA₁ (by rw [hdeg]; exact hqp.ne_zero)
  have h1 : e A A₁ = A.relfinrank A₁ := hP.prime hA hAA₁ (by rw [hdeg]; exact hqp)
  have h2 : e A₁ B = A₁.relfinrank B := by
    refine ih _ hlt hPA₁ hA₁B rfl hn1 fun z hz => ?_
    obtain ⟨k, hk⟩ := hpow z hz
    exact ⟨k, hAA₁ hk⟩
  exact hd.eq_trans hAA₁ hA₁B h1 h2

end Inseparable

section Finite

variable [IsAlgClosed Ω]

/-- **The degree argument** (Volume 9, Remark 5.11.8, steps (b) to (d), of the handbook). Let `Ω` be algebraically closed, let `e` be a bound for the degree, and let `e` be the degree on each step of prime degree above a field of the class `P`. Then `e(A, E) = [E : A]` for each `A` in `P` and each finite extension `E` of `A` in `Ω`. -/
theorem eq_relfinrank_of_finite (hd : DegreeBound e) (hP : PrimeStep e P) {A E : Subfield Ω}
    (hA : P A) (hAE : A ≤ E) (hfin : A.relfinrank E ≠ 0) : e A E = A.relfinrank E := by
  classical
  set E' := Subfield.extendScalars hAE with hE'
  have : FiniteDimensional A E' := (relfinrank_ne_zero_iff hAE).1 hfin
  -- The separable closure `S` of `A` in `E`, as an intermediate field of `Ω`.
  set S := separableClosure A E' with hS
  set S' : IntermediateField A Ω := S.map E'.val with hS'
  have : Algebra.IsSeparable A S' :=
    Algebra.IsSeparable.of_algHom A S (IntermediateField.equivMap S E'.val).symm.toAlgHom
  have : FiniteDimensional A S' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap S E'.val).toLinearEquiv
  -- The normal closure `M` of `S` in `Ω` is Galois over `A`.
  set M := normalClosure A S' Ω with hM
  have hsplit : ∀ x : S', ((minpoly A x).map (algebraMap A Ω)).Splits := fun x =>
    IsAlgClosed.splits _
  have hnc : IsNormalClosure A S' M :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure hsplit
  have : Normal A M := hnc.normal
  have : Algebra.IsSeparable A M := by
    have hsep : ∀ f : S' →ₐ[A] Ω, Algebra.IsSeparable A f.fieldRange := fun f =>
      Algebra.IsSeparable.of_algHom A S' (AlgEquiv.ofInjectiveField f).symm.toAlgHom
    exact IntermediateField.isSeparable_iSup (t := fun f : S' →ₐ[A] Ω => f.fieldRange)
  have : IsGalois A M := ⟨⟩
  have hMgal := eq_relfinrank_of_isGalois M hd hP hA
  have hSM : S'.toSubfield ≤ M.toSubfield := le_normalClosure S'
  have hAS : A ≤ S'.toSubfield := le_toSubfield S'
  have hMfin : A.relfinrank M.toSubfield ≠ 0 := by
    rw [relfinrank_toSubfield]
    exact Module.finrank_pos.ne'
  have hSgood := (hd.eq_of_le hAS hSM hMfin hMgal).1
  -- `E` is purely inseparable over `S`.
  have hSE : S'.toSubfield ≤ E := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have htow := Subfield.relfinrank_mul_relfinrank hAS hSE
  have hSE0 : S'.toSubfield.relfinrank E ≠ 0 := fun h0 => hfin (by rw [← htow, h0, mul_zero])
  obtain ⟨q, hq⟩ := ExpChar.exists A
  have : ExpChar Ω q := expChar_of_injective_algebraMap (algebraMap A Ω).injective q
  have : ExpChar S q := expChar_of_injective_algebraMap (algebraMap A S).injective q
  have : IsPurelyInseparable S E' := separableClosure.isPurelyInseparable A E'
  have hEgood : e S'.toSubfield E = S'.toSubfield.relfinrank E := by
    refine eq_relfinrank_of_pow_mem hd hP q _ (hP.closed hA hAS ?_) hSE rfl hSE0 fun x hx => ?_
    · intro h0
      rw [h0, zero_mul] at htow
      exact hfin htow.symm
    · obtain ⟨k, s, hs⟩ := IsPurelyInseparable.pow_mem S q (⟨x, hx⟩ : E')
      refine ⟨k, ⟨(s : E'), s.2, ?_⟩⟩
      have := congrArg (fun z : E' => (z : Ω)) hs
      simpa using this
  exact hd.eq_trans hAS hSE hSgood hEgood

end Finite

end Degree

section Valuation

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

/-- The ramification index `(Γ_E : Γ_B)` is a bound for the degree (the fundamental inequality, Volume 9, Theorem 4.2.10, of the handbook). -/
theorem degreeBound_relIndex :
    DegreeBound fun B E : Subfield Ω => (valueGroup V B).relIndex (valueGroup V E) where
  mul hAB hBC := (AddSubgroup.relIndex_mul_relIndex _ _ _ (valueGroup_mono hAB)
    (valueGroup_mono hBC)).symm
  le hAB hfin := (relIndex_le_relfinrank hAB hfin).1
  ne_zero hAB hfin := (relIndex_le_relfinrank hAB hfin).2

variable [IsAlgClosed Ω]

/-- **A finite extension of a henselian field is henselian** (Volume 9, Theorem 4.2.11, part 4, of the handbook). -/
theorem henselianLocalRing_of_le {N F : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap N Ω))]
    (hNF : N ≤ F) (hfin : N.relfinrank F ≠ 0) : HenselianLocalRing (V.comap (algebraMap F Ω)) := by
  let _ : Algebra N F := (Subfield.inclusion hNF).toAlgebra
  have : IsScalarTower N F Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional N (Subfield.extendScalars hNF) := (relfinrank_ne_zero_iff hNF).1 hfin
  have : Algebra.IsAlgebraic N F := by
    refine ⟨fun y => ?_⟩
    have hy : IsIntegral N ((⟨y, y.2⟩ : Subfield.extendScalars hNF) : Ω) :=
      (IsIntegral.of_finite N (⟨y, y.2⟩ : Subfield.extendScalars hNF)).map
        (Subfield.extendScalars hNF).val
    have h' : IsIntegral N y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom N F Ω) (algebraMap F Ω).injective).1 hy
    exact h'.isAlgebraic
  exact henselianLocalRing_of_isAlgebraic (E := N) (F := F) V

/-- **The values of a step of prime degree** (Volume 9, Remark 5.11.8, step (a), of the handbook). Let `F` be henselian and `[F' : F] = q`. Then for each nonzero `x ∈ F'` there is `c ∈ F` with `v(c) = v(x) ^ q`. The degree `d` of `x` divides `q`, the conjugates of `x` have the value of `x`, and the constant term of the minimal polynomial of `x` is the product of the conjugates, up to sign. -/
theorem exists_valuation_eq_pow {F F' : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap F Ω))]
    (hFF' : F ≤ F') (hfin : F.relfinrank F' ≠ 0) {x : Ω} (hx : x ∈ F') :
    ∃ c ∈ F, V.valuation c = V.valuation x ^ F.relfinrank F' := by
  classical
  have : FiniteDimensional F (Subfield.extendScalars hFF') := (relfinrank_ne_zero_iff hFF').1 hfin
  have hint : IsIntegral F x :=
    (IsIntegral.of_finite F (⟨x, hx⟩ : Subfield.extendScalars hFF')).map
      (Subfield.extendScalars hFF').val
  set g := minpoly F x with hg
  set d := g.natDegree with hd
  -- The degree `d` divides `[F' : F]`.
  have hle : (F⟮x⟯).toSubfield ≤ F' := by
    have : F⟮x⟯ ≤ Subfield.extendScalars hFF' := IntermediateField.adjoin_simple_le_iff.2 hx
    intro z hz
    exact this hz
  have hdvd : d ∣ F.relfinrank F' := by
    rw [← Subfield.relfinrank_mul_relfinrank (le_toSubfield F⟮x⟯) hle, relfinrank_toSubfield,
      IntermediateField.adjoin.finrank hint]
    exact Dvd.intro _ rfl
  -- The value of the constant term.
  have hsplit : (g.map (algebraMap F Ω)).Splits := IsAlgClosed.splits _
  have hmon : (g.map (algebraMap F Ω)).Monic := (minpoly.monic hint).map _
  have hcoeff := hsplit.coeff_zero_eq_prod_roots_of_monic hmon
  have hroots : ∀ r ∈ (g.map (algebraMap F Ω)).roots, V.valuation r = V.valuation x := by
    intro r hr
    have hr' : r ∈ g.aroots Ω := hr
    rw [mem_aroots] at hr'
    exact valuation_eq_of_isConjRoot_of_henselian V hint (isConjRoot_of_aeval_eq_zero hint hr'.2)
  have hcard : (g.map (algebraMap F Ω)).roots.card = d := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
  have hmap : (g.map (algebraMap F Ω)).roots.map V.valuation =
      Multiset.replicate d (V.valuation x) := by
    rw [Multiset.eq_replicate, Multiset.card_map, hcard]
    refine ⟨rfl, fun b hb => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb
    exact hroots r hr
  have hval : V.valuation (algebraMap F Ω (g.coeff 0)) = V.valuation x ^ d := by
    rw [← coeff_map, hcoeff, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      map_multiset_prod, hmap, Multiset.prod_replicate]
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨algebraMap F Ω (g.coeff 0 ^ m), (g.coeff 0 ^ m).2, ?_⟩
  rw [map_pow, map_pow, hval, hm, pow_mul]

/-- **The index of a step of prime degree divides the degree or is `1`.** Let `F` be henselian and `[F' : F] = q` prime. If `Γ_{F'} ⊄ Γ_F`, then `(Γ_{F'} : Γ_F) = q`. -/
theorem relIndex_eq_of_not_le {F F' : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap F Ω))]
    (hFF' : F ≤ F') (hq : (F.relfinrank F').Prime)
    (hnot : ¬ valueGroup V F' ≤ valueGroup V F) :
    (valueGroup V F).relIndex (valueGroup V F') = F.relfinrank F' := by
  classical
  set q := F.relfinrank F' with hqdef
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, haF', haF⟩ := Set.not_subset.1 hnot
  set Q := valueGroup V F' ⧸ (valueGroup V F).addSubgroupOf (valueGroup V F')
  set g : Q := QuotientAddGroup.mk ⟨a, haF'⟩
  have hg0 : g ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact haF h0
  have hqg : q • g = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    obtain ⟨x, hx, hxa⟩ := haF'
    obtain ⟨c, hc, hcv⟩ := exists_valuation_eq_pow V hFF' hq.ne_zero hx
    refine ⟨c, hc, ?_⟩
    rw [hcv, AddSubgroup.coe_nsmul, toMul_nsmul, Units.val_pow_eq_pow_val, ← hxa]
  have hord : addOrderOf g = q := addOrderOf_eq_prime hqg hg0
  have hdvd : q ∣ (valueGroup V F).relIndex (valueGroup V F') := by
    rw [← hord]
    exact addOrderOf_dvd_natCard g
  obtain ⟨hle, hne⟩ := relIndex_le_relfinrank (V := V) hFF' hq.ne_zero
  exact le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd)

/-- **A step of prime degree is ramified** (Volume 9, Remark 5.11.8, step (a), of the handbook). Let `F` be henselian and algebraically maximal, and let each element of value `1` of `Ω` be congruent to an element of `F`. If `[F' : F] = q` is prime, then `(Γ_{F'} : Γ_F) = q`. If the index were `1`, then `F'` would be an immediate extension of `F`. -/
theorem relIndex_eq_of_prime {F F' : Subfield Ω} [HenselianLocalRing (V.comap (algebraMap F Ω))]
    (hmax : IsAlgebraicallyMaximalIn F V.valuation)
    (hres : ∀ y : Ω, V.valuation y = 1 → ∃ c ∈ F, V.valuation (y - c) < 1)
    (hFF' : F ≤ F') (hq : (F.relfinrank F').Prime) :
    (valueGroup V F).relIndex (valueGroup V F') = F.relfinrank F' := by
  by_cases hle : valueGroup V F' ≤ valueGroup V F
  · exfalso
    set E := Subfield.extendScalars hFF' with hE
    have : FiniteDimensional F E := (relfinrank_ne_zero_iff hFF').1 hq.ne_zero
    have himm : IsImmediateIn V.valuation E := by
      refine ⟨fun y hy hy0 => ?_, fun y _ hy1 => ?_⟩
      · have hv0 : V.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
        obtain ⟨c, hc, hcv⟩ := hle (ofMul_mem_valueGroup (V := V) hy hv0)
        refine ⟨⟨c, hc⟩, ?_⟩
        rw [Subfield.algebraMap_ofSubfield]
        simpa using hcv.symm
      · obtain ⟨c, hc, hcv⟩ := hres y hy1
        exact ⟨⟨c, hc⟩, by simpa [Subfield.algebraMap_ofSubfield] using hcv⟩
    have hbot := hmax E (Algebra.IsAlgebraic.of_finite F E) himm
    have h1 : F.relfinrank F' = 1 := by
      rw [Subfield.relfinrank_eq_one_iff]
      intro y hy
      have hyE : y ∈ E := hy
      rw [hbot, IntermediateField.mem_bot] at hyE
      obtain ⟨c, rfl⟩ := hyE
      exact c.2
    rw [h1] at hq
    exact Nat.not_prime_one hq
  · exact relIndex_eq_of_not_le V hFF' hq hle

omit [IsAlgClosed Ω] in
/-- **The residue field does not grow** under the residue field hypothesis. -/
theorem residueSubfield_eq {N E : Subfield Ω} (hNE : N ≤ E)
    (hres : ∀ y : Ω, V.valuation y = 1 → ∃ c ∈ N, V.valuation (y - c) < 1) :
    residueSubfield V E = residueSubfield V N := by
  refine le_antisymm (residueSubfield_le_of_residueOver fun y _ hy => hres y hy) ?_
  refine Subfield.closure_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hNE hx, rfl⟩

/-- **A henselian field whose finite extensions are algebraically maximal is defectless** (Volume 9, Lemma 5.11.7, part 2, of the handbook, in the form of Remark 5.11.8: the residue field of `Ω` is the residue field of `N`). Let `Ω` be algebraically closed with a valuation subring `V`, and let `N` be a subfield of `Ω` with a henselian valuation ring. Assume that each element of value `1` of `Ω` is congruent to an element of `N`, and that each finite extension of `N` in `Ω` is algebraically maximal. Then each finite extension `E` of `N` in `Ω` has `[E : N] = (Γ_E : Γ_N) [κ_E : κ_N]`, with `[κ_E : κ_N] = 1`. -/
theorem isDefectlessIn_of_isAlgebraicallyMaximalIn {N : Subfield Ω}
    [HenselianLocalRing (V.comap (algebraMap N Ω))]
    (hres : ∀ y : Ω, V.valuation y = 1 → ∃ c ∈ N, V.valuation (y - c) < 1)
    (hmax : ∀ F : Subfield Ω, N ≤ F → N.relfinrank F ≠ 0 →
      IsAlgebraicallyMaximalIn F V.valuation) :
    IsDefectlessIn V N := by
  set P : Subfield Ω → Prop := fun F => N ≤ F ∧ N.relfinrank F ≠ 0 with hPdef
  have hP : PrimeStep (fun B E : Subfield Ω => (valueGroup V B).relIndex (valueGroup V E)) P :=
    { closed := fun {A B} hA hAB hfin => by
        refine ⟨hA.1.trans hAB, ?_⟩
        rw [← Subfield.relfinrank_mul_relfinrank hA.1 hAB]
        exact mul_ne_zero hA.2 hfin
      prime := fun {A B} hA hAB hq => by
        have := henselianLocalRing_of_le V hA.1 hA.2
        exact relIndex_eq_of_prime V (hmax A hA.1 hA.2)
          (fun y hy => (hres y hy).imp fun c hc => ⟨hA.1 hc.1, hc.2⟩) hAB hq }
  intro E hNE hfin
  have h := eq_relfinrank_of_finite (degreeBound_relIndex V) hP
    ⟨le_refl N, by rw [Subfield.relfinrank_self]; exact one_ne_zero⟩ hNE hfin
  rw [residueSubfield_eq V hNE hres, Subfield.relfinrank_self, mul_one]
  exact h.symm

end Valuation

end DefectlessOfAlgMaxFinite

end Singularity
