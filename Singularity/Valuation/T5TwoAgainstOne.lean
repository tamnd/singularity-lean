/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5GoodPairPDegree
import Singularity.Valuation.T1PerturbationSeparable
import Singularity.Valuation.T5Perturb

/-!
# Theorem 9.8.4 (two against one), for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves the statement `Singularity.T5HenselDescent.TwoAgainstOne`, Theorem 9.8.4 of the handbook (a case of [Te, Theorem 3.2.1]): if `s₁, s₂ ∈ cl(u)`, then `s₁ ∈ cl(s₂)` or `s₂ ∈ cl(s₁)`. Here `s ∈ cl(B)` means that the distance of `s` from `B^ac` is infinite (the negation of `Singularity.T5Assembly.HasFiniteAlgebraicDistance`).

The values are in multiplicative notation: a smaller value is a closer element.

## The proof

The proof does not use a big field, the completion or the rank of the valuation. Write `K₀` for the field generated over `k` by the set `S`.

* **The Gauss value.** For a monic polynomial `P` over an algebraically closed field and a value `ε ≠ 0`, the largest value `w(P_i) ε^i` of the terms is the product of `max(w(r), ε)` over the roots `r` of `P` (`isGaussValue_of_monic`). The proof is an induction over the linear factors.
* **The transport** (the needed direction of Lemma 9.8.3, part 3, of the handbook). Let `y₀` be a bound for the distance of `η` from `K₀(y)^ac`, and let `w(η' - η) < w(y₀)`. If the distance of `y` from `K₀(η)^ac` is infinite, then the distance of `y` from `K₀(η')^ac` is infinite (`not_hasFiniteAlgebraicDistance_of_perturbation`). The isometric isomorphism `K₀(y)(η) ≅ K₀(y)(η')` of `Singularity.T5Perturb.perturbationEquiv` moves the polynomial `g(X + y)`, with `g` the minimal polynomial over `K₀(η)` of an element `b` close to `y`. The two polynomials have coefficients with the same values, so they have the same Gauss value at `ε`. If all the roots of the moved polynomial had a value at least `ε`, the Gauss value would be the value of the constant coefficient. But the root `b - y` with `w(b - y) < ε` makes the Gauss value of the first polynomial larger than the value of its constant coefficient.
* **The exchange.** Assume that the distance of `s₁` from `K₀(s₂)^ac` is finite, with bound `y₀`, and that the distance of `s₂` from `K₀(s₁)^ac` is finite. Since `s₁ ∈ cl(u)`, there is `a₁` algebraic over `K₀(u)` with `w(s₁ - a₁) < w(y₀)`. The transport with `η = a₁` and `η' = s₁` gives a finite distance `y₁` of `s₂` from `K₀(a₁)^ac`. The element `a₁` is transcendental over `K₀`, so `u` is algebraic over `K₀(a₁)` by the exchange property. Since `s₂ ∈ cl(u)`, there is `a₂` algebraic over `K₀(u)`, thus over `K₀(a₁)`, with `w(s₂ - a₂) < w(y₁)`. This contradicts the bound `y₁`.

## Main results

* `isGaussValue_of_monic`: the Gauss value of a monic polynomial is the product over its roots.
* `not_hasFiniteAlgebraicDistance_of_perturbation`: the transport of a closure along a perturbation.
* `twoAgainstOne_core`: Theorem 9.8.4 for any set `S`, with no hypothesis on the valuation.
* `twoAgainstOne_holds`: the statement `TwoAgainstOne` holds for each `p`.
* The results that used `TwoAgainstOne` as a hypothesis, with no such hypothesis: `hasTauOne_of_isInClosure`, `hasFiniteAlgebraicDistance_of_not_hasTauOne`, `not_exists_termination_of_isClassOTwo`, `classOTwoEmpty_of_algebraicTypeTerminationTauTwo` (from `Singularity.T5HenselDescent`), and Corollary D of the referee report on the henselian good pairs: `not_exists_isHenselianGoodPair_of_isClassO`, `classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne` and `algebraicTypeTerminationClassOTauOne_iff_classOTauOneEmpty` (from `Singularity.T5GoodPairPDegree`).

## References

* The handbook, Volume 9, Section 9.8 (Lemma 9.8.3, Theorem 9.8.4).
* [Te] M. Temkin, Inseparable local uniformization, Theorem 3.2.1.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5TwoAgainstOne

open T5Bridge T5Assembly T5Termination T1DescentAssembly T5CellThree T5ClassO T5Exchange
  T5ExchangeTauOne T5HenselDescent T5TermSepHR T5KindsTwoToFour T5ContinuousBiClosed

universe u

/-! ### The Gauss value of a polynomial -/

section Gauss

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀)

/-- **The Gauss value.** The value `C` is the largest value `w(P_i) ε^i` of the terms of `P`. -/
def IsGaussValue (P : Polynomial Ω) (ε C : Γ₀) : Prop :=
  (∀ i, w (P.coeff i) * ε ^ i ≤ C) ∧ ∃ i, w (P.coeff i) * ε ^ i = C

variable {w}

/-- The Gauss value is unique. -/
theorem IsGaussValue.eq {P : Polynomial Ω} {ε C D : Γ₀} (hC : IsGaussValue w P ε C)
    (hD : IsGaussValue w P ε D) : C = D := by
  obtain ⟨i, hi⟩ := hC.2
  obtain ⟨j, hj⟩ := hD.2
  exact le_antisymm (hi ▸ hD.1 i) (hj ▸ hC.1 j)

/-- Two polynomials with coefficients of the same values have the same Gauss value. -/
theorem IsGaussValue.of_valuation_coeff_eq {P P' : Polynomial Ω} {ε C : Γ₀}
    (h : ∀ i, w (P'.coeff i) = w (P.coeff i)) (hP : IsGaussValue w P ε C) :
    IsGaussValue w P' ε C := by
  simpa only [IsGaussValue, h] using hP

variable (w) in
/-- The Gauss value of the polynomial 1 is 1. -/
theorem isGaussValue_one (ε : Γ₀) : IsGaussValue w 1 ε 1 := by
  refine ⟨fun i => ?_, 0, by simp⟩
  by_cases hi : i = 0 <;> simp [coeff_one, hi]

theorem coeff_X_sub_C_mul_zero (r : Ω) (Q : Polynomial Ω) : ((X - C r) * Q).coeff 0 = -(r * Q.coeff 0) := by
  rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]

theorem coeff_X_sub_C_mul_succ (r : Ω) (Q : Polynomial Ω) (n : ℕ) :
    ((X - C r) * Q).coeff (n + 1) = Q.coeff n - r * Q.coeff (n + 1) := by
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]

/-- **The Gauss value of a product with a linear factor.** If `D` is the Gauss value of `Q` at `ε ≠ 0`, then `max(w(r), ε) D` is the Gauss value of `(X - r) Q` at `ε`. -/
theorem IsGaussValue.X_sub_C_mul {Q : Polynomial Ω} {ε D : Γ₀} (hε : ε ≠ 0) (hQ : IsGaussValue w Q ε D)
    (r : Ω) : IsGaussValue w ((X - C r) * Q) ε (max (w r) ε * D) := by
  classical
  have hε0 : 0 < ε := zero_lt_iff.2 hε
  have key : ∀ x y : Ω, ∀ t B : Γ₀, w x * t ≤ B → w y * t ≤ B → w (x - y) * t ≤ B := by
    intro x y t B hx hy
    rcases le_total (w x) (w y) with h | h
    · exact le_trans (mul_le_mul' (w.map_sub_le h le_rfl) le_rfl) hy
    · exact le_trans (mul_le_mul' (w.map_sub_le le_rfl h) le_rfl) hx
  refine ⟨fun i => ?_, ?_⟩
  · rcases i with _ | n
    · rw [coeff_X_sub_C_mul_zero, Valuation.map_neg, map_mul, pow_zero, mul_one]
      have := hQ.1 0
      rw [pow_zero, mul_one] at this
      exact mul_le_mul' (le_max_left _ _) this
    · rw [coeff_X_sub_C_mul_succ]
      refine key _ _ _ _ ?_ ?_
      · calc w (Q.coeff n) * ε ^ (n + 1) = (w (Q.coeff n) * ε ^ n) * ε := by
              rw [pow_succ, mul_assoc]
          _ ≤ D * max (w r) ε := mul_le_mul' (hQ.1 n) (le_max_right _ _)
          _ = max (w r) ε * D := mul_comm _ _
      · rw [map_mul, mul_assoc]
        exact mul_le_mul' (le_max_left _ _) (hQ.1 (n + 1))
  · by_cases hD : D = 0
    · refine ⟨0, ?_⟩
      have h0 := hQ.1 0
      rw [pow_zero, mul_one, hD] at h0
      have h0' : w (Q.coeff 0) = 0 := le_antisymm h0 zero_le
      rw [coeff_X_sub_C_mul_zero, Valuation.map_neg, map_mul, h0', hD]
      simp
    have hD0 : 0 < D := zero_lt_iff.2 hD
    rcases le_total (w r) ε with hr | hr
    · -- the largest index with the largest term
      rw [max_eq_right hr]
      obtain ⟨j, hj⟩ := hQ.2
      have hjle : j ≤ Q.natDegree := by
        by_contra hlt
        rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hlt), map_zero, zero_mul] at hj
        exact hD hj.symm
      set i := Nat.findGreatest (fun i => w (Q.coeff i) * ε ^ i = D) Q.natDegree
      have hi : w (Q.coeff i) * ε ^ i = D := Nat.findGreatest_spec (P := fun i => w (Q.coeff i) * ε ^ i = D) hjle hj
      have hnext : w (Q.coeff (i + 1)) * ε ^ (i + 1) < D := by
        refine lt_of_le_of_ne (hQ.1 _) fun h => ?_
        by_cases hle : i + 1 ≤ Q.natDegree
        · exact Nat.findGreatest_is_greatest (P := fun i => w (Q.coeff i) * ε ^ i = D)
            (Nat.lt_succ_self i) hle h
        · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hle), map_zero, zero_mul] at h
          exact hD h.symm
      have hlt : w (r * Q.coeff (i + 1)) * ε ^ (i + 1) < w (Q.coeff i) * ε ^ (i + 1) := by
        calc w (r * Q.coeff (i + 1)) * ε ^ (i + 1)
            = w r * (w (Q.coeff (i + 1)) * ε ^ (i + 1)) := by rw [map_mul, mul_assoc]
          _ ≤ ε * (w (Q.coeff (i + 1)) * ε ^ (i + 1)) := mul_le_mul' hr le_rfl
          _ < ε * D := mul_lt_mul_of_pos_left hnext hε0
          _ = w (Q.coeff i) * ε ^ (i + 1) := by
            rw [← hi, pow_succ]
            exact (mul_comm _ _).trans (mul_assoc _ _ _)
      have hlt' : w (r * Q.coeff (i + 1)) < w (Q.coeff i) := by
        by_contra hge
        exact absurd (mul_le_mul' (not_lt.1 hge) le_rfl) (not_le.2 hlt)
      refine ⟨i + 1, ?_⟩
      rw [coeff_X_sub_C_mul_succ, w.map_sub_eq_of_lt_left hlt', pow_succ, ← mul_assoc, hi,
        mul_comm]
    · -- the smallest index with the largest term
      rw [max_eq_left hr]
      have hr0 : 0 < w r := lt_of_lt_of_le hε0 hr
      have hex : ∃ i, w (Q.coeff i) * ε ^ i = D := hQ.2
      set i := Nat.find hex
      have hi : w (Q.coeff i) * ε ^ i = D := Nat.find_spec hex
      have hmin : ∀ j < i, w (Q.coeff j) * ε ^ j < D := fun j hj =>
        lt_of_le_of_ne (hQ.1 j) (Nat.find_min hex hj)
      refine ⟨i, ?_⟩
      rcases hi' : i with _ | n
      · rw [hi'] at hi
        rw [coeff_X_sub_C_mul_zero, Valuation.map_neg, map_mul, pow_zero, mul_one]
        rw [pow_zero, mul_one] at hi
        rw [hi]
      · rw [hi'] at hi hmin
        have hn := hmin n (Nat.lt_succ_self n)
        have hlt : w (Q.coeff n) * ε ^ (n + 1) < w (r * Q.coeff (n + 1)) * ε ^ (n + 1) := by
          calc w (Q.coeff n) * ε ^ (n + 1) = (w (Q.coeff n) * ε ^ n) * ε := by
                rw [pow_succ, mul_assoc]
            _ ≤ (w (Q.coeff n) * ε ^ n) * w r := mul_le_mul' le_rfl hr
            _ < D * w r := mul_lt_mul_of_pos_right hn hr0
            _ = w (r * Q.coeff (n + 1)) * ε ^ (n + 1) := by
                rw [← hi, map_mul]
                exact (mul_comm _ _).trans (mul_assoc _ _ _).symm
        have hlt' : w (Q.coeff n) < w (r * Q.coeff (n + 1)) := by
          by_contra hge
          exact absurd (mul_le_mul' (not_lt.1 hge) le_rfl) (not_le.2 hlt)
        rw [coeff_X_sub_C_mul_succ, w.map_sub_eq_of_lt_right hlt', map_mul, mul_assoc, hi]

/-- The Gauss value of a product of linear factors is the product of the values `max(w(r), ε)`. -/
theorem isGaussValue_prod {ε : Γ₀} (hε : ε ≠ 0) (R : Multiset Ω) :
    IsGaussValue w (R.map fun r => X - C r).prod ε (R.map fun r => max (w r) ε).prod := by
  induction R using Multiset.induction_on with
  | empty => simpa using isGaussValue_one w ε
  | cons a R ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ih.X_sub_C_mul hε a

/-- **The Gauss value of a monic polynomial.** Over an algebraically closed field, the Gauss value of a monic polynomial `P` at `ε ≠ 0` is the product of `max(w(r), ε)` over the roots `r` of `P`. -/
theorem isGaussValue_of_monic [IsAlgClosed Ω] {P : Polynomial Ω} (hP : P.Monic) {ε : Γ₀} (hε : ε ≠ 0) :
    IsGaussValue w P ε (P.roots.map fun r => max (w r) ε).prod := by
  have h := isGaussValue_prod (w := w) hε P.roots
  rwa [prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP IsAlgClosed.card_roots_eq_natDegree]
    at h

variable (w) in
/-- The value of the constant coefficient of a monic polynomial is the product of the values of its roots. -/
theorem valuation_coeff_zero_of_monic [IsAlgClosed Ω] {P : Polynomial Ω} (hP : P.Monic) :
    w (P.coeff 0) = (P.roots.map fun r => w r).prod := by
  rw [coeff_zero_eq_eval_zero, T5Perturb.eval_eq_prod_roots, hP.leadingCoeff, one_mul,
    map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

variable (w) in
/-- A root of value less than `ε` makes the product of the values smaller than the product of the values `max(w(r), ε)`. -/
theorem prod_lt_prod_max (R : Multiset Ω) {r₀ : Ω} (hr₀ : r₀ ∈ R) {ε : Γ₀} (hε : ε ≠ 0)
    (h : w r₀ < ε) : (R.map fun r => w r).prod < (R.map fun r => max (w r) ε).prod := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hr₀
  simp only [Multiset.map_cons, Multiset.prod_cons]
  have hT : (T.map fun r => w r).prod ≤ (T.map fun r => max (w r) ε).prod :=
    T5Perturb.prod_map_le_prod_map _ _ _ fun i _ => le_max_left _ _
  have hpos : 0 < (T.map fun r => max (w r) ε).prod := by
    refine zero_lt_iff.2 (Multiset.prod_ne_zero fun h0 => ?_)
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h0
    exact hε (le_antisymm (hr ▸ le_max_right _ _) zero_le)
  calc w r₀ * (T.map fun r => w r).prod ≤ w r₀ * (T.map fun r => max (w r) ε).prod :=
        mul_le_mul' le_rfl hT
    _ < max (w r₀) ε * (T.map fun r => max (w r) ε).prod :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le h (le_max_right _ _)) hpos

end Gauss

/-! ### The algebraic closure as a matroid closure -/

section Matroid

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- The closure of the algebraic matroid is the set of the elements algebraic over the field generated by the set. -/
theorem mem_matroid_closure_iff (s : Set Ω) (b : Ω) :
    b ∈ (AlgebraicIndependent.matroid k Ω).closure s ↔ IsAlgebraic (adjoin k s) b := by
  rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
  exact IntermediateField.isAlgebraic_adjoin_iff.symm

/-- An element algebraic over the field generated by `S` is algebraic over the field generated by a larger set. -/
theorem isAlgebraic_mono {S T : Set Ω} (h : S ⊆ T) {b : Ω} (hb : IsAlgebraic (adjoin k S) b) :
    IsAlgebraic (adjoin k T) b :=
  (mem_matroid_closure_iff T b).1
    ((AlgebraicIndependent.matroid k Ω).closure_subset_closure h ((mem_matroid_closure_iff S b).2 hb))

/-- If `u` is algebraic over `k(S, a)` and `b` is algebraic over `k(S, u)`, then `b` is algebraic over `k(S, a)`. -/
theorem isAlgebraic_of_isAlgebraic_insert {S : Set Ω} {a u b : Ω}
    (hu : IsAlgebraic (adjoin k (insert a S)) u) (hb : IsAlgebraic (adjoin k (insert u S)) b) :
    IsAlgebraic (adjoin k (insert a S)) b := by
  refine (mem_matroid_closure_iff _ b).1
    (Matroid.closure_subset_closure_of_subset_closure ?_ ((mem_matroid_closure_iff _ b).2 hb))
  refine Set.insert_subset_iff.2 ⟨(mem_matroid_closure_iff _ u).2 hu, fun s hs => ?_⟩
  exact (mem_matroid_closure_iff _ s).2
    (isAlgebraic_algebraMap (⟨s, subset_adjoin k _ (Set.mem_insert_of_mem a hs)⟩ :
      adjoin k (insert a S)))

end Matroid

/-! ### The transport of a closure along a perturbation -/

section Transport

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- **The transport of a closure** (Volume 9, Lemma 9.8.3, part 3, of the handbook, the needed direction). Let `w(y₀) ≤ w(η - c)` for each `c` algebraic over `K₀(y)`, and let `w(η' - η) < w(y₀)`. If the distance of `y` from `K₀(η)^ac` is infinite, then the distance of `y` from `K₀(η')^ac` is infinite. -/
theorem not_hasFiniteAlgebraicDistance_of_perturbation (W : ValuationSubring Ω) {S : Set Ω}
    {η η' y y₀ : Ω}
    (hdist : ∀ c : Ω, IsAlgebraic (adjoin k (insert y S)) c →
      W.valuation y₀ ≤ W.valuation (η - c))
    (hz : W.valuation (η' - η) < W.valuation y₀)
    (hy : ¬ HasFiniteAlgebraicDistance W (adjoin k (insert η S)) y) :
    ¬ HasFiniteAlgebraicDistance W (adjoin k (insert η' S)) y := by
  set K := adjoin k (insert y S) with hKdef
  set E := adjoin k (insert η S) with hEdef
  set E' := adjoin k (insert η' S) with hE'def
  set w := W.valuation with hwdef
  have hy₀ : y₀ ≠ 0 := T5Perturb.ne_zero_of_valuation_sub_lt W hz
  have hη : Transcendental K η := T5Perturb.transcendental_of_valuation_le W hy₀ hdist
  have hη' : Transcendental K η' := T5Perturb.transcendental_of_valuation_sub_lt W hdist hz
  set φ := T5Perturb.perturbationEquiv K hη hη' with hφdef
  have hval : ∀ c : K⟮η⟯, w (φ c : Ω) = w (c : Ω) :=
    T5Perturb.valuation_perturbationEquiv W hdist hz hη hη'
  have hyK : y ∈ K := subset_adjoin _ _ (Set.mem_insert _ _)
  have hKη : ∀ x ∈ K, x ∈ K⟮η⟯ := fun x hx => IntermediateField.algebraMap_mem K⟮η⟯ (⟨x, hx⟩ : K)
  have hfix : ∀ x (hxK : x ∈ K), (φ ⟨x, hKη x hxK⟩ : Ω) = x := by
    intro x hxK
    have e : (⟨x, hKη x hxK⟩ : K⟮η⟯) = algebraMap K K⟮η⟯ ⟨x, hxK⟩ := rfl
    rw [e, AlgEquiv.commutes]
    rfl
  -- each element of `E` lies in `K(η)`, and `φ` sends it into `E'`
  have key : ∀ x (hx : x ∈ E), ∃ h : x ∈ K⟮η⟯, (φ ⟨x, h⟩ : Ω) ∈ E' := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hxS
      · refine ⟨mem_adjoin_simple_self K x, ?_⟩
        have hg : (φ (AdjoinSimple.gen K x) : Ω) = η' := T5Perturb.perturbationEquiv_gen hη hη'
        change (φ (AdjoinSimple.gen K x) : Ω) ∈ E'
        rw [hg]
        exact subset_adjoin _ _ (Set.mem_insert _ _)
      · have hxK : x ∈ K := subset_adjoin _ _ (Set.mem_insert_of_mem _ hxS)
        refine ⟨hKη x hxK, ?_⟩
        rw [hfix x hxK]
        exact subset_adjoin _ _ (Set.mem_insert_of_mem _ hxS)
    | algebraMap r =>
      have hrK : algebraMap k Ω r ∈ K := IntermediateField.algebraMap_mem K r
      refine ⟨hKη _ hrK, ?_⟩
      rw [hfix _ hrK]
      exact IntermediateField.algebraMap_mem E' r
    | add a b _ _ ha hb =>
      obtain ⟨h₁, e₁⟩ := ha
      obtain ⟨h₂, e₂⟩ := hb
      refine ⟨add_mem h₁ h₂, ?_⟩
      have e : (⟨a + b, add_mem h₁ h₂⟩ : K⟮η⟯) = ⟨a, h₁⟩ + ⟨b, h₂⟩ := rfl
      rw [e, map_add]
      exact add_mem e₁ e₂
    | inv a _ ha =>
      obtain ⟨h₁, e₁⟩ := ha
      refine ⟨inv_mem h₁, ?_⟩
      have e : (⟨a⁻¹, inv_mem h₁⟩ : K⟮η⟯) = (⟨a, h₁⟩ : K⟮η⟯)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem e₁
    | mul a b _ _ ha hb =>
      obtain ⟨h₁, e₁⟩ := ha
      obtain ⟨h₂, e₂⟩ := hb
      refine ⟨mul_mem h₁ h₂, ?_⟩
      have e : (⟨a * b, mul_mem h₁ h₂⟩ : K⟮η⟯) = ⟨a, h₁⟩ * ⟨b, h₂⟩ := rfl
      rw [e, map_mul]
      exact mul_mem e₁ e₂
  let ι : E →+* K⟮η⟯ :=
    { toFun := fun c => ⟨c, (key c c.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let f' : K⟮η⟯ →+* Ω := (algebraMap K⟮η'⟯ Ω).comp φ.toRingEquiv.toRingHom
  let ρ : E →+* Ω := f'.comp ι
  have hρ : ∀ c, ρ c ∈ E' := fun c => (key c c.2).2
  let ψ : E →+* E' := ρ.codRestrict E' hρ
  have hψ : f'.comp ι = (algebraMap E' Ω).comp ψ := RingHom.ext fun _ => rfl
  have hι : (algebraMap K⟮η⟯ Ω).comp ι = algebraMap E Ω := RingHom.ext fun _ => rfl
  rintro ⟨z, hz0, hzd⟩
  unfold HasFiniteAlgebraicDistance at hy
  push Not at hy
  obtain ⟨b, hb, hbz⟩ := hy z hz0
  set g := minpoly E b with hgdef
  have hg : g.Monic := minpoly.monic hb.isIntegral
  have hgb : aeval b g = 0 := minpoly.aeval E b
  let y' : K⟮η⟯ := ⟨y, hKη y hyK⟩
  set Q := (g.map ι).comp (X + C y') with hQdef
  have hQ : Q.Monic := (hg.map ι).comp_X_add_C y'
  set P := Q.map (algebraMap K⟮η⟯ Ω) with hPdef
  set P' := Q.map f' with hP'def
  have hP : P.Monic := hQ.map _
  have hP' : P'.Monic := hQ.map _
  have hev : ∀ (f : K⟮η⟯ →+* Ω) (r : Ω), (Q.map f).eval r = (g.map (f.comp ι)).eval (r + f y') := by
    intro f r
    simp only [hQdef, Polynomial.map_comp, Polynomial.map_map, Polynomial.map_add, map_X, map_C,
      eval_comp, eval_add, eval_X, eval_C]
  have hcoeff : ∀ i, w (P'.coeff i) = w (P.coeff i) := fun i => by
    simp only [hPdef, hP'def, coeff_map]
    exact hval (Q.coeff i)
  have hε : w z ≠ 0 := (w.ne_zero_iff).2 hz0
  -- the root `b - y` of `P`
  have hr₀ : b - y ∈ P.roots := by
    refine (mem_roots hP.ne_zero).2 ?_
    show P.eval (b - y) = 0
    rw [hPdef, hev, hι]
    change (g.map (algebraMap E Ω)).eval (b - y + y) = 0
    rw [sub_add_cancel, ← T5Perturb.aeval_eq_eval_map, hgb]
  -- the roots of `P'` are far from `0`
  have hroot : ∀ r ∈ P'.roots, w z ≤ w r := by
    intro r hr
    have h0 : P'.eval r = 0 := (mem_roots hP'.ne_zero).1 hr
    have hfy : f' y' = y := hfix y hyK
    rw [hP'def, hev, hfy, hψ, ← Polynomial.map_map] at h0
    have halg : IsAlgebraic E' (r + y) :=
      ⟨g.map ψ, Polynomial.map_ne_zero hg.ne_zero, by rw [T5Perturb.aeval_eq_eval_map]; exact h0⟩
    have := hzd (r + y) halg
    rwa [show y - (r + y) = -r by ring, Valuation.map_neg] at this
  have G1 := isGaussValue_of_monic (w := w) hP hε
  have G2 := isGaussValue_of_monic (w := w) hP' hε
  have e₁ := (G1.of_valuation_coeff_eq hcoeff).eq G2
  have e₂ : (P'.roots.map fun r => max (w r) (w z)).prod = (P'.roots.map fun r => w r).prod :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => max_eq_left (hroot r hr))
  have hlt := prod_lt_prod_max w P.roots hr₀ hε (by rwa [Valuation.map_sub_swap])
  rw [← valuation_coeff_zero_of_monic w hP, ← hcoeff 0, valuation_coeff_zero_of_monic w hP', ← e₂,
    ← e₁] at hlt
  exact lt_irrefl _ hlt

end Transport

/-! ### Theorem 9.8.4 -/

section Main

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- **Two against one** (Volume 9, Theorem 9.8.4 of the handbook), for any set `S`. Let `s₁` and `s₂` have an infinite distance from `k(S, u)^ac`. Then `s₁` has an infinite distance from `k(S, s₂)^ac`, or `s₂` has an infinite distance from `k(S, s₁)^ac`. -/
theorem twoAgainstOne_core (W : ValuationSubring Ω) (S : Set Ω) {s₁ s₂ u : Ω}
    (hu₁ : ¬ HasFiniteAlgebraicDistance W (adjoin k (insert u S)) s₁)
    (hu₂ : ¬ HasFiniteAlgebraicDistance W (adjoin k (insert u S)) s₂) :
    ¬ HasFiniteAlgebraicDistance W (adjoin k (insert s₂ S)) s₁ ∨
      ¬ HasFiniteAlgebraicDistance W (adjoin k (insert s₁ S)) s₂ := by
  by_contra h
  push Not at h
  obtain ⟨⟨y₀, hy₀, h₁⟩, h₂⟩ := h
  unfold HasFiniteAlgebraicDistance at hu₁ hu₂
  push Not at hu₁ hu₂
  obtain ⟨a₁, ha₁, hsa₁⟩ := hu₁ y₀ hy₀
  have hdist : ∀ c : Ω, IsAlgebraic (adjoin k (insert s₂ S)) c →
      W.valuation y₀ ≤ W.valuation (a₁ - c) := by
    intro c hc
    have hc' := h₁ c hc
    have e : a₁ - c = (s₁ - c) - (s₁ - a₁) := by ring
    rw [e, W.valuation.map_sub_eq_of_lt_left (lt_of_lt_of_le hsa₁ hc')]
    exact hc'
  have h₃ : HasFiniteAlgebraicDistance W (adjoin k (insert a₁ S)) s₂ := by
    by_contra h₃
    exact not_hasFiniteAlgebraicDistance_of_perturbation W hdist hsa₁ h₃ h₂
  obtain ⟨y₁, hy₁, hb₁⟩ := h₃
  obtain ⟨a₂, ha₂, hsa₂⟩ := hu₂ y₁ hy₁
  have htr : Transcendental (adjoin k S) a₁ := fun halg => by
    have := h₁ a₁ (isAlgebraic_mono (Set.subset_insert _ _) halg)
    exact absurd hsa₁ (not_lt.2 this)
  have hu : IsAlgebraic (adjoin k (insert a₁ S)) u :=
    T1PerturbationSeparable.isAlgebraic_adjoin_insert_of_transcendental htr ha₁
  have := hb₁ a₂ (isAlgebraic_of_isAlgebraic_insert hu ha₂)
  exact absurd hsa₂ (not_lt.2 this)

/-- **Theorem 9.8.4 holds** (Volume 9 of the handbook). The statement `Singularity.T5HenselDescent.TwoAgainstOne` is true for each `p`. -/
theorem twoAgainstOne_holds (p : ℕ) : TwoAgainstOne.{u} p := by
  intro _ k F Ω _ _ _ _ _ _ _ _ _ _ _ V W _ _ _ m x s₁ s₂ u hu₁ hu₂
  exact twoAgainstOne_core W _ hu₁ hu₂

end Main

/-! ### The consumers with no hypothesis -/

section TauTwo

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Lemma 9.8.5** (Volume 9 of the handbook), with no hypothesis. The form of `Singularity.T5HenselDescent.hasTauOne_of_isInClosure` with Theorem 9.8.4 proved. -/
theorem hasTauOne_of_isInClosure (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (htop : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤)
    {a : Ω} (ha : IsInClosure k F W (adjoin k (insert a (Set.range (algebraMap F Ω ∘ x))))) :
    HasTauOne k W x t₁ t₂ :=
  T5HenselDescent.hasTauOne_of_isInClosure (twoAgainstOne_holds p) hp hW hk hV htop ha

/-- **Lemma 9.60.2** (Volume 9 of the handbook), with no hypothesis. The form of `Singularity.T5HenselDescent.hasFiniteAlgebraicDistance_of_not_hasTauOne` with Theorem 9.8.4 proved. -/
theorem hasFiniteAlgebraicDistance_of_not_hasTauOne (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (htop : adjoin k (insert t₂ (insert t₁ (Set.range x))) = ⊤)
    (hτ : ¬ HasTauOne k W x t₁ t₂) {a b : Ω}
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert a (Set.range (algebraMap F Ω ∘ x))) ⊔ adjoin k {b})) :
    HasFiniteAlgebraicDistance W (adjoin k (insert a (Set.range (algebraMap F Ω ∘ x)))) b :=
  T5HenselDescent.hasFiniteAlgebraicDistance_of_not_hasTauOne (twoAgainstOne_holds p) hp hW hk hV
    htop hτ hle

/-- **Corollary 9.60.7, part 2** (Volume 9 of the handbook), with no hypothesis. No field of (O2) has a henselian good pair. -/
theorem not_exists_termination_of_isClassOTwo (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOTwo k V W x t₁ t₂) :
    ¬ ∃ t₁' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      ∃ t₂' ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        IsHenselizationIn W.valuation
          (adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
        IsGoodOver W
          (henselization W.valuation (adjoin k (insert t₁' (Set.range (algebraMap F Ω ∘ x)))))
          t₂' :=
  T5HenselDescent.not_exists_termination_of_isClassOTwo (twoAgainstOne_holds p) hp hW hk hV hO

/-- **Corollary D of the referee report, at one field**, with no hypothesis. Let `F` lie in (O) with `τ(F) = 1`. Then `N₂` has no henselian good pair. -/
theorem not_exists_isHenselianGoodPair_of_isClassO (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : T5ClassO.IsClassO k V W x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂) :
    ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v :=
  T5GoodPairPDegree.not_exists_isHenselianGoodPair_of_isClassO (twoAgainstOne_holds p) hp hW hk
    hV hO hτ

end TauTwo

section Corollary

variable {p : ℕ}

/-- **Corollary 9.60.7, part 3** (Volume 9 of the handbook), with no hypothesis. (TERM) on the data with `τ = 2` gives that (O2) is empty. -/
theorem classOTwoEmpty_of_algebraicTypeTerminationTauTwo
    (hT : AlgebraicTypeTerminationTauTwo.{u} p) : T5ClassO.ClassOTwoEmpty.{u} p :=
  T5HenselDescent.classOTwoEmpty_of_algebraicTypeTerminationTauTwo (twoAgainstOne_holds p) hT

/-- **Corollary D of the referee report**, with no hypothesis. (TERM)`_{(O),τ=1}` gives that (O) has no field with `τ = 1`. -/
theorem classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne
    (hT : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ClassOTauOneEmpty.{u} p :=
  T5GoodPairPDegree.classOTauOneEmpty_of_algebraicTypeTerminationClassOTauOne
    (twoAgainstOne_holds p) hT

/-- **Corollary D of the referee report, the equivalence**, with no hypothesis. (TERM)`_{(O),τ=1}` holds if and only if (O) has no field with `τ = 1`. -/
theorem algebraicTypeTerminationClassOTauOne_iff_classOTauOneEmpty :
    T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p ↔ ClassOTauOneEmpty.{u} p :=
  T5GoodPairPDegree.algebraicTypeTerminationClassOTauOne_iff_classOTauOneEmpty
    (twoAgainstOne_holds p)

end Corollary

end T5TwoAgainstOne

end Singularity
