/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.FoliatedMonomial
import Singularity.Valuation.MonomialNormalForm
import Singularity.Valuation.LocalUniformizationCurves
import Singularity.Valuation.LocalUniformizationTrdegTwo

/-!
# The open case in dimension 4: Problem W and the conjectures of defect one

This file states the open part of milestone LM5 as definitions of type `Prop`. It states Problem W (Statement 4 of the milestone), the conjecture with one dependent variable (Statement 5) and the truncated form of that conjecture (Statement 6). The statements are open. They are not axioms, and the library does not prove them.

The file then proves a conditional theorem. Problem W in transcendence degree 4, the theorem of Temkin, the toric step and the patching statement, together with three more named hypotheses, give `ResolutionDimFourCharP`. Each hypothesis is an explicit argument of the theorem.

All statements are along one valuation `V` of a field `E` over `k`. An additive value `v(e) > γ` is the inequality `V.valuation e < γ` in the multiplicative value group of `V`. A value `γ` of the group `Γ` is a unit `γ : V.ValueGroupˣ`. The rational rank of `V` is `Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)`, as in `IsAbhyankarValuation`. The residue field of `V` is algebraic over `k` when the transcendence degree `d` of the residue field is zero.

## Main definitions

* `Singularity.FoliatedLogMonomializationAlong`: foliated log monomialization along one valuation `V`.
* `Singularity.WeakLogMonomializationAlong`: weak log monomialization along one valuation `V`.
* `Singularity.IsMonomialModPowUpTo`: `f = h ^ p + g ^ p * u * ∏ x ^ a x + e` with `v(e) > γ` and `v(e) > v(g ^ p * u * ∏ x ^ a x)`. This is "monomial up to `γ`".
* `Singularity.TruncatedLogMonomializationAlong`: weak log monomialization up to each value `γ`, along `V`.
* `Singularity.IsOpenCaseValuation`: the valuations of Statement 3. The rank is 1, the residue field is algebraic over `k`, and the rational rank is less than `n`.
* `Singularity.IsOneDependentValuation`: the rational rank is `n - 1` and the residue field is algebraic over `k`.
* `Singularity.ProblemW`: Statement 4, Problem W.
* `Singularity.WeakLogMonomializationOneDependent`: Statement 5, the conjecture with one dependent variable.
* `Singularity.TruncatedLogMonomializationOneDependent`: Statement 6, the truncated form.
* `Singularity.FoliatedLogMonomializationOutsideOpenCase`: foliated log monomialization along the valuations that are not in the class of Problem W. This is an added hypothesis.
* `Singularity.LocalUniformizationPerfectInDim` and `Singularity.LocalUniformizationOfPerfectFour`: local uniformization over perfect fields, and the reduction from all fields to perfect fields in transcendence degree 4. The reduction is an added hypothesis.

## Main results

* `Singularity.foliatedLogMonomialization_of_problemW`: Problem W and the added hypothesis outside the class of Problem W give `FoliatedLogMonomialization`.
* `Singularity.problemW_of_foliatedLogMonomialization`: `FoliatedLogMonomialization` gives Problem W.
* `Singularity.IsMonomialModPow.isMonomialModPowUpTo`: the exact form gives the form up to each `γ`. Take `e = 0`.
* `Singularity.IsMonomialModPowUpTo.mono`: the form up to `γ` gives the form up to each smaller value.
* `Singularity.truncatedLogMonomializationOneDependent_of_weakLogMonomializationOneDependent`: Statement 5 gives Statement 6.
* `Singularity.weakLogMonomializationOneDependent_of_weakLogMonomialization`: `WeakLogMonomialization` gives Statement 5.
* `Singularity.foliatedLogMonomializationAlong_of_weakLogMonomializationOneDependent`: Statement 5 gives the conclusion of Problem W for each valuation of Statement 5.
* `Singularity.IsOpenCaseValuation.not_isAbhyankarValuation` and `Singularity.IsOneDependentValuation.not_isAbhyankarValuation`: the two classes contain no Abhyankar valuation.
* `Singularity.localUniformizationFour_of_problemW`: the hypotheses give `LocalUniformizationFour`.
* `Singularity.resolutionDimFourCharP_of_problemW`: the hypotheses give `ResolutionDimFourCharP`.

## The proof

Let `V` be a valuation of `E/k` with an affine model `A ⊆ V`. Then `k ⊆ V`, and this gives the structure `Algebra k V` that the classes of valuations use. Either `V` is in the class of Problem W or it is not. In the first case Problem W gives the model `A'`. In the second case the added hypothesis gives it. So foliated log monomialization holds in transcendence degree `n`.

For the main theorem, fix a prime `p`. The patching statement needs local uniformization in each transcendence degree `n ≤ 4`. For `n ≤ 1` the library proves it (`localUniformizationInDim_zero`, `localUniformizationInDim_one`). For `n = 2` and `n = 3` the known statements `LocalUniformizationTrdegTwo` and `localUniformization_three` give it. For `n = 4` and a perfect field `k`, foliated log monomialization, the theorem of Temkin and the toric step give it (`hasLocalUniformization_of_foliatedLogMonomialization`). The reduction to perfect fields gives it for all fields.

## What is not proved

This file does not prove local uniformization or resolution in dimension 4. Problem W, the two conjectures, the toric step, the patching statement and the two added hypotheses are open or not proved in Lean. The theorem of Temkin, `LocalUniformizationTrdegTwo` and `localUniformization_three` are known theorems, and they are hypotheses here.

The definitions differ from the text of the milestone in these points.

* The class of Problem W does not ask that `V` is "not formally monomial on any model". The library has no notion of a formally monomial valuation. Without the condition, the class is larger and Problem W is a stronger statement.
* Problem W asks for blowups that make the log-Jacobian order smaller. The library has the log-Jacobian order only for polynomials in coordinates, not along a valuation. The definition asks for the end of the induction: a model where `f` is foliated monomial. By Volume 5, Corollary 4.4.17 of the handbook, this is a model where the log-Jacobian ideal of `f` is principal, that is where the order is 0. This corollary is not in Lean.
* A sequence of permissible blowups is replaced by a larger affine model `A'` with `A ⊆ A' ⊆ V` and a regular local ring at the centre. This is the form of `WeakLogMonomialization`.
* Statements 5 and 6 ask that the residue field is algebraic over `k`, as in the handbook. The text of the milestone gives only the rational rank `n - 1`.
* The handbook states Problem W for the valuations with defect `ε = 1` over an algebraically closed field. This file states it for the class of Statement 3 and for each field `k`. The main theorem uses it only for perfect fields.
* The two classes are not shown to be nonempty in Lean.

## References

* Volume 9, Section 3.35 of the handbook: Definition 3.35.1 (the defect), Problem 3.35.6 (Problem W), Conjecture 3.35.7 (one dependent variable), Definition 3.35.9 (monomial up to `γ`), Lemma 3.35.10, Conjecture 3.35.11 (the truncated form).
* Volume 5, Chapter 4 of the handbook, Corollary 4.4.17 (foliated monomial elements and the log-Jacobian ideal).
* Volume 5, Proposition 3.1.2 of the handbook (local uniformization in transcendence degree 2).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
-/

open IsLocalRing TensorProduct

universe u v

namespace Singularity

section Along

variable (p : ℕ) (k : Type v) [Field k] {E : Type u} [Field E] [Algebra k E]
  (V : ValuationSubring E)

/-- **Foliated log monomialization along the valuation `V`.** Let `A ⊆ V` be an affine model of `E/k` such that the local ring `T_A` at the centre of `V` is regular. Let `f ∈ A` be an element that is not a `p`-th power in `E`. Then there is an affine model `A'` of `E/k` with `A ⊆ A' ⊆ V` such that `T_{A'}` is regular and `f` is foliated monomial in `T_{A'}`. This is the condition of `FoliatedLogMonomialization` for one valuation. -/
def FoliatedLogMonomializationAlong : Prop :=
  ∀ (A : Subalgebra k E), (∀ a ∈ A, a ∈ V) → IsAffineModel A →
    IsRegularLocalRing (centerSubring V A.toSubring) → ∀ f ∈ A, (¬ ∃ g : E, g ^ p = f) →
      ∃ A' : Subalgebra k E, A ≤ A' ∧ (∀ a ∈ A', a ∈ V) ∧ IsAffineModel A' ∧
        ∃ _ : IsRegularLocalRing (centerSubring V A'.toSubring),
          ∃ f' : centerSubring V A'.toSubring, (f' : E) = f ∧ IsFoliatedMonomial p E f'

/-- **Weak log monomialization along the valuation `V`.** This is `FoliatedLogMonomializationAlong` with `IsMonomialModPow` in place of `IsFoliatedMonomial`: in the new model, `f = h ^ p + g ^ p * u * ∏ x ^ a x` in `T_{A'}`. This is the condition of `WeakLogMonomialization` for one valuation. -/
def WeakLogMonomializationAlong : Prop :=
  ∀ (A : Subalgebra k E), (∀ a ∈ A, a ∈ V) → IsAffineModel A →
    IsRegularLocalRing (centerSubring V A.toSubring) → ∀ f ∈ A, (¬ ∃ g : E, g ^ p = f) →
      ∃ A' : Subalgebra k E, A ≤ A' ∧ (∀ a ∈ A', a ∈ V) ∧ IsAffineModel A' ∧
        ∃ _ : IsRegularLocalRing (centerSubring V A'.toSubring),
          ∃ f' : centerSubring V A'.toSubring, (f' : E) = f ∧ IsMonomialModPow p f'

variable {k V} in
/-- **Weak log monomialization along `V` gives foliated log monomialization along `V`**, for `p ≥ 2`. An element that is monomial modulo `p`-th powers is foliated monomial. -/
theorem WeakLogMonomializationAlong.foliatedLogMonomializationAlong {p : ℕ} (hp : 2 ≤ p)
    (h : WeakLogMonomializationAlong p k V) : FoliatedLogMonomializationAlong p k V := by
  intro A hAV hA hreg f hfA hnot
  obtain ⟨A', hAA', hA'V, hA', hreg', f', hf', hmon⟩ := h A hAV hA hreg f hfA hnot
  exact ⟨A', hAA', hA'V, hA', hreg', f', hf', hmon.isFoliatedMonomial hp E⟩

/-- **Foliated log monomialization is the condition along each valuation.** `FoliatedLogMonomialization p n k` says that `FoliatedLogMonomializationAlong p k V` holds for each valuation `V` of each extension `E` of `k` with `trdeg_k E = n`. -/
theorem foliatedLogMonomialization_iff_along (n : ℕ) :
    FoliatedLogMonomialization.{u} p n k ↔
      ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
        ∀ V : ValuationSubring E, FoliatedLogMonomializationAlong p k V :=
  Iff.rfl

end Along

section Truncated

variable {E : Type u} [Field E]

/-- **Monomial up to `γ`** (Volume 9, Definition 3.35.9 of the handbook). Let `R ⊆ E` be a local subring and let `γ` be a value of `V`. The element `f ∈ R` is monomial up to `γ` if `f = h ^ p + g ^ p * (u * ∏ x ∈ s, x ^ a x) + e` in `R`, with `s` a regular system of parameters of `R`, `u` a unit, `g ≠ 0` and `v(e) > max(γ, v(g ^ p * u * ∏ x ^ a x))`. The form has one of the two types of `IsMonomialModPow`. In multiplicative notation, `v(e) > γ` is `V.valuation e < γ`. With `e = 0` this is `IsMonomialModPow p f`. -/
def IsMonomialModPowUpTo (p : ℕ) (V : ValuationSubring E) {R : Subring E} [IsLocalRing R]
    (γ : V.ValueGroupˣ) (f : R) : Prop :=
  ∃ (h g u e : R) (s : Finset R) (a : R → ℕ), IsRegularSystemOfParameters s ∧ IsUnit u ∧
    g ≠ 0 ∧ f = h ^ p + g ^ p * (u * ∏ x ∈ s, x ^ a x) + e ∧
    V.valuation (e : E) < (γ : V.ValueGroup) ∧
    V.valuation (e : E) < V.valuation ((g ^ p * (u * ∏ x ∈ s, x ^ a x) : R) : E) ∧
    ((∃ x ∈ s, ¬ p ∣ a x) ∨
      ((∀ x ∈ s, a x = 0) ∧ ∀ c : ResidueField R, c ^ p ≠ residue R u))

/-- **A regular system of parameters has no zero element.** Let `R` be a Noetherian local ring and let `s` be a regular system of parameters. If `0 ∈ s`, then `s.erase 0` generates the same ideal with fewer elements, and this contradicts `IsRegularSystemOfParameters.of_span_eq_of_card_le`. -/
theorem IsRegularSystemOfParameters.ne_zero_of_mem {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {s : Finset R} (hs : IsRegularSystemOfParameters s) {x : R}
    (hx : x ∈ s) : x ≠ 0 := by
  classical
  rintro rfl
  have hspan : Ideal.span ((s.erase 0 : Finset R) : Set R) = Ideal.span (s : Set R) := by
    conv_rhs => rw [← Finset.insert_erase hx]
    rw [Finset.coe_insert, Ideal.span_insert_zero]
  have hcard := (hs.of_span_eq_of_card_le hspan (Finset.card_erase_le)).2
  rw [Finset.card_erase_of_mem hx] at hcard
  have : 0 < s.card := Finset.card_pos.2 ⟨0, hx⟩
  omega

/-- **The exact form gives the form up to each value** (Volume 9, Lemma 3.35.10 (1) of the handbook). Let `R ⊆ E` be a regular local ring. If `f` is monomial modulo `p`-th powers, then `f` is monomial up to each value `γ`, with `e = 0`. The monomial `g ^ p * u * ∏ x ^ a x` is not zero, so its value is larger than `v(0)`. -/
theorem IsMonomialModPow.isMonomialModPowUpTo {p : ℕ} {R : Subring E} [IsRegularLocalRing R]
    {f : R} (hf : IsMonomialModPow p f) (V : ValuationSubring E) (γ : V.ValueGroupˣ) :
    IsMonomialModPowUpTo p V γ f := by
  obtain ⟨h, g, u, s, a, hs, hu, hg, rfl, htype⟩ := hf
  have hm : (g ^ p * (u * ∏ x ∈ s, x ^ a x) : R) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (mul_ne_zero hu.ne_zero
      (Finset.prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ (hs.ne_zero_of_mem hx)))
  refine ⟨h, g, u, 0, s, a, hs, hu, hg, (add_zero _).symm, ?_, ?_, htype⟩
  · rw [ZeroMemClass.coe_zero, map_zero]
    exact Units.zero_lt γ
  · rw [ZeroMemClass.coe_zero, map_zero, zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact fun h0 => hm (Subtype.ext h0)

/-- **The form up to `γ` gives the form up to each smaller value** (Volume 9, Lemma 3.35.10 (2) of the handbook). In multiplicative notation a smaller additive value is a larger element `γ'` of the value group. -/
theorem IsMonomialModPowUpTo.mono {p : ℕ} {V : ValuationSubring E} {R : Subring E}
    [IsLocalRing R] {f : R} {γ γ' : V.ValueGroupˣ} (hγ : (γ : V.ValueGroup) ≤ γ')
    (hf : IsMonomialModPowUpTo p V γ f) : IsMonomialModPowUpTo p V γ' f := by
  obtain ⟨h, g, u, e, s, a, hs, hu, hg, hfe, he, he', htype⟩ := hf
  exact ⟨h, g, u, e, s, a, hs, hu, hg, hfe, he.trans_le hγ, he', htype⟩

variable (p : ℕ) (k : Type v) [Field k] [Algebra k E] (V : ValuationSubring E)

/-- **Weak log monomialization up to each value, along `V`.** Let `A ⊆ V` be an affine model of `E/k` such that `T_A` is regular, and let `f ∈ A` be an element that is not a `p`-th power in `E`. Then for each value `γ` of `V` there is an affine model `A'_γ` of `E/k` with `A ⊆ A'_γ ⊆ V` such that `T_{A'_γ}` is regular and `f` is monomial up to `γ` in `T_{A'_γ}`. The model can depend on `γ`. -/
def TruncatedLogMonomializationAlong : Prop :=
  ∀ (A : Subalgebra k E), (∀ a ∈ A, a ∈ V) → IsAffineModel A →
    IsRegularLocalRing (centerSubring V A.toSubring) → ∀ f ∈ A, (¬ ∃ g : E, g ^ p = f) →
      ∀ γ : V.ValueGroupˣ,
        ∃ A' : Subalgebra k E, A ≤ A' ∧ (∀ a ∈ A', a ∈ V) ∧ IsAffineModel A' ∧
          ∃ _ : IsRegularLocalRing (centerSubring V A'.toSubring),
            ∃ f' : centerSubring V A'.toSubring, (f' : E) = f ∧ IsMonomialModPowUpTo p V γ f'

variable {p k V} in
/-- **Weak log monomialization along `V` gives the truncated form along `V`.** Take the same model `A'` for each value `γ`, and use `IsMonomialModPow.isMonomialModPowUpTo`. -/
theorem WeakLogMonomializationAlong.truncatedLogMonomializationAlong
    (h : WeakLogMonomializationAlong p k V) : TruncatedLogMonomializationAlong p k V := by
  intro A hAV hA hreg f hfA hnot γ
  obtain ⟨A', hAA', hA'V, hA', hreg', f', hf', hmon⟩ := h A hAV hA hreg f hfA hnot
  exact ⟨A', hAA', hA'V, hA', hreg', f', hf', hmon.isMonomialModPowUpTo V γ⟩

end Truncated

section Classes

variable (n : ℕ) (k : Type v) [Field k] {E : Type u} [Field E] (V : ValuationSubring E)
  [Algebra k V]

/-- **The valuations of Statement 3**, for transcendence degree `n`. The valuation `V` has rank 1 (the Krull dimension of `V` is 1), the residue field of `V` is algebraic over `k` (`d = 0`), and the rational rank of `V` is less than `n`. For `n = 4` the rational rank is 1, 2 or 3: it is at least 1 because the value group is not trivial. The condition "not formally monomial on any model" of Statement 3 is not in the definition. -/
def IsOpenCaseValuation : Prop :=
  ringKrullDim V = 1 ∧ Algebra.IsAlgebraic k (ResidueField V) ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) < n

/-- **The valuations of Statement 5**, for transcendence degree `n`. The rational rank of `V` is `n - 1`, and the residue field of `V` is algebraic over `k` (`d = 0`). The defect `n - r - d` is 1. -/
def IsOneDependentValuation : Prop :=
  Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) + 1 = n ∧
    Algebra.IsAlgebraic k (ResidueField V)

variable {n k V} in
/-- **The rational rank of a valuation of Statement 5 is less than `n`.** -/
theorem IsOneDependentValuation.rank_lt (h : IsOneDependentValuation n k V) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) < n := by
  have hfin : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) < Cardinal.aleph0 :=
    (le_self_add.trans_eq h.1).trans_lt (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  have h1 := h.1
  rw [hm] at h1 ⊢
  norm_cast at h1 ⊢
  omega

variable {n k V} in
/-- **A valuation of Statement 5 with rank 1 is a valuation of Statement 3.** -/
theorem IsOneDependentValuation.isOpenCaseValuation (h : IsOneDependentValuation n k V)
    (hrk : ringKrullDim V = 1) : IsOpenCaseValuation n k V :=
  ⟨hrk, h.2, h.rank_lt⟩

end Classes

section Abhyankar

variable {n : ℕ} {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}
  [Algebra k V]

/-- **A valuation of Statement 3 is not an Abhyankar valuation.** The residue field has transcendence degree 0 over `k`, so the rational rank would be `n`. But it is less than `n`. -/
theorem IsOpenCaseValuation.not_isAbhyankarValuation (htr : Algebra.trdeg k E = n)
    (h : IsOpenCaseValuation n k V) : ¬ IsAbhyankarValuation k V := by
  intro hab
  rw [IsAbhyankarValuation, trdeg_eq_zero_iff.2 h.2.1, add_zero, htr] at hab
  exact h.2.2.ne hab

/-- **A valuation of Statement 5 is not an Abhyankar valuation.** -/
theorem IsOneDependentValuation.not_isAbhyankarValuation (htr : Algebra.trdeg k E = n)
    (h : IsOneDependentValuation n k V) : ¬ IsAbhyankarValuation k V := by
  intro hab
  rw [IsAbhyankarValuation, trdeg_eq_zero_iff.2 h.2, add_zero, htr] at hab
  exact h.rank_lt.ne hab

end Abhyankar

section Statements

variable (p n : ℕ) (k : Type v) [Field k]

/-- **Statement 4: Problem W** (Volume 9, Problem 3.35.6 of the handbook). Let `E` be an extension of `k` with `trdeg_k E = n`, and let `V` be a valuation of `E/k` of Statement 3: rank 1, a residue field algebraic over `k`, and a rational rank less than `n`. Let `A ⊆ V` be an affine model of `E/k` with a regular local ring `T_A` at the centre, and let `f ∈ A` be an element that is not a `p`-th power in `E`. Then there is an affine model `A' ⊇ A` in `V` with a regular local ring at the centre where `f` is foliated monomial. By Volume 5, Corollary 4.4.17 of the handbook, this is a model where the log-Jacobian order of `f` is 0. The milestone asks for blowups that make the order smaller, and the induction on the order gives this form.

This is open for `n = 4`. It is a definition, not an axiom. -/
def ProblemW : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      IsOpenCaseValuation n k V → FoliatedLogMonomializationAlong p k V

/-- **Statement 5: the conjecture with one dependent variable** (Volume 9, Conjecture 3.35.7 of the handbook). Let `E` be an extension of `k` with `trdeg_k E = n`, and let `V` be a valuation of `E/k` with rational rank `n - 1` and a residue field algebraic over `k`. Then weak log monomialization holds along `V`.

This is open for `n ≥ 4`. It is a definition, not an axiom. -/
def WeakLogMonomializationOneDependent : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      IsOneDependentValuation n k V → WeakLogMonomializationAlong p k V

/-- **Statement 6: the truncated form** (Volume 9, Conjecture 3.35.11 of the handbook). Let `E` and `V` be as in Statement 5. Then for each value `γ` of `V`, weak log monomialization holds along `V` up to elements of value larger than `γ`.

This is open for `n ≥ 4`. It is a definition, not an axiom. -/
def TruncatedLogMonomializationOneDependent : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      IsOneDependentValuation n k V → TruncatedLogMonomializationAlong p k V

/-- **Foliated log monomialization outside the class of Problem W.** Let `E` be an extension of `k` with `trdeg_k E = n`, and let `V` be a valuation of `E/k` that is not a valuation of Statement 3. Then foliated log monomialization holds along `V`.

This is an added hypothesis of the main theorem. The library does not prove it. For `n = 4` it contains the valuations with defect at least 2, and it is open. -/
def FoliatedLogMonomializationOutsideOpenCase : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E], Algebra.trdeg k E = n →
    ∀ (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E],
      ¬ IsOpenCaseValuation n k V → FoliatedLogMonomializationAlong p k V

/-- **Local uniformization over perfect fields.** This is `LocalUniformizationInDim p n` for perfect fields `k` only. -/
def LocalUniformizationPerfectInDim : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [PerfectField k] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], HasLocalUniformization k V

/-- **The reduction to perfect fields in transcendence degree 4.** For each prime `p`, local uniformization in transcendence degree 4 over perfect fields of characteristic `p` gives it over all fields of characteristic `p`.

This is an added hypothesis of the main theorem. The library does not prove it. The Frobenius descent `Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable` uses the Frobenius map of `k`, so it needs a perfect field; the step of degree `p` itself does not. See `Singularity/Valuation/FrobeniusDescentAllFields.lean` for a form of the descent over every field. -/
def LocalUniformizationOfPerfectFour : Prop :=
  ∀ p : ℕ, p.Prime → LocalUniformizationPerfectInDim.{u} p 4 → LocalUniformizationInDim.{u} p 4

end Statements

section Results

variable {p n : ℕ} {k : Type v} [Field k]

/-- **Problem W and the added hypothesis give foliated log monomialization.** Let `V` be a valuation of `E/k` with an affine model `A ⊆ V`. Then `k ⊆ V`. If `V` is a valuation of Statement 3, then Problem W gives the new model. If not, then `FoliatedLogMonomializationOutsideOpenCase` gives it. -/
theorem foliatedLogMonomialization_of_problemW (hW : ProblemW.{u} p n k)
    (hout : FoliatedLogMonomializationOutsideOpenCase.{u} p n k) :
    FoliatedLogMonomialization.{u} p n k := by
  intro E _ _ htr V A hAV
  let : Algebra k V :=
    ((algebraMap k E).codRestrict V fun c => hAV _ (A.algebraMap_mem c)).toAlgebra
  have : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_cases hV : IsOpenCaseValuation n k V
  · exact hW E htr V hV A hAV
  · exact hout E htr V hV A hAV

/-- **Foliated log monomialization gives Problem W.** Problem W is the restriction of `FoliatedLogMonomialization p n k` to the valuations of Statement 3. -/
theorem problemW_of_foliatedLogMonomialization (h : FoliatedLogMonomialization.{u} p n k) :
    ProblemW.{u} p n k :=
  fun E _ _ htr V _ _ _ => h E htr V

/-- **Weak log monomialization gives Statement 5.** Statement 5 is the restriction of `WeakLogMonomialization p n k` to the valuations of Statement 5. -/
theorem weakLogMonomializationOneDependent_of_weakLogMonomialization
    (h : WeakLogMonomialization.{u} p n k) : WeakLogMonomializationOneDependent.{u} p n k :=
  fun E _ _ htr V _ _ _ => h E htr V

/-- **Statement 5 gives Statement 6** (Volume 9, Lemma 3.35.10 of the handbook). Take `e = 0`. -/
theorem truncatedLogMonomializationOneDependent_of_weakLogMonomializationOneDependent
    (h : WeakLogMonomializationOneDependent.{u} p n k) :
    TruncatedLogMonomializationOneDependent.{u} p n k :=
  fun E _ _ htr V _ _ hV => (h E htr V hV).truncatedLogMonomializationAlong

/-- **Statement 5 gives the conclusion of Problem W** for each valuation of Statement 5 (Volume 9, Proposition 3.35.8 of the handbook), for `p ≥ 2`. An element that is monomial modulo `p`-th powers is foliated monomial. -/
theorem foliatedLogMonomializationAlong_of_weakLogMonomializationOneDependent (hp : 2 ≤ p)
    (h : WeakLogMonomializationOneDependent.{u} p n k) {E : Type u} [Field E] [Algebra k E]
    (htr : Algebra.trdeg k E = n) (V : ValuationSubring E) [Algebra k V] [IsScalarTower k V E]
    (hV : IsOneDependentValuation n k V) : FoliatedLogMonomializationAlong p k V :=
  (h E htr V hV).foliatedLogMonomializationAlong hp

end Results

section Main

/-- **Local uniformization in dimension 4 from Problem W, with named hypotheses.** Assume, for each prime `p` and each perfect field `k` of characteristic `p`, Problem W in transcendence degree 4, foliated log monomialization outside the class of Problem W, and the toric step `MonomialInseparableStep p 4 k`. Assume the theorem of Temkin and the reduction to perfect fields. Then `LocalUniformizationFour` holds. The library does not prove these hypotheses. -/
theorem localUniformizationFour_of_problemW
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCase.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStep.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u}) :
    LocalUniformizationFour.{u} := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine hperf p hp ?_
  intro k K _ _ _ _ _ hK htr V _ _
  exact hasLocalUniformization_of_foliatedLogMonomialization p 4 htem
    (foliatedLogMonomialization_of_problemW (hW p hp k) (hout p hp k)) (hmono p hp k) hK htr V

/-- **Resolution in dimension 4 from Problem W, with named hypotheses.** The hypotheses are those of `localUniformizationFour_of_problemW`, the known statements in transcendence degree 2 and 3 (`LocalUniformizationTrdegTwo`, `localUniformization_three`), and the patching statement `resolution_of_localUniformization_four`. Then each variety of dimension at most 4 over a field of characteristic `p > 0` has a resolution. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCase.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStep.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} := by
  intro p hp
  refine hpatch p hp fun n hn => ?_
  interval_cases n
  · exact localUniformizationInDim_zero p
  · exact localUniformizationInDim_one p
  · intro k K _ _ _ _ hK htr V _ _
    exact htwo k K hK htr V
  · exact hthree p hp
  · exact localUniformizationFour_of_problemW hW hout htem hmono hperf p hp

end Main

end Singularity
