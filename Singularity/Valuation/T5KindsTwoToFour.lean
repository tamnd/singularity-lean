/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeTauOne
import Singularity.Valuation.T5TermSepHR
import Singularity.Valuation.T5Transcendental

/-!
# The kinds (K2) to (K4) of the class (O)_G, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes results of Section 9.74 of the handbook (Volume 9), "The kinds (K2) to (K4) of the class (O)_G".

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a field over `k` with a valuation `V` of rank one, let `x = (x₁, ..., xₘ)` be elements of `F` with independent values, and let `F` be immediate over `K₀ = k(x)` with `trdeg_k F = m + 2`. Let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `S = ι(x)` and `N₂ = h(ι F)`. As in `Singularity.T5ExchangeTauOne`, the closures `cl(B)` are taken in `Ω`, not in a complete big field.

For a henselian presentation `(t₁', t₂')` of `N₂`, the field `K' = K₀(t₁', t₂') = k(S, t₁', t₂')` is the subfield `Singularity.T5TermSepHR.fieldIn` of `Ω`, with the data `xIn`, `firstIn` and `secondIn`, and with the valuation `W ∩ K'`.

## The words

* **The class (O)_G** (`IsClassOG`). The pairs `(F, x)` of Setting G of Section 9.60 with `τ_x(F) = 1` on which (C) fails and that have no datum of Theorem 9.4.6. The invariant `τ_x(F) = 1` is modeled by `F ⊆ cl(K₀(c))` for some `c ∈ Ω` and `F ⊄ cl(K₀)`.
* **(TERM)`_{(O),τ=1}`** (`AlgebraicTypeTerminationClassOTauOne`). The termination (TERM) on the fields of (O) with `τ = 1`. The general statement (TERM) (`Singularity.T5Assembly.AlgebraicTypeTermination`) is false (the field `F_ex` of Theorem 9.71.8 lies in cell 4). So this file does not use (TERM), and it does not use (TERM)`_{τ=1}` on all data of T5-R with `τ = 1`. It uses only the restricted statement (TERM)`_{(O),τ=1}`, as a hypothesis.
* **GAP`_m`** (`PropertyMClassOG`). M holds on each pair of (O)_G with this `m`.
* **Question 9.74.6** (`PropertyMKindTwo`). M holds on each pair of (O)_G of kind (K2). This is a named statement, and the results of this file use it only as a hypothesis.
* **The kinds (K4a) and (K4b)** (`IsKindFourA` and `IsKindFourB`). Kind (K4) without a henselian presentation, and kind (K4) with one.

Each of these statements is a definition of a proposition, not an axiom.

## Main results

* `henselization_fieldIn`, `isImmediateSecondLevel_of_isHenselianPresentation`, `isRationalSecondLevel_fieldIn`, `hasFiniteDistance_firstIn`, `hasFiniteDistance_secondIn`, `hasTauOne_fieldIn` and `isClassOG_fieldIn`: Lemma 9.74.3, part 1. A presentation gives data of T5-R for `K'` with `h(K') = N₂`, `λ₁ < ∞`, `λ₂ < ∞` and `τ(K') = 1`, and `(K', x)` is a pair of (O)_G when `K'` has no datum of Theorem 9.4.6.
* `isCompleteOverFirstLevelIn_of_fieldIn`: Lemma 9.74.3, part 2. (C) fails for `K'`.
* `isHenselianGoodPair_of_not_isAlgebraicApproximationType` and `exists_isHenselianGoodPair_of_isGeneratingGoodPair`: Lemma 9.74.3, part 3. In cell 2 and in cell 3, `N₂` has a henselian good pair.
* `exists_isHenselianGoodPair_of_termination`: Lemma 9.74.3, part 4, in a restricted form. Under (TERM)`_{(O),τ=1}`, `N₂` has a henselian good pair, or `K'` has a datum of Theorem 9.4.6.
* `hasFiniteAlgebraicDistance_of_isHenselianGoodPair`, `hasPresentationM_of_isHenselianGoodPair`, `not_isBiClosedPresentation_of_isHenselianGoodPair'`, `memClosure_of_isHenselianGoodPair'`, `ne_algebraMap_of_isHenselianGoodPair'` and `isKindOne_or_isKindTwo_of_isHenselianGoodPair`: Proposition 9.74.4, parts 1 and 3, and the claim `u ∉ F` of part 2.
* `not_exists_isHenselianGoodPair_of_isKindThree`, `isCellFour_fieldIn_of_isKindThree`, `isBiClosedPresentation_of_isKindThree`, `isBiClosed_fieldIn`, `isClassOOneBi_or_isDescentDatum_of_isKindThree`, `isDescentDatum_fieldIn_of_isKindThree` and `isDescentDatum_of_isKindThree_of_termination`: Theorem 9.74.8, parts 1 to 3, without the transversality of part 3 (b), and part 4 under (TERM)`_{(O),τ=1}`.
* `isClassO_fieldIn_of_isKindFour`, `not_isKindFourB_of_propertyMClassOG`, `not_isKindFourB_of_propertyMClassOTauOne`, `not_isKindFourB_of_classONOne_of_classONTwo` and `not_isKindFourB_of_termination`: Theorem 9.74.10, parts 3 and 4, and the claims on kind (K4b) of part 5.
* `isKindOne_or_isKindTwo_of_termination`: Theorem 9.74.10, part 5, the third item, under (TERM)`_{(O),τ=1}`, for a henselian presentation whose field `K'` has no datum of Theorem 9.4.6.
* `isClassOG_of_isClassO`, `propertyMClassOTauOne_of_propertyMClassOG`, `classONOne_and_classONTwo_of_propertyMClassOG`, `hasPropertyM_of_termination_of_propertyMKindTwo`: Corollary 9.74.11, part 2, and the item of part 4 on kind (K2) in the restricted form. This item uses `PropertyMKindTwo` (Question 9.74.6) as a hypothesis.

## What is not proved

* The transversality of the datum in Theorem 9.74.8, part 3 (b), uses the generalized Lüroth theorem (Theorem 9.74.2), which is not in Lean.
* Kind (K4a) (Theorem 9.74.10, parts 1 and 2) needs the T5 field of Theorem 11.31.12 and the statement (HR-R), which are not in this form in Lean. So Corollary 9.74.11, parts 1 and 3, are not proved. The statement that kind (K1) has M (Theorem 9.66.6) is not in Lean.
* Proposition 9.74.5 (the normal form of kind (K2)) uses Proposition 9.60.13, which is not in Lean. Question 9.74.6 is a named statement used as a hypothesis.
* The claims on M(`FK'`) and on Question 3.59.15 (Theorem 9.74.8, part 5) are not in this file.
* The statements of Lemma 9.74.3, part 4, Theorem 9.74.8, part 4, and Theorem 9.74.10, part 5, that use (TERM)`_{τ=1}` on all data of T5-R with `τ = 1` are not proved in that form. In particular, "kind (K3) is empty" is not proved. This file proves only the forms under (TERM)`_{(O),τ=1}`, in which a datum of Theorem 9.4.6 for `K'` is a possible result.

## References

* The handbook, Volume 9, Section 9.74 (Lemma 9.74.3, Proposition 9.74.4, Theorem 9.74.8, Theorem 9.74.10, Corollary 9.74.11, Question 9.74.6), Section 9.66, Section 9.60 and Section 9.46.
* [Te] M. Temkin, Topological transcendence degree, Theorem 3.2.1 (Theorem 9.8.4 of the handbook, `Singularity.T5HenselDescent.TwoAgainstOne`).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5KindsTwoToFour

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5TermSepHR

universe u

/-! ### Fields in `Ω` -/

section Fields

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ}

/-- The field `k(X, s₂)` of the data `(X, s₁, s₂)` in `Ω`. -/
theorem baseIn_secondIn (X : Fin m → Ω) (s₁ s₂ : Ω) :
    baseIn k Ω (xIn k X s₁ s₂) (secondIn k X s₁ s₂) = adjoin k (insert s₂ (Set.range X)) := by
  show (adjoin k (insert (secondIn k X s₁ s₂) (Set.range (xIn k X s₁ s₂)))).map
    (fieldIn k X s₁ s₂).val = _
  rw [T4ClosureForm.map_adjoin_insert]
  rfl

variable [IsAlgClosed Ω] {W : ValuationSubring Ω}

/-- If `s₂ ∈ cl(k(X, s₁))`, then `k(X, s₁, s₂) ⊆ cl(k(X, s₁))` (Volume 9, (R4) of the handbook). -/
theorem isInClosure_fieldIn_first {X : Fin m → Ω} {s₁ s₂ : Ω}
    (h : MemClosure W (adjoin k (insert s₁ (Set.range X))) s₂) :
    IsInClosure k (fieldIn k X s₁ s₂) W (adjoin k (insert s₁ (Set.range X))) := by
  intro a
  refine memClosure_of_memClosure_adjoin (fun d hd => ?_) (memClosure_of_mem a.2)
  rcases hd with rfl | hd
  · exact h
  · exact memClosure_of_mem (subset_adjoin k _ hd)

/-- If `s₁ ∈ cl(k(X, s₂))`, then `k(X, s₁, s₂) ⊆ cl(k(X, s₂))` (Volume 9, (R4) of the handbook). -/
theorem isInClosure_fieldIn_second {X : Fin m → Ω} {s₁ s₂ : Ω}
    (h : MemClosure W (adjoin k (insert s₂ (Set.range X))) s₁) :
    IsInClosure k (fieldIn k X s₁ s₂) W (adjoin k (insert s₂ (Set.range X))) := by
  intro a
  refine memClosure_of_memClosure_adjoin (fun d hd => ?_) (memClosure_of_mem a.2)
  rcases hd with rfl | rfl | hd
  · exact memClosure_of_mem (subset_adjoin k _ (Set.mem_insert _ _))
  · exact h
  · exact memClosure_of_mem (subset_adjoin k _ (Set.mem_insert_of_mem _ hd))

end Fields

/-! ### The words of Section 9.74 -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **The class (O)_G** (Volume 9, Section 9.66, Setting, and Section 9.60 of the handbook). The pair `(F, x)` is in Setting G: `F` is a function field over `k`, the values of `x` are independent, `F` is immediate over `K₀ = k(x)` and `trdeg_k F = m + 2`. Also `τ_x(F) = 1`, in the form `F ⊆ cl(K₀(c))` for some `c ∈ Ω` and `F ⊄ cl(K₀)`, the closure form (C) fails, and `F` has no datum of Theorem 9.4.6. -/
def IsClassOG (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) :
    Prop :=
  IsFunctionField k F ∧ IsValueIndependent V x ∧ IsImmediateOver V (adjoin k (Set.range x)) ⊤ ∧
    Algebra.trdeg k F = (m + 2 : ℕ) ∧
    (∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x))))) ∧
    ¬ IsInClosure k F W (adjoin k (Set.range (algebraMap F Ω ∘ x))) ∧
    (¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∧ ¬ IsDescentDatum k F W

variable (k) in
/-- **Kind (K4a)** (Volume 9, Definition 9.74.1, part 5, of the handbook). Kind (K4), and `N₂` has no henselian presentation. -/
def IsKindFourA (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  IsKindFour k W x ∧ ¬ ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂'

variable (k) in
/-- **Kind (K4b)** (Volume 9, Definition 9.74.1, part 5, of the handbook). Kind (K4), and `N₂` has a henselian presentation, but none with M. -/
def IsKindFourB (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  IsKindFour k W x ∧ ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂'

/-- Kind (K4) is kind (K4a) or kind (K4b). -/
theorem isKindFour_iff {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} :
    IsKindFour k W x ↔ IsKindFourA k W x ∨ IsKindFourB k W x := by
  refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
  by_cases hP : ∃ t₁' t₂' : Ω, IsHenselianPresentation k W x t₁' t₂'
  · exact Or.inr ⟨h, hP⟩
  · exact Or.inl ⟨h, hP⟩

end Words

/-! ### The statements -/

section Statements

/-- **(TERM)`_{(O),τ=1}`** (Volume 9, Definition 9.74.1, part 2, of the handbook). The termination (TERM) holds at each field of (O) with `τ = 1`: for each such field, `N₂` has a henselian good pair. This is a definition of a proposition, not an axiom. This file uses it only as a hypothesis. The general statement (TERM) (`Singularity.T5Assembly.AlgebraicTypeTermination`) is false, so this file does not use it. -/
def AlgebraicTypeTerminationClassOTauOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → ∃ t₁' t₂' : Ω, IsHenselianGoodPair k W x t₁' t₂'

/-- **GAP`_m`** (Volume 9, Definition 9.74.1, part 4, of the handbook). M(`F`) holds for each pair `(F, x)` of (O)_G with this `m`. This is a definition of a proposition, not an axiom. -/
def PropertyMClassOG (p m : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ x : Fin m → F, IsClassOG k V W x → HasPropertyM k V

/-- **Question 9.74.6** (the descent on kind (K2), Volume 9 of the handbook). M(`F`) holds for each pair `(F, x)` of (O)_G of kind (K2). This is a definition of a proposition, not an axiom. It is a named statement, and this file uses it only as a hypothesis. -/
def PropertyMKindTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F), IsClassOG k V W x → IsKindTwo k W x → HasPropertyM k V

/-- The statement `AlgebraicTypeTerminationClassOTauOne` of this file is equivalent to `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`. The two statements give the same henselian good pair: this file writes it with `IsHenselianGoodPair`, and `T5ClassO` writes the membership, the henselization and the goodness one by one. -/
theorem algebraicTypeTerminationClassOTauOne_iff {p : ℕ} :
    AlgebraicTypeTerminationClassOTauOne.{u} p ↔
      T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
    obtain ⟨a, b, ⟨ha, hb, hH⟩, hG⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
    exact ⟨a, ha, b, hb, hH, hG⟩
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
    obtain ⟨a, ha, b, hb, hH, hG⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
    refine ⟨a, b, ?_⟩
    unfold IsHenselianGoodPair IsHenselianPresentation
    exact ⟨⟨ha, hb, hH⟩, hG⟩

end Statements

/-! ### Part A: a presentation gives data of T5-R without (C) -/

section PartA

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

omit [IsAlgClosed k] in
/-- **The number of monomials is positive.** Let the values of `x` be independent, and let `F` be immediate over `k(x)`. If `ringKrullDim V = 1`, then `m > 0`. For `m = 0` each nonzero element of `F` has the value 1, and `V = F` has Krull dimension 0. -/
theorem pos_of_isImmediateOver (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso
    have h1 : ∀ z : F, z ≠ 0 → V.valuation z = 1 := by
      intro z hz
      obtain ⟨c, hc, hzc⟩ := hF.1 z IntermediateField.mem_top
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, Valuation.zero_iff] at hzc
        exact hz hzc
      obtain ⟨n, hn⟩ := T5Bridge.IsValueIndependent.exists_valuation_eq hk hX hc hc0
      rw [hzc, hn]
      simp
    have hfield : IsField V := by
      refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
      have ha' : (a : F) ≠ 0 := fun h0 => ha (Subtype.ext h0)
      refine ⟨⟨(a : F)⁻¹, (V.valuation_le_one_iff _).1 (h1 _ (inv_ne_zero ha')).le⟩, ?_⟩
      apply Subtype.ext
      show (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha'
    have h0 := ringKrullDim_eq_zero_of_isField hfield
    rw [hV] at h0
    exact one_ne_zero h0
  · exact hm

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **The henselization of `K'`** (Volume 9, Lemma 9.74.3, part 1, of the handbook). For a henselian presentation `(t₁', t₂')`, `h(K₀(t₁', t₂')) = N₂`. -/
theorem henselization_fieldIn {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂') :
    henselization W.valuation (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') =
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange :=
  (hP.2.2.unique (isHenselizationIn_henselization W.valuation _)).symm

omit [IsAlgClosed k] in
/-- `Ω` is algebraic over `k[S, t₁', t₂']` for a henselian presentation `(t₁', t₂')`. -/
theorem isAlgebraic_algebraAdjoin_of_isHenselianPresentation {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') (z : Ω) :
    IsAlgebraic (Algebra.adjoin k (insert t₂' (insert t₁' (Set.range (algebraMap F Ω ∘ x))))) z := by
  have hFz : IsAlgebraic (IsScalarTower.toAlgHom k F Ω).fieldRange z :=
    (isAlgebraic_ringHom_iff_of_comp_eq
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F Ω)).toRingEquiv (RingHom.id Ω)
      Function.injective_id (RingHom.ext fun _ => rfl)).2
      (Algebra.IsAlgebraic.isAlgebraic (R := F) z)
  have h1 : IsAlgebraic (Algebra.adjoin k
      (((IsScalarTower.toAlgHom k F Ω).fieldRange : IntermediateField k Ω) : Set Ω)) z := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff, IntermediateField.adjoin_self]
    exact hFz
  refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun y hy => ?_) h1
  have hyK : y ∈ henselization W.valuation (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
    rw [henselization_fieldIn hP]
    exact T5SettingS.le_henselization W _ hy.1
  exact IntermediateField.isAlgebraic_adjoin_iff.1
    (T5ExchangeBase.isAlgebraic_of_mem_henselization W hyK)

omit [IsAlgClosed k] in
/-- `Ω` is algebraic over `K' = K₀(t₁', t₂')` for a henselian presentation `(t₁', t₂')`. -/
theorem isAlgebraic_fieldIn {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂') :
    Algebra.IsAlgebraic (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω :=
  IntermediateField.isAlgebraic_adjoin_iff_top.2
    ⟨isAlgebraic_algebraAdjoin_of_isHenselianPresentation hP⟩

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 1, the data of Target T5** (Volume 9 of the handbook). Let `(t₁', t₂')` be a henselian presentation. Then `(x, t₁', t₂')` are data of Target T5 for `K' = K₀(t₁', t₂')`. The field `N₂ = h(K')` is algebraic over `K'` and has transcendence degree `m + 2` over `k`, so `S, t₁', t₂'` are algebraically independent over `k`, and `K' ⊆ N₂` is immediate over `K₀` (Lemma 9.6.5, part 1). -/
theorem isImmediateSecondLevel_of_isHenselianPresentation (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂') :
    T5DimThree.IsImmediateSecondLevel k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  have htrΩ : Algebra.trdeg k Ω = (m + 2 : ℕ) := by
    rw [← trdeg_add_eq k F (A := Ω), trdeg_eq_zero (R := F) (A := Ω), add_zero]
    exact htr
  exact isImmediateSecondLevel_fieldIn
    (T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hX)
    (T5Exchange.isImmediateOver_henselization hW hV hF)
    (fun i => algebraMap_mem_henselization' (x i)) hP.1 hP.2.1
    (algebraicIndependent_of_isAlgebraic htrΩ
      (isAlgebraic_algebraAdjoin_of_isHenselianPresentation hP))

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The field `k` lies in `W ∩ K'`. -/
theorem mem_comap_fieldIn (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (t₁' t₂' : Ω) (a : k) :
    algebraMap k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') a ∈
      W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω) := by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k F Ω]
  have h := hk a
  rw [← hW] at h
  exact h

omit [IsAlgClosed Ω] [IsAlgClosed k] in
/-- The valuation `W ∩ K'` has rank one. -/
theorem ringKrullDim_comap_fieldIn (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (t₁' t₂' : Ω) :
    ringKrullDim (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) = 1 :=
  ringKrullDim_fieldIn (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy)
    (T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hX)
    (pos_of_isImmediateOver hk hV hX hF) t₁' t₂'

omit [IsAlgClosed k] in
/-- **A dense element gives (C)** (Volume 9, Lemma 9.60.1 and Section 9.66 of the handbook). Let `F` be immediate over `K₀`, let `t ∈ N₂`, let `F ⊆ h(K₀(t)(η))`, and let `η` be dense over `K₀(t)`. Then (C) holds at `t`. This is `Singularity.T5Exchange.isCompleteOverFirstLevelIn_of_dense_of_mem` without the data of T5-R. -/
theorem isCompleteOverFirstLevelIn_of_dense_of_mem' (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) {t η : Ω}
    (ht : t ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x))) ⊔
        adjoin k {η}))
    (hη : ¬ HasFiniteDistance W (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x)))) η) :
    T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  refine ⟨hX, ?_, fun a z hz => ?_, fun z hz => ?_⟩
  · exact T5SettingSMain.isImmediateOver_of_le_henselization W harch
      (T5Exchange.isImmediateOver_henselization hW hV hF)
      ((adjoin_insert_le_henselization ht).trans (T5SettingS.le_henselization W _))
  · have hnd := T5SettingS.not_hasFiniteDistance_of_mem_henselization harch
      (hle (show algebraMap F Ω a ∈ _ from AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) hη
    exact T1CompleteCase.mem_limits_iff.1 (T5ExchangeOfLevels.not_hasFiniteDistance_iff.1 hnd)
      (W.valuation z) ((Valuation.ne_zero_iff _).2 hz)
  · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ ht hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨a, hlt⟩

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 2** (Volume 9 of the handbook). Let `(t₁', t₂')` be a henselian presentation. If (C) holds for `K'` at `t`, then (C) holds for `F` at `t`. The fields `K'` and `ι F` are dense in `h(K') = N₂`. -/
theorem isCompleteOverFirstLevelIn_of_fieldIn (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') {t : Ω}
    (h : T4ClosureForm.IsCompleteOverFirstLevelIn k
      (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') t) :
    T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  obtain ⟨-, himm, happ, hdense⟩ := h
  refine ⟨hX, himm, fun a z hz => ?_, fun z hz => ?_⟩
  · have ha : algebraMap F Ω a ∈
        henselization W.valuation (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
      rw [henselization_fieldIn hP]
      exact algebraMap_mem_henselization' a
    obtain ⟨c', hc', hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ ha hz
    obtain ⟨c, hc, hlt'⟩ := happ ⟨c', hc'⟩ z hz
    refine ⟨c, hc, ?_⟩
    rw [← sub_add_sub_cancel (algebraMap F Ω a) c' c]
    exact Valuation.map_add_lt _ hlt hlt'
  · obtain ⟨a', hlt⟩ := hdense z hz
    have ha' : (a' : Ω) ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
      rw [← henselization_fieldIn hP]
      exact T5SettingS.le_henselization W _ a'.2
    obtain ⟨c, hc, hlt'⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ ha' hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    refine ⟨a, ?_⟩
    rw [← sub_add_sub_cancel t (a' : Ω) _]
    exact Valuation.map_add_lt _ hlt hlt'

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 1, `λ₁ < ∞`** (Volume 9 of the handbook). If `F` has no (C) and `(t₁', t₂')` is a henselian presentation, then the distance of `t₁'` from `K₀` is finite. If not, then (C) holds at `t₂'`. -/
theorem hasFiniteDistance_firstIn (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    HasFiniteDistance (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (adjoin k (Set.range (xIn k (algebraMap F Ω ∘ x) t₁' t₂')))
      (firstIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  have := isAlgebraic_fieldIn hP
  by_contra hnd
  have h := not_hasFiniteDistance_map (W := W) rfl hnd
  rw [T5Exchange.map_adjoin_range] at h
  exact hC ⟨t₂', isCompleteOverFirstLevelIn_of_dense_of_mem' hW hV hX hF hP.2.1
    (fieldRange_le_of_isHenselianPresentation' hP)
    (not_hasFiniteDistance_of_le (adjoin_le_adjoin_insert _ _) h)⟩

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 1, `λ₂ < ∞`** (Volume 9 of the handbook). If `F` has no (C) and `(t₁', t₂')` is a henselian presentation, then the distance of `t₂'` from `K₀(t₁')` is finite. If not, then (C) holds at `t₁'`. -/
theorem hasFiniteDistance_secondIn (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    HasFiniteDistance (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (adjoin k (insert (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (Set.range (xIn k (algebraMap F Ω ∘ x) t₁' t₂'))))
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  have := isAlgebraic_fieldIn hP
  by_contra hnd
  have h := not_hasFiniteDistance_map (W := W) rfl hnd
  change ¬ HasFiniteDistance W (baseIn k Ω (xIn k (algebraMap F Ω ∘ x) t₁' t₂')
    (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')) t₂' at h
  rw [T5TermSepHR.baseIn_fieldIn] at h
  exact hC ⟨t₁', isCompleteOverFirstLevelIn_of_dense_of_mem' hW hV hX hF hP.1
    (fieldRange_le_of_isHenselianPresentation hP) h⟩

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 1** (Volume 9 of the handbook). If `F` has no (C) and `(t₁', t₂')` is a henselian presentation, then `(x, t₁', t₂')` are data of T5-R for `K'`. -/
theorem isRationalSecondLevel_fieldIn (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsRationalSecondLevel k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') :=
  (isImmediateSecondLevel_of_isHenselianPresentation hW hV hX hF htr hP).isRationalSecondLevel
    (hasFiniteDistance_secondIn hW hV hX hF hC hP)

/-- **Lemma 9.74.3, part 1, `τ(K') = 1`** (Volume 9 of the handbook). Let `F ⊆ cl(K₀(c))`, and let `(t₁', t₂')` be a henselian presentation. Then `K' ⊆ cl(t₁')` or `K' ⊆ cl(t₂')`. Theorem 9.8.4 gives `t₁' ∈ cl(t₂')` or `t₂' ∈ cl(t₁')`, and (R4) gives the claim. -/
theorem hasTauOne_fieldIn (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hc : ∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))))
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂') :
    HasTauOne k W (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  obtain ⟨c, hc⟩ := hc
  rw [HasTauOne, T5TermSepHR.baseIn_fieldIn, baseIn_secondIn]
  rcases hTA hp k F Ω V W hW hk hV m x t₁' t₂' c (memClosure_of_isInClosure hW hV hc hP.1)
    (memClosure_of_isInClosure hW hV hc hP.2.1) with h | h
  · exact Or.inr (isInClosure_fieldIn_second h)
  · exact Or.inl (isInClosure_fieldIn_first h)

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **A henselian good pair of `K'` is a henselian good pair of `F`.** The two fields have the same henselization `N₂`. -/
theorem isHenselianGoodPair_xIn_iff {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂')
    {s₁ s₂ : Ω} :
    IsHenselianGoodPair k W (xIn k (algebraMap F Ω ∘ x) t₁' t₂') s₁ s₂ ↔
      IsHenselianGoodPair k W x s₁ s₂ := by
  unfold IsHenselianGoodPair IsHenselianPresentation
  rw [fieldRange_toAlgHom, henselization_fieldIn hP]
  rfl

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 3, cell 2** (Volume 9 of the handbook). Let `F` have no (C), let `(t₁', t₂')` be a henselian presentation, and let the approximation type of `t₂'` over `K₀(t₁')` not be algebraic. Then the type is transcendental, and `(t₁', t₂')` is a henselian good pair. -/
theorem isHenselianGoodPair_of_not_isAlgebraicApproximationType
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂')
    (h : ¬ IsAlgebraicApproximationType
      (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (adjoin k (insert (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (Set.range (xIn k (algebraMap F Ω ∘ x) t₁' t₂'))))
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂')) :
    IsHenselianGoodPair k W x t₁' t₂' := by
  have := isAlgebraic_fieldIn hP
  have hd := isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂'
  have htt := hasTranscendentalApproximationType_of_not_isAlgebraic rfl hk' hV' hd
    (fun hA => h ((isAlgebraicApproximationType_henselization_iff rfl hk' hV' hd).1 hA))
  rw [T5TermSepHR.baseIn_fieldIn] at htt
  exact ⟨hP, Or.inr htt⟩

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **The conclusion of (TERM) at `K'`** gives a henselian good pair of `N₂`. -/
theorem exists_isHenselianGoodPair_of_fieldIn {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂')
    (h : ∃ a ∈ henselization W.valuation
        (IsScalarTower.toAlgHom k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω).fieldRange,
      ∃ b ∈ henselization W.valuation
        (IsScalarTower.toAlgHom k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω).fieldRange,
        IsHenselizationIn W.valuation
          (adjoin k (insert b (insert a (Set.range (algebraMap
            (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω ∘ xIn k (algebraMap F Ω ∘ x) t₁' t₂')))))
          (henselization W.valuation
            (IsScalarTower.toAlgHom k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω).fieldRange) ∧
        IsGoodOver W (henselization W.valuation (adjoin k (insert a (Set.range (algebraMap
          (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω ∘ xIn k (algebraMap F Ω ∘ x) t₁' t₂'))))) b) :
    ∃ a b : Ω, IsHenselianGoodPair k W x a b := by
  obtain ⟨a, ha, b, hb, hh, hg⟩ := h
  exact ⟨a, b, (isHenselianGoodPair_xIn_iff hP).1 ⟨⟨ha, hb, hh⟩, hg⟩⟩

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 3, cell 3** (Volume 9 of the handbook). Let `(t₁', t₂')` be a henselian presentation, and let a good pair `(u, v)` generate `K'`. Then `(u, v)` is a henselian good pair of `N₂`. -/
theorem exists_isHenselianGoodPair_of_isGeneratingGoodPair (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') {u v : fieldIn k (algebraMap F Ω ∘ x) t₁' t₂'}
    (h : IsGeneratingGoodPair k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') u v) :
    ∃ a b : Ω, IsHenselianGoodPair k W x a b := by
  have := isAlgebraic_fieldIn hP
  exact exists_isHenselianGoodPair_of_fieldIn hP (exists_termination_of_isGeneratingGoodPair rfl
    (ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂') h)

/-- **Lemma 9.74.3, part 4** (Volume 9 of the handbook, with (TERM) only on the fields of (O) with `τ = 1`). Assume (TERM)`_{(O),τ=1}` and Theorem 9.8.4. Let `F` have no (C), let `F ⊆ cl(K₀(c))`, and let `(t₁', t₂')` be a henselian presentation. Then `N₂` has a henselian good pair, or `K'` has a datum of Theorem 9.4.6. If the type of `t₂'` over `K₀(t₁')` is not algebraic, then `K'` lies in cell 2. If a good pair generates `K'`, then `K'` lies in cell 3. In the other case, `K'` is a field of (O) with `τ(K') = 1` or `K'` has a datum, and (TERM) at `K'` applies in the first case. -/
theorem exists_isHenselianGoodPair_of_termination
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hc : ∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    (∃ a b : Ω, IsHenselianGoodPair k W x a b) ∨
      IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W := by
  have := isAlgebraic_fieldIn hP
  have hd := isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂'
  by_cases hD' : IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W
  · exact Or.inr hD'
  refine Or.inl ?_
  by_cases hA : IsAlgebraicApproximationType
      (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (adjoin k (insert (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (Set.range (xIn k (algebraMap F Ω ∘ x) t₁' t₂'))))
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂')
  · by_cases hg : ∃ u v : fieldIn k (algebraMap F Ω ∘ x) t₁' t₂', IsGeneratingGoodPair k
        (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') u v
    · obtain ⟨u, v, huv⟩ := hg
      exact exists_isHenselianGoodPair_of_isGeneratingGoodPair hW hk hV hX hF hP huv
    · obtain ⟨a, b, hab⟩ := hT hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω
        (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W rfl hk' hV' m
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂')
        ⟨hd, hasFiniteDistance_firstIn hW hV hX hF hC hP, hA, fun u v h => hg ⟨u, v, h⟩,
          fun ⟨t, ht⟩ => hC ⟨t, isCompleteOverFirstLevelIn_of_fieldIn hW hV hX hP ht⟩, hD'⟩
        (hasTauOne_fieldIn hTA hp hW hk hV hc hP)
      exact ⟨a, b, (isHenselianGoodPair_xIn_iff hP).1 hab⟩
  · exact ⟨t₁', t₂', isHenselianGoodPair_of_not_isAlgebraicApproximationType hW hk hV hX hF htr hC
      hP hA⟩

/-! ### Proposition 9.74.4: a henselian good pair gives a presentation with M -/

omit [IsAlgClosed k] in
/-- **Proposition 9.74.4, part 1, the type** (Volume 9 of the handbook). Let `F` have no (C), and let `(u, v)` be a henselian good pair. Then `v` has a finite distance from `K₀(u)` and the transcendental type over `K₀(u)`. If `v` were dense over `K₀(u)`, then (C) would hold at `u`. -/
theorem hasFiniteDistance_and_hasTranscendentalApproximationType
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) :
    HasFiniteDistance W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) v ∧
      HasTranscendentalApproximationType W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x))))
        v := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  have hfd : HasFiniteDistance W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) v := by
    by_contra hnd
    exact hC ⟨u, isCompleteOverFirstLevelIn_of_dense_of_mem' hW hV hX hF hP.1.1
      (fieldRange_le_of_isHenselianPresentation hP.1) hnd⟩
  refine ⟨hfd, ?_⟩
  rcases hP.2 with hnf | htt
  · exact absurd hfd (not_hasFiniteDistance_of_henselization hdim hnf)
  · exact (hasTranscendentalApproximationType_henselization_iff hdim _ _).2 htt

omit [IsAlgClosed k] in
/-- **Proposition 9.74.4, part 1, `dist(v, K₀(u)^ac) < ∞`** (Volume 9 of the handbook). Let `F` have no (C), and let `(u, v)` be a henselian good pair. Then the distance of `v` from `K₀(u)^ac` is finite, so `v ∉ cl(u)`. This is the fact (A) of Section 9.66. -/
theorem hasFiniteAlgebraicDistance_of_isHenselianGoodPair (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) :
    HasFiniteAlgebraicDistance W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) v := by
  obtain ⟨hfd, htt⟩ := hasFiniteDistance_and_hasTranscendentalApproximationType hW hV hX hF hC hP
  exact (T5SettingS.transcendental_and_hasFiniteAlgebraicDistance
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy) hfd htt).2

/-- **Proposition 9.74.4, part 1, M** (Volume 9 of the handbook). Let `F` have no (C), and let `(u, v)` be a henselian good pair. Then M(`K₀(u, v)`) holds. The field `K₀(u, v)` is a field of the data of T5-R, and `v` has the transcendental type over `K₀(u)`, so Part T5-R in the case of transcendental type (`Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds`) applies. -/
theorem hasPresentationM_of_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) : HasPresentationM k W x u v := by
  obtain ⟨-, htt⟩ := hasFiniteDistance_and_hasTranscendentalApproximationType hW hV hX hF hC hP
  have hd := isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP.1
  have hE : HasTranscendentalApproximationType W
      ((adjoin k (insert (firstIn k (algebraMap F Ω ∘ x) u v)
        (Set.range (xIn k (algebraMap F Ω ∘ x) u v)))).map
          (fieldIn k (algebraMap F Ω ∘ x) u v).val)
      ((fieldIn k (algebraMap F Ω ∘ x) u v).val (secondIn k (algebraMap F Ω ∘ x) u v)) := by
    rw [map_adjoin_insert_xIn]
    exact htt
  exact T5Transcendental.propertyMSecondLevelTranscendental_holds p hp k
    (fieldIn k (algebraMap F Ω ∘ x) u v)
    (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) u v) Ω)) (mem_comap_fieldIn hW hk u v)
    (ringKrullDim_comap_fieldIn hW hk hV hX hF u v) m _ _ _ hd
    (T5ExchangeBase.hasTranscendentalApproximationType_of_map
      (f := (fieldIn k (algebraMap F Ω ∘ x) u v).val) rfl hE).2

omit [IsAlgClosed k] in
/-- **Proposition 9.74.4, part 1, not bi-closed** (Volume 9 of the handbook). Let `F` have no (C). Then no henselian good pair is bi-closed. -/
theorem not_isBiClosedPresentation_of_isHenselianGoodPair' (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) : ¬ IsBiClosedPresentation k W x u v :=
  fun h => h.2 (hasFiniteAlgebraicDistance_of_isHenselianGoodPair hW hV hX hF hC hP)

/-- **Proposition 9.74.4, part 1, `u ∈ cl(v)`** (Volume 9 of the handbook). Assume Theorem 9.8.4. Let `F` have no (C), let `F ⊆ cl(K₀(c))`, and let `(u, v)` be a henselian good pair. Then `u ∈ cl(v)`. Theorem 9.8.4 gives `u ∈ cl(v)` or `v ∈ cl(u)`, and `v ∉ cl(u)`. -/
theorem memClosure_of_isHenselianGoodPair' (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hc : ∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range (algebraMap F Ω ∘ x)))))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) :
    MemClosure W (adjoin k (insert v (Set.range (algebraMap F Ω ∘ x)))) u := by
  obtain ⟨c, hc⟩ := hc
  exact (hTA hp k F Ω V W hW hk hV m x u v c (memClosure_of_isInClosure hW hV hc hP.1.1)
    (memClosure_of_isInClosure hW hV hc hP.1.2.1)).resolve_right
      fun h => h (hasFiniteAlgebraicDistance_of_isHenselianGoodPair hW hV hX hF hC hP)

/-- **Proposition 9.74.4, part 2, `u ∉ F`** (Volume 9 of the handbook). Let `F` have no (C) and no datum of Theorem 9.4.6, and let `(u, v)` be a henselian good pair. Then `u ∉ ι F`. If `u = ι w`, then `(k(x, w), v)` is a datum of Theorem 9.4.6 for `F`. -/
theorem ne_algebraMap_of_isHenselianGoodPair' (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t)
    (hD : ¬ IsDescentDatum k F W) {u v : Ω} (hP : IsHenselianGoodPair k W x u v) (w : F) :
    algebraMap F Ω w ≠ u := by
  rintro rfl
  refine hD ⟨adjoin k (insert w (Set.range x)), v, hP.1.2.1, ?_, ?_, ?_⟩
  · rw [T4ClosureForm.map_adjoin_insert, ← T5Exchange.adjoin_insert_eq_sup]
    exact (T5SettingS.le_henselization W _).trans (henselization_fieldIn hP.1).ge
  · rw [T4ClosureForm.map_adjoin_insert]
    exact hasFiniteAlgebraicDistance_of_isHenselianGoodPair hW hV hX hF hC hP
  · rw [T4ClosureForm.map_adjoin_insert, ← T5Exchange.adjoin_insert_eq_sup]
    exact hasPresentationM_of_isHenselianGoodPair hp hW hk hV hX hF htr hC hP

/-- **Proposition 9.74.4, part 3** (Volume 9 of the handbook). Let `F` have no (C), and let `N₂` have a henselian good pair. Then `(F, x)` has kind (K1) or kind (K2). By part 1, the pair is a henselian presentation with M that is not bi-closed. -/
theorem isKindOne_or_isKindTwo_of_isHenselianGoodPair (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {u v : Ω}
    (hP : IsHenselianGoodPair k W x u v) : IsKindOne k W x ∨ IsKindTwo k W x := by
  by_cases h1 : IsKindOne k W x
  · exact Or.inl h1
  · exact Or.inr ⟨h1, u, v, hP.1, hasPresentationM_of_isHenselianGoodPair hp hW hk hV hX hF htr hC hP,
      not_isBiClosedPresentation_of_isHenselianGoodPair' hW hV hX hF hC hP⟩

omit [IsAlgClosed k] in
/-- **Cell 4** (Volume 9, Lemma 9.74.3, part 3, of the handbook). Let `F` have no (C) and no henselian good pair, and let `(t₁', t₂')` be a henselian presentation. Then `K'` lies in cell 4: `t₂'` has the algebraic type over `K₀(t₁')`, no good pair generates `K'`, and (TERM) fails at `K'`. -/
theorem isCellFour_fieldIn (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hX : IsValueIndependent V x)
    (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) (htr : Algebra.trdeg k F = (m + 2 : ℕ))
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t)
    (hno : ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsAlgebraicApproximationType (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
        (adjoin k (insert (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
          (Set.range (xIn k (algebraMap F Ω ∘ x) t₁' t₂'))))
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') ∧
      (∀ u v : fieldIn k (algebraMap F Ω ∘ x) t₁' t₂', ¬ IsGeneratingGoodPair k
        (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') u v) ∧
      ¬ ∃ a b : Ω, IsHenselianGoodPair k W (xIn k (algebraMap F Ω ∘ x) t₁' t₂') a b := by
  refine ⟨?_, fun u v h => hno (exists_isHenselianGoodPair_of_isGeneratingGoodPair hW hk hV hX hF
    hP h), fun ⟨a, b, h⟩ => hno ⟨a, b, (isHenselianGoodPair_xIn_iff hP).1 h⟩⟩
  by_contra hA
  exact hno ⟨t₁', t₂', isHenselianGoodPair_of_not_isAlgebraicApproximationType hW hk hV hX hF htr
    hC hP hA⟩

omit [IsAlgClosed k] in
/-- **Lemma 9.74.3, part 1, Setting G** (Volume 9 of the handbook). Let `(F, x)` be a pair of (O)_G, let `(t₁', t₂')` be a henselian presentation, and let `K'` have no datum of Theorem 9.4.6. Then `(K', x)` is a pair of (O)_G. -/
theorem isClassOG_fieldIn (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x)
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂')
    (hD' : ¬ IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W) :
    IsClassOG k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  obtain ⟨-, hX, hF, htr, ⟨c, hc⟩, hc0, hC, -⟩ := hG
  have := isAlgebraic_fieldIn hP
  have hd := isImmediateSecondLevel_of_isHenselianPresentation hW hV hX hF htr hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂'
  refine ⟨T5DimThree.isFunctionField hd, hd.1,
    T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1, T5DimThree.trdeg_eq hk' hd,
    ⟨c, fun a => memClosure_of_isInClosure hW hV hc ?_⟩, fun h => hc0 fun a => ?_,
    fun ⟨t, ht⟩ => hC ⟨t, isCompleteOverFirstLevelIn_of_fieldIn hW hV hX hP ht⟩, hD'⟩
  · rw [← henselization_fieldIn hP]
    exact T5SettingS.le_henselization W _ a.2
  · refine memClosure_of_isInClosure (F := fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') rfl hV' h ?_
    rw [fieldRange_toAlgHom, henselization_fieldIn hP]
    exact algebraMap_mem_henselization' a

/-! ### Theorem 9.74.8: kind (K3) -/

/-- **Theorem 9.74.8, part 1** (Volume 9 of the handbook). On a pair of (O)_G of kind (K3), `N₂` has no henselian good pair. A henselian good pair would give kind (K1) or kind (K2) (Proposition 9.74.4, part 3). -/
theorem not_exists_isHenselianGoodPair_of_isKindThree (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h3 : IsKindThree k W x) :
    ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v := by
  obtain ⟨-, hX, hF, htr, -, -, hC, -⟩ := hG
  rintro ⟨u, v, hP⟩
  rcases isKindOne_or_isKindTwo_of_isHenselianGoodPair hp hW hk hV hX hF htr hC hP with h | h
  · exact h3.1 h
  · exact h3.2.1 h

/-- **Theorem 9.74.8, part 1, cell 4** (Volume 9 of the handbook). On a pair of (O)_G of kind (K3), the field `K'` of each henselian presentation lies in cell 4, and (TERM) fails at `K'`. -/
theorem isCellFour_fieldIn_of_isKindThree (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h3 : IsKindThree k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsAlgebraicApproximationType (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
        (adjoin k (insert (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
          (Set.range (xIn k (algebraMap F Ω ∘ x) t₁' t₂'))))
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') ∧
      (∀ u v : fieldIn k (algebraMap F Ω ∘ x) t₁' t₂', ¬ IsGeneratingGoodPair k
        (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') u v) ∧
      ¬ ∃ a b : Ω, IsHenselianGoodPair k W (xIn k (algebraMap F Ω ∘ x) t₁' t₂') a b :=
  isCellFour_fieldIn hW hk hV hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.2.2.1
    (not_exists_isHenselianGoodPair_of_isKindThree hp hW hk hV hG h3) hP

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **Theorem 9.74.8, part 2, the presentation** (Volume 9 of the handbook). On kind (K3), each henselian presentation with M is bi-closed. If not, the pair would have kind (K2). -/
theorem isBiClosedPresentation_of_isKindThree (h3 : IsKindThree k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') (hM : HasPresentationM k W x t₁' t₂') :
    IsBiClosedPresentation k W x t₁' t₂' := by
  by_contra hb
  exact h3.2.1 ⟨h3.1, t₁', t₂', hP, hM, hb⟩

omit [IsAlgClosed k] [Algebra k F] [Algebra.IsAlgebraic F Ω] [IsScalarTower k F Ω] in
/-- **Theorem 9.74.8, part 2, the data** (Volume 9 of the handbook). If `(t₁', t₂')` is bi-closed, then `K' ⊆ cl(t₁') ∩ cl(t₂')`, so the data `(x, t₁', t₂')` of `K'` are bi-closed. -/
theorem isBiClosed_fieldIn {t₁' t₂' : Ω} (hb : IsBiClosedPresentation k W x t₁' t₂') :
    IsBiClosed k W (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  rw [IsBiClosed, T5TermSepHR.baseIn_fieldIn, baseIn_secondIn]
  exact ⟨isInClosure_fieldIn_first hb.2, isInClosure_fieldIn_second hb.1⟩

/-- **Theorem 9.74.8, part 3** (Volume 9 of the handbook, without the transversality of case (b)). Let `(F, x)` be a pair of (O)_G of kind (K3), and let `(t₁', t₂')` be a henselian presentation with M. Then `K'` lies in (O1-bi) and M(`K'`) holds, or `K'` has a datum of Theorem 9.4.6. The two cases exclude each other by the definition of (O). -/
theorem isClassOOneBi_or_isDescentDatum_of_isKindThree (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h3 : IsKindThree k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') (hM : HasPresentationM k W x t₁' t₂') :
    (IsClassOOneBi k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') ∧
      HasPropertyM k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))) ∨
      IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W := by
  by_cases hD' : IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W
  · exact Or.inr hD'
  obtain ⟨hA, hno, -⟩ := isCellFour_fieldIn_of_isKindThree hp hW hk hV hG h3 hP
  obtain ⟨-, hX, hF, htr, -, -, hC, -⟩ := hG
  exact Or.inl ⟨⟨⟨isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP,
    hasFiniteDistance_firstIn hW hV hX hF hC hP, hA, hno,
    fun ⟨t, ht⟩ => hC ⟨t, isCompleteOverFirstLevelIn_of_fieldIn hW hV hX hP ht⟩, hD'⟩,
    isBiClosed_fieldIn (isBiClosedPresentation_of_isKindThree h3 hP hM)⟩, hM⟩

/-- **Theorem 9.74.8, part 4, the first item, in the restricted form** (Volume 9 of the handbook). Assume (TERM)`_{(O),τ=1}` and Theorem 9.8.4. On a pair of (O)_G of kind (K3), the field `K'` of each henselian presentation has a datum of Theorem 9.4.6. Lemma 9.74.3, part 4, gives a henselian good pair or a datum of `K'`, and part 1 excludes a henselian good pair. The handbook takes (TERM)`_{τ=1}` on all data of T5-R with `τ = 1` and gets that kind (K3) is empty. This file does not use that hypothesis. -/
theorem isDescentDatum_fieldIn_of_isKindThree (hT : AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h3 : IsKindThree k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W :=
  (exists_isHenselianGoodPair_of_termination hT hTA hp hW hk hV hG.2.1 hG.2.2.1 hG.2.2.2.1
    hG.2.2.2.2.1 hG.2.2.2.2.2.2.1 hP).resolve_left
      (not_exists_isHenselianGoodPair_of_isKindThree hp hW hk hV hG h3)

/-- **Theorem 9.74.8, part 4, the second item** (Volume 9 of the handbook). Assume (TERM)`_{(O),τ=1}`. On a pair of (O)_G of kind (K3), case (a) of part 3 does not occur: the field `K'` of each henselian presentation with M has a datum of Theorem 9.4.6. In case (a), `K'` is a field of (O) with bi-closed data, so `τ(K') = 1`, and (TERM) at `K'` gives a henselian good pair of `N₂`. -/
theorem isDescentDatum_of_isKindThree_of_termination
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h3 : IsKindThree k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') (hM : HasPresentationM k W x t₁' t₂') :
    IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W := by
  rcases isClassOOneBi_or_isDescentDatum_of_isKindThree hp hW hk hV hG h3 hP hM with
    ⟨hO, -⟩ | hD'
  · exfalso
    have := isAlgebraic_fieldIn hP
    obtain ⟨a, b, hab⟩ := hT hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω
      (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W rfl
      (mem_comap_fieldIn hW hk t₁' t₂')
      (ringKrullDim_comap_fieldIn hW hk hV hG.2.1 hG.2.2.1 t₁' t₂') m _ _ _ hO.1 hO.2.hasTauOne
    exact not_exists_isHenselianGoodPair_of_isKindThree hp hW hk hV hG h3
      ⟨a, b, (isHenselianGoodPair_xIn_iff hP).1 hab⟩
  · exact hD'

/-! ### Theorem 9.74.10: kind (K4) -/

/-- **Theorem 9.74.10, part 3** (Volume 9 of the handbook). Let `(F, x)` be a pair of (O)_G of kind (K4), and let `(t₁', t₂')` be a henselian presentation. Then `K'` lies in (O), and M(`K'`) fails. `N₂` has no henselian good pair, since it would give a presentation with M (Proposition 9.74.4, part 1). So `K'` lies in cell 4, (C) fails for it, and a datum of Theorem 9.4.6 would give M(`K'`). -/
theorem isClassO_fieldIn_of_isKindFour (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) (h4 : IsKindFour k W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsClassO k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') ∧
      ¬ HasPropertyM k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) := by
  obtain ⟨-, hX, hF, htr, -, -, hC, -⟩ := hG
  have := isAlgebraic_fieldIn hP
  have hnM : ¬ HasPropertyM k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) :=
    fun hM => h4.2 ⟨t₁', t₂', hP, hM⟩
  have hno : ¬ ∃ u v : Ω, IsHenselianGoodPair k W x u v := fun ⟨u, v, huv⟩ =>
    h4.2 ⟨u, v, huv.1, hasPresentationM_of_isHenselianGoodPair hp hW hk hV hX hF htr hC huv⟩
  obtain ⟨hA, hno', -⟩ := isCellFour_fieldIn hW hk hV hX hF htr hC hno hP
  have hd := isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP
  refine ⟨⟨hd, hasFiniteDistance_firstIn hW hV hX hF hC hP, hA, hno',
    fun ⟨t, ht⟩ => hC ⟨t, isCompleteOverFirstLevelIn_of_fieldIn hW hV hX hP ht⟩,
    fun hD' => hnM (hasPropertyM_of_closure_or_isDescentDatum hp rfl
      (mem_comap_fieldIn hW hk t₁' t₂') (ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂') hd
      (Or.inr hD'))⟩, hnM⟩

/-- **Theorem 9.74.10, part 3, GAP`_m`** (Volume 9 of the handbook). GAP`_m` excludes kind (K4b). By part 3, `(K', x)` is a pair of (O)_G on which M fails. -/
theorem not_isKindFourB_of_propertyMClassOG (h : PropertyMClassOG.{u} p m) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) : ¬ IsKindFourB k W x := by
  rintro ⟨h4, t₁', t₂', hP⟩
  obtain ⟨hO, hnM⟩ := isClassO_fieldIn_of_isKindFour hp hW hk hV hG h4 hP
  have := isAlgebraic_fieldIn hP
  exact hnM (h hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω _ W rfl
    (mem_comap_fieldIn hW hk t₁' t₂') (ringKrullDim_comap_fieldIn hW hk hV hG.2.1 hG.2.2.1 t₁' t₂')
    _ (isClassOG_fieldIn hW hk hV hG hP hO.2.2.2.2.2))

/-- **Theorem 9.74.10, part 3, M on (O) with `τ = 1`** (Volume 9 of the handbook). Assume Theorem 9.8.4. If M holds on the fields of (O) with `τ = 1`, then no pair of (O)_G has kind (K4b). By part 3, `K'` is a field of (O) with `τ(K') = 1` on which M fails. -/
theorem not_isKindFourB_of_propertyMClassOTauOne (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (h : PropertyMClassOTauOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) : ¬ IsKindFourB k W x := by
  rintro ⟨h4, t₁', t₂', hP⟩
  obtain ⟨hO, hnM⟩ := isClassO_fieldIn_of_isKindFour hp hW hk hV hG h4 hP
  have := isAlgebraic_fieldIn hP
  exact hnM (h hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω _ W rfl
    (mem_comap_fieldIn hW hk t₁' t₂') (ringKrullDim_comap_fieldIn hW hk hV hG.2.1 hG.2.2.1 t₁' t₂')
    m _ _ _ hO (hasTauOne_fieldIn hTA hp hW hk hV hG.2.2.2.2.1 hP))

/-- **Theorem 9.74.10, parts 3 and 5, (N1) and (N2)** (Volume 9 of the handbook). Assume Theorem 9.8.4. Under (N1) and (N2), no pair of (O)_G has kind (K4b). -/
theorem not_isKindFourB_of_classONOne_of_classONTwo (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (h1 : ClassONOne.{u} p) (h2 : ClassONTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) : ¬ IsKindFourB k W x :=
  not_isKindFourB_of_propertyMClassOTauOne hTA (propertyMClassOTauOne_iff.2 ⟨h1, h2⟩) hp hW hk hV
    hG

/-- **Theorem 9.74.10, part 4** (Volume 9 of the handbook). Assume (TERM)`_{(O),τ=1}` and Theorem 9.8.4. Then no pair of (O)_G has kind (K4b). By part 3, `K'` is a field of (O) with `τ(K') = 1`, and (TERM) at `K'` gives a henselian good pair of `N₂`, so a presentation with M. -/
theorem not_isKindFourB_of_termination (hT : AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) : ¬ IsKindFourB k W x := by
  rintro ⟨h4, t₁', t₂', hP⟩
  obtain ⟨hO, -⟩ := isClassO_fieldIn_of_isKindFour hp hW hk hV hG h4 hP
  have := isAlgebraic_fieldIn hP
  obtain ⟨a, b, hab⟩ := hT hp k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω _ W rfl
    (mem_comap_fieldIn hW hk t₁' t₂') (ringKrullDim_comap_fieldIn hW hk hV hG.2.1 hG.2.2.1 t₁' t₂')
    m _ _ _ hO (hasTauOne_fieldIn hTA hp hW hk hV hG.2.2.2.2.1 hP)
  have hP' := (isHenselianGoodPair_xIn_iff hP).1 hab
  obtain ⟨-, hX, hF, htr, -, -, hC, -⟩ := hG
  exact h4.2 ⟨a, b, hP'.1, hasPresentationM_of_isHenselianGoodPair hp hW hk hV hX hF htr hC hP'⟩

/-- **Theorem 9.74.10, part 5, the third item, in the restricted form** (Volume 9 of the handbook). Assume (TERM)`_{(O),τ=1}` and Theorem 9.8.4. Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a henselian presentation such that `K'` has no datum of Theorem 9.4.6. Then `(F, x)` has kind (K1) or kind (K2). The handbook takes (TERM)`_{τ=1}` on all data of T5-R with `τ = 1` and does not need the condition on `K'`. -/
theorem isKindOne_or_isKindTwo_of_termination (hT : AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂')
    (hD' : ¬ IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W) :
    IsKindOne k W x ∨ IsKindTwo k W x := by
  obtain ⟨-, hX, hF, htr, hc, -, hC, -⟩ := hG
  obtain ⟨u, v, huv⟩ :=
    (exists_isHenselianGoodPair_of_termination hT hTA hp hW hk hV hX hF htr hc hC hP).resolve_right
      hD'
  exact isKindOne_or_isKindTwo_of_isHenselianGoodPair hp hW hk hV hX hF htr hC huv

/-! ### Corollary 9.74.11 -/

/-- **A field of (O) with `τ = 1` is a pair of (O)_G** (Volume 9, Proposition 9.66.7, part 1, of the handbook). The distance `λ₁` is finite, so `t₁ ∉ cl(K₀)` (Proposition 9.8.6), and `F ⊄ cl(K₀)`. -/
theorem isClassOG_of_isClassO (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {t₁ t₂ : F}
    (hO : IsClassO k V W x t₁ t₂) (hτ : HasTauOne k W x t₁ t₂) : IsClassOG k V W x := by
  have hd := hO.1
  have hF := T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  refine ⟨T5Bridge.isFunctionField hd, hd.1, hF, T5Bridge.trdeg_eq hk hd, ?_, fun h => ?_,
    hO.2.2.2.2.1, hO.2.2.2.2.2⟩
  · rcases hτ with h | h
    · rw [T5SettingS.baseIn_eq] at h
      exact ⟨_, h⟩
    · rw [T5SettingS.baseIn_eq] at h
      exact ⟨_, h⟩
  · have hfd := T5Exchange.hasFiniteDistance_map hW hO.2.1
    rw [T5Exchange.map_adjoin_range] at hfd
    exact h t₁ (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1 hF
      (algebraMap_mem_henselization' t₁) hfd)

end PartA

section Corollary

variable {p : ℕ}

/-- **Corollary 9.74.11, part 2, M on (O) with `τ = 1`** (Volume 9 of the handbook). If GAP`_m` holds for each `m`, then M holds on the fields of (O) with `τ = 1`. -/
theorem propertyMClassOTauOne_of_propertyMClassOG (h : ∀ m, PropertyMClassOG.{u} p m) :
    PropertyMClassOTauOne.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x _ _ hO hτ =>
    h m hp k F Ω V W hW hk hV x (isClassOG_of_isClassO hp hW hk hV hO hτ)

/-- **Corollary 9.74.11, part 2** (Volume 9 of the handbook). If GAP`_m` holds for each `m`, then (N1) and (N2) hold (Proposition 9.66.7, part 3). -/
theorem classONOne_and_classONTwo_of_propertyMClassOG (h : ∀ m, PropertyMClassOG.{u} p m) :
    ClassONOne.{u} p ∧ ClassONTwo.{u} p :=
  propertyMClassOTauOne_iff.1 (propertyMClassOTauOne_of_propertyMClassOG h)

/-- **Corollary 9.74.11, part 4, kinds (K1) and (K2), in the restricted form** (Volume 9 of the handbook). Assume (TERM)`_{(O),τ=1}`, Theorem 9.8.4 and Question 9.74.6 (`PropertyMKindTwo`, used as a hypothesis). Let `(F, x)` be a pair of (O)_G that is not of kind (K1), and let `(t₁', t₂')` be a henselian presentation such that `K'` has no datum of Theorem 9.4.6. Then M(`F`) holds. -/
theorem hasPropertyM_of_termination_of_propertyMKindTwo
    (hT : AlgebraicTypeTerminationClassOTauOne.{u} p) (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hK2 : PropertyMKindTwo.{u} p) (hp : p.Prime) {k F Ω : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x)
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂')
    (hD' : ¬ IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W)
    (h1 : ¬ IsKindOne k W x) : HasPropertyM k V :=
  hK2 hp k F Ω V W hW hk hV m x hG
    ((isKindOne_or_isKindTwo_of_termination hT hTA hp hW hk hV hG hP hD').resolve_left h1)

end Corollary

end T5KindsTwoToFour

end Singularity
