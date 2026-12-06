/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KindsTwoToFour

/-!
# The invariant `τ` along algebraic extensions (Target T5, Lemma 9.60.1)

This file is a step to Target T5 of the milestone S13 (issue #678). It proves Lemma 9.60.1 of the handbook (Volume 9): the invariant `τ` does not change along algebraic extensions. It applies the lemma to the field `K' = K₀(t₁', t₂')` of a henselian presentation, and it proves the remaining claims of Theorem 9.66.6, part 1: for `a, b ∈ F` with `F ⊆ h(K₀(a, b))`, the field `K₀(a, b)` lies in (O), with `τ = 1`.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

As in `Singularity.T5ExchangeTauOne` and `Singularity.T5KindsTwoToFour`, the closures `cl(B)` are taken in an algebraically closed field `Ω`, not in a complete big field. The closure `cl(B)` is algebraically closed in `Ω` (`Singularity.T5ClosureAbsorption.memClosure_of_isAlgebraic`, Lemma 9.8.2, part 1). This is the only input of Lemma 9.60.1.

## The words

* **`τ_X(F) = 1`** (`IsTauOneIn`, Definition 9.8.1). `F ⊆ cl(K₀(c))` for some `c ∈ Ω`, and `F ⊄ cl(K₀)`, with `K₀ = k(X)` for a tuple `X` of `Ω`. This is the form of the definition. The word `Singularity.T5ClassO.HasTauOne` is the form of Lemma 9.8.5 (`F ⊆ cl(t₁)` or `F ⊆ cl(t₂)`), and the two forms are equivalent by Theorem 9.8.4 [Te] (`Singularity.T5HenselDescent.TwoAgainstOne`).
* **(N1) in the form of Definition 9.8.1** (`ClassONOneCl`). The data of each field of (O) with `τ(F) = 1` are bi-closed. This is the statement (N1) of Section 9.46 of the handbook, with `τ` as in Definition 9.8.1. It is a definition of a proposition, not an axiom. It is open.

## Main results

* `forall_memClosure_iff_of_isAlgebraic`: Lemma 9.60.1. Let `E ⊆ G` with `G/E` algebraic. Then `E ⊆ cl(B)` if and only if `G ⊆ cl(B)`.
* `isInClosure_iff_forall_memClosure` and `isInClosure_iff_of_isAlgebraic`: Lemma 9.60.1 for two fields `F` and `G` over which `Ω` is algebraic. `F ⊆ cl(B)` if and only if `G ⊆ cl(B)`.
* `isTauOneIn_iff_of_isAlgebraic`: Lemma 9.60.1, the invariant. `τ_X(F) = 1` if and only if `τ_X(G) = 1`.
* `isTauOneIn_fieldIn_iff` and `isTauOneIn_fieldIn`: Lemma 9.60.1 at `K'`. For a henselian presentation, `τ(K') = τ_x(F)`. So `τ(K') = 1` on (O)_G, with no use of Theorem 9.8.4.
* `classONOne_of_classONOneCl`, `classONOneCl_iff_classONOne` and `classONOneCl_of_propertyMClassOG`: `ClassONOneCl` gives `Singularity.T5ClassO.ClassONOne`, the two are equivalent under Theorem 9.8.4, and GAP`_m` for each `m` gives `ClassONOneCl` (Proposition 9.66.7, part 3).
* `isDescentDatum_of_le`: the transfer of data of Theorem 9.66.6, part 1. A datum of Theorem 9.4.6 for a subfield `K ⊆ F` with `h(K) = h(F)` is a datum for `F`.
* `isClassO_fieldIn_of_le` and `isClassO_and_isTauOneIn_fieldIn`: Theorem 9.66.6, part 1. Let `(F, x)` be a pair of (O)_G and let `(t₁', t₂')` be a henselian presentation with `K' ⊆ F`. Then `K'` lies in (O), and `τ(K') = 1`.

## What is not proved

* Lemma 9.60.1, parts 2 and 3, compare big fields. In Lean the closures are taken in `Ω`, so these parts have no content here.
* The swap of Theorem 9.66.6, part 1 (the field `K` lies in (O1) after a swap, Theorem 9.11.10, part 5) is not in this file.
* (N1) and (N2) stay open.

## References

* The handbook, Volume 9: Lemma 9.60.1, Theorem 9.66.6, Proposition 9.66.7, Definition 9.8.1, Lemmas 9.8.2 and 9.8.5, Theorem 9.8.4, Section 9.46.
* [Te] M. Temkin, Topological transcendence degree, Theorem 3.2.1.
-/

open IntermediateField

namespace Singularity

namespace T5TauAlgebraic

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5TermSepHR T5KindsTwoToFour

universe u

/-! ### Lemma 9.60.1 -/

section Closure

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {B : IntermediateField k Ω}

/-- **Lemma 9.60.1** (`τ` along algebraic extensions, Volume 9 of the handbook). Let `E ⊆ G` be subfields of `Ω` with `G/E` algebraic, and let `B` be a subfield of `Ω`. Then `E ⊆ cl(B)` if and only if `G ⊆ cl(B)`. The closure `cl(B)` is algebraically closed in `Ω` (Lemma 9.8.2, part 1). -/
theorem forall_memClosure_iff_of_isAlgebraic {E G : IntermediateField k Ω} (hEG : E ≤ G)
    (hG : ∀ y ∈ G, IsAlgebraic E y) :
    (∀ y ∈ E, MemClosure W B y) ↔ ∀ y ∈ G, MemClosure W B y :=
  ⟨fun hE y hy => memClosure_of_isAlgebraic hE (hG y hy), fun h _ hy => h _ (hEG hy)⟩

end Closure

section Fields

variable {k F G Ω : Type*} [Field k] [Field F] [Algebra k F] [Field G] [Algebra k G] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [Algebra G Ω]
  [IsScalarTower k G Ω] {W : ValuationSubring Ω} {B : IntermediateField k Ω}

omit [IsAlgClosed Ω] in
/-- `F ⊆ cl(B)` if and only if each element of the image `ι F` lies in `cl(B)`. -/
theorem isInClosure_iff_forall_mem_fieldRange :
    IsInClosure k F W B ↔ ∀ y ∈ (IsScalarTower.toAlgHom k F Ω).fieldRange, MemClosure W B y := by
  refine ⟨fun h y hy => ?_, fun h a => h _ (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)⟩
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  exact h a

omit [IsAlgClosed Ω] in
/-- If `Ω` is algebraic over `F`, then each element of `Ω` is algebraic over the image `ι F`. -/
theorem isAlgebraic_fieldRange [Algebra.IsAlgebraic F Ω] (z : Ω) :
    IsAlgebraic (IsScalarTower.toAlgHom k F Ω).fieldRange z :=
  (isAlgebraic_ringHom_iff_of_comp_eq
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k F Ω)).toRingEquiv (RingHom.id Ω)
    Function.injective_id (RingHom.ext fun _ => rfl)).2
    (Algebra.IsAlgebraic.isAlgebraic (R := F) z)

/-- **Lemma 9.60.1, in `Ω`** (Volume 9 of the handbook). Let `Ω` be algebraic over `F`. Then `F ⊆ cl(B)` if and only if `Ω ⊆ cl(B)`. -/
theorem isInClosure_iff_forall_memClosure [Algebra.IsAlgebraic F Ω] :
    IsInClosure k F W B ↔ ∀ z : Ω, MemClosure W B z := by
  rw [isInClosure_iff_forall_mem_fieldRange]
  exact ⟨fun h z => memClosure_of_isAlgebraic h (isAlgebraic_fieldRange (k := k) z),
    fun h y _ => h y⟩

/-- **Lemma 9.60.1, for two fields** (Volume 9 of the handbook). Let `Ω` be algebraic over `F` and over `G`. Then `F ⊆ cl(B)` if and only if `G ⊆ cl(B)`. -/
theorem isInClosure_iff_of_isAlgebraic [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic G Ω] :
    IsInClosure k F W B ↔ IsInClosure k G W B := by
  rw [isInClosure_iff_forall_memClosure, isInClosure_iff_forall_memClosure]

variable (k F) in
/-- **The invariant `τ_X(F)` is 1** (Volume 9, Definition 9.8.1 of the handbook, in `Ω`). `F ⊆ cl(K₀(c))` for some `c ∈ Ω`, and `F ⊄ cl(K₀)`, with `K₀ = k(X)`. -/
def IsTauOneIn (W : ValuationSubring Ω) {m : ℕ} (X : Fin m → Ω) : Prop :=
  (∃ c : Ω, IsInClosure k F W (adjoin k (insert c (Set.range X)))) ∧
    ¬ IsInClosure k F W (adjoin k (Set.range X))

/-- **Lemma 9.60.1, the invariant** (Volume 9 of the handbook). Let `Ω` be algebraic over `F` and over `G`. Then `τ_X(F) = 1` if and only if `τ_X(G) = 1`. -/
theorem isTauOneIn_iff_of_isAlgebraic [Algebra.IsAlgebraic F Ω] [Algebra.IsAlgebraic G Ω] {m : ℕ}
    {X : Fin m → Ω} : IsTauOneIn k F W X ↔ IsTauOneIn k G W X := by
  simp only [IsTauOneIn, isInClosure_iff_forall_memClosure]

end Fields

/-! ### The statement (N1) in the form of Definition 9.8.1 -/

section Statements

/-- **The statement (N1)** (Volume 9, Section 9.46 of the handbook, with `τ` as in Definition 9.8.1). The data of each field of (O) with `τ(F) = 1` are bi-closed. Here `τ(F) = 1` means `F ⊆ cl(K₀(c))` for some `c ∈ Ω` and `F ⊄ cl(K₀)`. This is a definition of a proposition, not an axiom. It is open. The statement `Singularity.T5ClassO.ClassONOne` takes `τ(F) = 1` in the form of Lemma 9.8.5. It follows from this statement (`classONOne_of_classONOneCl`), and the two are equivalent under Theorem 9.8.4 (`classONOneCl_iff_classONOne`). -/
def ClassONOneCl (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        IsTauOneIn k F W (algebraMap F Ω ∘ x) → IsBiClosed k W x t₁ t₂

end Statements

/-! ### Lemma 9.60.1 at `K'` and Theorem 9.66.6, part 1 -/

section Presentation

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

omit [IsAlgClosed k] [CharP k p] in
/-- **Lemma 9.60.1 at `K'`** (Volume 9 of the handbook). Let `(t₁', t₂')` be a henselian presentation. Then `τ(K') = 1` if and only if `τ_x(F) = 1`. The field `Ω` is algebraic over `K'` and over `F`. -/
theorem isTauOneIn_fieldIn_iff {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsTauOneIn k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W (algebraMap F Ω ∘ x) ↔
      IsTauOneIn k F W (algebraMap F Ω ∘ x) :=
  have := isAlgebraic_fieldIn hP
  isTauOneIn_iff_of_isAlgebraic

omit [IsAlgClosed k] [CharP k p] in
/-- **`τ(K') = 1`** (Volume 9, Lemma 9.74.3, part 1, of the handbook, by Lemma 9.60.1). Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a henselian presentation. Then `τ(K') = 1` in the form of Definition 9.8.1. Theorem 9.8.4 is not used. -/
theorem isTauOneIn_fieldIn (hG : IsClassOG k V W x) {t₁' t₂' : Ω}
    (hP : IsHenselianPresentation k W x t₁' t₂') :
    IsTauOneIn k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W
      (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω ∘
        xIn k (algebraMap F Ω ∘ x) t₁' t₂') :=
  (isTauOneIn_fieldIn_iff hP).2 ⟨hG.2.2.2.2.1, hG.2.2.2.2.2.1⟩

omit [IsAlgClosed k] [CharP k p] [Algebra.IsAlgebraic F Ω] in
/-- **The transfer of data** (Volume 9, Theorem 9.66.6, part 1, of the handbook). Let `K ⊆ ι F` with `h(K) = h(ι F)`. A datum `(B, η)` of Theorem 9.4.6 for `K` is a datum for `F`: `B ⊆ K ⊆ ι F`, `η ∈ h(K) = N₂`, and `h(B(η))` contains `K`, so it contains `h(K) ⊇ ι F`. -/
theorem isDescentDatum_of_le {K : IntermediateField k Ω}
    (hKF : K ≤ (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hh : henselization W.valuation K =
      henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (h : IsDescentDatum k K W) : IsDescentDatum k F W := by
  obtain ⟨B, η, hη, hle, hfd, hM⟩ := h
  obtain ⟨B', hB'⟩ : ∃ B' : IntermediateField k F,
      B'.map (IsScalarTower.toAlgHom k F Ω) = B.map (IsScalarTower.toAlgHom k K Ω) := by
    refine ⟨(B.map (IsScalarTower.toAlgHom k K Ω)).comap (IsScalarTower.toAlgHom k F Ω), ?_⟩
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · obtain ⟨b, hb, rfl⟩ := hz
      obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 (hKF b.2)
      refine ⟨a, ?_, ha⟩
      change IsScalarTower.toAlgHom k F Ω a ∈ B.map (IsScalarTower.toAlgHom k K Ω)
      rw [ha]
      exact ⟨b, hb, rfl⟩
  rw [← hB'] at hle hfd hM
  rw [fieldRange_toAlgHom] at hη hle
  refine ⟨B', η, hh ▸ hη, ?_, hfd, hM⟩
  have h1 : henselization W.valuation K ≤
      henselization W.valuation (B'.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) :=
    (isHenselizationIn_henselization W.valuation K).le_of_isHenselianIn _
      (isHenselizationIn_henselization W.valuation _).isHenselianIn hle
  rw [hh] at h1
  exact (T5SettingS.le_henselization W _).trans h1

/-- **Theorem 9.66.6, part 1, the class (O)** (Volume 9 of the handbook). Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a henselian presentation with `K' ⊆ ι F`. Then `K'` lies in (O). The data of `K'` are data of T5-R with `λ₁ < ∞` (Lemma 9.74.3, part 1). (C) for `K'` gives (C) for `F` (Lemma 9.74.3, part 2), and a datum of Theorem 9.4.6 for `K'` gives a datum for `F` (`isDescentDatum_of_le`). A good pair of `K'` that generates `K'` is an exchange pair (Corollary 3.59.11), so it gives (C) or a datum for `K'` (Proposition 9.46.1, part 2). If the type of `t₂'` over `K₀(t₁')` is not algebraic, then `(t₁', t₂')` is such a pair. -/
theorem isClassO_fieldIn_of_le (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x)
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂')
    (hK : fieldIn k (algebraMap F Ω ∘ x) t₁' t₂' ≤ (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    IsClassO k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
      (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') := by
  obtain ⟨-, hX, hF, htr, -, -, hC, hD⟩ := hG
  have := isAlgebraic_fieldIn hP
  have hd := isRationalSecondLevel_fieldIn hW hV hX hF htr hC hP
  have hlam := hasFiniteDistance_firstIn hW hV hX hF hC hP
  have hk' := mem_comap_fieldIn hW hk (x := x) t₁' t₂'
  have hV' := ringKrullDim_comap_fieldIn hW hk hV hX hF t₁' t₂'
  have hnC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k
      (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') t :=
    fun ⟨t, ht⟩ => hC ⟨t, isCompleteOverFirstLevelIn_of_fieldIn hW hV hX hP ht⟩
  have hnD : ¬ IsDescentDatum k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W :=
    fun h => hD (isDescentDatum_of_le hK (henselization_fieldIn hP) h)
  have hno : ∀ u v, ¬ IsGeneratingGoodPair k
      (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω))
      (xIn k (algebraMap F Ω ∘ x) t₁' t₂') u v := fun u v huv =>
    (closure_or_isDescentDatum_of_isExchangePair hp rfl hk' hV' hd hlam
      (isExchangePair_of_isGeneratingGoodPair rfl huv)).elim hnC hnD
  refine ⟨hd, hlam, ?_, hno, hnC, hnD⟩
  by_contra hA
  exact hno _ _ ⟨hd.2.2.2.2.1, Or.inr (hasTranscendentalApproximationType_secondLevel hd hA),
    hd.2.2.2.2.2.2⟩

/-- **Theorem 9.66.6, part 1** (Volume 9 of the handbook). Let `(F, x)` be a pair of (O)_G, and let `(t₁', t₂')` be a henselian presentation with `K' ⊆ ι F`. Then `K'` lies in (O), and `τ(K') = 1` (Lemma 9.60.1). -/
theorem isClassO_and_isTauOneIn_fieldIn (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (hG : IsClassOG k V W x)
    {t₁' t₂' : Ω} (hP : IsHenselianPresentation k W x t₁' t₂')
    (hK : fieldIn k (algebraMap F Ω ∘ x) t₁' t₂' ≤ (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    IsClassO k (W.comap (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω)) W
        (xIn k (algebraMap F Ω ∘ x) t₁' t₂') (firstIn k (algebraMap F Ω ∘ x) t₁' t₂')
        (secondIn k (algebraMap F Ω ∘ x) t₁' t₂') ∧
      IsTauOneIn k (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') W
        (algebraMap (fieldIn k (algebraMap F Ω ∘ x) t₁' t₂') Ω ∘
          xIn k (algebraMap F Ω ∘ x) t₁' t₂') :=
  ⟨isClassO_fieldIn_of_le hp hW hk hV hG hP hK, isTauOneIn_fieldIn hG hP⟩

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **A field of (O) with `τ = 1` is a pair of (O)_G** (Volume 9, Proposition 9.66.7, part 1, of the handbook, with `τ` as in Definition 9.8.1). -/
theorem isClassOG_of_isClassO_of_isTauOneIn (hk : ∀ a : k, algebraMap k F a ∈ V) {t₁ t₂ : F}
    (hO : IsClassO k V W x t₁ t₂) (hτ : IsTauOneIn k F W (algebraMap F Ω ∘ x)) :
    IsClassOG k V W x :=
  ⟨T5Bridge.isFunctionField hO.1, hO.1.1, T5ExchangeOfLevels.isImmediateOver_trans hO.1.2.1
    hO.1.2.2.2.1, T5Bridge.trdeg_eq hk hO.1, hτ.1, hτ.2, hO.2.2.2.2.1, hO.2.2.2.2.2⟩

end Presentation

/-! ### The two forms of (N1) -/

section Reduction

variable {p : ℕ}

/-- **(N1) in the form of Definition 9.8.1 gives (N1) in the form of Lemma 9.8.5.** A field of (O) with `F ⊆ cl(t₁)` or `F ⊆ cl(t₂)` is a pair of (O)_G (Proposition 9.66.7, part 1), so it has `τ_x(F) = 1` in the form of Definition 9.8.1. -/
theorem classONOne_of_classONOneCl (h : ClassONOneCl.{u} p) : ClassONOne.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ =>
    have hG := isClassOG_of_isClassO hp hW hk hV hO hτ
    h hp k F Ω V W hW hk hV m x t₁ t₂ hO ⟨hG.2.2.2.2.1, hG.2.2.2.2.2.1⟩

/-- **The two forms of (N1) under Theorem 9.8.4** (Volume 9, Lemma 9.8.5, of the handbook). Under Theorem 9.8.4, `ClassONOneCl` is equivalent to `Singularity.T5ClassO.ClassONOne`. -/
theorem classONOneCl_iff_classONOne (hTA : T5HenselDescent.TwoAgainstOne.{u} p) :
    ClassONOneCl.{u} p ↔ ClassONOne.{u} p := by
  refine ⟨classONOne_of_classONOneCl, fun h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂
    hO hτ => ?_⟩
  obtain ⟨c, hc⟩ := hτ.1
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO
    (T5HenselDescent.hasTauOne_of_isInClosure hTA hp hW hk hV hO.1.2.2.2.2.2.2 hc)

/-- **Proposition 9.66.7, part 3, for (N1) in the form of Definition 9.8.1** (Volume 9 of the handbook). If GAP`_m` holds for each `m`, then `ClassONOneCl` holds. A field of (O) with `τ = 1` is a pair of (O)_G, so M holds on it, and its data are bi-closed (Corollary 9.46.3). -/
theorem classONOneCl_of_propertyMClassOG (h : ∀ m, PropertyMClassOG.{u} p m) :
    ClassONOneCl.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x _ _ hO hτ =>
    isBiClosed_of_isClassO_of_hasPropertyM hW hV hO
      (h m hp k F Ω V W hW hk hV x (isClassOG_of_isClassO_of_isTauOneIn hk hO hτ))

end Reduction

end T5TauAlgebraic

end Singularity
