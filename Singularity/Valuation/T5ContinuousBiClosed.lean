/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KindsTwoToFour

/-!
# The continuous bi-closed part of (O1), for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the relations of Theorem 9.73.11 of the handbook (Volume 9, Section 9.73, "The continuous bi-closed part of (O1)") between the statements (CT), (CT`_h`) and (CT`_{bi}`) and the statements of Sections 9.11, 9.46, 9.62 and 9.66.

## Full `p`-degree

The handbook says that a field `F` of the data of T5-R has full `p`-degree if `[F̂ : F̂^p] = p^(m+2)`. By Lemma 9.11.11, part 2, this holds if and only if the derivations `∂₁ = d/dt₁` and `∂₂ = d/dt₂` are both continuous. As in `Singularity.T5HenselDescent`, this file uses the second form: full `p`-degree is `¬ IsDiscontinuous k p V x t₁ t₂`. The class (O1-bi, cont) is `Singularity.T5HenselDescent.IsClassOOneBiCont`.

## The words

* **A CT field** (`IsCTField`, Definition 9.73.1, part 1). A field of the data of T5-R with `τ(F) = 1`, full `p`-degree and data that are not bi-closed.
* **(CT)** (`ContinuousTemkin`, Definition 9.73.1, part 2). No CT field exists.
* **(CT`_h`)** (`ContinuousTemkinHenselian`, Definition 9.73.1, part 3). For each field of (O) with `τ(F) = 1` and full `p`-degree, each henselian presentation of `N₂` is bi-closed.
* **(CT`_{bi}`)** (`ContinuousTemkinBiClosed`, Definition 9.73.1, part 4). No field of (O1-bi, cont) has a henselian presentation that is not bi-closed.
* **The third part of Question 9.11.21, with a negative answer** (`FullPDegreeTauOneEmpty`). No field of the data of T5-R has `τ = 1` and full `p`-degree.
* **(TERM) on (O1-bi, cont)** (`AlgebraicTypeTerminationClassOOneBiCont`). For each field of (O1-bi, cont), `N₂` has a henselian good pair. This is the hypothesis "(TERM) at each field of (O1-bi, cont)" of Theorem 9.73.11, part 4. It follows from (TERM)`_{(O),τ=1}` (`Singularity.T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne`). The general statement (TERM) is false, and this file does not use it.

Each of these statements is a definition of a proposition, not an axiom.

## Main results

* `continuousTemkinBiClosed_of_continuousTemkinHenselian`: Theorem 9.73.11, part 1, the direction from (CT`_h`) to (CT`_{bi}`).
* `isBiClosedPresentation_of_hasExchange` and `continuousTemkinHenselian_of_exchangeOnClassO`: Theorem 9.73.11, part 2. (EX-O) and Theorem 9.8.4 give (CT`_h`).
* `continuousTemkin_of_fullPDegreeTauOneEmpty` and `classOOneBiContEmpty_of_fullPDegreeTauOneEmpty`: Theorem 9.73.11, part 3.
* `exists_not_isBiClosedPresentation_of_isClassO`, `classOOneBiContEmpty_of_continuousTemkinBiClosed` and `classONTwoCont_of_continuousTemkinBiClosed`: Theorem 9.73.11, part 4.
* `classOTauOneFullEmpty_of_continuousTemkinHenselian`: Theorem 9.73.11, part 5, without the claims under FIN.
* `continuousTemkinHenselian_iff`: Theorem 9.73.11, part 6, without the claims under FIN.
* `isBiClosedPresentation_of_continuousTemkinBiClosed`: Theorem 9.73.11, part 7, the first sentence.

## What is not proved

* The implication from (CT) to (CT`_h`) (Theorem 9.73.11, part 1) uses Lemma 9.73.5, part 5: for a henselian presentation `(a, b)`, the field `K₀(a, b)` has full `p`-degree. This needs the `p`-degree of the completion, which is not in Lean in this form.
* The equivalence of (CT`_h`) with (N1') and (CT`_{bi}`) (Theorem 9.73.11, part 1) uses Corollary 9.73.7, which is not in Lean.
* The claims under FIN in parts 5 and 6 are relative to [KT18, Lemma 2.4] and use Corollary 9.15.18, which is not in Lean. Warning (Section 9.104 of the handbook): the field `F_π` with `δ = 2` refutes the forward direction of [KT18, Lemma 2.4](b) in characteristic `p`, Theorem 9.15.17, parts 3, 4 (first claim) and 5 (first claim), and the implication of Corollary 9.15.18, part 1, off (O). So these claims under FIN are open at `δ = 2`. The results of this file do not use them, and they stay sound. The last claims of part 7 are remarks on the routes to M.
* The statements (CT), (CT`_h`) and (CT`_{bi}`) are not proved in this file. `Singularity.T5TauOnePDegree` proves them from `FullPDegreeTauOneEmpty`, which it also proves.

## References

* The handbook, Volume 9, Section 9.73 (Definition 9.73.1, Theorem 9.73.11), Section 9.74, Section 9.66 and Section 9.62.
* [Te] M. Temkin, Topological transcendence degree, Theorem 3.2.1 (Theorem 9.8.4 of the handbook, `Singularity.T5HenselDescent.TwoAgainstOne`).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5ContinuousBiClosed

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5HenselDescent T5KindsTwoToFour

universe u

/-! ### The words -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **A CT field** (Volume 9, Definition 9.73.1, part 1, of the handbook). A field of the data of T5-R with `τ(F) = 1`, full `p`-degree and data that are not bi-closed. Full `p`-degree is the statement that `∂₁` and `∂₂` are both continuous (Lemma 9.11.11, part 2). -/
def IsCTField (p : ℕ) (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F)
    (t₁ t₂ : F) : Prop :=
  IsRationalSecondLevel k V x t₁ t₂ ∧ HasTauOne k W x t₁ t₂ ∧ ¬ IsDiscontinuous k p V x t₁ t₂ ∧
    ¬ IsBiClosed k W x t₁ t₂

end Words

/-! ### The statements -/

section Statements

/-- **(CT)** (Volume 9, Definition 9.73.1, part 2, of the handbook). No CT field exists: each field of the data of T5-R with `τ = 1` and full `p`-degree has bi-closed data. This is a definition of a proposition, not an axiom. It is proved as `Singularity.T5TauOnePDegree.continuousTemkin_holds`. -/
def ContinuousTemkin (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), ¬ IsCTField k p V W x t₁ t₂

/-- **(CT`_h`)** (Volume 9, Definition 9.73.1, part 3, of the handbook). For each field of (O) with `τ(F) = 1` and full `p`-degree, each henselian presentation of `N₂ = h(ι F)` is bi-closed. This is a definition of a proposition, not an axiom. It is proved as `Singularity.T5TauOnePDegree.continuousTemkinHenselian_holds`. -/
def ContinuousTemkinHenselian (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ → HasTauOne k W x t₁ t₂ →
        ¬ IsDiscontinuous k p V x t₁ t₂ → ∀ a b : Ω, IsHenselianPresentation k W x a b →
          IsBiClosedPresentation k W x a b

/-- **(CT`_{bi}`)** (Volume 9, Definition 9.73.1, part 4, of the handbook). No field of (O1-bi, cont) has a henselian presentation that is not bi-closed. This is a definition of a proposition, not an axiom. It is proved as `Singularity.T5TauOnePDegree.continuousTemkinBiClosed_holds`. -/
def ContinuousTemkinBiClosed (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneBiCont k p V W x t₁ t₂ →
        ∀ a b : Ω, IsHenselianPresentation k W x a b → IsBiClosedPresentation k W x a b

/-- **The third part of Question 9.11.21, with a negative answer** (Volume 9, Remark 9.73.3, item 2, of the handbook). No field of the data of T5-R has `τ = 1` and full `p`-degree. This is a definition of a proposition, not an axiom. It is proved as `Singularity.T5TauOnePDegree.fullPDegreeTauOneEmpty_holds`. -/
def FullPDegreeTauOneEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → IsDiscontinuous k p V x t₁ t₂

/-- **(O) has no field with `τ = 1` and full `p`-degree** (Volume 9, Theorem 9.73.11, part 5, of the handbook). This is a definition of a proposition, not an axiom. It is proved as `Singularity.T5TauOnePDegree.classOTauOneFullEmpty_holds`. -/
def ClassOTauOneFullEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ → HasTauOne k W x t₁ t₂ →
        IsDiscontinuous k p V x t₁ t₂

/-- **The class (O1-bi, cont) is empty** (Volume 9, Theorem 9.73.11, parts 3 and 4, of the handbook). This is a definition of a proposition, not an axiom. It is proved as `Singularity.T5TauOnePDegree.classOOneBiContEmpty_holds`. -/
def ClassOOneBiContEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), ¬ IsClassOOneBiCont k p V W x t₁ t₂

/-- **(TERM) on (O1-bi, cont)** (Volume 9, Theorem 9.73.11, part 4, of the handbook). For each field of (O1-bi, cont), `N₂` has a henselian good pair. This is a definition of a proposition, not an axiom. It is open. The general statement (TERM) (`Singularity.T5Assembly.AlgebraicTypeTermination`) is false, so this file uses only this restricted statement. -/
def AlgebraicTypeTerminationClassOOneBiCont (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneBiCont k p V W x t₁ t₂ →
        ∃ a b : Ω, IsHenselianGoodPair k W x a b

variable {p : ℕ}

/-- (TERM)`_{(O),τ=1}` gives (TERM) on (O1-bi, cont). A field of (O1-bi, cont) is a field of (O) with bi-closed data, so `τ(F) = 1`. -/
theorem algebraicTypeTerminationClassOOneBiCont_of_classOTauOne
    (h : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    AlgebraicTypeTerminationClassOOneBiCont.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO =>
    h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.1.2.hasTauOne

/-- **Theorem 9.73.11, part 1, the restriction** (Volume 9 of the handbook). (CT`_h`) gives (CT`_{bi}`). A field of (O1-bi, cont) is a field of (O) with `τ(F) = 1` and full `p`-degree. -/
theorem continuousTemkinBiClosed_of_continuousTemkinHenselian
    (h : ContinuousTemkinHenselian.{u} p) : ContinuousTemkinBiClosed.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO =>
    h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1 hO.1.2.hasTauOne hO.2

/-- **Theorem 9.73.11, part 3** (Volume 9 of the handbook). A negative answer to the third part of Question 9.11.21 gives (CT). -/
theorem continuousTemkin_of_fullPDegreeTauOneEmpty (h : FullPDegreeTauOneEmpty.{u} p) :
    ContinuousTemkin.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hCT =>
    hCT.2.2.1 (h hp k F Ω V W hW hk hV m x t₁ t₂ hCT.1 hCT.2.1)

/-- **Theorem 9.73.11, part 3, the class** (Volume 9 of the handbook). A negative answer to the third part of Question 9.11.21 gives that (O1-bi, cont) is empty. Each field of (O1-bi, cont) is a field of the data of T5-R with `τ = 1` and full `p`-degree (Proposition 9.73.2, (b)). -/
theorem classOOneBiContEmpty_of_fullPDegreeTauOneEmpty (h : FullPDegreeTauOneEmpty.{u} p) :
    ClassOOneBiContEmpty.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO =>
    hO.2 (h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1.1.1 hO.1.2.hasTauOne)

end Statements

/-! ### The fields of (O) with `τ = 1` -/

section Fields

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

omit [IsAlgClosed k] in
/-- **The first element of a presentation is not in `cl(K₀)`** (Volume 9, Lemma 9.73.5, part 2, of the handbook). Let `F` be immediate over `K₀`, let (C) fail, and let `(a, b)` be a henselian presentation. Then the distance of `a` from `K₀` is finite. If not, then `a` is a limit of `K₀(b)`, and (C) holds at `b`. -/
theorem hasFiniteDistance_first (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {a b : Ω}
    (hP : IsHenselianPresentation k W x a b) :
    HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) a := by
  by_contra hnd
  exact hC ⟨b, isCompleteOverFirstLevelIn_of_dense_of_mem' hW hV hX hF hP.2.1
    (fieldRange_le_of_isHenselianPresentation' hP)
    (not_hasFiniteDistance_of_le (adjoin_le_adjoin_insert _ _) hnd)⟩

omit [IsAlgClosed k] in
/-- **The second element of a presentation is not in `cl(K₀)`** (Volume 9, Lemma 9.73.5, part 2, of the handbook). Let `F` be immediate over `K₀`, let (C) fail, and let `(a, b)` be a henselian presentation. Then the distance of `b` from `K₀` is finite. If not, then `b` is a limit of `K₀(a)`, and (C) holds at `a`. -/
theorem hasFiniteDistance_second (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤)
    (hC : ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) {a b : Ω}
    (hP : IsHenselianPresentation k W x a b) :
    HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) b := by
  by_contra hnd
  exact hC ⟨a, isCompleteOverFirstLevelIn_of_dense_of_mem' hW hV hX hF hP.1
    (fieldRange_le_of_isHenselianPresentation hP)
    (not_hasFiniteDistance_of_le (adjoin_le_adjoin_insert _ _) hnd)⟩

/-- **Theorem 9.73.11, part 2, at one field** (Volume 9 of the handbook). Assume Theorem 9.8.4. Let `F` lie in (O) with `τ(F) = 1`, and let the exchange hold for the elements of `N₂`. Then each henselian presentation `(a, b)` of `N₂` is bi-closed. Theorem 9.8.4 gives `a ∈ cl(b)` or `b ∈ cl(a)`. Neither `a` nor `b` lies in `cl(K₀)` (Lemma 9.73.5, part 2), and the exchange gives the other inclusion. -/
theorem isBiClosedPresentation_of_hasExchange (hTA : TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {t₁ t₂ : F} (hO : IsClassO k V W x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂) (hE : HasExchange k W x) {a b : Ω}
    (hP : IsHenselianPresentation k W x a b) : IsBiClosedPresentation k W x a b := by
  obtain ⟨-, hX, hF, -, ⟨c, hc⟩, -, hC, -⟩ := isClassOG_of_isClassO hp hW hk hV hO hτ
  have hna : ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) a := fun h =>
    h (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hX hF hP.1
      (hasFiniteDistance_first hW hV hX hF hC hP))
  have hnb : ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) b := fun h =>
    h (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hX hF hP.2.1
      (hasFiniteDistance_second hW hV hX hF hC hP))
  rcases hTA hp k F Ω V W hW hk hV m x a b c (memClosure_of_isInClosure hW hV hc hP.1)
    (memClosure_of_isInClosure hW hV hc hP.2.1) with h | h
  · exact ⟨h, hE a hP.1 b hP.2.1 h hna⟩
  · exact ⟨hE b hP.2.1 a hP.1 h hnb, h⟩

/-- **Theorem 9.73.11, part 4, at one field** (Volume 9 of the handbook). Let `F` lie in (O), and let `N₂` have a henselian good pair `(a, b)`. Then `(a, b)` is a henselian presentation with M that is not bi-closed (Proposition 9.74.4, part 1). -/
theorem exists_not_isBiClosedPresentation_of_isClassO (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {t₁ t₂ : F} (hO : IsClassO k V W x t₁ t₂) {a b : Ω}
    (hab : IsHenselianGoodPair k W x a b) :
    IsHenselianPresentation k W x a b ∧ HasPresentationM k W x a b ∧
      ¬ IsBiClosedPresentation k W x a b := by
  have hd := hO.1
  have hF := T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have hC := hO.2.2.2.2.1
  exact ⟨hab.1, hasPresentationM_of_isHenselianGoodPair hp hW hk hV hd.1 hF
    (T5Bridge.trdeg_eq hk hd) hC hab,
    not_isBiClosedPresentation_of_isHenselianGoodPair' hW hV hd.1 hF hC hab⟩

/-- **Theorem 9.73.11, part 7, the first sentence** (Volume 9 of the handbook). Assume (CT`_{bi}`), and let `F` lie in (O1-bi, cont). Then each henselian presentation of `N₂` with M is bi-closed. -/
theorem isBiClosedPresentation_of_continuousTemkinBiClosed (h : ContinuousTemkinBiClosed.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {t₁ t₂ : F} (hO : IsClassOOneBiCont k p V W x t₁ t₂) {a b : Ω}
    (hP : IsHenselianPresentation k W x a b) (_hM : HasPresentationM k W x a b) :
    IsBiClosedPresentation k W x a b :=
  h hp k F Ω V W hW hk hV m x t₁ t₂ hO a b hP

end Fields

/-! ### Theorem 9.73.11 -/

section Relations

variable {p : ℕ}

/-- **Theorem 9.73.11, part 2** (Volume 9 of the handbook). Assume Theorem 9.8.4. Then (EX-O) gives (CT`_h`). The proof does not use the full `p`-degree. -/
theorem continuousTemkinHenselian_of_exchangeOnClassO (hTA : TwoAgainstOne.{u} p)
    (h : ExchangeOnClassO.{u} p) : ContinuousTemkinHenselian.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ _ _ _ hP =>
    isBiClosedPresentation_of_hasExchange hTA hp hW hk hV hO hτ
      (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ) hP

/-- **Theorem 9.73.11, part 4** (Volume 9 of the handbook). (CT`_{bi}`) and (TERM) at each field of (O1-bi, cont) give that (O1-bi, cont) is empty. (TERM) gives a henselian presentation that is not bi-closed, and (CT`_{bi}`) forbids it. -/
theorem classOOneBiContEmpty_of_continuousTemkinBiClosed
    (hT : AlgebraicTypeTerminationClassOOneBiCont.{u} p) (h : ContinuousTemkinBiClosed.{u} p) :
    ClassOOneBiContEmpty.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO => by
    obtain ⟨a, b, hab⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hO
    obtain ⟨hP, -, hnb⟩ := exists_not_isBiClosedPresentation_of_isClassO hp hW hk hV hO.1.1 hab
    exact hnb (h hp k F Ω V W hW hk hV m x t₁ t₂ hO a b hP)

/-- **Theorem 9.73.11, part 4, (N2-cont)** (Volume 9 of the handbook). (CT`_{bi}`) and (TERM) at each field of (O1-bi, cont) give (N2-cont), because it has no instance. -/
theorem classONTwoCont_of_continuousTemkinBiClosed
    (hT : AlgebraicTypeTerminationClassOOneBiCont.{u} p) (h : ContinuousTemkinBiClosed.{u} p) :
    ClassONTwoCont.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO =>
    absurd hO (classOOneBiContEmpty_of_continuousTemkinBiClosed hT h hp k F Ω V W hW hk hV m x
      t₁ t₂)

/-- **Theorem 9.73.11, part 5** (Volume 9 of the handbook, without the claims under FIN). (CT`_h`) and (TERM)`_{(O),τ=1}` give that (O) has no field with `τ = 1` and full `p`-degree. -/
theorem classOTauOneFullEmpty_of_continuousTemkinHenselian
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (h : ContinuousTemkinHenselian.{u} p) :
    ClassOTauOneFullEmpty.{u} p :=
  fun hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ => by
    by_contra hc
    obtain ⟨a, b, hab⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
    obtain ⟨hP, -, hnb⟩ := exists_not_isBiClosedPresentation_of_isClassO hp hW hk hV hO hab
    exact hnb (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ hc a b hP)

/-- **Theorem 9.73.11, part 6** (Volume 9 of the handbook, without the claims under FIN). Under (TERM)`_{(O),τ=1}`, (CT`_h`) holds if and only if (O) has no field with `τ = 1` and full `p`-degree. -/
theorem continuousTemkinHenselian_iff
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ContinuousTemkinHenselian.{u} p ↔ ClassOTauOneFullEmpty.{u} p :=
  ⟨classOTauOneFullEmpty_of_continuousTemkinHenselian hT,
    fun h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ hc _ _ _ =>
      absurd (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ) hc⟩

end Relations

end T5ContinuousBiClosed

end Singularity
