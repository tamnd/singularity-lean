/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KindsTwoToFour

/-!
# The forms of the exchange property, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes Part A of Section 9.71 of the handbook (Volume 9), "The exchange property and a field where it fails": Definition 9.71.1 and Proposition 9.71.2.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` such that `W ∩ F = V`. Let `ι : F → Ω` be the embedding, `S = ι(x)`, `K₀ = k(S)` and `N₂ = h(ι F)`. The closure `cl(B)` is `Singularity.T5Exchange.MemClosure`, `cl(w)` is `cl(K₀(w))` and `cl(∅)` is `cl(K₀)`. As in `Singularity.T5ExchangeTauOne`, the closures are taken in `Ω`, not in a complete big field.

## The words

* **Exchange at a pair** (`ExchangeAt`). For `y, w ∈ Ω`: if `y ∈ cl(w) \ cl(∅)`, then `w ∈ cl(y)`. Exchange *fails* at `(y, w)` (`ExchangeFailsAt`) if `y ∈ cl(w) \ cl(∅)` and `w ∉ cl(y)`.
* **The class (O1)** (`IsClassOOne`). The fields of (O) with `F ⊆ cl(t₂)`. Such a field has `τ(F) = 1`.
* **`∂₁` is continuous** (`IsFirstContinuous`). The distance of `t₁` from `K₀(t₁^p, t₂)` is finite. This is the negation of the first case of `Singularity.T5HenselDescent.IsDiscontinuous`.
* **The forms of exchange of Definition 9.71.1.** (EX-all) is `ExchangeAll`, (EX-un) is `ExchangeUnrestricted`, (EX-O) is `Singularity.T5Exchange.ExchangeOnClassO`, (EX-N1) is `ExchangeClassONOne`, (EX-hgp) is `ExchangeHenselianGoodPair` and (EX-cont) is `ExchangeClassONOneCont`.
* **The statements that Proposition 9.71.2 compares with them.** `ClassOOneBiClosed` (the data of each field of (O1) are bi-closed), `ClassONOneCont` (the Lean form of (N1')) and `ClassOTauOneNoHenselianGoodPair` (no field of (O) with `τ = 1` has a henselian good pair).

Each of these statements is a definition of a proposition, not an axiom.

## Main results

* `exchangeUnrestricted_of_exchangeAll`, `exchangeOnClassO_of_exchangeUnrestricted`, `exchangeClassONOne_of_exchangeOnClassO`, `exchangeHenselianGoodPair_of_exchangeOnClassO` and `exchangeClassONOneCont_of_exchangeClassONOne`: the order of the forms in Definition 9.71.1.
* `exchangeAt_iff_isInClosure`, `exchangeClassONOne_iff_classOOneBiClosed`, `classOOneBiClosed_of_classONOne` and `exchangeClassONOneCont_iff_classONOneCont`: Proposition 9.71.2, part 1, on (O1).
* `classONOne_of_exchangeOnClassO'`, `classOTauOneEmpty_of_exchangeOnClassO_of_termination`, `classOEmpty_of_exchangeOnClassO_of_termination` and `propertyMSecondLevel_of_exchangeOnClassO_of_termination`: Proposition 9.71.2, part 2. The termination is used only in the restricted forms (TERM)`_{(O),τ=1}` and (TERM)`_{τ=2}`. Here (TERM)`_{(O),τ=1}` is `Singularity.T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne`. It is equivalent to the form in `Singularity.T5ClassO` by `Singularity.T5KindsTwoToFour.algebraicTypeTerminationClassOTauOne_iff`.
* `exchangeHenselianGoodPair_iff`: Proposition 9.71.2, part 3.
* `exchangeOnClassO_iff_exchangeHenselianGoodPair` and `exchangeOnClassO_iff_classOTauOneEmpty'`: Proposition 9.71.2, part 4.
* `not_exchangeUnrestricted_of_exchangeFailsAt` and `not_exchangeAll_of_exchangeFailsAt`: Proposition 9.71.2, part 5, from a field of T5-R with `τ = 1` and a failure of exchange at `(ι t₁, ι t₂)`. The field `F_ex` of Theorem 9.71.8 is such a field. See `Singularity.T5ExchangeFailure`.
* `exchangeFailsAt_of_not_isBiClosed`, `exchangeAt_of_isInClosure` and `classOOneBiClosed_of_exchangeOnClassO`: Proposition 9.71.2, part 6.

## What is not proved

* The converse `ClassOOneBiClosed → ClassONOne` of Proposition 9.71.2, part 1, needs that the class (O) does not change under the swap of `t₁` and `t₂` (Theorem 9.11.17). This is not in Lean. So this file proves "(EX-N1) is (N1)" in the form "(EX-N1) is bi-closedness on (O1)", and it proves (N1) ⇒ bi-closedness on (O1).
* "(EX-cont) is (N1')" is proved with (O1) and `∂₁` continuous in place of (O1-W, cont). The identification of the two classes uses Theorem 9.11.17, which is not in Lean.
* Part 3 and Part 4 use Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`) as a hypothesis. It is a case of [Te, Theorem 3.2.1]. It is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`), and `Singularity.T5Unconditional` states the results of this file with no such hypothesis.

## References

* The handbook, Volume 9, Section 9.71 (Definition 9.71.1, Proposition 9.71.2), Section 9.66 (Proposition 9.66.13, Corollary 9.66.14), Section 9.55 (Remark 9.55.4), Section 9.46 and Section 9.8.
* [Te] M. Temkin, Topological transcendence degree, Theorem 3.2.1.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5ExchangeForms

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5KindsTwoToFour

universe u

/-! ### Exchange at a pair -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **Exchange at a pair** (Volume 9, Section 9.71, Setting, of the handbook). For `y, w ∈ Ω`: if `y ∈ cl(w)` and `y ∉ cl(∅)`, then `w ∈ cl(y)`. Here `cl(w)` is the closure of `k(ι x, w)` and `cl(∅)` is the closure of `k(ι x)`. -/
def ExchangeAt (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (y w : Ω) : Prop :=
  MemClosure W (adjoin k (insert w (Set.range (algebraMap F Ω ∘ x)))) y →
    ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y →
      MemClosure W (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) w

variable (k) in
/-- **Exchange fails at a pair** (Volume 9, Section 9.71, Setting, of the handbook). `y ∈ cl(w)`, `y ∉ cl(∅)` and `w ∉ cl(y)`. -/
def ExchangeFailsAt (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (y w : Ω) : Prop :=
  MemClosure W (adjoin k (insert w (Set.range (algebraMap F Ω ∘ x)))) y ∧
    ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y ∧
      ¬ MemClosure W (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) w

omit [Algebra k F] [IsScalarTower k F Ω] in
/-- Exchange fails at `(y, w)` if and only if exchange at `(y, w)` is false. -/
theorem exchangeFailsAt_iff_not {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {y w : Ω} :
    ExchangeFailsAt k W x y w ↔ ¬ ExchangeAt k W x y w := by
  unfold ExchangeFailsAt ExchangeAt
  tauto

/-- The exchange property at a field is exchange at each pair of elements of `N₂`. -/
theorem hasExchange_iff {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} :
    HasExchange k W x ↔
      ∀ y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
        ∀ w ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
          ExchangeAt k W x y w :=
  Iff.rfl

variable (k) in
/-- **The class (O1)** (Volume 9, Section 9.71, Setting, and Theorem 9.11.17 of the handbook). The field `F` lies in (O), and `F ⊆ cl(t₂)`. So `τ(F) = 1`. -/
def IsClassOOne (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F)
    (t₁ t₂ : F) : Prop :=
  IsClassO k V W x t₁ t₂ ∧ IsInClosure k F W (baseIn k Ω x t₂)

/-- A field of (O1) has `τ(F) = 1`. -/
theorem IsClassOOne.hasTauOne {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
    {x : Fin m → F} {t₁ t₂ : F} (h : IsClassOOne k V W x t₁ t₂) : HasTauOne k W x t₁ t₂ :=
  Or.inr h.2

variable (k) in
/-- **The derivation `∂₁` is continuous** (Volume 9, Section 9.62 of the handbook). The distance of `t₁` from `P₁ = K₀(t₁^p, t₂)` is finite. It is the negation of the first case of `Singularity.T5HenselDescent.IsDiscontinuous`. -/
def IsFirstContinuous (p : ℕ) (V : ValuationSubring F) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) :
    Prop :=
  HasFiniteDistance V (adjoin k (insert t₂ (insert (t₁ ^ p) (Set.range x)))) t₁

/-- If neither derivation is discontinuous, then `∂₁` is continuous. -/
theorem isFirstContinuous_of_not_isDiscontinuous {p : ℕ} {V : ValuationSubring F} {m : ℕ}
    {x : Fin m → F} {t₁ t₂ : F} (h : ¬ T5HenselDescent.IsDiscontinuous k p V x t₁ t₂) :
    IsFirstContinuous k p V x t₁ t₂ :=
  not_not.1 fun h' => h (Or.inl h')

end Words

/-! ### The forms of exchange of Definition 9.71.1 -/

section Forms

/-- **(EX-all)** (Volume 9, Definition 9.71.1 of the handbook). Exchange holds at each pair `(y, w)` of elements of `Ω`, for all data of T5-R. The handbook states it for the pairs of the big field `𝕄`. This is a definition of a proposition, not an axiom. It is false (`Singularity.T5ExchangeFailure.not_exchangeAll`, from the field of Theorem 9.71.8). -/
def ExchangeAll (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ∀ y w : Ω, ExchangeAt k W x y w

/-- **(EX-un), the unrestricted form** (Volume 9, Definition 9.71.1 of the handbook). For all data of T5-R with `τ(F) = 1`, the exchange property holds at `F`. This is a definition of a proposition, not an axiom. It is false (`Singularity.T5ExchangeFailure.not_exchangeUnrestricted`, from the field of Theorem 9.71.8). -/
def ExchangeUnrestricted (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → HasExchange k W x

/-- **(EX-N1)** (Volume 9, Definition 9.71.1 of the handbook). Exchange holds at `(ι t₁, ι t₂)` for each field of (O1). This is a definition of a proposition, not an axiom. It is open. -/
def ExchangeClassONOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOne k V W x t₁ t₂ →
        ExchangeAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂)

/-- **(EX-hgp)** (Volume 9, Definition 9.71.1 of the handbook). For each field of (O) with `τ(F) = 1` and each henselian good pair `(t₁', t₂')` of `N₂`, exchange holds at `(t₁', t₂')`. This is a definition of a proposition, not an axiom. It is open. -/
def ExchangeHenselianGoodPair (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → ∀ t₁' t₂' : Ω, IsHenselianGoodPair k W x t₁' t₂' →
          ExchangeAt k W x t₁' t₂'

/-- **(EX-cont)** (Volume 9, Definition 9.71.1 of the handbook). Exchange holds at `(ι t₁, ι t₂)` for each field of (O1) on which `∂₁` is continuous. This is a definition of a proposition, not an axiom. It is open. -/
def ExchangeClassONOneCont (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOne k V W x t₁ t₂ →
        IsFirstContinuous k p V x t₁ t₂ →
          ExchangeAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂)

/-- **(N1) on (O1)** (Volume 9, Section 9.46 and Proposition 9.71.2, part 1, of the handbook). The data of each field of (O1) are bi-closed. This is a definition of a proposition, not an axiom. It is open. It follows from (N1) (`classOOneBiClosed_of_classONOne`). -/
def ClassOOneBiClosed (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOne k V W x t₁ t₂ →
        IsBiClosed k W x t₁ t₂

/-- **(N1')** (Volume 9, Section 9.46 and Proposition 9.71.2, part 1, of the handbook). Each field of (O1) on which `∂₁` is continuous has `F ⊆ cl(t₁)`. The handbook states it for the class (O1-W, cont). This is a definition of a proposition, not an axiom. It is open. -/
def ClassONOneCont (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOne k V W x t₁ t₂ →
        IsFirstContinuous k p V x t₁ t₂ → IsInClosure k F W (baseIn k Ω x t₁)

/-- **No henselian good pair on (O) with `τ = 1`** (Volume 9, Proposition 9.71.2, part 3, of the handbook). No field of (O) with `τ(F) = 1` has a henselian good pair for `N₂`. This is a definition of a proposition, not an axiom. It is open. -/
def ClassOTauOneNoHenselianGoodPair (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassO k V W x t₁ t₂ →
        HasTauOne k W x t₁ t₂ → ∀ t₁' t₂' : Ω, ¬ IsHenselianGoodPair k W x t₁' t₂'

variable {p : ℕ}

/-- **The order of the forms, first arrow** (Volume 9, Definition 9.71.1 of the handbook). (EX-all) implies (EX-un). -/
theorem exchangeUnrestricted_of_exchangeAll (h : ExchangeAll.{u} p) :
    ExchangeUnrestricted.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd _
  exact hasExchange_iff.2 fun y _ w _ => h hp k F Ω V W hW hk hV m x t₁ t₂ hd y w

/-- **The order of the forms, second arrow** (Volume 9, Definition 9.71.1 of the handbook). (EX-un) implies (EX-O). -/
theorem exchangeOnClassO_of_exchangeUnrestricted (h : ExchangeUnrestricted.{u} p) :
    ExchangeOnClassO.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hτ

/-- **The order of the forms, third arrow** (Volume 9, Definition 9.71.1 of the handbook). (EX-O) implies (EX-N1), because `ι t₁, ι t₂ ∈ N₂`. -/
theorem exchangeClassONOne_of_exchangeOnClassO (h : ExchangeOnClassO.{u} p) :
    ExchangeClassONOne.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hO.hasTauOne _ (algebraMap_mem_henselization' t₁)
    _ (algebraMap_mem_henselization' t₂)

/-- **The order of the forms, fourth arrow** (Volume 9, Definition 9.71.1 of the handbook). (EX-O) implies (EX-hgp), because a henselian good pair lies in `N₂`. -/
theorem exchangeHenselianGoodPair_of_exchangeOnClassO (h : ExchangeOnClassO.{u} p) :
    ExchangeHenselianGoodPair.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ t₁' t₂' hP
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ t₁' hP.1.1 t₂' hP.1.2.1

/-- **The order of the forms, last arrow** (Volume 9, Definition 9.71.1 of the handbook). (EX-N1) implies (EX-cont). -/
theorem exchangeClassONOneCont_of_exchangeClassONOne (h : ExchangeClassONOne.{u} p) :
    ExchangeClassONOneCont.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO

end Forms

/-! ### Proposition 9.71.2 at a field -/

section Field

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- On bi-closed data, or more generally if `F ⊆ cl(t₁)`, exchange holds at `(ι t₁, ι t₂)`. -/
theorem exchangeAt_of_isInClosure (h : IsInClosure k F W (baseIn k Ω x t₁)) :
    ExchangeAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂) := fun _ _ =>
  memClosure_baseIn_iff.1 (h t₂)

/-- **`t₁ ∉ cl(∅)`** (Volume 9, Proposition 9.8.6 of the handbook). In the data of T5-R with `λ₁ < ∞`, the element `ι t₁` is not in `cl(∅)`. -/
theorem not_memClosure_base (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    ¬ MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) (algebraMap F Ω t₁) := by
  have hfd := hasFiniteDistance_map (Ω := Ω) hW hlam
  rw [map_adjoin_range] at hfd
  exact not_not.2 (hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1
    (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1)
    (algebraMap_mem_henselization' t₁) hfd)

/-- **Proposition 9.71.2, part 1, at a field** (Volume 9 of the handbook, Remark 9.55.4). On a field of (O1), exchange at `(ι t₁, ι t₂)` holds if and only if `F ⊆ cl(t₁)`, that is, if and only if the data are bi-closed. On (O1), `ι t₁ ∈ cl(t₂) \ cl(∅)`. So exchange at `(ι t₁, ι t₂)` says `ι t₂ ∈ cl(t₁)`, and this is `F ⊆ cl(t₁)` by Lemma 9.11.8. -/
theorem exchangeAt_iff_isInClosure (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOOne k V W x t₁ t₂) :
    ExchangeAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂) ↔
      IsInClosure k F W (baseIn k Ω x t₁) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hd := hO.1.1
  refine ⟨fun h => ?_, exchangeAt_of_isInClosure⟩
  have h1 : MemClosure W (adjoin k (insert (algebraMap F Ω t₂)
      (Set.range (algebraMap F Ω ∘ x)))) (algebraMap F Ω t₁) :=
    memClosure_baseIn_iff.1 (hO.2 t₁)
  exact isInClosure_of_not_hasFiniteAlgebraicDistance harch
    ((fieldRange_eq_baseIn_sup hd.2.2.2.2.2.2).le.trans (T5SettingS.le_henselization W _))
    (memClosure_baseIn_iff.2 (h h1 (not_memClosure_base hp hW hk hV hd hO.1.2.1)))

/-- **Proposition 9.71.2, part 6, first claim** (Volume 9 of the handbook). Let `F` lie in (O1), with data that are not bi-closed. Then exchange fails at `(ι t₁, ι t₂)`. -/
theorem exchangeFailsAt_of_not_isBiClosed (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hO : IsClassOOne k V W x t₁ t₂) (hb : ¬ IsBiClosed k W x t₁ t₂) :
    ExchangeFailsAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂) :=
  exchangeFailsAt_iff_not.2 fun h => hb ⟨(exchangeAt_iff_isInClosure hp hW hk hV hO).1 h, hO.2⟩

/-- **Proposition 9.71.2, part 5, from a field** (Volume 9 of the handbook). If some data of T5-R with `τ(F) = 1` have a failure of exchange at `(ι t₁, ι t₂)`, then (EX-un) is false. -/
theorem not_exchangeUnrestricted_of_exchangeFailsAt (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂)
    (hf : ExchangeFailsAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂)) :
    ¬ ExchangeUnrestricted.{u} p := fun h =>
  exchangeFailsAt_iff_not.1 hf (h hp k F Ω V W hW hk hV m x t₁ t₂ hd hτ _
    (algebraMap_mem_henselization' t₁) _ (algebraMap_mem_henselization' t₂))

/-- **Proposition 9.71.2, part 5, from a field** (Volume 9 of the handbook). If some data of T5-R with `τ(F) = 1` have a failure of exchange at `(ι t₁, ι t₂)`, then (EX-all) is false. -/
theorem not_exchangeAll_of_exchangeFailsAt (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hτ : HasTauOne k W x t₁ t₂)
    (hf : ExchangeFailsAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂)) :
    ¬ ExchangeAll.{u} p := fun h =>
  not_exchangeUnrestricted_of_exchangeFailsAt hp hW hk hV hd hτ hf
    (exchangeUnrestricted_of_exchangeAll h)

end Field

/-! ### Proposition 9.71.2 -/

section Main

variable {p : ℕ}

/-- **Proposition 9.71.2, part 1, (EX-N1)** (Volume 9 of the handbook). (EX-N1) holds if and only if the data of each field of (O1) are bi-closed. -/
theorem exchangeClassONOne_iff_classOOneBiClosed :
    ExchangeClassONOne.{u} p ↔ ClassOOneBiClosed.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    exact ⟨(exchangeAt_iff_isInClosure hp hW hk hV hO).1
      (h hp k F Ω V W hW hk hV m x t₁ t₂ hO), hO.2⟩
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    exact (exchangeAt_iff_isInClosure hp hW hk hV hO).2 (h hp k F Ω V W hW hk hV m x t₁ t₂ hO).1

/-- **Proposition 9.71.2, part 1, (N1)** (Volume 9 of the handbook). (N1) gives that the data of each field of (O1) are bi-closed, so it gives (EX-N1). The converse needs the swap of `t₁` and `t₂` of Theorem 9.11.17, which is not in Lean. -/
theorem classOOneBiClosed_of_classONOne (h : ClassONOne.{u} p) : ClassOOneBiClosed.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
  exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1 hO.hasTauOne

/-- **Proposition 9.71.2, part 1, (EX-cont)** (Volume 9 of the handbook). (EX-cont) is equivalent to (N1'). -/
theorem exchangeClassONOneCont_iff_classONOneCont :
    ExchangeClassONOneCont.{u} p ↔ ClassONOneCont.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hc
    exact (exchangeAt_iff_isInClosure hp hW hk hV hO).1 (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hc)
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hc
    exact (exchangeAt_iff_isInClosure hp hW hk hV hO).2 (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hc)

/-- **Proposition 9.71.2, part 2, first claim** (Volume 9 of the handbook, Corollary 9.66.14, part 1). (EX-O) implies (N1). -/
theorem classONOne_of_exchangeOnClassO' (h : ExchangeOnClassO.{u} p) : ClassONOne.{u} p :=
  classONOne_of_exchangeOnClassO h

/-- **Proposition 9.71.2, part 2, second claim** (Volume 9 of the handbook). (EX-O), with (TERM) at each field of (O) with `τ = 1`, gives that (O) has no field with `τ = 1`. -/
theorem classOTauOneEmpty_of_exchangeOnClassO_of_termination (hEX : ExchangeOnClassO.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ClassOTauOneEmpty.{u} p := by
  rintro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩
  obtain ⟨t₁', t₂', hP⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
  exact T5ClosureAbsorption.false_of_hasExchange_of_termination hp hW hk hV hO hτ
    (hEX hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ) hP.1.1 hP.1.2.1 hP.1.2.2 hP.2

/-- **Proposition 9.71.2, part 2, third claim** (Volume 9 of the handbook, Corollary 9.66.14, part 2, in the form of repair R9 of the referee report). (EX-O), with (TERM) at each field of (O) with `τ = 1` and (TERM) on all data of T5-R with `τ = 2`, gives that (O) is empty. -/
theorem classOEmpty_of_exchangeOnClassO_of_termination (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hEX : ExchangeOnClassO.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hT₂ : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p) : ClassOEmpty.{u} p :=
  classOEmpty_of_classOTauOneEmpty (classOTauOneEmpty_of_exchangeOnClassO_of_termination hEX hT)
    (T5HenselDescent.classOTwoEmpty_of_algebraicTypeTerminationTauTwo hTA hT₂)

/-- **Proposition 9.71.2, part 2, last claim** (Volume 9 of the handbook). Under the hypotheses of `classOEmpty_of_exchangeOnClassO_of_termination`, Part T5-R holds. -/
theorem propertyMSecondLevel_of_exchangeOnClassO_of_termination
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hEX : ExchangeOnClassO.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hT₂ : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p) : PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_iff_propertyMClassO.2
    (propertyMClassO_of_classOEmpty (classOEmpty_of_exchangeOnClassO_of_termination hTA hEX hT hT₂))

/-- **Proposition 9.71.2, part 3** (Volume 9 of the handbook). (EX-hgp) holds if and only if no field of (O) with `τ = 1` has a henselian good pair. Exchange fails at each henselian good pair of such a field (Proposition 9.66.13, part 1). -/
theorem exchangeHenselianGoodPair_iff (hTA : T5HenselDescent.TwoAgainstOne.{u} p) :
    ExchangeHenselianGoodPair.{u} p ↔ ClassOTauOneNoHenselianGoodPair.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ t₁' t₂' hP
    have hf := exchange_fails_of_isHenselianGoodPair hTA hp hW hk hV hO hτ hP
    exact hf.2.2 (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ t₁' t₂' hP hf.1 hf.2.1)
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hτ t₁' t₂' hP
    exact absurd hP (h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ t₁' t₂')

/-- **Proposition 9.71.2, part 4, a step** (Volume 9 of the handbook). (EX-hgp), with (TERM) at each field of (O) with `τ = 1`, gives that (O) has no field with `τ = 1`. -/
theorem classOTauOneEmpty_of_exchangeHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (h : ExchangeHenselianGoodPair.{u} p) :
    ClassOTauOneEmpty.{u} p := by
  rintro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ ⟨hO, hτ⟩
  obtain ⟨t₁', t₂', hP⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ
  exact (exchangeHenselianGoodPair_iff hTA).1 h hp k F Ω V W hW hk hV m x t₁ t₂ hO hτ t₁' t₂' hP

/-- **Proposition 9.71.2, part 4, first equivalence** (Volume 9 of the handbook). Under (TERM) at each field of (O) with `τ = 1`, (EX-O) and (EX-hgp) are equivalent. -/
theorem exchangeOnClassO_iff_exchangeHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ExchangeOnClassO.{u} p ↔ ExchangeHenselianGoodPair.{u} p :=
  ⟨exchangeHenselianGoodPair_of_exchangeOnClassO, fun h =>
    exchangeOnClassO_of_classOTauOneEmpty (classOTauOneEmpty_of_exchangeHenselianGoodPair hTA hT h)⟩

/-- **Proposition 9.71.2, part 4, second equivalence** (Volume 9 of the handbook). Under (TERM) at each field of (O) with `τ = 1`, (EX-O) holds if and only if (O) has no field with `τ = 1`. -/
theorem exchangeOnClassO_iff_classOTauOneEmpty'
    (hT : T5KindsTwoToFour.AlgebraicTypeTerminationClassOTauOne.{u} p) :
    ExchangeOnClassO.{u} p ↔ ClassOTauOneEmpty.{u} p :=
  ⟨fun h => classOTauOneEmpty_of_exchangeOnClassO_of_termination h hT,
    exchangeOnClassO_of_classOTauOneEmpty⟩

/-- **Proposition 9.71.2, part 6, second claim** (Volume 9 of the handbook). (EX-O) gives that each field of (O1) lies in (O1-bi). -/
theorem classOOneBiClosed_of_exchangeOnClassO (h : ExchangeOnClassO.{u} p) :
    ClassOOneBiClosed.{u} p :=
  exchangeClassONOne_iff_classOOneBiClosed.1 (exchangeClassONOne_of_exchangeOnClassO h)

end Main

end T5ExchangeForms

end Singularity
