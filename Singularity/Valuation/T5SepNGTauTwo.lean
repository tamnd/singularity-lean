/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5QThree
import Singularity.Valuation.T5QFChain
import Singularity.Valuation.T5SepOpen

/-!
# (SEP-NG) at `τ = 2` from (MG)₂ and the narrow free statement, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It reduces the leaf HR-NG2, the named statement `Singularity.T5SepNG.SeparableNoGoodPairTauTwo` ((SEP-NG) at `τ = 2`), to the statement (MG)₂ of Definition 9.113.8 of the handbook (Volume 9), and to the narrow statement (MG)₂^free of Definition 9.118.3, part 7, with the change of value basis (BC) of Corollary 9.118.10. It does not prove HR-NG2.

Let `(x, t₁, t₂)` be the data of T5-R for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `N₂` be the henselization of `F` in `Ω`.

* An NG base with `τ = 2` (the class `NG₂` of Section 9.113) is an NG base (`Singularity.T5SepNG.IsNGBase`) with `¬ HasTauOne`. It lies in cell 4 (`Singularity.T5SepOpen.isCellFour_of_isNGBase`).
* The class `X` (Definition 9.113.8, part 1) is the class of the fields of `NG₂` with M. `ClassXEmpty` says that `X` is empty. This is the statement "`X_x` is empty for each `x`" of Lemma 9.118.4, part 3.
* (MG)₂ (`MGTwo`, Definition 9.113.8, part 2): each datum of T5-R in cell 4 with `τ = 2` and M has an exchange pair. The Lean form also assumes that (C) fails. The handbook shows that (C) fails in cell 4 at `τ = 2` (Lemma 9.99.3, part 3), so the Lean form follows from the handbook form.
* Narrow (MG)₂^free (`NarrowMGTwoFree`, Definition 9.118.3, parts 5 and 7): for each field of `X`, `N₂` has a henselian good pair `HGP_y` (`IsHenselianGoodPairFor`) for some value basis `y ∈ N₂^m` (`IsValueBasisIn`).
* (BC) (`ChangeOfValueBasis`, Definition 9.118.3, part 9, and Corollary 9.118.10): at `τ = 2`, an `HGP_y` of `N₂` for a value basis `y ∈ N₂^m` gives a henselian good pair of `N₂` for the basis `x` of the data.

## The reduction

1. `isClassOTwo_or_hasPropertyM_of_isNGBase` (Theorem 9.113.9, part 3): an NG base with `τ = 2` lies in (O2), or M holds for it. It cannot do both (`Singularity.T5ClassO.not_isClassOTwo_of_hasPropertyM`).
2. `classXEmpty_of_mgTwo` (Corollary 9.113.10, part 3, and Lemma 9.118.4, part 3, one direction): (MG)₂ gives `X = ∅`, since an exchange pair gives a henselian good pair (`isHenselianGoodPair_of_isExchangePair`, from `Singularity.T5Termination.exists_termination_of_isExchangePair`).
3. `classXEmpty_of_narrowMGTwoFree` (Corollary 9.118.12, part 3, one direction): narrow (MG)₂^free and (BC) give `X = ∅`. Conversely `narrowMGTwoFree_of_classXEmpty`: `X = ∅` gives narrow (MG)₂^free.
4. `ngTwoEmpty_of_classXEmpty` (Corollary 9.113.10, part 1): if (O2) and `X` are empty, then each NG base has `τ = 1`.
5. `separableNoGoodPairTauTwo_of_ngTwoEmpty` (Remark 9.118.18): then (SEP-NG) at `τ = 2` holds, since it is vacuous.

So (SEP-NG) at `τ = 2` follows from (O2) = ∅ and (MG)₂ (`separableNoGoodPairTauTwo_of_mgTwo`), or from (O2) = ∅, narrow (MG)₂^free and (BC) (`separableNoGoodPairTauTwo_of_narrowMGTwoFree`). The hypothesis (O2) = ∅ is the leaf R-CP1 (`Singularity.T5ClassO.ClassOTwoEmpty`), which Target T5 already assumes (`Singularity.T5QThree.targetT5_of_classORBiM'` and `Singularity.T5QFChain.targetT5_of_qfChainChoices'`). So `targetT5_of_mgTwo` and `targetT5_of_narrowMGTwoFree` replace the leaf HR-NG2 by (MG)₂, or by narrow (MG)₂^free and (BC).

## Status of the named statements

* `MGTwo`, `ClassXEmpty` and `NarrowMGTwoFree` are research-open. No member of `X` is known, and no proof that `X` is empty is known (Section 9.113 of the handbook).
* `ChangeOfValueBasis` is proved in the handbook (Corollary 9.118.10, from Theorem 9.118.9, checked by a referee report, with full `p`-degree at `τ = 2` from Lemma 9.118.1), but not in Lean (formalization-open). The Lean form is the case of the data of T5-R with `τ = 2`. Its hypothesis asks the transcendence of `s₂` over `k(y, s₁)`, as the handbook does, and its conclusion is a henselian good pair in the Lean sense, which drops this transcendence. So the Lean form follows from the handbook form.

## What is not proved

* The converse of step 2, "(MG)₂ follows from `X = ∅`", needs Theorem 9.113.9, part 2 (a henselian good pair gives an exchange pair in cell 4, from Corollary 9.60.7). It is not in Lean.
* The inclusion (O2) ⊆ `NG₂` (Lemma 9.99.3, part 3) is not in Lean.
* HR-NG2, (MG)₂ and narrow (MG)₂^free themselves.

## References

* Volume 9, Section 9.113 of the handbook (Definition 9.113.8, Theorem 9.113.9, Corollary 9.113.10).
* Volume 9, Section 9.118 of the handbook (Definition 9.118.3, Lemma 9.118.4, Corollary 9.118.10, Corollary 9.118.12, Remark 9.118.18).
* Volume 9, Section 9.99 of the handbook (Definition 9.99.1, Question 9.99.19).
-/

open IntermediateField

universe u

namespace Singularity

namespace T5SepNGTauTwo

open T1DescentAssembly T5Bridge T5Assembly T5Termination T5TermSepHR T5ClassO T5ExchangeTauOne
  T5CellThree T5SepNG T5SepOpen

/-! ### Value bases and henselian good pairs for a value basis -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (F) in
/-- **A value basis in `N`** (Volume 9, Section 9.118, Notation, of the handbook). The elements `y i` lie in `N` and are not `0`, their values are values of elements of `F`, and they form a basis of the value group of `F`: each value of `F` is a monomial in the values of `y`, with unique exponents. -/
def IsValueBasisIn (W : ValuationSubring Ω) (N : IntermediateField k Ω) {m : ℕ} (y : Fin m → Ω) :
    Prop :=
  (∀ i, y i ∈ N) ∧ (∀ i, y i ≠ 0) ∧
    (∀ i, ∃ f : F, W.valuation (algebraMap F Ω f) = W.valuation (y i)) ∧
    (∀ f : F, f ≠ 0 → ∃ n : Fin m → ℤ,
      W.valuation (algebraMap F Ω f) = ∏ i, W.valuation (y i) ^ n i) ∧
    ∀ n : Fin m → ℤ, ∏ i, W.valuation (y i) ^ n i = 1 → n = 0

variable (k F) in
/-- **A henselian good pair for a value basis `y`** (`HGP_y`, Volume 9, Definition 9.118.3, part 1, of the handbook). The elements `s₁, s₂` lie in `N₂`, `s₂` is transcendental over `k(y, s₁)`, `N₂` is the henselization of `k(y, s₁, s₂)`, and `s₂` is good over the henselization of `k(y, s₁)`. -/
def IsHenselianGoodPairFor (W : ValuationSubring Ω) {m : ℕ} (y : Fin m → Ω) (s₁ s₂ : Ω) : Prop :=
  s₁ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    s₂ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    Transcendental (adjoin k (insert s₁ (Set.range y))) s₂ ∧
    IsHenselizationIn W.valuation (adjoin k (insert s₂ (insert s₁ (Set.range y))))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) ∧
    IsGoodOver W (henselization W.valuation (adjoin k (insert s₁ (Set.range y)))) s₂

/-- For the basis `x` of the data, an `HGP_x` is a henselian good pair (Definition 9.118.3, part 1, last sentence). -/
theorem IsHenselianGoodPairFor.isHenselianGoodPair {W : ValuationSubring Ω} {m : ℕ}
    {x : Fin m → F} {s₁ s₂ : Ω} (h : IsHenselianGoodPairFor k F W (algebraMap F Ω ∘ x) s₁ s₂) :
    IsHenselianGoodPair k W x s₁ s₂ :=
  ⟨⟨h.1, h.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

end Words

/-! ### The statements -/

section Statements

/-- **The statement (MG)₂** (Volume 9, Definition 9.113.8, part 2, of the handbook). Each datum of T5-R in cell 4 with `τ = 2` for which M holds has an exchange pair. The Lean form also assumes that (C) fails, which the handbook proves in this case (Lemma 9.99.3, part 3).

This is a definition of a proposition, not an axiom. It is open. -/
def MGTwo (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        (∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) →
        (¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) →
        ¬ HasTauOne k W x t₁ t₂ → HasPropertyM k V →
          ∃ u : F, ∃ v : Ω, IsExchangePair k W x u v

/-- **The class `X` is empty** (Volume 9, Definition 9.113.8, part 1, and Lemma 9.118.4, part 3, of the handbook). No NG base with `τ = 2` has M.

This is a definition of a proposition, not an axiom. It is open. -/
def ClassXEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsNGBase k V W x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ → ¬ HasPropertyM k V

/-- **The class `NG₂` is empty** (Volume 9, Corollary 9.113.10, part 1, of the handbook). Each NG base has `τ = 1`. By Corollary 9.113.10, part 1, this is (TERM) at `τ = 2`.

This is a definition of a proposition, not an axiom. It is open. -/
def NGTwoEmpty (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsNGBase k V W x t₁ t₂ → HasTauOne k W x t₁ t₂

/-- **Narrow (MG)₂^free** (Volume 9, Definition 9.118.3, parts 5 and 7, of the handbook). The narrow free class is empty: for each field of `X` (an NG base with `τ = 2` and M), the henselization `N₂` has a henselian good pair `HGP_y` for some value basis `y ∈ N₂^m`.

This is a definition of a proposition, not an axiom. It is open. -/
def NarrowMGTwoFree (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsNGBase k V W x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ → HasPropertyM k V →
          ∃ y : Fin m → Ω,
            IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
              y ∧
            ∃ s₁ s₂ : Ω, IsHenselianGoodPairFor k F W y s₁ s₂

/-- **The change of value basis (BC) at `τ = 2`** (Volume 9, Definition 9.118.3, part 9, and Corollary 9.118.10, of the handbook, for the data of T5-R with `τ = 2`, which have full `p`-degree by Lemma 9.118.1). If `N₂` has an `HGP_y` for a value basis `y ∈ N₂^m`, then `N₂` has a henselian good pair for the basis `x` of the data.

This is a definition of a proposition, not an axiom. It is proved in the handbook (Corollary 9.118.10, from Theorem 9.118.9), but not in Lean. -/
def ChangeOfValueBasis (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        ¬ HasTauOne k W x t₁ t₂ → ∀ y : Fin m → Ω,
          IsValueBasisIn F W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            y →
          ∀ s₁ s₂ : Ω, IsHenselianGoodPairFor k F W y s₁ s₂ →
            ∃ u v : Ω, IsHenselianGoodPair k W x u v

end Statements

/-! ### The NG bases with `τ = 2` -/

section Bases

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Theorem 9.113.9, part 3** (Volume 9 of the handbook). An NG base with `τ = 2` lies in (O2), or M holds for it. It lies in cell 4 and (C) fails. If it has no datum of Theorem 9.4.6, it lies in (O2). If it has one, M holds (Theorem 9.10.16, part 1). -/
theorem isClassOTwo_or_hasPropertyM_of_isNGBase (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hB : IsNGBase k V W x t₁ t₂) (hτ : ¬ HasTauOne k W x t₁ t₂) :
    IsClassOTwo k V W x t₁ t₂ ∨ HasPropertyM k V := by
  obtain ⟨hlam, ha, hno⟩ := isCellFour_of_isNGBase hW hk hV hB
  by_cases hD : IsDescentDatum k F W
  · exact Or.inr (hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hB.1 (Or.inr hD))
  · exact Or.inl ⟨⟨hB.1, hlam, ha, hno, hB.2.1, hD⟩, hτ⟩

omit [IsAlgClosed k] in
/-- **Theorem 9.113.9, part 3, the union is disjoint.** A field of (O2) does not have M. -/
theorem not_isClassOTwo_and_hasPropertyM (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) : ¬ (IsClassOTwo k V W x t₁ t₂ ∧ HasPropertyM k V) := fun h =>
  not_isClassOTwo_of_hasPropertyM hW hV h.2 h.1

omit [IsAlgClosed k] in
/-- **An exchange pair gives a henselian good pair** (Volume 9, Theorem 9.113.9, part 2, one direction, of the handbook). This is `Singularity.T5Termination.exists_termination_of_isExchangePair`. -/
theorem isHenselianGoodPair_of_isExchangePair (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {u : F} {v : Ω} (hpair : IsExchangePair k W x u v) :
    ∃ u v : Ω, IsHenselianGoodPair k W x u v := by
  obtain ⟨t₁', h₁, t₂', h₂, hH, hg⟩ := exists_termination_of_isExchangePair hW hV hpair
  exact ⟨t₁', t₂', ⟨h₁, h₂, hH⟩, hg⟩

/-- **An NG base with (MG)₂ has no M** (Volume 9, Corollary 9.113.10, part 3, of the handbook). An NG base with `τ = 2` lies in cell 4 and (C) fails. With M, (MG)₂ would give an exchange pair, so a henselian good pair, and an NG base has none. -/
theorem not_hasPropertyM_of_isNGBase_of_mgTwo (hMG : MGTwo.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hB : IsNGBase k V W x t₁ t₂) (hτ : ¬ HasTauOne k W x t₁ t₂) :
    ¬ HasPropertyM k V := fun hM => by
  obtain ⟨hlam, ha, hno⟩ := isCellFour_of_isNGBase hW hk hV hB
  obtain ⟨u, v, hpair⟩ := hMG hp k F Ω V W hW hk hV m x t₁ t₂ hB.1 hlam ha hno hB.2.1 hτ hM
  exact hB.2.2 (isHenselianGoodPair_of_isExchangePair hW hV hpair)

end Bases

/-! ### The reduction -/

section Reduction

variable {p : ℕ}

/-- **(MG)₂ gives `X = ∅`** (Volume 9, Lemma 9.118.4, part 3, and Corollary 9.113.10, part 3, one direction, of the handbook). -/
theorem classXEmpty_of_mgTwo (hMG : MGTwo.{u} p) : ClassXEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB hτ
  exact not_hasPropertyM_of_isNGBase_of_mgTwo hMG hp hW hk hV hB hτ

/-- **Narrow (MG)₂^free and (BC) give `X = ∅`** (Volume 9, Corollary 9.118.12, part 3, one direction, of the handbook). For a field of `X`, narrow (MG)₂^free gives an `HGP_y` for some value basis `y`, and (BC) moves it to the basis `x`. An NG base has no henselian good pair. -/
theorem classXEmpty_of_narrowMGTwoFree (hBC : ChangeOfValueBasis.{u} p)
    (hN : NarrowMGTwoFree.{u} p) : ClassXEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB hτ hM
  obtain ⟨y, hy, s₁, s₂, hs⟩ := hN hp k F Ω V W hW hk hV m x t₁ t₂ hB hτ hM
  exact hB.2.2 (hBC hp k F Ω V W hW hk hV m x t₁ t₂ hB.1 hτ y hy s₁ s₂ hs)

/-- **`X = ∅` gives narrow (MG)₂^free**: the narrow free class is a subclass of `X` (Definition 9.118.3, part 5). -/
theorem narrowMGTwoFree_of_classXEmpty (hX : ClassXEmpty.{u} p) : NarrowMGTwoFree.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB hτ hM
  exact (hX hp k F Ω V W hW hk hV m x t₁ t₂ hB hτ hM).elim

/-- **Corollary 9.118.12, part 3, in Lean** (Volume 9 of the handbook). Under (BC), `X = ∅` if and only if narrow (MG)₂^free holds. -/
theorem classXEmpty_iff_narrowMGTwoFree (hBC : ChangeOfValueBasis.{u} p) :
    ClassXEmpty.{u} p ↔ NarrowMGTwoFree.{u} p :=
  ⟨narrowMGTwoFree_of_classXEmpty, classXEmpty_of_narrowMGTwoFree hBC⟩

/-- **(O2) = ∅ and `X = ∅` give `NG₂ = ∅`** (Volume 9, Theorem 9.113.9, part 3, and Corollary 9.113.10, part 1, of the handbook). -/
theorem ngTwoEmpty_of_classXEmpty (hO2 : ClassOTwoEmpty.{u} p) (hX : ClassXEmpty.{u} p) :
    NGTwoEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB
  by_contra hτ
  rcases isClassOTwo_or_hasPropertyM_of_isNGBase hp hW hk hV hB hτ with hO | hM
  · exact hO2 hp k F Ω V W hW hk hV m x t₁ t₂ hO
  · exact hX hp k F Ω V W hW hk hV m x t₁ t₂ hB hτ hM

/-- **`NG₂ = ∅` gives `X = ∅`**, since `X ⊆ NG₂`. -/
theorem classXEmpty_of_ngTwoEmpty (h : NGTwoEmpty.{u} p) : ClassXEmpty.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB hτ _
  exact hτ (h hp k F Ω V W hW hk hV m x t₁ t₂ hB)

/-- **Under (O2) = ∅, `X = ∅` if and only if `NG₂ = ∅`** (Volume 9, Corollary 9.113.10, part 1, of the handbook). -/
theorem classXEmpty_iff_ngTwoEmpty (hO2 : ClassOTwoEmpty.{u} p) :
    ClassXEmpty.{u} p ↔ NGTwoEmpty.{u} p :=
  ⟨ngTwoEmpty_of_classXEmpty hO2, classXEmpty_of_ngTwoEmpty⟩

/-- **`NG₂ = ∅` gives (SEP-NG) at `τ = 2`** (Volume 9, Remark 9.118.18, of the handbook). The statement is vacuous: no NG base has `τ = 2`. -/
theorem separableNoGoodPairTauTwo_of_ngTwoEmpty (h : NGTwoEmpty.{u} p) :
    SeparableNoGoodPairTauTwo.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hB hτ
  exact (hτ (h hp k F Ω V W hW hk hV m x t₁ t₂ hB)).elim

/-- **(SEP-NG) at `τ = 2` from (O2) = ∅ and `X = ∅`.** -/
theorem separableNoGoodPairTauTwo_of_classXEmpty (hO2 : ClassOTwoEmpty.{u} p)
    (hX : ClassXEmpty.{u} p) : SeparableNoGoodPairTauTwo.{u} p :=
  separableNoGoodPairTauTwo_of_ngTwoEmpty (ngTwoEmpty_of_classXEmpty hO2 hX)

/-- **(SEP-NG) at `τ = 2` from (O2) = ∅ and (MG)₂** (Volume 9, Corollary 9.113.10 and Remark 9.118.18, of the handbook). -/
theorem separableNoGoodPairTauTwo_of_mgTwo (hO2 : ClassOTwoEmpty.{u} p) (hMG : MGTwo.{u} p) :
    SeparableNoGoodPairTauTwo.{u} p :=
  separableNoGoodPairTauTwo_of_classXEmpty hO2 (classXEmpty_of_mgTwo hMG)

/-- **(SEP-NG) at `τ = 2` from (O2) = ∅, narrow (MG)₂^free and (BC)** (Volume 9, Corollary 9.118.12, part 3, and Remark 9.118.18, of the handbook). -/
theorem separableNoGoodPairTauTwo_of_narrowMGTwoFree (hO2 : ClassOTwoEmpty.{u} p)
    (hBC : ChangeOfValueBasis.{u} p) (hN : NarrowMGTwoFree.{u} p) :
    SeparableNoGoodPairTauTwo.{u} p :=
  separableNoGoodPairTauTwo_of_classXEmpty hO2 (classXEmpty_of_narrowMGTwoFree hBC hN)

end Reduction

/-! ### Target T5 with HR-NG2 replaced -/

section Top

variable {p : ℕ}

open T5QThree T5RSplit in
/-- **Target T5 with the leaf HR-NG2 replaced by (MG)₂.** This is `Singularity.T5QFChain.targetT5_of_qfChainChoices'` (Target T5 from the leaves, with the corrected leaf `QFChainChoices` for R-L9100) with (SEP-NG) at `τ = 2` from `separableNoGoodPairTauTwo_of_mgTwo`. The leaf (O2) = ∅ is used twice.

This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_mgTwo (hO2 : ClassOTwoEmpty.{u} p) (hQ3 : ClassQThreeEmpty.{u} p)
    (hR : ClassORBiM.{u} p) (hQF : T5QFChain.QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : SeparableCellTwo.{u} p) (hMG : MGTwo.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  T5QFChain.targetT5_of_qfChainChoices' hO2 hQ3 hR hQF h5 hCC hS
    (separableNoGoodPairTauTwo_of_mgTwo hO2 hMG)

open T5QThree T5RSplit in
/-- **Target T5 with the leaf HR-NG2 replaced by narrow (MG)₂^free and (BC).** This is `Singularity.T5QFChain.targetT5_of_qfChainChoices'` (Target T5 from the leaves, with the corrected leaf `QFChainChoices` for R-L9100) with (SEP-NG) at `τ = 2` from `separableNoGoodPairTauTwo_of_narrowMGTwoFree`.

This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_narrowMGTwoFree (hO2 : ClassOTwoEmpty.{u} p) (hQ3 : ClassQThreeEmpty.{u} p)
    (hR : ClassORBiM.{u} p) (hQF : T5QFChain.QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : SeparableCellTwo.{u} p) (hBC : ChangeOfValueBasis.{u} p)
    (hN : NarrowMGTwoFree.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  T5QFChain.targetT5_of_qfChainChoices' hO2 hQ3 hR hQF h5 hCC hS
    (separableNoGoodPairTauTwo_of_narrowMGTwoFree hO2 hBC hN)

end Top

end T5SepNGTauTwo

end Singularity
