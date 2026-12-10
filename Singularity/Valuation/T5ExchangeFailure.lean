/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeForms

/-!
# A field where exchange fails, and the failure of (TERM), for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the parts of Section 9.71 of the handbook (Volume 9), "The exchange property and a field where it fails", that come after the construction of the field `F_ex` of Setting 9.71.6: the conclusions of Theorem 9.71.8, parts 3, 5, 6 and 7, of Theorem 9.71.9, part 4, and of Corollary 9.71.11. It also formalizes the main result of the referee report on the field (report `t5-referee-mfex-core`): `F_ex` has no henselian good pair. So `F_ex` lies in cell 4, and the statements (TERM) (`Singularity.T5Assembly.AlgebraicTypeTermination`), (TERM) on cell 4 (`Singularity.T5Termination.AlgebraicTypeTerminationCellFour`) and SLE (`Singularity.T5Assembly.SecondLevelExchange`) are false.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

## The properties of the field

The construction of `F_ex` (Setting 9.71.6 and the eleven steps of the proof of Theorem 9.71.8) is a tower of additive polynomials in a field of Hahn series. It is not in Lean. This file states the properties of `F_ex` that the proofs use, as the predicate `IsExchangeFailureField`:

* (F1) `t₂ ∉ cl(t₁)` (Theorem 9.71.8, part 3);
* (F2) `F ⊆ cl(t₂)` (Theorem 9.71.8, part 6);
* (F3) `[A(E) : N(E)] = ∞` for `E = k(x, t₁)`, in the form `IsAlgebraicPartInfinite`: for each `a ∈ N₂` algebraic over `E` there is `z ∈ N₂` algebraic over `E` with `z ∉ h(E(a))` (Theorem 9.71.8, part 5);
* (F4) the closure form (C) fails for each `t ∈ Ω` (Theorem 9.71.9, part 4);

together with the data of T5-R and `λ₁ < ∞` (Theorem 9.71.8, part 4). The statement `ExchangeFailureFieldExists` says that some data have these properties. It carries the construction of `F_ex`, so it carries the main content of Part B of Section 9.71.

## Main results

* `not_isHenselianGoodPair` and `not_exists_isHenselianGoodPair`: a field with the properties (F1) to (F4) has no henselian good pair. This is the main result of the referee report. It uses Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`) and Theorem 9.4.10, part A4 (`HenselizationRelAlgClosed`) as hypotheses.
* `not_isGeneratingGoodPair`, `isAlgebraicApproximationType` and `isCellFour`: the field lies in cell 4 (Corollary 9.71.11, part 1, made exact by the report).
* `hasTauOne`, `not_isBiClosed`, `isClassOOne_of_isClassO` and `exchangeFailsAt`: Theorem 9.71.8, parts 6 and 7, from (F1) and (F2).
* `isClassO_iff_not_isDescentDatum`: Corollary 9.71.11, part 3, in the form "(O) if and only if no datum of Theorem 9.4.6".
* `hasPropertyM_of_classOOneBiClosed`, `hasPropertyM_of_classONOne`, `hasPropertyM_of_exchangeOnClassO` and `hasPropertyM_of_exchangeClassONOne`: Corollary 9.71.11, part 4.
* `not_exchangeUnrestricted` and `not_exchangeAll`: Proposition 9.71.2, part 5, from `ExchangeFailureFieldExists` only.
* `not_algebraicTypeTerminationCellFour`, `not_algebraicTypeTermination` and `not_secondLevelExchange`: (TERM) on cell 4, (TERM) and SLE are false, from `ExchangeFailureFieldExists`, `TwoAgainstOne` and `HenselizationRelAlgClosed`.

## What is not proved

* The construction of `F_ex` and the proofs of (F1) to (F4) (Theorems 9.71.8 to 9.71.10) are not in this file. They are in the hypothesis `ExchangeFailureFieldExists`. This statement is proved in `Singularity.T5ExchangeFailureHahn.exchangeFailureFieldExists_holds`.
* Theorem 9.4.10, part A4 (`HenselizationRelAlgClosed`), and Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`). Part A4 is a result of the handbook itself, not of the literature: the handbook takes only part A3 of Theorem 9.4.10 from [KV, Lemmas 10.2 and 10.6, with Corollary 8.3]. Theorem 9.8.4 is proved in `Singularity.T5TwoAgainstOne` (`twoAgainstOne_holds`). Part A4 is proved in `Singularity.T5HenselRelAlg.henselizationRelAlgClosed_holds`, and `Singularity.T5Unconditional` states the results of this file with no named hypothesis.
* The step from the degree statement `[A(E) : N(E)] = ∞` to (F3). It uses `h(E(a)) = N(E)(a)` for `a` algebraic over `E`.

## References

* The handbook, Volume 9, Section 9.71 (Theorems 9.71.8 to 9.71.10, Corollary 9.71.11), Section 9.4 (Theorem 9.4.10), Section 9.8 and Section 9.66.
* The referee report `t5-referee-mfex-core` on the field `F_ex`.
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5ExchangeFailure

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5KindsTwoToFour T5ExchangeForms

universe u

/-! ### Algebraic dependence -/

section Algebraic

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- An element of `T` is algebraic over `k(T)`. -/
theorem isAlgebraic_of_mem {T : Set Ω} {z : Ω} (hz : z ∈ T) : IsAlgebraic (adjoin k T) z :=
  isAlgebraic_algebraMap (⟨z, subset_adjoin k T hz⟩ : adjoin k T)

/-- **The transitivity of algebraic dependence.** If each element of `T` is algebraic over `k(S)` and `z` is algebraic over `k(T)`, then `z` is algebraic over `k(S)`. -/
theorem isAlgebraic_of_forall {S T : Set Ω} {z : Ω} (hT : ∀ y ∈ T, IsAlgebraic (adjoin k S) y)
    (hz : IsAlgebraic (adjoin k T) z) : IsAlgebraic (adjoin k S) z := by
  rw [isAlgebraic_adjoin_iff_mem_closure] at hz ⊢
  exact Matroid.closure_subset_closure_of_subset_closure
    (fun y hy => (isAlgebraic_adjoin_iff_mem_closure (k := k) S y).1 (hT y hy)) hz

end Algebraic

/-! ### The properties of the field -/

section Defs

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k F) in
/-- **The algebraic part of `N₂` over `E` is infinite over `h(E)`** (Volume 9, Theorem 9.71.8, part 5, of the handbook). For each `a ∈ N₂` algebraic over `E`, there is `z ∈ N₂` algebraic over `E` with `z ∉ h(E(a))`. This is the form of `[A(E) : N(E)] = ∞` that the proofs use, with `A(E) = N₂ ∩ E^ac` and `N(E) = h(E)`: since `h(E(a)) = N(E)(a)` is finite over `N(E)`, it does not contain `A(E)`. -/
def IsAlgebraicPartInfinite (W : ValuationSubring Ω) (E : IntermediateField k Ω) : Prop :=
  ∀ a ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange, IsAlgebraic E a →
    ∃ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      IsAlgebraic E z ∧ z ∉ henselization W.valuation (E ⊔ adjoin k {a})

variable (k) in
/-- **A field where exchange fails** (Volume 9, Setting 9.71.6 and Theorems 9.71.8 and 9.71.9 of the handbook). The data of T5-R with `λ₁ < ∞`, and:

* (F1) `ι t₂ ∉ cl(t₁)` (Theorem 9.71.8, part 3);
* (F2) `F ⊆ cl(t₂)` (Theorem 9.71.8, part 6);
* (F3) the algebraic part of `N₂` over `k(x, t₁)` is infinite over its henselization (Theorem 9.71.8, part 5);
* (F4) the closure form (C) fails for each `t ∈ Ω` (Theorem 9.71.9, part 4). -/
def IsExchangeFailureField (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ}
    (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsRationalSecondLevel k V x t₁ t₂ ∧ HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∧
    ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂) ∧
    IsInClosure k F W (baseIn k Ω x t₂) ∧
    IsAlgebraicPartInfinite k F W (baseIn k Ω x t₁) ∧
    ¬ ∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t

end Defs

/-- **The henselization is relatively algebraically closed** (Volume 9, Theorem 9.4.10, part A4, of the handbook). Let the distance of `η` from `B` be finite, and let the approximation type of `η` over `B` be transcendental. Then `h(B)` is relatively algebraically closed in `h(B(η))`: each element of `h(B(η))` that is algebraic over `B` lies in `h(B)`.

This is a definition of a proposition, not an axiom. It is a result of the handbook itself (Theorem 9.4.10, part A4), not of the literature; the handbook takes only part A3 of Theorem 9.4.10 from [KV, Lemmas 10.2 and 10.6, with Corollary 8.3]. It is proved in `Singularity.T5HenselRelAlg.henselizationRelAlgClosed_holds`. -/
def HenselizationRelAlgClosed (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (B : IntermediateField k Ω) (η : Ω), HasFiniteDistance W B η →
        HasTranscendentalApproximationType W B η →
          ∀ z ∈ henselization W.valuation (B ⊔ adjoin k {η}), IsAlgebraic B z →
            z ∈ henselization W.valuation B

/-- **The field `F_ex` exists** (Volume 9, Setting 9.71.6 and Theorems 9.71.8 and 9.71.9 of the handbook). There are data of T5-R with `λ₁ < ∞` and the properties (F1) to (F4) of `IsExchangeFailureField`.

This is a definition of a proposition, not an axiom. It carries the construction of `F_ex` by a tower of additive polynomials, which is the main content of Part B of Section 9.71. It is not in Lean. -/
def ExchangeFailureFieldExists (p : ℕ) : Prop :=
  ∃ (k F Ω : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (_ : Field F)
    (_ : Algebra k F) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra F Ω)
    (_ : Algebra.IsAlgebraic F Ω) (_ : Algebra k Ω) (_ : IsScalarTower k F Ω)
    (V : ValuationSubring F) (W : ValuationSubring Ω) (m : ℕ) (x : Fin m → F) (t₁ t₂ : F),
    W.comap (algebraMap F Ω) = V ∧ (∀ a : k, algebraMap k F a ∈ V) ∧ ringKrullDim V = 1 ∧
      IsExchangeFailureField k V W x t₁ t₂

/-! ### The field has no henselian good pair -/

section Field

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **The field has no henselian good pair** (the referee report on `F_ex`, the main result). Let `F` have the properties (F1) to (F4). Then `N₂` has no henselian good pair.

Let `(a, b)` be one, so `N₂ = h(K₀(a, b))` and `b` is good over `h(K₀(a))`. By (F4) and Lemma 9.11.8, `b ∉ cl(a)`, so the type of `b` over `K₀(a)` is transcendental. Put `σ = ι t₁` and `s = ι t₂`, and `E = K₀(σ)`.

* If `a` is algebraic over `E`, then `a` is transcendental over `K₀` (otherwise `s` is algebraic over `E`), and `σ` is algebraic over `K₀(a)`. By (F3) there is `z ∈ N₂` algebraic over `E`, so over `K₀(a)`, with `z ∉ h(E(a))`. But `z ∈ N₂ ⊆ h(K₀(a)(b))`, and Theorem 9.4.10, part A4, gives `z ∈ h(K₀(a)) ⊆ h(E(a))`.
* If `a` is transcendental over `E`, then `s` is algebraic over `K₀(σ, a)`. By (F2), `σ, a ∈ cl(s)`, and Theorem 9.8.4 gives `σ ∈ cl(a)` or `a ∈ cl(σ)`. In the first case `s ∈ cl(a)`, so `N₂ ⊆ cl(a)` and `b ∈ cl(a)`. In the second case `s ∈ cl(σ)`, against (F1). -/
theorem not_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) {a b : Ω} (hP : IsHenselianGoodPair k W x a b) :
    False := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by
    rw [hW]
    exact hV
  obtain ⟨hd, -, hF1, hF2, hF3, hF4⟩ := hE
  have hFR := fieldRange_eq_baseIn_sup (k := k) (Ω := Ω) hd.2.2.2.2.2.2
  have hσtr := T5SettingS.transcendental_baseIn (Ω := Ω) hk hd
  have hstr := T5Termination.transcendental_baseIn (Ω := Ω) hk hd
  rw [T5SettingS.baseIn_eq] at hF1 hF2 hF3 hFR hσtr hstr
  rw [← T5Exchange.adjoin_insert_eq_sup] at hFR
  set X := Set.range (algebraMap F Ω ∘ x) with hX
  set σ := algebraMap F Ω t₁ with hσ
  set s := algebraMap F Ω t₂ with hs
  have ha : a ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := hP.1.1
  have hb : b ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := hP.1.2.1
  -- `N₂ ⊆ cl(s)`.
  have hN : ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      MemClosure W (adjoin k (insert s X)) z := fun z hz => memClosure_of_isInClosure hW hV hF2 hz
  -- `N₂ ⊆ h(K₀(a, b))`.
  have hNle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (adjoin k (insert b (insert a X))) :=
    (hP.1.2.2.unique (isHenselizationIn_henselization W.valuation _)).le
  have hNalg : ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      IsAlgebraic (adjoin k (insert b (insert a X))) z := fun z hz =>
    T5ExchangeBase.isAlgebraic_of_mem_henselization W (hNle hz)
  have hFalg : ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      IsAlgebraic (adjoin k (insert s (insert σ X))) z := fun z hz => by
    have h := T5ExchangeBase.isAlgebraic_of_mem_henselization W hz
    rwa [hFR] at h
  have hσtr' : Transcendental (adjoin k X) σ := fun h =>
    hσtr (T1Perturbation.isAlgebraic_of_le (adjoin_le_adjoin_insert s X) h)
  -- `b ∉ cl(a)`, so `b` has a finite distance from `K₀(a)` and a transcendental type over it.
  have hbcl : ¬ MemClosure W (adjoin k (insert a X)) b := fun h =>
    hF4 ⟨a, isCompleteOverFirstLevelIn_of_memClosure hW hV hd hP h⟩
  have hfd : HasFiniteDistance W (adjoin k (insert a X)) b := by
    obtain ⟨y, hy, hle⟩ := not_not.1 hbcl
    exact ⟨y, hy, fun c hc => hle c (isAlgebraic_algebraMap (⟨c, hc⟩ : adjoin k (insert a X)))⟩
  have htt : HasTranscendentalApproximationType W (adjoin k (insert a X)) b :=
    ((isGoodOver_henselization_iff hdim _ b).2 hP.2).resolve_left (not_not.2 hfd)
  by_cases haE : IsAlgebraic (adjoin k (insert σ X)) a
  · -- `a` is transcendental over `K₀`.
    have hat : Transcendental (adjoin k X) a := by
      intro hax
      have hσb : IsAlgebraic (adjoin k (insert b X)) σ := by
        refine isAlgebraic_of_forall (fun y hy => ?_) (hNalg σ (algebraMap_mem_henselization' t₁))
        rcases hy with hy | hy | hy
        · rw [hy]
          exact isAlgebraic_of_mem (Set.mem_insert _ _)
        · rw [hy]
          exact T1Perturbation.isAlgebraic_of_le (adjoin_le_adjoin_insert b X) hax
        · exact isAlgebraic_of_mem (Set.mem_insert_of_mem _ hy)
      have hbσ : IsAlgebraic (adjoin k (insert σ X)) b :=
        isAlgebraic_insert_of_isAlgebraic_insert hσb hσtr'
      refine hstr (isAlgebraic_of_forall (fun y hy => ?_)
        (hNalg s (algebraMap_mem_henselization' t₂)))
      rcases hy with hy | hy | hy
      · rw [hy]
        exact hbσ
      · rw [hy]
        exact T1Perturbation.isAlgebraic_of_le (adjoin_le_adjoin_insert σ X) hax
      · exact isAlgebraic_of_mem (Set.mem_insert_of_mem _ hy)
    -- `σ` is algebraic over `K₀(a)`.
    have hσa : IsAlgebraic (adjoin k (insert a X)) σ :=
      isAlgebraic_insert_of_isAlgebraic_insert haE hat
    obtain ⟨z, hzN, hzE, hzn⟩ := hF3 a ha haE
    have hzK : IsAlgebraic (adjoin k (insert a X)) z := by
      refine isAlgebraic_of_forall (fun y hy => ?_) hzE
      rcases hy with hy | hy
      · rw [hy]
        exact hσa
      · exact isAlgebraic_of_mem (Set.mem_insert_of_mem _ hy)
    have hzb : z ∈ henselization W.valuation (adjoin k (insert a X) ⊔ adjoin k {b}) := by
      rw [← T5Exchange.adjoin_insert_eq_sup]
      exact hNle hzN
    have hzh := hA4 hp k F Ω V W hW hk hV _ b hfd htt z hzb hzK
    refine hzn (henselization_mono ?_ hzh)
    rw [← T5Exchange.adjoin_insert_eq_sup]
    refine adjoin_le_iff.2 (fun y hy => subset_adjoin k _ ?_)
    rcases hy with hy | hy
    · rw [hy]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)
  · -- `s` is algebraic over `K₀(σ, a)`.
    have hsa : IsAlgebraic (adjoin k (insert a (insert σ X))) s :=
      isAlgebraic_insert_of_isAlgebraic_insert (hFalg a ha) haE
    rcases hTA hp k F Ω V W hW hk hV m x σ a s (hN σ (algebraMap_mem_henselization' t₁))
        (hN a ha) with h | h
    · -- `σ ∈ cl(a)`, so `s ∈ cl(a)` and `b ∈ cl(a)`.
      have hsa' : MemClosure W (adjoin k (insert a X)) s :=
        memClosure_of_memClosure_insert h le_rfl
          (memClosure_of_isAlgebraic' (by rw [Set.insert_comm σ a X]; exact hsa))
      exact hbcl (memClosure_of_memClosure_insert hsa' (adjoin_le_adjoin_insert a X) (hN b hb))
    · -- `a ∈ cl(σ)`, so `s ∈ cl(σ)`.
      exact hF1 (memClosure_of_memClosure_insert h le_rfl (memClosure_of_isAlgebraic' hsa))

/-- **The field has no henselian good pair** (the referee report on `F_ex`). -/
theorem not_exists_isHenselianGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) : ¬ ∃ a b : Ω, IsHenselianGoodPair k W x a b :=
  fun ⟨_, _, hP⟩ => not_isHenselianGoodPair hTA hA4 hp hW hk hV hE hP

/-- **No good pair generates the field** (the referee report on `F_ex`). A good pair that generates `F` gives a henselian good pair (Proposition H8.4, part 2). -/
theorem not_isGeneratingGoodPair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) (u v : F) : ¬ IsGeneratingGoodPair k V x u v :=
  fun h => by
    obtain ⟨a, ha, b, hb, hN, hg⟩ := exists_termination_of_isGeneratingGoodPair (W := W) hW hV h
    exact not_isHenselianGoodPair hTA hA4 hp hW hk hV hE ⟨⟨ha, hb, hN⟩, hg⟩

/-- **The type of `t₂` over `k(x, t₁)` is algebraic** (Volume 9, Corollary 9.71.11, part 1, of the handbook). If the type is not algebraic, then `(t₁, t₂)` is a good pair that generates `F`. -/
theorem isAlgebraicApproximationType (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) :
    IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ := by
  by_contra hnot
  exact not_isGeneratingGoodPair hTA hA4 hp hW hk hV hE t₁ t₂
    ⟨hE.1.2.2.2.2.1, Or.inr (hasTranscendentalApproximationType_secondLevel hE.1 hnot),
      hE.1.2.2.2.2.2.2⟩

/-- **The field lies in cell 4** (Volume 9, Corollary 9.71.11, part 1, of the handbook, made exact by the referee report). The data of T5-R with `λ₁ < ∞`, `t₂` of algebraic type over `k(x, t₁)`, and no good pair generates `F`. -/
theorem isCellFour (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) :
    IsRationalSecondLevel k V x t₁ t₂ ∧ HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∧
      IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ ∧
      ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v :=
  ⟨hE.1, hE.2.1, isAlgebraicApproximationType hTA hA4 hp hW hk hV hE,
    not_isGeneratingGoodPair hTA hA4 hp hW hk hV hE⟩

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **`τ(F) = 1`** (Volume 9, Theorem 9.71.8, part 6, of the handbook). -/
theorem hasTauOne (hE : IsExchangeFailureField k V W x t₁ t₂) : HasTauOne k W x t₁ t₂ :=
  Or.inr hE.2.2.2.1

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **The data are not bi-closed** (Volume 9, Theorem 9.71.8, part 7, of the handbook). -/
theorem not_isBiClosed (hE : IsExchangeFailureField k V W x t₁ t₂) : ¬ IsBiClosed k W x t₁ t₂ :=
  fun hb => hE.2.2.1 (hb.1 t₂)

/-- **Exchange fails at `(t₁, t₂)`** (Volume 9, Theorem 9.71.8, part 7, of the handbook). `ι t₁ ∈ cl(t₂) \ cl(∅)` and `ι t₂ ∉ cl(t₁)`. -/
theorem exchangeFailsAt (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) :
    ExchangeFailsAt k W x (algebraMap F Ω t₁) (algebraMap F Ω t₂) :=
  ⟨memClosure_baseIn_iff.1 (hE.2.2.2.1 t₁), not_memClosure_base hp hW hk hV hE.1 hE.2.1,
    fun h => hE.2.2.1 (memClosure_baseIn_iff.2 h)⟩

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **A field of (O) with the properties is in (O1)** (Volume 9, Corollary 9.71.11, part 3, of the handbook). -/
theorem isClassOOne_of_isClassO (hE : IsExchangeFailureField k V W x t₁ t₂)
    (hO : IsClassO k V W x t₁ t₂) : IsClassOOne k V W x t₁ t₂ :=
  ⟨hO, hE.2.2.2.1⟩

/-- **The field lies in (O) if and only if it has no datum** (Volume 9, Corollary 9.71.11, parts 2 and 3, of the handbook). The field lies in cell 4, and (C) fails, so it lies in (O) if and only if it has no datum of Theorem 9.4.6. -/
theorem isClassO_iff_not_isDescentDatum (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) :
    IsClassO k V W x t₁ t₂ ↔ ¬ IsDescentDatum k F W := by
  refine ⟨fun hO => hO.2.2.2.2.2, fun hD => ?_⟩
  obtain ⟨hd, hlam, halg, hg⟩ := isCellFour hTA hA4 hp hW hk hV hE
  exact ⟨hd, hlam, halg, hg, hE.2.2.2.2.2, hD⟩

/-- **M(F) from bi-closedness on (O1)** (Volume 9, Corollary 9.71.11, part 4, of the handbook). If the data of each field of (O1) are bi-closed, then M(F) holds for the field. If `F` has a datum of Theorem 9.4.6, then M(F) holds. If not, then `F` lies in (O1), and its data are not bi-closed. -/
theorem hasPropertyM_of_classOOneBiClosed (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) (h : ClassOOneBiClosed.{u} p) :
    HasPropertyM k V := by
  by_cases hD : IsDescentDatum k F W
  · exact hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hE.1 (Or.inr hD)
  · exact absurd (h hp k F Ω V W hW hk hV m x t₁ t₂ (isClassOOne_of_isClassO hE
      ((isClassO_iff_not_isDescentDatum hTA hA4 hp hW hk hV hE).2 hD))) (not_isBiClosed hE)

/-- **M(F) from (N1)** (Volume 9, Corollary 9.71.11, part 4, of the handbook). -/
theorem hasPropertyM_of_classONOne (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) (h : ClassONOne.{u} p) : HasPropertyM k V :=
  hasPropertyM_of_classOOneBiClosed hTA hA4 hp hW hk hV hE (classOOneBiClosed_of_classONOne h)

/-- **M(F) from (EX-N1)** (Volume 9, Corollary 9.71.11, part 4, of the handbook). -/
theorem hasPropertyM_of_exchangeClassONOne (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) (h : ExchangeClassONOne.{u} p) :
    HasPropertyM k V :=
  hasPropertyM_of_classOOneBiClosed hTA hA4 hp hW hk hV hE
    (exchangeClassONOne_iff_classOOneBiClosed.1 h)

/-- **M(F) from (EX-O)** (Volume 9, Corollary 9.71.11, part 4, of the handbook). -/
theorem hasPropertyM_of_exchangeOnClassO (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) (h : ExchangeOnClassO.{u} p) :
    HasPropertyM k V :=
  hasPropertyM_of_classOOneBiClosed hTA hA4 hp hW hk hV hE (classOOneBiClosed_of_exchangeOnClassO h)

end Field

/-! ### The refutations -/

section Main

variable {p : ℕ}

/-- **(EX-un) is false** (Volume 9, Proposition 9.71.2, part 5, of the handbook), from the field `F_ex`. This rests only on `ExchangeFailureFieldExists`. -/
theorem not_exchangeUnrestricted (hp : p.Prime) (hex : ExchangeFailureFieldExists.{u} p) :
    ¬ ExchangeUnrestricted.{u} p := by
  obtain ⟨k, F, Ω, _, _, _, _, _, _, _, _, _, _, _, V, W, m, x, t₁, t₂, hW, hk, hV, hE⟩ := hex
  exact not_exchangeUnrestricted_of_exchangeFailsAt hp hW hk hV hE.1 (hasTauOne hE)
    (exchangeFailsAt hp hW hk hV hE)

/-- **(EX-all) is false** (Volume 9, Proposition 9.71.2, part 5, of the handbook), from the field `F_ex`. This rests only on `ExchangeFailureFieldExists`. -/
theorem not_exchangeAll (hp : p.Prime) (hex : ExchangeFailureFieldExists.{u} p) :
    ¬ ExchangeAll.{u} p := fun h =>
  not_exchangeUnrestricted hp hex (exchangeUnrestricted_of_exchangeAll h)

/-- **(TERM) on cell 4 is false** (the referee report on `F_ex`). The field `F_ex` lies in cell 4 and has no henselian good pair. This rests on `ExchangeFailureFieldExists` (the construction of `F_ex`), on Theorem 9.8.4 (`TwoAgainstOne`) and on Theorem 9.4.10, part A4 (`HenselizationRelAlgClosed`). -/
theorem not_algebraicTypeTerminationCellFour (hp : p.Prime)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hA4 : HenselizationRelAlgClosed.{u} p)
    (hex : ExchangeFailureFieldExists.{u} p) : ¬ AlgebraicTypeTerminationCellFour.{u} p := by
  intro hT
  obtain ⟨k, F, Ω, _, _, _, _, _, _, _, _, _, _, _, V, W, m, x, t₁, t₂, hW, hk, hV, hE⟩ := hex
  obtain ⟨hd, hlam, halg, hg⟩ := isCellFour hTA hA4 hp hW hk hV hE
  obtain ⟨a, ha, b, hb, hN, hgood⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam halg hg
  exact not_isHenselianGoodPair hTA hA4 hp hW hk hV hE ⟨⟨ha, hb, hN⟩, hgood⟩

/-- **(TERM) is false** (the referee report on `F_ex`). This rests on `ExchangeFailureFieldExists`, `TwoAgainstOne` and `HenselizationRelAlgClosed`. -/
theorem not_algebraicTypeTermination (hp : p.Prime)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hA4 : HenselizationRelAlgClosed.{u} p)
    (hex : ExchangeFailureFieldExists.{u} p) : ¬ AlgebraicTypeTermination.{u} p := fun h =>
  not_algebraicTypeTerminationCellFour hp hTA hA4 hex (algebraicTypeTermination_iff_cellFour.1 h)

/-- **SLE is false** (the referee report on `F_ex`). SLE gives (TERM) (Proposition H8.5). This rests on `ExchangeFailureFieldExists`, `TwoAgainstOne` and `HenselizationRelAlgClosed`. -/
theorem not_secondLevelExchange (hp : p.Prime)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hA4 : HenselizationRelAlgClosed.{u} p)
    (hex : ExchangeFailureFieldExists.{u} p) : ¬ SecondLevelExchange.{u} p := fun h =>
  not_algebraicTypeTermination hp hTA hA4 hex (algebraicTypeTermination_of_secondLevelExchange h)

end Main

end T5ExchangeFailure

end Singularity
