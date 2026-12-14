/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SepNG

/-!
# The formalization-open statements of T5-HR from (SEP) and (SEP-NG), for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). The file `Singularity.T5SepNG` gives Target T5-HR from (SEP) and (SEP-NG) (Corollary 9.99.15 of the handbook, Volume 9, Section 9.99). It uses six named statements that are proved in the handbook but not in Lean. This file proves four of them, and it replaces the other two by one smaller named statement.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of Target T5 for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` that extends `V`. Let `N₂` be the henselization of `F` in `Ω`, let `K₀ = k(x)`, and let `L` be a finite immediate extension of `N₂`.

## The proofs

1. **The `p`-basis of a model of `L`** (`exists_pBasis_of_immediate`, Lemmas 3.55.4 and 3.55.5 of the handbook). Let `L = N₂(s₁, ..., sₙ)` and `K = k(x, t₁, t₂, s₁, ..., sₙ)`. Then `L` is the henselization of `K`. The field `K` is a function field of transcendence degree `m + 2`, it is immediate over `K₀`, and the values of `x` are free. So `x` is `p`-independent in `K` (`Singularity.T1PBasisExists.isPIndependent_image`), and `x` is part of a `p`-basis `(x, a, b)` of `K`. The field `K` is separable over `k(x, a, b)`. So each generator of `K` is separable over each field that contains `k(x, a, b)`.
2. **The change of base** (`separableChangeOfBase_holds`, Proposition 9.24.31). With `N₂' = h(k(x, b, a))`, the field `N₂'(s, t₁, t₂)` is finite, separable and henselian. It contains `K`, so it is `L`.
3. **At most one new distance is infinite** (`notBothDistancesInfinite_holds`, Lemma 9.51.4, part 3). If both distances of the new data `(x, s₁, s₂)` of `K' ⊆ Ω` are infinite, then `k(x)` is dense in `K'`. So each element of `K'` is in the closure `cl(K₀)`, and so is each element of `Ω` that is algebraic over `K'` (`Singularity.T5ClosureAbsorption.memClosure_of_isAlgebraic`). The element `t₂` is algebraic over `K'`, but it is not in `cl(K₀)` (`Singularity.T5FirstCoordinate.not_memClosure_two`).
4. **T5-HR in the closure of `C`** (`henselianRationalOfClosure_holds`, Theorem 9.50.16, part 2). Let `C = h(K₀)`, and let each element of `L` be a limit of `C`. Take the `p`-basis `(x, a, b)` of step 1, and let `H = C ⊔ k(x, b, a)`. Each generator of `K` is separable over `H` and a limit of `H`, so it is in `h(H)` by the Krasner lemma (`Singularity.mem_henselization_of_isSeparable`). And `h(H) = h(k(x, b, a))`. So `L = h(k(x, b, a))`. This proof replaces the theorem of Kuhlmann [ER2, Theorem 2.3] of the handbook by the `p`-basis of step 1.
5. **A dense base keeps `L` in its closure** (`immediateInClosureOfDenseBase_holds`, Theorem 9.99.13, part 1). Proposition 9.8.6 holds in each immediate extension `M` of `K₀` that contains `h(K₀)` (`hasFiniteAlgebraicDistance_of_mem_immediate`). If `z ∈ L` has a finite distance from `K₀`, then its distance from `K₀^ac` is finite. But `K₀` is dense in `F`, so each element of `N₂` is in `cl(K₀)`, and `z` is algebraic over `N₂`, so `z ∈ cl(K₀)`. This proof does not use the completion of `K₀`.

## The statement that stays open

The statements `Singularity.T5LambdaTwoInfinite.ClosureCoordinate` (Theorem 9.51.2, part 2) and `Singularity.T5SepNG.ConditionCHenselianRational` (Theorem 9.51.2, case (iii)) are not proved. Both follow from one statement, `ClosureCoordinateIn`. It is Theorem 9.51.2, part 2, for an element `u ∈ Ω` with `F` in the closure of `k(x, u)` and `u` a limit of `F` (the closure form of condition (C)), and with `u ∉ cl(K₀)`.

* `closureCoordinate_of_in`: for `u ∈ F`, the hypotheses of `ClosureCoordinate` give the closure form at `u`, and Proposition 9.8.6 gives `u ∉ cl(K₀)`.
* `conditionCHenselianRational_of_in`: under (C) at `t ∈ Ω`, if `t ∈ cl(K₀)`, then `F ⊆ cl(K₀)` and `t₂ ∈ cl(K₀)`, which is false. So `t ∉ cl(K₀)`. Also `m ≥ 2`, and the closure coordinate with Step 4 of Theorem 9.51.2 gives the claim.

The proof of `ClosureCoordinateIn` in the handbook takes the completion `L̂` of `L`, transfers Section 9.10 from `F̂` to `L̂` (Proposition 9.51.1, Proposition 9.10.8, part 3), and moves the element of `L̂` that it gets to `L` (Lemma 9.10.2, with Theorem 4.1.2). Mathlib and this project do not have these parts:

* the completion of a valued field of rank one as a field with the extended valuation, together with the embedding of `L` and of `Ω`;
* the Krasner lemma in the completion, and the fact that a henselian field of rank one is separably closed in its completion;
* the closure fields `L_v` of Section 9.10 and Theorem 4.1.2.

## Lemmas 9.99.2 and 9.99.3

* `isGeneratingGoodPair_of_not_hasFiniteDistance` and `isGeneratingGoodPair_of_hasTranscendentalApproximationType`: Lemma 9.99.2 for cells 1 and 2. Cell 3 is a good pair by its definition. `isHenselianGoodPair_of_isGeneratingGoodPair` gives the henselian good pair.
* `isCellFour_of_isNGBase`: Lemma 9.99.3, part 1. An NG base lies in cell 4, and `λ₁ < ∞`.

## Main results

* `notBothDistancesInfinite_holds`, `separableChangeOfBase_holds`, `henselianRationalOfClosure_holds` and `immediateInClosureOfDenseBase_holds`: four of the six named statements of `Singularity.T5SepNG.targetT5HR_of_sep`.
* `henselianRationalBothInfinite_holds`: Theorem 9.99.13, part 2, T5-HR in the cell `λ₁ = λ₂ = ∞`, with no hypothesis.
* `targetT5HR_of_sep_of_in` and `targetT5_of_sep_of_in`: Corollary 9.99.15 from (SEP), (SEP-NG) and `ClosureCoordinateIn`.

## What is not proved

* `ClosureCoordinateIn` (see above). The file `Singularity.T5ClosureCoordinate` reduces it to the smaller named statement `Singularity.T5ClosureCoordinate.CompletionCoordinateIn`.
* Lemma 9.99.3, part 3: if `τ = 2`, then (C) fails. It needs the `p`-degree of the completion `F̂` (facts (T1) and (T5) of Section 9.99, Theorem 9.94.7 and Theorem 9.93.2, part 2). They are not in Lean.
* Theorem 9.99.13, part 3: for `m ≥ 2`, `L/N₂` is purely inseparable (Theorem 9.50.16, part 3). The file `Singularity.T5ClosureCoordinate` proves it (`Singularity.T5ClosureCoordinate.isPurelyInseparable_of_dense`) with the Krasner lemma in `Ω`, with no completion.

## References

* Volume 9, Sections 9.24, 9.50, 9.51 and 9.99 of the handbook (Proposition 9.24.31, Theorem 9.50.16, Theorem 9.51.2, Lemma 9.51.4, Lemmas 9.99.2 and 9.99.3, Theorem 9.99.13, Corollary 9.99.15).
* Volume 9, Section 3.55 of the handbook (Lemmas 3.55.4 and 3.55.5) and Section 9.8 (Proposition 9.8.6).
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5SepOpen

open T1DescentAssembly T5Bridge T5Assembly T5DimThree T5LambdaTwoInfinite T5Termination
  T5TermSepHR T5SepNG T5CellThree T5ClassO T5ExchangeTauOne

/-! ### The named statement that stays open -/

/-- **The closure coordinate at an element of `Ω`** (Theorem 9.51.2, part 2, of the handbook, Volume 9, Section 9.51, with the closure form of condition (C) of Corollary 9.10.10, part 1). Let `(x, t₁, t₂)` be the data of Target T5 with `m ≥ 2`. Let `u ∈ Ω` be a limit of `F` with `F` in the closure of `k(x, u)` (`Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`), and let the distance of `u` from `K₀^ac` be finite, with `K₀ = k(x)`. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there is `v ∈ L` such that `L` is in the closure of `k(x, v)`.

This statement gives both `Singularity.T5LambdaTwoInfinite.ClosureCoordinate` (`closureCoordinate_of_in`) and `Singularity.T5SepNG.ConditionCHenselianRational` (`conditionCHenselianRational_of_in`). Its proof in the handbook uses the completion of `L` and Section 9.10 (Proposition 9.51.1, Proposition 9.10.8, part 3, Lemma 9.10.2 and Theorem 4.1.2).

This is a definition of a proposition, not an axiom. It is not proved in Lean. Section 9.10 has had no outside reading. -/
def ClosureCoordinateIn (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsImmediateSecondLevel k V x t₁ t₂ → 2 ≤ m →
        ∀ u : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x u →
        HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) u →
        ∀ (L : IntermediateField k Ω)
          (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L),
          FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            ↥(extendScalars hle) →
          IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
            L →
            ∃ v ∈ L, ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
              ∃ c ∈ adjoin k (insert v (Set.range (algebraMap F Ω ∘ x))),
                W.valuation (a - c) < W.valuation y

/-! ### Lemmas 9.99.2 and 9.99.3, part 1 -/

section Cells

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Lemma 9.99.2, cell 1** (Volume 9, Section 9.99 of the handbook). In the data of T5-R, let the distance `λ₁` of `t₁` from `k(x)` be infinite. Then `(t₂, t₁)` is a good pair that generates `F`: `t₁` is transcendental over `k(x, t₂)` and dense over it. -/
theorem isGeneratingGoodPair_of_not_hasFiniteDistance (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (h₁ : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    IsGeneratingGoodPair k V x t₂ t₁ := by
  refine ⟨transcendental_swap hk hd, Or.inl fun ⟨y, hy, hle⟩ => h₁ ⟨y, hy, fun c hc => hle c ?_⟩,
    ?_⟩
  · exact adjoin_le_iff.2 (fun z hz => subset_adjoin k _ (Set.mem_insert_of_mem _ hz)) hc
  · rw [Set.insert_comm]
    exact (IsImmediateSecondLevel.of_isRationalSecondLevel hd).2.2.2.2.2

/-- **Lemma 9.99.2, cell 2** (Volume 9, Section 9.99 of the handbook). In the data of T5-R, let the approximation type of `t₂` over `k(x, t₁)` be transcendental. Then `(t₁, t₂)` is a good pair that generates `F`. -/
theorem isGeneratingGoodPair_of_hasTranscendentalApproximationType
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (h₂ : HasTranscendentalApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    IsGeneratingGoodPair k V x t₁ t₂ :=
  ⟨(IsImmediateSecondLevel.of_isRationalSecondLevel hd).2.2.2.2.1, Or.inr h₂,
    (IsImmediateSecondLevel.of_isRationalSecondLevel hd).2.2.2.2.2⟩

variable [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
  [Algebra.IsAlgebraic F Ω] {W : ValuationSubring Ω}

/-- **Lemma 9.99.2, the henselian good pair** (Volume 9, Section 9.99 of the handbook). A good pair `(u, v)` that generates `F` gives the henselian good pair `(ι u, ι v)` of `N₂`. The field `N₂` is the henselization of `k(x, u, v) = F`, and `v` is good over `h(k(x, u))` (Lemma H8.2). -/
theorem isHenselianGoodPair_of_isGeneratingGoodPair (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {u v : F} (h : IsGeneratingGoodPair k V x u v) :
    IsHenselianGoodPair k W x (algebraMap F Ω u) (algebraMap F Ω v) := by
  have hdim : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
  obtain ⟨-, hg, htop⟩ := h
  refine ⟨⟨algebraMap_mem_henselization u, algebraMap_mem_henselization v, ?_⟩, ?_⟩
  · have heq : adjoin k (insert (algebraMap F Ω v) (insert (algebraMap F Ω u)
        (Set.range (algebraMap F Ω ∘ x)))) = (IsScalarTower.toAlgHom k F Ω).fieldRange := by
      rw [AlgHom.fieldRange_eq_map, ← htop, adjoin_map, Set.image_insert_eq, Set.image_insert_eq,
        ← Set.range_comp]
      rfl
    rw [heq]
    exact isHenselizationIn_henselization _ _
  · have hg' : IsGoodOver W (baseIn k Ω x u) (algebraMap F Ω v) := isGoodOver_map hW hg
    rw [T5SettingS.baseIn_eq] at hg'
    exact isGoodOver_henselization hdim hg'

/-- **Lemma 9.99.3, part 1** (Volume 9, Section 9.99 of the handbook). An NG base lies in cell 4: `λ₁ < ∞`, the approximation type of `t₂` over `k(x, t₁)` is algebraic, and no good pair generates `F`.

A good pair that generates `F` gives a henselian good pair of `N₂` (`isHenselianGoodPair_of_isGeneratingGoodPair`). So cells 1, 2 and 3 do not occur (Lemma 9.99.2). The field `F` is immediate over `k(x, t₁)`, so `t₂` has no best approximation in `k(x, t₁)`. So its type is algebraic. -/
theorem isCellFour_of_isNGBase (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hB : IsNGBase k V W x t₁ t₂) :
    HasFiniteDistance V (adjoin k (Set.range x)) t₁ ∧
      IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ ∧
      ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v := by
  have hgp : ∀ u v : F, ¬ IsGeneratingGoodPair k V x u v := fun u v h =>
    hB.2.2 ⟨_, _, isHenselianGoodPair_of_isGeneratingGoodPair hW hV h⟩
  have hd := hB.1
  refine ⟨not_not.1 fun h₁ => hgp _ _ (isGeneratingGoodPair_of_not_hasFiniteDistance hk hd h₁),
    not_not.1 fun hna => hgp _ _ (isGeneratingGoodPair_of_hasTranscendentalApproximationType hd
      ⟨fun c₀ => ?_, hna⟩), hgp⟩
  have hd' := IsImmediateSecondLevel.of_isRationalSecondLevel hd
  have ht₂ : t₂ ∉ adjoin k (insert t₁ (Set.range x)) := fun h =>
    hd'.2.2.2.2.1 (isAlgebraic_algebraMap (⟨t₂, h⟩ : adjoin k (insert t₁ (Set.range x))))
  obtain ⟨c, hc, hlt⟩ := T5Isoclinic.hasNoBestApprox_of_isImmediateOver V le_top hd'.2.2.2.1
    mem_top ht₂ c₀ c₀.2
  exact ⟨⟨c, hc⟩, hlt⟩

end Cells

/-! ### Proposition 9.8.6 in an immediate extension -/

section Steps

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **Proposition 9.8.6 in an immediate extension** (Volume 9 of the handbook). Let the values of `x` be free, let `M ⊇ h(K₀)` be an immediate extension of `K₀ = k(ι x)` in `Ω`, and let `y ∈ M` have a finite distance from `K₀`. Then the distance of `y` from `K₀^ac` is finite.

This is `Singularity.T5Exchange.hasFiniteAlgebraicDistance_of_mem_henselization` with `N₂` replaced by `M`, and the proof is the same. The field `h(K₀)` is algebraically maximal. If `y` is algebraic over `K₀`, then `y` has a best approximation in `h(K₀)`, so `y ∈ h(K₀)`, and `y` is dense over `K₀`. If `y` is transcendental over `K₀`, then `y` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type, and Lemma P1 bounds its distance from `K₀^ac`. -/
theorem hasFiniteAlgebraicDistance_of_mem_immediate (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} (hx : IsValueIndependent V x)
    {M : IntermediateField k Ω}
    (hHM : henselization W.valuation (adjoin k (Set.range (algebraMap F Ω ∘ x))) ≤ M)
    (himm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) M) {y : Ω}
    (hy : y ∈ M) (hfd : HasFiniteDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y) :
    HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have harch : ∀ e z : Ω, W.valuation e < 1 → z ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation z :=
    fun _ _ he hz => exists_valuation_pow_lt_of_comap_eq hW hV he hz
  have := T4TaylorBound.mulArchimedean_of_forall_pow_lt W harch
  have hkW : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F Ω, ← valuation_eq_one_iff_of_comap_eq hW]
    exact T5Bridge.valuation_algebraMap_eq_one hk hc
  have hy0 : ∀ i, (algebraMap F Ω ∘ x) i ≠ 0 := fun i => (_root_.map_ne_zero _).2 (hx.1 i)
  have hind : HasFreeValues W (algebraMap F Ω ∘ x) := by
    intro a ha
    refine hx.2 a ?_
    rw [show laurentMonomial (algebraMap F Ω ∘ x) a = algebraMap F Ω (laurentMonomial x a) from
      (map_laurentMonomial (algebraMap F Ω) x a).symm,
      ← valuation_eq_one_iff_of_comap_eq hW] at ha
    exact ha
  have hinj : Function.Injective (MvPolynomial.aeval (R := k) (algebraMap F Ω ∘ x)) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    obtain ⟨d, -, -, hd⟩ := exists_valuation_aeval_eq_dominant W hy0 hkW hind hf0
    rw [hf, map_zero, eq_comm, Valuation.zero_iff] at hd
    exact laurentMonomial_ne_zero hy0 _ hd
  have hindy : AlgebraicIndependent k (algebraMap F Ω ∘ x) :=
    algebraicIndependent_iff_injective_aeval.2 hinj
  have hmax := isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hkW hindy hind
  set K₀ := adjoin k (Set.range (algebraMap F Ω ∘ x)) with hK₀
  have hK₀M : K₀ ≤ M := (T5SettingS.le_henselization W K₀).trans hHM
  obtain ⟨e, he, hz⟩ := hfd
  by_cases halg : IsAlgebraic K₀ y
  · exfalso
    set H := henselization W.valuation K₀ with hH
    obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax
      (T1Perturbation.isAlgebraic_of_le (T5SettingS.le_henselization W K₀) halg)
    by_cases hyH : y ∈ H
    · obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch K₀ hyH he
      exact absurd (hz c hc) (not_le.2 hlt)
    · have hHimm : IsImmediateOver W H M :=
        ⟨fun z hz => let ⟨c, hc, h⟩ := himm.1 z hz; ⟨c, T5SettingS.le_henselization W K₀ hc, h⟩,
          fun z hz h1 => let ⟨c, hc, h⟩ := himm.2 z hz h1;
            ⟨c, T5SettingS.le_henselization W K₀ hc, h⟩⟩
      obtain ⟨b', hb', hlt⟩ :=
        T5Isoclinic.hasNoBestApprox_of_isImmediateOver W hHM hHimm hy hyH b b.2
      exact absurd (hb ⟨b', hb'⟩) (not_le.2 hlt)
  · have hyK₀ : y ∉ K₀ := T5ExchangeTransType.not_mem_of_transcendental halg
    have hnb := T5Isoclinic.hasNoBestApprox_of_isImmediateOver W hK₀M himm hy hyK₀
    obtain ⟨cs, hcs⟩ := T5ExchangeTransType.exists_isTranscendentalPseudoLimit harch hmax halg hnb
    refine ⟨e, he, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := T5Perturb.exists_valuation_sub_lt_of_isTranscendentalType W
      hcs.pseudoCauchy hcs.pseudoLimit hcs.transcendentalType ha
    exact (hz _ (cs n).2).trans hn.le

/-! ### The `p`-basis of a model of `L` -/

/-- **A `p`-basis of a model of `L`** (Lemmas 3.55.4 and 3.55.5 of the handbook, Volume 9, Section 3.55, for Proposition 9.24.31 and Theorem 9.50.16, part 2). Let `(x, t₁, t₂)` be the data of Target T5, and let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there are `s₁, s₂ ∈ L` and a finite set `S ⊆ L` such that `L` is the henselization of `k(S)` and each element of `S` is separable over each field that contains `k(x, s₁, s₂)`.

Let `L = N₂(s'₁, ..., s'ₙ)`, and let `K = k(S)` with `S = {x, t₁, t₂, s'₁, ..., s'ₙ}`. Then `L = h(K)`. The field `K` is a function field of transcendence degree `m + 2`, it is immediate over `k(x)`, and the values of `x` are free. So `x` is `p`-independent in `K`, and it is part of a `p`-basis `(x, s₁, s₂)` of `K` with `m + 2` elements. The field `K` is separable over `k(x, s₁, s₂)`. -/
theorem exists_pBasis_of_immediate (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsImmediateSecondLevel k V x t₁ t₂) {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (himm : IsImmediateOver W (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      L) :
    ∃ s₁ ∈ L, ∃ s₂ ∈ L, ∃ S : Set Ω, S.Finite ∧ S ⊆ L ∧ IsHenselizationIn W.valuation (adjoin k S) L ∧
      ∀ H : IntermediateField k Ω,
        adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) ≤ H →
        ∀ z ∈ S, IsSeparable H z := by
  classical
  have := Fact.mk hp
  have hm := pos_of_isImmediateSecondLevel hk hV hd
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  set ιF := (IsScalarTower.toAlgHom k F Ω).fieldRange with hιF
  set N := henselization W.valuation ιF with hN
  have hιFN : ιF ≤ N := (isHenselizationIn_henselization W.valuation ιF).le
  have hFL : ∀ a : F, algebraMap F Ω a ∈ L := fun a =>
    hle (hιFN (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩))
  -- The field `L` is henselian.
  have hLh : IsHenselianIn W.valuation L := by
    have : Algebra.IsAlgebraic N (extendScalars hle) := Algebra.IsAlgebraic.of_finite _ _
    exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation
      (isHenselizationIn_henselization W.valuation ιF).isHenselianIn (extendScalars hle)
  -- Generators of `L` over `N₂`.
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := N) (M := extendScalars hle)
  -- The field `K`.
  set S : Set Ω := insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
    (Set.range (algebraMap F Ω ∘ x))) ∪ Set.range (fun i => (s i : Ω)) with hS
  set K := adjoin k S with hK
  have hSL : S ⊆ L := by
    rintro z ((rfl | rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hFL t₂
    · exact hFL t₁
    · exact hFL (x i)
    · exact (s i).2
  have hKL : K ≤ L := adjoin_le_iff.2 hSL
  have hιFK : ιF ≤ K := by
    intro z hz
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hz
    have ha : a ∈ adjoin k (insert t₂ (insert t₁ (Set.range x))) := hd.2.2.2.2.2 ▸ mem_top
    have hmap : (adjoin k (insert t₂ (insert t₁ (Set.range x)))).map
        (IsScalarTower.toAlgHom k F Ω) ≤ K := by
      rw [adjoin_map, adjoin_le_iff]
      rintro _ ⟨b, hb, rfl⟩
      apply subset_adjoin
      rcases hb with rfl | rfl | ⟨i, rfl⟩
      · exact Or.inl (Set.mem_insert _ _)
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    exact hmap ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
  -- The field `L` is the henselization of `K`.
  have hNK : N ≤ henselization W.valuation K := T5Termination.henselization_mono hιFK
  have hLK : L ≤ henselization W.valuation K := by
    intro z hz
    suffices h : ∀ a : extendScalars hle, a ∈ Submodule.span N (Set.range s) →
        (a : Ω) ∈ henselization W.valuation K from
      h ⟨z, hz⟩ (hs ▸ Submodule.mem_top)
    intro a ha
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      exact (isHenselizationIn_henselization W.valuation K).le
        (subset_adjoin k S (Or.inr ⟨i, rfl⟩))
    | zero => exact (henselization W.valuation K).zero_mem
    | add b c _ _ hb hc => exact (henselization W.valuation K).add_mem hb hc
    | smul c b _ hb =>
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact (henselization W.valuation K).mul_mem (hNK c.2) hb
  have hKLh : IsHenselizationIn W.valuation K L :=
    ⟨hKL, hLh, fun E hE hKE => hLK.trans
      ((isHenselizationIn_henselization W.valuation K).le_of_isHenselianIn E hE hKE)⟩
  -- The elements of `K`.
  have hXK : ∀ i, algebraMap F Ω (x i) ∈ K := fun i => subset_adjoin k S
    (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
  have ht₁K : algebraMap F Ω t₁ ∈ K := hιFK (AlgHom.mem_fieldRange.2 ⟨t₁, rfl⟩)
  have ht₂K : algebraMap F Ω t₂ ∈ K := hιFK (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩)
  let xK : Fin m → K := fun i => ⟨algebraMap F Ω (x i), hXK i⟩
  let t₁K : K := ⟨algebraMap F Ω t₁, ht₁K⟩
  let t₂K : K := ⟨algebraMap F Ω t₂, ht₂K⟩
  -- The field `k` is in `W ∩ K`.
  have hkK : ∀ a : k, algebraMap k K a ∈ W.comap (algebraMap K Ω) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k F Ω]
    have h := hk a
    rw [← hW] at h
    exact h
  -- The values of `x`.
  have hXW : IsValueIndependent W (algebraMap F Ω ∘ x) :=
    T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hd.1
  have hxK : IsValueIndependent (W.comap (algebraMap K Ω)) xK :=
    T5ExchangeBase.isValueIndependent_of_comp (f := K.val) (x := xK) rfl hXW
  -- The field `K` is a function field.
  have hSfin : S.Finite :=
    (((Set.finite_range _).insert _).insert _).union (Set.finite_range _)
  have hFFK : IsFunctionField k K := by
    have hsub : S ⊆ Set.range (Subtype.val : K → Ω) := fun z hz =>
      ⟨⟨z, subset_adjoin k S hz⟩, rfl⟩
    have htop : adjoin k (Subtype.val ⁻¹' S : Set K) = ⊤ := by
      apply IntermediateField.lift_injective K
      rw [lift_adjoin, lift_top, Set.image_preimage_eq_of_subset hsub]
    refine ⟨(hSfin.preimage Subtype.val_injective.injOn).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, htop]
  -- The transcendence degree of `K`.
  have hT : AlgebraicIndependent k fun o : Option (Option (Fin m)) =>
      o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
    have h := (T5DimThree.algebraicIndependent hk hd).map' (f := IsScalarTower.toAlgHom k F Ω)
      (fun a b hab => (algebraMap F Ω).injective hab)
    have heq : ((IsScalarTower.toAlgHom k F Ω) ∘
        fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) =
        fun o : Option (Option (Fin m)) =>
          o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq] at h
    exact h
  have hAIK : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim t₂K fun o' => o'.elim t₁K xK := by
    refine AlgebraicIndependent.of_comp K.val ?_
    have heq : (K.val ∘ fun o : Option (Option (Fin m)) => o.elim t₂K fun o' => o'.elim t₁K xK) =
        fun o : Option (Option (Fin m)) =>
          o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq]
    exact hT
  have htrΩ : Algebra.trdeg k Ω = (m + 2 : ℕ) := by
    rw [← trdeg_add_eq k F (A := Ω), trdeg_eq_zero (R := F) (A := Ω), add_zero]
    exact T5DimThree.trdeg_eq hk hd
  have htrK : Algebra.trdeg k K = (m + 2 : ℕ) := by
    refine le_antisymm ?_ ?_
    · rw [← htrΩ]
      exact trdeg_le_of_injective K.val Subtype.val_injective
    · have h1 := hAIK.lift_cardinalMk_le_trdeg
      simp only [Cardinal.lift_uzero, Cardinal.mk_option, Cardinal.mk_fin, Cardinal.lift_add,
        Cardinal.lift_natCast, Cardinal.lift_one] at h1
      refine le_of_eq_of_le ?_ h1
      push_cast
      ring
  -- The immediacy of `K` over `k(x)`.
  have hFimm : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have hΩimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) ιF := by
    have h := (T4ClosureForm.isImmediateOver_map_iff (VB := W)
      (f := IsScalarTower.toAlgHom k F Ω) hW _ _).2 hFimm
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map] at h
    exact h
  have hNimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) N :=
    T5ExchangeBase.isImmediateOver_of_forall_approx hΩimm fun z hz y hy =>
      exists_valuation_sub_lt_of_mem_henselization W harch ιF hz hy
  have hLimm := T5ExchangeBase.isImmediateOver_trans hNimm himm
  have himmΩK : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) K :=
    ⟨fun z hz => hLimm.1 z (hKL hz), fun z hz h1 => hLimm.2 z (hKL hz) h1⟩
  have himmK : IsImmediateOver (W.comap (algebraMap K Ω)) (adjoin k (Set.range xK)) ⊤ := by
    refine (T4ClosureForm.isImmediateOver_map_iff (VB := W) (f := K.val) rfl _ _).1 ?_
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact himmΩK
  -- The family `x` is `p`-independent in `K`.
  let _ : Algebra k (W.comap (algebraMap K Ω)) :=
    ((algebraMap k K).codRestrict (W.comap (algebraMap K Ω)).toSubring hkK).toAlgebra
  have _ : IsScalarTower k (W.comap (algebraMap K Ω)) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hFFK
  set X₀ := Finset.univ.image xK with hX₀
  have hxinj : Function.Injective xK :=
    (T5Bridge.IsValueIndependent.algebraicIndependent hkK hxK).injective
  have hXind : Singularity.Algebra.IsPIndependent k p X₀ :=
    T1PBasisExists.isPIndependent_image (k := k) (W.comap (algebraMap K Ω)).valuation hxK.1 hxK.2
      (fun y hy => by
        obtain ⟨c, hc, hyc⟩ := himmK.1 y mem_top
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero, Valuation.zero_iff] at hyc
          exact hy hyc
        obtain ⟨a, ha⟩ := T4PBasis.exists_value_eq_of_mem_adjoin hxK hc hc0
        exact ⟨a, hyc.trans ha⟩) hxinj
  -- The `p`-basis `(x, b, a)` of `K`.
  obtain ⟨B, hsub, hB, hcard⟩ :=
    T1PBasisExists.exists_isPBasis_superset_of_perfectField (k := k) htrK hXind
  have hcardX : X₀.card = m := by
    rw [hX₀, Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨a, b, -, hab⟩ : ∃ a b, a ≠ b ∧ B \ X₀ = {a, b} := Finset.card_eq_two.1 (by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hcardX]
    omega)
  have hBeq : B = insert a (insert b X₀) := by
    rw [← Finset.sdiff_union_of_subset hsub, hab, Finset.insert_union, ← Finset.insert_eq]
  have hBimg : algebraMap K Ω '' (B : Set K) =
      insert (a : Ω) (insert (b : Ω) (Set.range (algebraMap F Ω ∘ x))) := by
    rw [hBeq, Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq, hX₀,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    rfl
  -- The field `K` is separable over `k(x, b, a)`.
  set K₀ := adjoin k (B : Set K)
  have hsep : Algebra.IsSeparable K₀ K := T1PBasisExists.isSeparable_adjoin_of_isPBasis hB
  have hE : adjoin k (algebraMap K Ω '' (B : Set K)) = K₀.map (IsScalarTower.toAlgHom k K Ω) := by
    rw [adjoin_map, IsScalarTower.coe_toAlgHom']
  have hmemE : ∀ c ∈ K₀, algebraMap K Ω c ∈ adjoin k (algebraMap K Ω '' (B : Set K)) :=
    fun c hc => by
      rw [hE]
      exact ⟨c, hc, rfl⟩
  -- The conclusion.
  refine ⟨(b : Ω), hKL b.2, (a : Ω), hKL a.2, S, hSfin, hSL, hKLh, fun H hH z hz => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c : K, algebraMap K Ω c = z := ⟨⟨z, subset_adjoin k S hz⟩, rfl⟩
  have hEH : adjoin k (algebraMap K Ω '' (B : Set K)) ≤ H := by
    rw [hBimg]
    exact hH
  let ψ : K₀ →+* H :=
    ((algebraMap K Ω).comp (algebraMap K₀ K)).codRestrict H fun d => hEH (hmemE d d.2)
  have hroot : aeval (algebraMap K Ω c) ((minpoly K₀ c).map ψ) = 0 := by
    have hψ : (algebraMap H Ω).comp ψ = (algebraMap K Ω).comp (algebraMap K₀ K) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hψ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := ψ)
    (Algebra.IsSeparable.isSeparable K₀ c)) (minpoly.dvd H _ hroot)

end Steps

/-! ### The four named statements -/

variable {p : ℕ}

/-- **Lemma 9.51.4, part 3, of the handbook** (Volume 9, Section 9.51: at most one new distance is infinite). The named statement `Singularity.T5TermSepHR.NotBothDistancesInfinite` holds.

Let `(x, s₁, s₂)` be data of Target T5 for `K ⊆ Ω` with both distances infinite. Then `k(x)` is dense in `K` (`Singularity.T5SepNG.denseSubfield_base_of_not_hasFiniteDistance`). So each element of `K` has infinite distance from `K₀ = k(ι x)`, and so it lies in `cl(K₀)`. The element `ι t₂` is algebraic over `K`, so `ι t₂ ∈ cl(K₀)` (Lemma 9.8.2). This contradicts `Singularity.T5FirstCoordinate.not_memClosure_two`. -/
theorem notBothDistancesInfinite_holds (p : ℕ) : NotBothDistancesInfinite.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd K xK s₁ s₂ hxK hdK halg
  by_contra hne
  rw [not_or] at hne
  have hdense := denseSubfield_base_of_not_hasFiniteDistance hdK hne.1 hne.2
  have hx : algebraMap K Ω ∘ xK = algebraMap F Ω ∘ x := funext hxK
  have : Algebra.IsAlgebraic K Ω := ⟨fun w =>
    T5SecondLevelType.isAlgebraic_of_isAlgebraic_of_forall (N := K)
      (B := (IsScalarTower.toAlgHom k F Ω).fieldRange) (fun z hz => by
        obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hz
        exact halg a) (T5TauAlgebraic.isAlgebraic_fieldRange (k := k) w)⟩
  have hcl : ∀ z ∈ K, T5Exchange.MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) z := by
    intro z hz
    have h0 : ¬ HasFiniteDistance (W.comap (algebraMap K Ω)) (adjoin k (Set.range xK))
        ⟨z, hz⟩ := by
      rintro ⟨y, hy, hle⟩
      obtain ⟨c, hc, hlt⟩ := hdense ⟨z, hz⟩ y hy
      exact absurd (hle c hc) (not_le.2 hlt)
    have h1 := not_hasFiniteDistance_map (Ω := Ω) (k := k) rfl h0
    rw [T5Exchange.map_adjoin_range, hx] at h1
    exact memClosure_of_not_hasFiniteDistance h1
  exact T5FirstCoordinate.not_memClosure_two hp hW hk hV hd
    (T5ClosureAbsorption.memClosure_of_isAlgebraic hcl (halg t₂))

/-- **Proposition 9.24.31 of the handbook** (Volume 9, Section 9.24: the separable change of base). The named statement `Singularity.T5TermSepHR.SeparableChangeOfBase` holds.

Take `s₁, s₂ ∈ L` and the finite set `S` of `exists_pBasis_of_immediate`, and let `N₂' = h(k(x, s₁, s₂))`. Then `N₂' ⊆ L`, and the field `N₂'(S)` is finite and separable over `N₂'`, and henselian. It contains `k(S)`, so it contains `L = h(k(S))`. So `L = N₂'(S)`. -/
theorem separableChangeOfBase_holds (p : ℕ) : SeparableChangeOfBase.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin himm
  obtain ⟨s₁, hs₁, s₂, hs₂, S, hSfin, hSL, hKLh, hsep⟩ :=
    exists_pBasis_of_immediate hp hW hk hV (IsImmediateSecondLevel.of_isRationalSecondLevel hd)
      hle hfin himm
  refine ⟨s₁, hs₁, s₂, hs₂, ?_⟩
  set E := adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) with hE
  set H₀ := henselization W.valuation E with hH₀
  have hEL : E ≤ L := by
    rw [adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact hs₂
    · exact hs₁
    · exact hle (T5Exchange.algebraMap_mem_henselization' (x i))
  have hHL : H₀ ≤ L := (isHenselizationIn_henselization W.valuation E).le_of_isHenselianIn L
    hKLh.isHenselianIn hEL
  have hsepS : ∀ z ∈ S, IsSeparable H₀ z := hsep H₀ (isHenselizationIn_henselization W.valuation E).le
  have : Finite S := hSfin.to_subtype
  have hfinA : FiniteDimensional H₀ (IntermediateField.adjoin H₀ S) :=
    IntermediateField.finiteDimensional_adjoin fun z hz => (hsepS z hz).isIntegral
  have heq : extendScalars hHL = IntermediateField.adjoin H₀ S := by
    refine le_antisymm (fun z hz => ?_) (IntermediateField.adjoin_le_iff.2 fun z hz => hSL hz)
    have : Algebra.IsAlgebraic H₀ (IntermediateField.adjoin H₀ S) :=
      Algebra.IsAlgebraic.of_finite _ _
    have hA := isHenselianIn_restrictScalars_of_isAlgebraic W.valuation
      (isHenselizationIn_henselization W.valuation E).isHenselianIn (IntermediateField.adjoin H₀ S)
    exact (IntermediateField.mem_restrictScalars k).1 (hKLh.le_of_isHenselianIn _ hA
      (adjoin_le_iff.2 fun w hw =>
        (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin H₀ S hw)) hz)
  refine ⟨hHL, ?_⟩
  rw [heq]
  exact ⟨hfinA, (IntermediateField.isSeparable_adjoin_iff_isSeparable H₀ Ω).2 hsepS⟩

/-- **Theorem 9.50.16, part 2, of the handbook** (Volume 9, Section 9.50: T5-HR in the closure of `C`). The named statement `Singularity.T5SepNG.HenselianRationalOfClosure` holds.

Take `s₁, s₂ ∈ L` and the finite set `S` of `exists_pBasis_of_immediate`. Let `C = h(K₀)` and `H = C ⊔ k(x, s₁, s₂)`. Each element of `S` is separable over `H`, and it is a limit of `C ⊆ H`, so it lies in `h(H)` by the Krasner lemma (`Singularity.mem_henselization_of_isSeparable`). Also `h(H) ⊆ h(k(x, s₁, s₂))`. So `L = h(k(S)) = h(k(x, s₁, s₂))`. The proof in the handbook uses the theorem of Kuhlmann [ER2, Theorem 2.3] instead of the `p`-basis. -/
theorem henselianRationalOfClosure_holds (p : ℕ) : HenselianRationalOfClosure.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd L hle hfin himm hcl
  obtain ⟨s₁, hs₁, s₂, hs₂, S, -, hSL, hKLh, hsep⟩ :=
    exists_pBasis_of_immediate hp hW hk hV hd hle hfin himm
  refine ⟨s₁, hs₁, s₂, hs₂, ?_⟩
  set E := adjoin k (insert s₂ (insert s₁ (Set.range (algebraMap F Ω ∘ x)))) with hE
  set C := henselization W.valuation (adjoin k (Set.range (algebraMap F Ω ∘ x))) with hC
  have hEL : E ≤ L := by
    rw [adjoin_le_iff]
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact hs₂
    · exact hs₁
    · exact hle (T5Exchange.algebraMap_mem_henselization' (x i))
  have hCE : C ≤ henselization W.valuation E := henselization_mono (adjoin_le_iff.2 fun z hz =>
    subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))
  have hHE : C ⊔ E ≤ henselization W.valuation E :=
    sup_le hCE (isHenselizationIn_henselization W.valuation E).le
  have hSE : adjoin k S ≤ henselization W.valuation E := by
    rw [adjoin_le_iff]
    intro z hz
    have hz' : z ∈ henselization W.valuation (C ⊔ E) :=
      mem_henselization_of_isSeparable W (C ⊔ E) (hsep (C ⊔ E) le_sup_right z hz)
        fun c _ hc0 => by
          obtain ⟨e, he, hlt⟩ := hcl z (hSL hz) c hc0
          exact ⟨e, le_sup_left (a := C) he, hlt⟩
    exact (isHenselizationIn_henselization W.valuation (C ⊔ E)).le_of_isHenselianIn _
      (isHenselizationIn_henselization W.valuation E).isHenselianIn hHE hz'
  exact T5Termination.isHenselizationIn_of_le hKLh hEL hSE

/-- **Theorem 9.99.13, part 1, of the handbook** (Volume 9, Section 9.99: a dense base keeps the immediate extensions in its closure). The named statement `Singularity.T5SepNG.ImmediateInClosureOfDenseBase` holds.

Let `z ∈ L` have a finite distance from `K₀ = k(ι x)`. The field `L` is immediate over `K₀` and contains `h(K₀)`, so the distance of `z` from `K₀^ac` is finite (`hasFiniteAlgebraicDistance_of_mem_immediate`). But `K₀` is dense in `F`, so each element of `N₂` is a limit of `K₀`, and so it lies in `cl(K₀)`. The element `z` is algebraic over `N₂`, so `z ∈ cl(K₀)` (Lemma 9.8.2). This is false. The proof in the handbook uses the completion of `K₀` instead. -/
theorem immediateInClosureOfDenseBase_holds (p : ℕ) : ImmediateInClosureOfDenseBase.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hdense L hle hfin himm z hz y hy
  by_contra hne
  push_neg at hne
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  set ιF := (IsScalarTower.toAlgHom k F Ω).fieldRange with hιF
  set K₀ := adjoin k (Set.range (algebraMap F Ω ∘ x)) with hK₀
  have hLimm : IsImmediateOver W K₀ L := isImmediateOver_of_henselization hW hV hd himm
  have hHL : henselization W.valuation K₀ ≤ L :=
    (henselization_mono (T5Exchange.adjoin_range_le_fieldRange x)).trans hle
  have hfad : HasFiniteAlgebraicDistance W K₀ z :=
    hasFiniteAlgebraicDistance_of_mem_immediate hp hW hk hV hd.1 hHL hLimm hz ⟨y, hy, hne⟩
  have hdK : T5ConditionC.IsDenseIn k F W K₀ := by
    have h := T5ConditionC.isDenseIn_map hW hV hdense
    rw [T5Exchange.map_adjoin_range] at h
    exact h
  have hNcl : ∀ w ∈ henselization W.valuation ιF, T5Exchange.MemClosure W K₀ w := by
    intro w hw
    refine memClosure_of_not_hasFiniteDistance fun ⟨y', hy', hle'⟩ => ?_
    obtain ⟨c, hc, hwc⟩ := exists_valuation_sub_lt_of_mem_henselization W harch ιF hw hy'
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 hc
    have ha' : algebraMap F Ω a = c := ha
    obtain ⟨d, hd', had⟩ := hdK a y' hy'
    rw [← ha'] at hwc
    have h := Valuation.map_add_lt W.valuation hwc had
    rw [sub_add_sub_cancel] at h
    exact absurd (hle' d hd') (not_le.2 h)
  have : FiniteDimensional (henselization W.valuation ιF) (extendScalars hle) := hfin
  exact T5ClosureAbsorption.memClosure_of_isAlgebraic hNcl
    (isAlgebraic_of_mem_of_finiteDimensional hle hz) hfad

/-! ### The two statements from `ClosureCoordinateIn` -/

/-- **`ClosureCoordinateIn` gives `ClosureCoordinate`** (Theorem 9.51.2, part 2, of the handbook). Let `u ∈ F` have a finite distance from `k(x)`, and let `k(x, u)` be dense in `F`. Then the closure form of (C) holds at `ι u`, and the distance of `ι u` from `K₀^ac` is finite by Proposition 9.8.6 (`Singularity.T5Exchange.hasFiniteAlgebraicDistance_of_mem_henselization`). -/
theorem closureCoordinate_of_in (h : ClosureCoordinateIn.{u} p) : ClosureCoordinate.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ u hd hm _ hfd hdense L hle hfin himm
  have hFimm : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1
  refine h hp k F Ω V W hW hk hV m x t₁ t₂ hd hm (algebraMap F Ω u) ?_ ?_ L hle hfin himm
  · refine ⟨hd.1, ?_, ?_, fun y hy => ⟨u, ?_⟩⟩
    · have hi := (T4ClosureForm.isImmediateOver_map_iff (f := IsScalarTower.toAlgHom k F Ω) hW
        _ _).2 (⟨fun z _ => hFimm.1 z mem_top, fun z _ hz => hFimm.2 z mem_top hz⟩ :
          IsImmediateOver V (adjoin k (Set.range x)) (adjoin k (insert u (Set.range x))))
      rw [T4ClosureForm.map_adjoin_range, T4ClosureForm.map_adjoin_insert] at hi
      exact hi
    · intro a y hy
      have hd' := T5ConditionC.isDenseIn_map hW hV hdense a y hy
      rw [T4ClosureForm.map_adjoin_insert] at hd'
      exact hd'
    · rw [sub_self, map_zero]
      exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  · have h1 := T5Exchange.hasFiniteDistance_map hW hfd
    rw [T5Exchange.map_adjoin_range] at h1
    exact T5Exchange.hasFiniteAlgebraicDistance_of_mem_henselization hp hW hk hV hd.1 hFimm
      (T5Exchange.algebraMap_mem_henselization' u) h1

/-- **`ClosureCoordinateIn` gives `ConditionCHenselianRational`** (Theorem 9.51.2, case (iii), of the handbook). Let (C) hold at `t ∈ Ω`. If `t ∈ cl(K₀)`, then `k(x, t) ⊆ cl(K₀)`, so `F ⊆ cl(K₀)` (Lemma 9.8.2, part 1), and `ι t₂ ∈ cl(K₀)`. This contradicts `Singularity.T5FirstCoordinate.not_memClosure_two`. So the distance of `t` from `K₀^ac` is finite. The distance `λ₂` is finite, so `m ≥ 2`. Then `ClosureCoordinateIn` gives `v ∈ L` with `L` in the closure of `k(x, v)`, and Step 4 of Theorem 9.51.2 (`Singularity.T5LambdaTwoInfinite.exists_isHenselizationIn_of_dense`) gives the claim. -/
theorem conditionCHenselianRational_of_in (h : ClosureCoordinateIn.{u} p) :
    ConditionCHenselianRational.{u} p := by
  rintro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd ⟨t, ht⟩ L hle hfin himm
  have hd' := IsImmediateSecondLevel.of_isRationalSecondLevel hd
  have hm := two_le_of_hasFiniteDistance_second hk hV hd' hd.2.2.2.2.2.1
  have hfad : HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) t := by
    by_contra hcl
    have hEcl : adjoin k (insert t (Set.range (algebraMap F Ω ∘ x))) ≤
        T5ClosureAbsorption.closureField W (adjoin k (Set.range (algebraMap F Ω ∘ x))) :=
      adjoin_le_iff.2 fun d hd₀ => T5ClosureAbsorption.mem_closureField_iff.2
        (forall_mem_insert_memClosure hcl le_rfl d hd₀)
    have ht₂ : T5Exchange.MemClosure W (adjoin k (insert t (Set.range (algebraMap F Ω ∘ x))))
        (algebraMap F Ω t₂) :=
      memClosure_of_not_hasFiniteDistance fun ⟨y, hy, hle'⟩ => by
        obtain ⟨c, hc, hlt⟩ := ht.2.2.1 t₂ y hy
        exact absurd (hle' c hc) (not_le.2 hlt)
    exact T5FirstCoordinate.not_memClosure_two hp hW hk hV hd
      (T5ClosureAbsorption.memClosure_of_forall_memClosure
        (fun d hd₀ => T5ClosureAbsorption.mem_closureField_iff.1 (hEcl hd₀)) ht₂)
  obtain ⟨v, hvL, hv⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hd' hm t ht hfad L hle hfin himm
  exact exists_isHenselizationIn_of_dense hp hW hk hV hd' hle hfin himm hvL hv

/-! ### The assemblies -/

/-- **Theorem 9.99.13, part 2, of the handbook, with no hypothesis** (Volume 9, Section 9.99: T5-HR in the cell `λ₁ = λ₂ = ∞`). Target T5-HR holds for all data of Target T5 with `λ₁ = λ₂ = ∞`, for every `m`. -/
theorem henselianRationalBothInfinite_holds (p : ℕ) : HenselianRationalBothInfinite.{u} p :=
  henselianRationalBothInfinite_of_closure (immediateInClosureOfDenseBase_holds p)
    (henselianRationalOfClosure_holds p)

/-- **Corollary 9.99.15, (b) implies (a), of the handbook, with one formalization-open statement** (Volume 9, Section 9.99). Target T5-HR holds for all data of Target T5 if (SEP) (`Singularity.T5TermSepHR.SeparableCellTwo`), (SEP-NG) at `τ = 2` and at `τ = 1`, and `ClosureCoordinateIn` hold. The other named statements of `Singularity.T5SepNG.targetT5HR_of_sep` are proved in this file. -/
theorem targetT5HR_of_sep_of_in (hCCI : ClosureCoordinateIn.{u} p)
    (hS : SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (h₁ : SeparableNoGoodPairTauOne.{u} p) : HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep (separableChangeOfBase_holds p) (notBothDistancesInfinite_holds p)
    (closureCoordinate_of_in hCCI) (conditionCHenselianRational_of_in hCCI)
    (immediateInClosureOfDenseBase_holds p) (henselianRationalOfClosure_holds p) hS h₂ h₁

/-- **Corollary 9.99.15, (a) and (b), of the handbook, with one formalization-open statement.** Relative to `ClosureCoordinateIn`, Target T5-HR holds if and only if (SEP), (SEP-NG)`_{τ=2}` and (SEP-NG)`_{τ=1}` hold. -/
theorem henselianRationalTargetT5_iff_sep_of_in (hCCI : ClosureCoordinateIn.{u} p) :
    HenselianRationalTargetT5.{u} p ↔
      SeparableCellTwo.{u} p ∧ SeparableNoGoodPairTauTwo.{u} p ∧
        SeparableNoGoodPairTauOne.{u} p :=
  henselianRationalTargetT5_iff_sep (separableChangeOfBase_holds p)
    (notBothDistancesInfinite_holds p) (closureCoordinate_of_in hCCI)
    (conditionCHenselianRational_of_in hCCI) (immediateInClosureOfDenseBase_holds p)
    (henselianRationalOfClosure_holds p)

/-- **Target T5 from (SEP), (SEP-NG), `ClosureCoordinateIn` and the open statements of T5-R.** This is `Singularity.T5SepNG.targetT5_of_sep` with the four named statements of this file discharged. -/
theorem targetT5_of_sep_of_in (hO2 : T5ClassO.ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCCI : ClosureCoordinateIn.{u} p) (hS : SeparableCellTwo.{u} p)
    (h₂ : SeparableNoGoodPairTauTwo.{u} p) (h₁ : SeparableNoGoodPairTauOne.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep hO2 hN1 hN2 (separableChangeOfBase_holds p) (notBothDistancesInfinite_holds p)
    (closureCoordinate_of_in hCCI) (conditionCHenselianRational_of_in hCCI)
    (immediateInClosureOfDenseBase_holds p) (henselianRationalOfClosure_holds p) hS h₂ h₁

end T5SepOpen

end Singularity
