/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SepOpen
import Singularity.Valuation.ClosurePerturbation

/-!
# The closure coordinate from a coordinate in the closure, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). The file `Singularity.T5SepOpen` reduces Target T5-HR, relative to (SEP) and (SEP-NG), to one named statement, `Singularity.T5SepOpen.ClosureCoordinateIn` (Theorem 9.51.2, part 2, of the handbook). This file proves Step 3 of the proof of Theorem 9.51.2, so it replaces `ClosureCoordinateIn` by the smaller named statement `CompletionCoordinateIn` (Steps 1 and 2). It also proves `ClosureCoordinateIn` when `L` is in the closure of `N₂`. Last, it proves Theorem 9.99.13, part 3.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of Target T5 for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` that extends `V`. Let `N₂` be the henselization of `F` in `Ω`, let `K₀ = k(x)`, and let `L` be a finite immediate extension of `N₂`. We use multiplicative notation: a smaller value means that two elements are nearer.

## The closure form

The handbook works in the completion `L̂` of `L`. Here all fields are in `Ω`. An element `v' ∈ Ω` is in the closure of `L` if it is a limit of elements of `L`. The statement `L̂ = L_{v'}` of the handbook then says that `v'` is in the closure of `L` and that `L` is in the closure of `k(x, v')`. The statement `v' ∉ cl(∅)` says that the distance of `v'` from `K₀^ac` is finite (`Singularity.T5Assembly.HasFiniteAlgebraicDistance`).

## The proof of Step 3

Let `v'` be in the closure of `L`, with `L` in the closure of `k(x, v')`, and let `w(y₀) ≤ w(v' - a)` for each `a` algebraic over `K₀`, with `y₀ ≠ 0`. Take `v ∈ L` with `w(v - v') < w(y₀)`. Lemma 9.10.2 (`Singularity.ClosurePerturbation.limit_adjoin_insert_of_near`) with `M = L` shows that `L` is in the closure of `k(x, v)`.

## The dense case

If each element of `L` is a limit of elements of `N₂`, then `v' = u` works. Each element of `N₂` is a limit of elements of `F` (Lemma 4.5.1, `Singularity.exists_valuation_sub_lt_of_mem_henselization`), each element of `F` is a limit of elements of `k(x, u)`, and `u` is a limit of elements of `F ⊆ L`. This covers the case `L = N₂`.

## Main results

* `exists_closureCoordinate_of_near`: Step 3 of the proof of Theorem 9.51.2, for an intermediate field `L` of `Ω`.
* `closureCoordinateIn_of_completionCoordinateIn`: `CompletionCoordinateIn` gives `Singularity.T5SepOpen.ClosureCoordinateIn`.
* `exists_closureCoordinate_of_dense`: the conclusion of `ClosureCoordinateIn` when `L` is in the closure of `N₂`.
* `targetT5HR_of_sep_of_completion` and `targetT5_of_sep_of_completion`: Corollary 9.99.15 from (SEP), (SEP-NG) and `CompletionCoordinateIn`.
* `mem_henselization_of_isSeparable_of_dense` and `isPurelyInseparable_of_dense`: Theorem 9.99.13, part 3. If `k(x)` is dense in `F`, then `L/N₂` is purely inseparable. Each element of `L` is a limit of elements of `k(x)` (part 1), and a separable limit of elements of the henselian field `N₂` lies in `N₂` (the Krasner lemma). So the fact that a henselian field of rank one is separably closed in its completion is not needed.

## What is not proved

* `CompletionCoordinateIn`: Steps 1 and 2 of the proof of Theorem 9.51.2, that is, Proposition 9.51.1, part 4, with Lemma 9.10.7 and Proposition 9.10.8. For a separable step `L/N₂` the proof uses the Krasner lemma over the closure of `k(x, u)` and Theorem 4.1.2. For an inseparable step it uses Proposition 9.10.8, part 2, on the `p`-basis of the completion. These parts are not in Lean.

## References

* Volume 9, Sections 9.10 and 9.51 of the handbook (Lemma 9.10.2, Proposition 9.51.1, Theorem 9.51.2), and Section 9.99 (Corollary 9.99.15).
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5ClosureCoordinate

open T1DescentAssembly T5Bridge T5Assembly T5DimThree T5LambdaTwoInfinite T5Termination
  T5TermSepHR T5SepNG T5ClassO T5SepOpen

/-! ### The named statement -/

/-- **A coordinate in the closure of `L`** (Steps 1 and 2 of the proof of Theorem 9.51.2 of the handbook, Volume 9, Section 9.51, with Proposition 9.51.1, part 4, Lemma 9.10.7 and Proposition 9.10.8). Let `(x, t₁, t₂)` be the data of Target T5 with `m ≥ 2`. Let `u ∈ Ω` be a limit of `F` with `F` in the closure of `k(x, u)`, and let the distance of `u` from `K₀^ac` be finite, with `K₀ = k(x)`. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`. Then there is `v' ∈ Ω` in the closure of `L`, with a finite distance from `K₀^ac`, such that `L` is in the closure of `k(x, v')`. In the handbook, `v'` is the element `V'` of the completion `L̂` with `L̂ = L_{V'}`.

This is a definition of a proposition, not an axiom. It is not proved in Lean. Section 9.10 has had no outside reading. -/
def CompletionCoordinateIn (p : ℕ) : Prop :=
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
            ∃ v' : Ω, (∀ y : Ω, y ≠ 0 → ∃ c ∈ L, W.valuation (v' - c) < W.valuation y) ∧
              HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) v' ∧
              ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
                ∃ c ∈ adjoin k (insert v' (Set.range (algebraMap F Ω ∘ x))),
                  W.valuation (a - c) < W.valuation y

/-! ### Step 3 of Theorem 9.51.2 -/

section Step

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- **Step 3 of the proof of Theorem 9.51.2** (Volume 9, Section 9.51 of the handbook, with Lemma 9.10.2). Let the value group of `w` be archimedean, let `L` be an intermediate field that contains `S`, and let `v'` be a limit of elements of `L` with a finite distance from the algebraic closure of `k(S)`. If `L` is in the closure of `k(S, v')`, then there is `v ∈ L` such that `L` is in the closure of `k(S, v)`. -/
theorem exists_closureCoordinate_of_near
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (S : Set Ω) (L : IntermediateField k Ω) (hS : S ⊆ L) {v' : Ω}
    (hv'L : ∀ y : Ω, y ≠ 0 → ∃ c ∈ L, W.valuation (v' - c) < W.valuation y)
    (hfad : HasFiniteAlgebraicDistance W (adjoin k S) v')
    (hL : ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
      ∃ c ∈ adjoin k (insert v' S), W.valuation (a - c) < W.valuation y) :
    ∃ v ∈ L, ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
      ∃ c ∈ adjoin k (insert v S), W.valuation (a - c) < W.valuation y := by
  obtain ⟨y₀, hy₀, hd⟩ := hfad
  obtain ⟨v, hvL, hv⟩ := hv'L y₀ hy₀
  rw [Valuation.map_sub_swap] at hv
  exact ⟨v, hvL, ClosurePerturbation.limit_adjoin_insert_of_near W S harch hd hv hS hvL hL⟩

end Step

/-! ### `ClosureCoordinateIn` from `CompletionCoordinateIn` -/

/-- **`CompletionCoordinateIn` gives `ClosureCoordinateIn`** (Step 3 of the proof of Theorem 9.51.2 of the handbook). The value group of `W` is archimedean, because `V` has rank one and `Ω/F` is algebraic (`Singularity.exists_valuation_pow_lt_of_comap_eq`). The elements `x i` are in `F ⊆ N₂ ⊆ L`. So `exists_closureCoordinate_of_near` applies to the element `v'` of `CompletionCoordinateIn`. -/
theorem closureCoordinateIn_of_completionCoordinateIn {p : ℕ}
    (h : CompletionCoordinateIn.{u} p) : ClosureCoordinateIn.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hm u hu hfad L hle hfin himm
  obtain ⟨v', hv'L, hfad', hL⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hd hm u hu hfad L hle hfin himm
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hS : Set.range (algebraMap F Ω ∘ x) ⊆ L := by
    rintro _ ⟨i, rfl⟩
    exact hle (T5Exchange.algebraMap_mem_henselization' (k := k) (W := W) (x i))
  exact exists_closureCoordinate_of_near W harch _ L hS hv'L hfad' hL

/-! ### The dense case -/

section Dense

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
  [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω}

/-- **`ClosureCoordinateIn` when `L` is in the closure of `N₂`** (Theorem 9.51.2, part 2, of the handbook, in the case of a dense step `L/N₂`; the first remark after the theorem). Let `u` be a limit of `F` with `F` in the closure of `k(x, u)`, and let the distance of `u` from `K₀^ac` be finite. Let `L ⊇ N₂` be an intermediate field with each element of `L` a limit of elements of `N₂`. Then there is `v ∈ L` such that `L` is in the closure of `k(x, v)`. -/
theorem exists_closureCoordinate_of_dense (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {u : Ω}
    (hu : T4ClosureForm.IsCompleteOverFirstLevelIn k V W x u)
    (hfad : HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) u)
    {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hdense : ∀ a ∈ L, ∀ y : Ω, y ≠ 0 → ∃ c ∈ henselization W.valuation
      (IsScalarTower.toAlgHom k F Ω).fieldRange, W.valuation (a - c) < W.valuation y) :
    ∃ v ∈ L, ∀ a ∈ L, ∀ y : Ω, y ≠ 0 →
      ∃ c ∈ adjoin k (insert v (Set.range (algebraMap F Ω ∘ x))),
        W.valuation (a - c) < W.valuation y := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hFL : ∀ a : F, algebraMap F Ω a ∈ L := fun a =>
    hle (T5Exchange.algebraMap_mem_henselization' (k := k) (W := W) a)
  have hS : Set.range (algebraMap F Ω ∘ x) ⊆ L := by
    rintro _ ⟨i, rfl⟩
    exact hFL (x i)
  refine exists_closureCoordinate_of_near W harch _ L hS (fun y hy => ?_) hfad ?_
  · obtain ⟨a, ha⟩ := hu.2.2.2 y hy
    exact ⟨_, hFL a, ha⟩
  · intro a ha y hy
    obtain ⟨c₁, hc₁, h₁⟩ := hdense a ha y hy
    obtain ⟨c₂, hc₂, h₂⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hc₁ hy
    obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 hc₂
    obtain ⟨c₃, hc₃, h₃⟩ := hu.2.2.1 b y hy
    refine ⟨c₃, hc₃, ?_⟩
    have e : a - c₃ = (a - c₁) + ((c₁ - IsScalarTower.toAlgHom k F Ω b) +
        (algebraMap F Ω b - c₃)) := by
      simp only [IsScalarTower.coe_toAlgHom']
      ring
    rw [e]
    refine Valuation.map_add_lt _ h₁ (Valuation.map_add_lt _ h₂ ?_)
    exact h₃

end Dense

/-! ### Theorem 9.99.13, part 3 -/

section PurelyInseparable

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **A separable element of `L` is in `N₂` when `k(x)` is dense in `F`** (Theorem 9.99.13, part 3, of the handbook, Volume 9, Section 9.99, in the closure form). Let `(x, t₁, t₂)` be the data of Target T5 with `k(x)` dense in `F`, that is `λ₁ = λ₂ = ∞`. Let `L` be a finite immediate extension of `N₂`, and let `θ ∈ L` be separable over `N₂`. Then `θ ∈ N₂`. Each element of `L` is a limit of elements of `k(x) ⊆ N₂` (Theorem 9.99.13, part 1, `Singularity.T5SepOpen.immediateInClosureOfDenseBase_holds`). The field `N₂` is henselian, so a separable limit of elements of `N₂` lies in `N₂` (the Krasner lemma, `Singularity.T5Perturb.mem_bot_of_isSeparable_of_limit`). This replaces the fact that a henselian field of rank one is separably closed in its completion. -/
theorem mem_henselization_of_isSeparable_of_dense (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hd : IsImmediateSecondLevel k V x t₁ t₂)
    (hdense : DenseSubfield V.valuation (adjoin k (Set.range x)).toSubfield)
    {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (himm : IsImmediateOver W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L)
    {θ : Ω} (hθ : θ ∈ L)
    (hsep : IsSeparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) θ) :
    θ ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange := by
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap N Ω)) :=
    (isHenselizationIn_henselization W.valuation
      (IsScalarTower.toAlgHom k F Ω).fieldRange).isHenselianIn
  have hKN : adjoin k (Set.range (algebraMap F Ω ∘ x)) ≤ N := by
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    exact T5Exchange.algebraMap_mem_henselization' (k := k) (W := W) (x i)
  have hlim : ∀ y : Ω, y ≠ 0 → ∃ c : N, W.valuation (θ - algebraMap N Ω c) < W.valuation y := by
    intro y hy
    obtain ⟨c, hc, hlt⟩ := immediateInClosureOfDenseBase_holds p hp k F Ω V W hW hk hV m x t₁ t₂
      hd hdense L hle hfin himm θ hθ y hy
    exact ⟨⟨c, hKN hc⟩, hlt⟩
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (T5Perturb.mem_bot_of_isSeparable_of_limit W.valuation hsep hlim)
  rw [← hc]
  exact c.2

/-- **`L/N₂` is purely inseparable when `k(x)` is dense in `F`** (Theorem 9.99.13, part 3, of the handbook, Volume 9, Section 9.99). Let `(x, t₁, t₂)` be the data of Target T5 with `k(x)` dense in `F`, and let `L` be a finite immediate extension of `N₂`. Then `L/N₂` is purely inseparable. The proof (`mem_henselization_of_isSeparable_of_dense`) does not use `m ≥ 2`. -/
theorem isPurelyInseparable_of_dense (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}
    (hd : IsImmediateSecondLevel k V x t₁ t₂)
    (hdense : DenseSubfield V.valuation (adjoin k (Set.range x)).toSubfield)
    {L : IntermediateField k Ω}
    (hle : henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ L)
    (hfin : FiniteDimensional ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle))
    (himm : IsImmediateOver W
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) L) :
    IsPurelyInseparable ↥(henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
      ↥(extendScalars hle) := by
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange
  have : FiniteDimensional N (extendScalars hle) := hfin
  refine ⟨Algebra.IsIntegral.of_finite _ _, fun z hz => ?_⟩
  have hz' : IsSeparable N (z : Ω) := by
    have e := minpoly.algHom_eq (IsScalarTower.toAlgHom N (extendScalars hle) Ω)
      Subtype.val_injective z
    unfold IsSeparable
    rw [show (z : Ω) = IsScalarTower.toAlgHom N (extendScalars hle) Ω z from rfl, e]
    exact hz
  have hmem := mem_henselization_of_isSeparable_of_dense hp hW hk hV hd hdense hle hfin himm
    ((mem_extendScalars hle).1 z.2) hz'
  exact ⟨⟨z, hmem⟩, Subtype.ext rfl⟩

end PurelyInseparable

/-! ### The assemblies -/

/-- **Corollary 9.99.15, (b) implies (a), of the handbook, with `CompletionCoordinateIn`** (Volume 9, Section 9.99). Target T5-HR holds for all data of Target T5 if (SEP), (SEP-NG) at `τ = 2` and at `τ = 1`, and `CompletionCoordinateIn` hold. -/
theorem targetT5HR_of_sep_of_completion {p : ℕ} (hCC : CompletionCoordinateIn.{u} p)
    (hS : SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (h₁ : SeparableNoGoodPairTauOne.{u} p) : HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep_of_in (closureCoordinateIn_of_completionCoordinateIn hCC) hS h₂ h₁

/-- **Target T5 from (SEP), (SEP-NG), `CompletionCoordinateIn` and the open statements of T5-R.** This is `Singularity.T5SepOpen.targetT5_of_sep_of_in` with `ClosureCoordinateIn` replaced by `CompletionCoordinateIn`. -/
theorem targetT5_of_sep_of_completion {p : ℕ} (hO2 : T5ClassO.ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCC : CompletionCoordinateIn.{u} p) (hS : SeparableCellTwo.{u} p)
    (h₂ : SeparableNoGoodPairTauTwo.{u} p) (h₁ : SeparableNoGoodPairTauOne.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep_of_in hO2 hN1 hN2 (closureCoordinateIn_of_completionCoordinateIn hCC) hS h₂ h₁

end T5ClosureCoordinate

end Singularity
