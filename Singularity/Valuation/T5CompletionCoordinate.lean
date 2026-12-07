/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClosureCoordinate
import Singularity.Valuation.T4PBasis

/-!
# The coordinate of a finite extension, one generator at a time, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). The file `Singularity.T5ClosureCoordinate` reduces Target T5, relative to (SEP), (SEP-NG) and the open statements of T5-R, to the named statement `Singularity.T5ClosureCoordinate.CompletionCoordinateIn` (Steps 1 and 2 of the proof of Theorem 9.51.2 of the handbook, Volume 9, Section 9.51). This file proves `CompletionCoordinateIn` from a smaller named statement, `CoordinateStepIn`. It is the same claim for one new generator `θ` of `L` that is not in the closure of `k(x, s)`.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `(x, t₁, t₂)` be the data of Target T5 for a valuation `V` of `F = k(x, t₁, t₂)` of rank one, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation ring `W` that extends `V`. Let `N₂` be the henselization of `F` in `Ω`, let `K₀ = k(x)`, and let `L` be a finite immediate extension of `N₂`. We use multiplicative notation: a smaller value means that two elements are nearer.

## The closure coordinate of a field

Let `N₂ ⊆ M ⊆ L`. An element `s ∈ Ω` is a closure coordinate of `M` (`IsClosureCoordinate`) if `s` is a limit of elements of `M`, the distance of `s` from `K₀^ac` is finite, and `M` is in the closure of `k(x, s)`. In the handbook this is the statement `M̂ = L_s` with `s ∉ cl(∅)`. The conclusion of `CompletionCoordinateIn` is that `L` has a closure coordinate.

## The proof

1. **The base** (`isClosureCoordinate_henselization`). The element `u` is a closure coordinate of `N₂`. Each element of `N₂` is a limit of elements of `F` (Lemma 4.5.1, `Singularity.exists_valuation_sub_lt_of_mem_henselization`), each element of `F` is a limit of elements of `k(x, u)`, and `u` is a limit of elements of `F ⊆ N₂`.
2. **A generator in the closure** (`IsClosureCoordinate.adjoin_of_limit`). Let `s` be a closure coordinate of `M`, and let `θ` be in the closure of `k(x, s)`. The limits of elements of a field form a field (`Singularity.T1CompleteCase.limits`). So `M(θ)` is in the closure of `k(x, s)`, and `s` is a closure coordinate of `M(θ)`.
3. **A generator not in the closure.** This is the named statement `CoordinateStepIn`.
4. **The induction** (`completionCoordinateIn_of_coordinateStepIn`). The field `L` is finite over `N₂`, so `L = N₂(T)` for a finite set `T`. Induction on `T` with steps 1, 2 and 3 gives a closure coordinate of `L`.

## Main results

* `IsClosureCoordinate`: the closure coordinate of an intermediate field of `Ω`.
* `CoordinateStepIn`: the named statement for one generator.
* `completionCoordinateIn_of_coordinateStepIn`: `CoordinateStepIn` gives `CompletionCoordinateIn`.
* `targetT5HR_of_sep_of_step` and `targetT5_of_sep_of_step`: Corollary 9.99.15 of the handbook from (SEP), (SEP-NG) and `CoordinateStepIn`. They are `Singularity.T5ClosureCoordinate.targetT5HR_of_sep_of_completion` and `Singularity.T5ClosureCoordinate.targetT5_of_sep_of_completion` with `CompletionCoordinateIn` replaced by `CoordinateStepIn`.

## What is not proved

* `CoordinateStepIn` is not proved. In the handbook it is Lemma 9.10.7 if `θ` is separable over `M`, and Proposition 9.10.8, part 2, Steps 2 and 3, with Lemma 9.10.7, if `θ ^ p ∈ M`. Both parts use Theorem 4.1.2 for a field `K₀(s, b)` of transcendence degree `m + 1` in `Ω`. The inseparable part also uses the derivation of Lemma 9.10.1 and the étale exchange of Theorem 9.10.3 in a complete field. The files in `Singularity/Valuation/EtaleExchange/` prove them in the field `HahnSeries ℝ k`. To use them, a valued embedding of `Ω` into `HahnSeries ℝ k` over `k` is necessary. It follows from Kaplansky's theorem on maximal immediate extensions (I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Theorems 5 and 6). It is not in Mathlib or in this project.

## References

* Volume 9, Sections 9.10 and 9.51 of the handbook (Lemma 9.10.7, Proposition 9.10.8, Proposition 9.51.1, Theorem 9.51.2), and Section 9.99 (Corollary 9.99.15).
* Volume 9, Section 4.5 of the handbook (Lemma 4.5.1).
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5CompletionCoordinate

open T1DescentAssembly T5Bridge T5Assembly T5DimThree T5LambdaTwoInfinite T5Termination
  T5TermSepHR T5SepNG T5ClassO T5SepOpen T5ClosureCoordinate

/-! ### The closure coordinate of a field -/

section Coordinate

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **A closure coordinate of `M`** (Volume 9, Sections 9.10 and 9.51 of the handbook, in the closure form). The element `s` is a limit of elements of `M`, the distance of `s` from the algebraic closure of `k(S)` is finite, and `M` is in the closure of `k(S, s)`. In the handbook, with `S = x`, this is the statement `M̂ = L_s` with `s ∉ cl(∅)`. -/
def IsClosureCoordinate (W : ValuationSubring Ω) (S : Set Ω) (M : IntermediateField k Ω)
    (s : Ω) : Prop :=
  (∀ y : Ω, y ≠ 0 → ∃ c ∈ M, W.valuation (s - c) < W.valuation y) ∧
    HasFiniteAlgebraicDistance W (adjoin k S) s ∧
    ∀ a ∈ M, ∀ y : Ω, y ≠ 0 → ∃ c ∈ adjoin k (insert s S), W.valuation (a - c) < W.valuation y

variable {W : ValuationSubring Ω} {S : Set Ω} {M : IntermediateField k Ω} {s : Ω}

/-- **A generator in the closure.** Let `s` be a closure coordinate of `M`, and let `θ` be a limit of elements of `k(S, s)`. Then `s` is a closure coordinate of `M(θ)`. The limits of elements of `k(S, s)` form a field (`Singularity.T1CompleteCase.limits`), and it contains `M` and `θ`. -/
theorem IsClosureCoordinate.adjoin_of_limit (h : IsClosureCoordinate W S M s) {θ : Ω}
    (hθ : ∀ y : Ω, y ≠ 0 → ∃ c ∈ adjoin k (insert s S), W.valuation (θ - c) < W.valuation y) :
    IsClosureCoordinate W S (adjoin k (insert θ (M : Set Ω))) s := by
  refine ⟨fun y hy => ?_, h.2.1, fun a ha y hy => ?_⟩
  · obtain ⟨c, hc, hlt⟩ := h.1 y hy
    exact ⟨c, subset_adjoin k _ (Set.mem_insert_of_mem _ hc), hlt⟩
  · have hle : adjoin k (insert θ (M : Set Ω)) ≤
        T1CompleteCase.limits W.valuation (adjoin k (insert s S)) := by
      refine adjoin_le_iff.2 (Set.insert_subset (T4PBasis.mem_limits_of_forall hθ) ?_)
      intro b hb
      exact T4PBasis.mem_limits_of_forall (h.2.2 b hb)
    exact T1CompleteCase.mem_limits_iff.1 (hle ha) (W.valuation y)
      ((Valuation.ne_zero_iff _).2 hy)

/-- The field generated by `N`, `a` and `T` is the field generated by `a` over the field generated by `N` and `T`. -/
theorem adjoin_union_insert (N : IntermediateField k Ω) (T : Set Ω) (a : Ω) :
    adjoin k ((N : Set Ω) ∪ insert a T) =
      adjoin k (insert a (adjoin k ((N : Set Ω) ∪ T) : Set Ω)) := by
  apply le_antisymm
  · refine adjoin_le_iff.2 ?_
    rintro z (hz | rfl | hz)
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ (subset_adjoin k _ (Or.inl hz)))
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ (subset_adjoin k _ (Or.inr hz)))
  · refine adjoin_le_iff.2 (Set.insert_subset (subset_adjoin k _ (Or.inr (Set.mem_insert _ _))) ?_)
    exact adjoin_le_iff.2
      ((Set.union_subset_union_right _ (Set.subset_insert _ _)).trans (subset_adjoin k _))

end Coordinate

/-! ### The base -/

section Base

variable {k F Ω : Type u} [Field k] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
  [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω}

/-- **The base of the induction.** Let `u` be a limit of `F` with `F` in the closure of `k(x, u)`, and let the distance of `u` from `K₀^ac` be finite. Then `u` is a closure coordinate of the henselization `N₂` of `F` in `Ω`. Each element of `N₂` is a limit of elements of `F` (Lemma 4.5.1 of the handbook, `Singularity.exists_valuation_sub_lt_of_mem_henselization`). -/
theorem isClosureCoordinate_henselization (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F} {u : Ω}
    (hu : T4ClosureForm.IsCompleteOverFirstLevelIn k V W x u)
    (hfad : HasFiniteAlgebraicDistance W (adjoin k (Set.range (algebraMap F Ω ∘ x))) u) :
    IsClosureCoordinate W (Set.range (algebraMap F Ω ∘ x))
      (henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) u := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  refine ⟨fun y hy => ?_, hfad, fun a ha y hy => ?_⟩
  · obtain ⟨b, hb⟩ := hu.2.2.2 y hy
    exact ⟨_, T5Exchange.algebraMap_mem_henselization' (k := k) (W := W) b, hb⟩
  · obtain ⟨c₂, hc₂, h₂⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ ha hy
    obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 hc₂
    obtain ⟨c₃, hc₃, h₃⟩ := hu.2.2.1 b y hy
    refine ⟨c₃, hc₃, ?_⟩
    have e : a - c₃ = (a - IsScalarTower.toAlgHom k F Ω b) + (algebraMap F Ω b - c₃) := by
      simp only [IsScalarTower.coe_toAlgHom']
      ring
    rw [e]
    exact Valuation.map_add_lt _ h₂ h₃

end Base

/-! ### The named statement -/

/-- **The closure coordinate after one new generator** (Volume 9 of the handbook, Lemma 9.10.7 and Proposition 9.10.8, part 2, Steps 2 and 3, in the closure form inside `Ω`). Let `(x, t₁, t₂)` be the data of Target T5 with `m ≥ 2`, let `u ∈ Ω` be a limit of `F` with `F` in the closure of `k(x, u)`, and let the distance of `u` from `K₀^ac` be finite. Let `L` be a finite immediate extension of the henselization `N₂` of `F` in `Ω`, and let `N₂ ⊆ M ⊆ L`. Let `s` be a closure coordinate of `M` (`IsClosureCoordinate`), and let `θ ∈ L` not be a limit of elements of `k(x, s)`. Then `M(θ)` has a closure coordinate.

In the handbook, `M̂ = L_s`, and `M̂(θ)` is a finite extension of `L_s`. If `θ` is separable over `M`, Lemma 9.10.7 gives `M̂(θ) = L_{s'}`: the Krasner lemma gives a root `b` of a polynomial over `K₀(s)` with `M(θ) = M(b)`, and Theorem 4.1.2 gives a coordinate `s'` of `K₀(s, b)^h`. If `θ ^ p ∈ M`, the derivation `∂` of `L_s` (Lemma 9.10.1) has `∂(θ ^ p) ≠ 0`, the étale exchange (Theorem 9.10.3) gives `V*` algebraic over `K₀(θ ^ p)` with `L_{V*} = L_s`, and Theorem 4.1.2 for `K₀(θ, V*)` gives `s'`.

This is a definition of a proposition, not an axiom. It is not proved in Lean. -/
def CoordinateStepIn (p : ℕ) : Prop :=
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
          ∀ M : IntermediateField k Ω,
            henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ M → M ≤ L →
          ∀ s : Ω, IsClosureCoordinate W (Set.range (algebraMap F Ω ∘ x)) M s →
          ∀ θ ∈ L, ¬ (∀ y : Ω, y ≠ 0 → ∃ c ∈ adjoin k (insert s (Set.range (algebraMap F Ω ∘ x))),
              W.valuation (θ - c) < W.valuation y) →
            ∃ s' : Ω, IsClosureCoordinate W (Set.range (algebraMap F Ω ∘ x))
              (adjoin k (insert θ (M : Set Ω))) s'

/-! ### The induction -/

/-- **`CoordinateStepIn` gives `CompletionCoordinateIn`** (Steps 1 and 2 of the proof of Theorem 9.51.2 of the handbook, one generator at a time). The element `u` is a closure coordinate of `N₂` (`isClosureCoordinate_henselization`). The field `L` is finite over `N₂`, so `L = N₂(T)` for a finite set `T ⊆ L`. For each new element `θ` of `T`, `IsClosureCoordinate.adjoin_of_limit` keeps the coordinate if `θ` is a limit of elements of `k(x, s)`, and `CoordinateStepIn` gives a new coordinate otherwise. -/
theorem completionCoordinateIn_of_coordinateStepIn {p : ℕ} (h : CoordinateStepIn.{u} p) :
    CompletionCoordinateIn.{u} p := by
  classical
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hm u hu hfad L hle hfin himm
  set N := henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange with hN
  set S := Set.range (algebraMap F Ω ∘ x) with hS
  have key : ∀ T : Finset Ω, (T : Set Ω) ⊆ L →
      ∃ s : Ω, IsClosureCoordinate W S (adjoin k ((N : Set Ω) ∪ T)) s := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, Set.union_empty, adjoin_self]
      exact ⟨u, isClosureCoordinate_henselization hW hV hu hfad⟩
    | insert a T _ ih =>
      intro hT
      rw [Finset.coe_insert] at hT ⊢
      obtain ⟨s, hs⟩ := ih ((Set.subset_insert _ _).trans hT)
      rw [adjoin_union_insert]
      have hNM : N ≤ adjoin k ((N : Set Ω) ∪ T) := fun z hz => subset_adjoin k _ (Or.inl hz)
      have hML : adjoin k ((N : Set Ω) ∪ T) ≤ L :=
        adjoin_le_iff.2 (Set.union_subset (fun z hz => hle hz) ((Set.subset_insert _ _).trans hT))
      by_cases hlim : ∀ y : Ω, y ≠ 0 →
          ∃ c ∈ adjoin k (insert s S), W.valuation (a - c) < W.valuation y
      · exact ⟨s, hs.adjoin_of_limit hlim⟩
      · exact h hp k F Ω V W hW hk hV m x t₁ t₂ hd hm u hu hfad L hle hfin himm _ hNM hML s hs a
          (hT (Set.mem_insert _ _)) hlim
  have hfg : (extendScalars hle).FG := by
    have : Module.Finite N (extendScalars hle) := hfin
    refine fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule ?_)
    exact Module.Finite.iff_fg.1 this
  obtain ⟨T, hTfin, hTeq⟩ := fg_def.1 hfg
  have hLeq : L = adjoin k ((N : Set Ω) ∪ hTfin.toFinset) := by
    rw [Set.Finite.coe_toFinset, ← restrictScalars_adjoin, hTeq, extendScalars_restrictScalars]
  have hTL : ((hTfin.toFinset : Finset Ω) : Set Ω) ⊆ L := by
    rw [hLeq]
    exact fun z hz => subset_adjoin k _ (Or.inr hz)
  obtain ⟨s, hs⟩ := key _ hTL
  rw [← hLeq] at hs
  exact ⟨s, hs.1, hs.2.1, hs.2.2⟩

/-! ### The assemblies -/

/-- **Corollary 9.99.15, (b) implies (a), of the handbook, with `CoordinateStepIn`** (Volume 9, Section 9.99). Target T5-HR holds for all data of Target T5 if (SEP), (SEP-NG) at `τ = 2` and at `τ = 1`, and `CoordinateStepIn` hold. -/
theorem targetT5HR_of_sep_of_step {p : ℕ} (hCS : CoordinateStepIn.{u} p)
    (hS : SeparableCellTwo.{u} p) (h₂ : SeparableNoGoodPairTauTwo.{u} p)
    (h₁ : SeparableNoGoodPairTauOne.{u} p) : HenselianRationalTargetT5.{u} p :=
  targetT5HR_of_sep_of_completion (completionCoordinateIn_of_coordinateStepIn hCS) hS h₂ h₁

/-- **Target T5 from (SEP), (SEP-NG), `CoordinateStepIn` and the open statements of T5-R.** This is `Singularity.T5ClosureCoordinate.targetT5_of_sep_of_completion` with `CompletionCoordinateIn` replaced by `CoordinateStepIn`. -/
theorem targetT5_of_sep_of_step {p : ℕ} (hO2 : T5ClassO.ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hN2 : T5HenselDescent.ClassONTwoDisc.{u} p)
    (hCS : CoordinateStepIn.{u} p) (hS : SeparableCellTwo.{u} p)
    (h₂ : SeparableNoGoodPairTauTwo.{u} p) (h₁ : SeparableNoGoodPairTauOne.{u} p) :
    PropertyMSecondLevel.{u} p ∧ HenselianRationalTargetT5.{u} p :=
  targetT5_of_sep_of_completion hO2 hN1 hN2 (completionCoordinateIn_of_coordinateStepIn hCS) hS h₂ h₁

end T5CompletionCoordinate

end Singularity
