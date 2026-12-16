/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Bridge
import Singularity.Monomialization.Thick.ValuedCompletion

/-!
# Forms of thickness

Theorem 16.4.2 of Volume 10 of the handbook. Let `k` be a perfect field of characteristic `p`, let `L` be a subfield of `Ω = HahnSeries ℝ κ` over `k` whose absolute value is nontrivial, let `x_1, ..., x_r` be a `p`-basis of `L` over `k`, and let `∂_1, ..., ∂_r` be the derivations dual to it. Write `L̂` for the completion of `L`. The following are equivalent.

1. The valuation of `L` is thick (Definition 16.4.1).
2. `[L̂ : L̂^p] = [L : L^p]`.
3. The `p`-monomials `x^α` are linearly independent over `L̂^p`.
4. The extension `L̂/L` is separable in the sense of Definition 3.2.2.
5. The derivations `∂_1, ..., ∂_r` are bounded.
6. Every derivation of `L` over `k` is bounded.

## Main definitions

* `valuedAbsVal L`: the valued field structure of `L` from the absolute value of `Ω`. It is a local instance here, and `UniformSpace.Completion L` is the completion `L̂`.

## Main results

* `span_pMonomial_completion`: the `p`-monomials of a `p`-basis of `L` span `L̂` over `L̂^p`.
* `IsThicknessConstant.linearIndependent_completion`: (i) implies (iii). The proof is `linearIndependent_completion_of_le`, for any finite family with a thickness inequality.
* `exists_isThicknessConstant_of_linearIndependent_completion`: (iii) implies (i).
* `finrank_completion_eq_iff`: (ii) is equivalent to (iii).
* `linearIndependent_completion_iff_preservesPIndep`: (iii) is equivalent to (iv).
* `isThickValuation_iff_bounded_derivation`: (i) is equivalent to (v).
* `isThickValuation_tfae`: Theorem 16.4.2.

The steps (i) to (iv) hold for any valued field: they are the lemmas of `Singularity/Monomialization/Thick/ValuedCompletion.lean`, applied to `L`, and `[L : L^p] = p^{|B|}` is `finrank_pthPowers_eq` there.

The last claim of Theorem 16.4.2 is `IsThicknessConstant.absVal_mul_derivation_le`, and (i) is equivalent to (vi) by `isThick_iff_isThickValuation`, both in `Singularity/Flows/Bridge.lean`.

## Choices

The field `L^p` is `pthPowers L p` and `L̂^p` is `pthPowers L̂ p`, and the degrees are `Module.finrank`. Form (ii) is `[L̂ : L̂^p] = [L : L^p]`; the book adds `[L : L^p] = p^r`, which is `finrank_pSubring_eq` for the `p`-basis. Form (iv) is `PreservesPIndep p L L̂`, the separability of Definition 3.2.2 in the form of Mac Lane's criterion. As in `PPowerCriterion`, the derivations dual to the `p`-basis are a family `D b ∈ Der_k(L)`, `b ∈ B`, with `D b b' = 1` if `b = b'` and `0` otherwise. The constant of form (v) is the same for all `b ∈ B`.

## Proof

(i) implies (iii): a relation `∑_α e_α^p x^α = 0` over `L̂^p` with a nonzero term of largest value `M` is approximated by `∑_α c_α^p x^α` with `c_α ∈ L` close to `e_α`, whose value is below `C M` while its largest term has value `M`, against thickness. (iii) implies (i): the coordinates in a basis over the complete field `L̂^p` are bounded (`exists_valuation_coeff_le`). The monomials span `L̂` over `L̂^p`, because their span is closed and contains the dense subfield `L` (`span_image_eq_top`), so (ii) and (iii) both say that their number `p^r` is the dimension. Form (iv) is (iii) by Mac Lane's criterion for a `p`-basis (`preservesPIndep_of_isPBasis`). Forms (i), (v) and (vi) are equivalent by Proposition 18.4.4 (`isThick_tfae`), since the dual derivations are the partial derivatives `pBasisPartial`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion
  Singularity.T3CompletionDegree
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/-- The valued field structure of a subfield `L` of `Ω` over `k`, from the absolute value of `Ω`. -/
@[instance_reducible]
noncomputable def valuedAbsVal (L : IntermediateField k (HahnSeries ℝ κ)) : Valued L ℝ≥0 :=
  Valued.mk' (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

attribute [local instance] valuedAbsVal

variable {L : IntermediateField k (HahnSeries ℝ κ)} [(Valued.v : Valuation L ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
/-- The value of `z ∈ L` in the completion is its absolute value in `Ω`. -/
theorem valued_coe_completion (z : L) :
    Valued.v (z : UniformSpace.Completion L) = absVal (z : HahnSeries ℝ κ) :=
  Valued.valuedCompletion_apply z

/-- Theorem 16.4.2 of Volume 10, a step of the proof: the `p`-monomials of a finite `p`-basis `B` of `L` over a perfect field `k` span the completion `L̂` over `L̂^p`. -/
theorem span_pMonomial_completion [Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    (hB : IsPBasis k p B) :
    Submodule.span (pthPowers (UniformSpace.Completion L) p)
      (Set.range fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) = ⊤ := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact ValuedCompletion.span_pMonomial hB

/-- Theorem 16.4.2 of Volume 10, the proof that (i) implies (iii), for any finite family: if nonzero `x_i ∈ L` satisfy `C max_i |c_i^p x_i| ≤ |∑_i c_i^p x_i|` for all `c_i ∈ L`, with `C > 0`, then they are linearly independent over `L̂^p`. -/
theorem linearIndependent_completion_of_le [Fact p.Prime] [CharP k p] {ι : Type*} [Fintype ι]
    {b : ι → L} (hb0 : ∀ i, b i ≠ 0) {C : ℝ≥0} (hC0 : 0 < C)
    (hC : ∀ c : ι → L,
      C * Finset.univ.sup (fun i => absVal ((c i ^ p * b i : L) : HahnSeries ℝ κ)) ≤
        absVal ((∑ i, c i ^ p * b i : L) : HahnSeries ℝ κ)) :
    LinearIndependent (pthPowers (UniformSpace.Completion L) p)
      fun i => ((b i : L) : UniformSpace.Completion L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact ValuedCompletion.linearIndependent_of_le hb0 hC0 hC

/-- Theorem 16.4.2 of Volume 10, (i) implies (iii): if the valuation of `L` has a thickness constant `C` for the finite `p`-basis `B`, then the `p`-monomials of `B` are linearly independent over `L̂^p`. -/
theorem IsThicknessConstant.linearIndependent_completion [Fact p.Prime] [CharP k p]
    {B : Finset L} {C : ℝ≥0} (hB : IsPBasis k p B) (hC : IsThicknessConstant L p B C) :
    LinearIndependent (pthPowers (UniformSpace.Completion L) p)
      fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L) := by
  classical
  exact linearIndependent_completion_of_le hB.1.ne_zero hC.1 hC.2

/-- Theorem 16.4.2 of Volume 10, (iii) implies (i): if the `p`-monomials of the finite `p`-basis `B` of `L` are linearly independent over `L̂^p`, then the valuation of `L` has a thickness constant for `B`. -/
theorem exists_isThicknessConstant_of_linearIndependent_completion [Fact p.Prime] [CharP k p]
    {B : Finset L}
    (h : LinearIndependent (pthPowers (UniformSpace.Completion L) p)
      fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) :
    ∃ C, IsThicknessConstant L p B C := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact ValuedCompletion.exists_le_of_linearIndependent h

/-- Theorem 16.4.2 of Volume 10, (ii) is equivalent to (iii): for a finite `p`-basis `B` of `L` over a perfect field `k`, `[L̂ : L̂^p] = [L : L^p]` exactly when the `p`-monomials of `B` are linearly independent over `L̂^p`. -/
theorem finrank_completion_eq_iff [Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    (hB : IsPBasis k p B) :
    finrank (pthPowers (UniformSpace.Completion L) p) (UniformSpace.Completion L) =
        finrank (pthPowers L p) L ↔
      LinearIndependent (pthPowers (UniformSpace.Completion L) p)
        fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact ValuedCompletion.finrank_eq_iff hB

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
/-- Theorem 16.4.2 of Volume 10, (iii) is equivalent to (iv): for a finite `p`-basis `B` of `L` over a perfect field `k`, the `p`-monomials of `B` are linearly independent over `L̂^p` exactly when `L̂/L` is separable in the sense of Definition 3.2.2. -/
theorem linearIndependent_completion_iff_preservesPIndep [Fact p.Prime] [CharP k p]
    [PerfectField k] {B : Finset L} (hB : IsPBasis k p B) :
    LinearIndependent (pthPowers (UniformSpace.Completion L) p)
        (fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L)) ↔
      PreservesPIndep p L (UniformSpace.Completion L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  exact ValuedCompletion.linearIndependent_iff_preservesPIndep hB

omit [(Valued.v : Valuation L ℝ≥0).IsNontrivial] in
open Classical in
/-- Theorem 16.4.2 of Volume 10, (i) is equivalent to (v): for a finite `p`-basis `B` of `L` over a perfect field `k`, with dual derivations `D b`, `b ∈ B`, the valuation of `L` is thick exactly when there is `C` with `|D_b g| ≤ C |g|` for all `b ∈ B` and `g ∈ L`. -/
theorem isThickValuation_iff_bounded_derivation [hp : Fact p.Prime] [CharP k p] [PerfectField k]
    {B : Finset L} (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) :
    IsThickValuation L p B ↔ ∃ C : ℝ≥0, ∀ (b : B) (g : L),
      absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : HasBoundedDerivations L ↔ ∀ b : B, ∃ C : ℝ≥0, ∀ g : L,
      absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ) := by
    have h := (isThick_tfae hB (absVal.comap (algebraMap L (HahnSeries ℝ κ)))).out 1 2
    simp only [← derivation_eq_pBasisPartial hB hD] at h
    exact h
  rw [← isThick_iff_isThickValuation hB, key]
  constructor
  · intro h
    choose C hC using h
    refine ⟨∑ b, C b, fun b g => (hC b g).trans ?_⟩
    gcongr
    exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ b)
  · rintro ⟨C, hC⟩ b
    exact ⟨C, hC b⟩

open Classical in
/-- Theorem 16.4.2 of Volume 10. Let `k` be a perfect field of characteristic `p`, let `L` be a subfield of `Ω` over `k` with a nontrivial absolute value, let `B` be a finite `p`-basis of `L` over `k`, and let `D b`, `b ∈ B`, be the derivations dual to it. The following are equivalent: (i) the valuation of `L` is thick; (ii) `[L̂ : L̂^p] = [L : L^p]`; (iii) the `p`-monomials of `B` are linearly independent over `L̂^p`; (iv) `L̂/L` is separable in the sense of Definition 3.2.2; (v) there is `C` with `|D_b g| ≤ C |g|` for all `b` and `g`; (vi) every derivation of `L` over `k` is bounded. -/
theorem isThickValuation_tfae [Fact p.Prime] [CharP k p] [PerfectField k] {B : Finset L}
    (hB : IsPBasis k p B) {D : B → Derivation k L L}
    (hD : ∀ b b' : B, D b b' = if b = b' then 1 else 0) :
    List.TFAE [IsThickValuation L p B,
      finrank (pthPowers (UniformSpace.Completion L) p) (UniformSpace.Completion L) =
        finrank (pthPowers L p) L,
      LinearIndependent (pthPowers (UniformSpace.Completion L) p)
        fun α : B → Fin p => ((pMonomial B α : L) : UniformSpace.Completion L),
      PreservesPIndep p L (UniformSpace.Completion L),
      ∃ C : ℝ≥0, ∀ (b : B) (g : L),
        absVal ((D b g : L) : HahnSeries ℝ κ) ≤ C * absVal (g : HahnSeries ℝ κ),
      HasBoundedDerivations L] := by
  tfae_have 1 → 3 := fun ⟨_, _, hC⟩ => hC.linearIndependent_completion hB
  tfae_have 3 → 1 := fun h => ⟨hB, exists_isThicknessConstant_of_linearIndependent_completion h⟩
  tfae_have 2 ↔ 3 := finrank_completion_eq_iff hB
  tfae_have 3 ↔ 4 := linearIndependent_completion_iff_preservesPIndep hB
  tfae_have 1 ↔ 5 := isThickValuation_iff_bounded_derivation hB hD
  tfae_have 6 ↔ 1 := isThick_iff_isThickValuation hB
  tfae_finish

end Singularity.Monomialization
