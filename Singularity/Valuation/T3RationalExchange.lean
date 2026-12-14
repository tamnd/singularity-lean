/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalComplete
import Singularity.Valuation.T3StepRankOneDerivation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The exchange of a `p`-basis and dense rational subfields

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It uses the automorphisms of Theorem 7.4.5 of Volume 9 of the handbook (Theorem 6.11.5), from `Singularity/Valuation/T3RationalComplete.lean`, to prove the parts of Corollary 7.4.7 (Corollary 6.11.6) and Lemma 7.4.10 (Lemma 6.11.9) that are about a complete field.

## Main definitions

* `Singularity.T3RationalComplete.pspan p w s`: the span over `K^p` of the `p`-monomials of the family `w` whose exponents are `0` outside the set `s`. It is closed under products (`pspanAlg`), and it contains `K^p(w i : i ∈ s)` (`mem_pspan_of_mem_adjoin`).

## Main results

* `Singularity.T3RationalComplete.isPBasisFamily_of_dense`: Lemma 7.4.10, part 1, and the first claim of Corollary 7.4.7. Let `K` be a complete valued field of rank one and characteristic `p` with `[K : K^p] = p ^ n`, and let `ζ` be a family of `n` elements such that `k(ζ)` is dense. Then `ζ` is a `p`-basis of `K`. `IsRationalCoordinateSystem.isPBasisFamily` is the case of a rational coordinate system.
* `Singularity.T3RationalComplete.IsPBasisFamily.exists_not_mem_adjoin`: Lemma 7.4.10, part 2, the first claim. If `g ∉ K^p`, then `g ∉ M_j = K^p(ζ_i : i ≠ j)` for some `j`.
* `Singularity.T3RationalComplete.IsPBasisFamily.update`: Lemma 7.4.10, part 2, the second claim. If `g ∉ M_j`, then the family that we get from `ζ` when we replace `ζ j` by `g` is a `p`-basis.
* `Singularity.T3RationalComplete.exists_algEquiv_apply_eq`: Lemma 7.4.10, part 3, the automorphism. For `g ∉ M_j` there is a constant such that each `g'` close enough to `g` is `φ g` for an automorphism `φ` of `K` over `k` that keeps the values. Then `g' ∉ K^p`.
* `Singularity.T3RationalComplete.exists_mem_algEquiv_apply_eq`: Lemma 7.4.10, part 4, the element `g₀`. For a dense subfield `R`, some `g₀ ∈ R` with `v g₀ = v g` and `g₀ ∉ K^p` is `φ g` for such an automorphism.
* `Singularity.T3RationalComplete.exists_dense_algEquiv`: Corollary 7.4.7 (Corollary 6.11.6) for a complete field. If `k(ζ)` is dense and `[K : K^p] = p ^ n`, and `R` is a dense subfield, then there are `ζ' i ∈ R` with `v (ζ' i) = v (ζ i)` such that `k(ζ')` is dense. An automorphism of `K` over `k` that keeps the values maps `ζ` to `ζ'`.

## The proof

For part 1 the span over `K^p` of the `p`-monomials of `ζ` has finite dimension, so it is closed (`T3CompletionDegree.isClosed_submodule`). It is closed under products and contains `K^p` and `ζ`, so it contains `k(ζ)`, which is dense. So it is `K`. There are `p ^ n` monomials and `[K : K^p] = p ^ n`, so they are linearly independent.

For part 2 an element of `M_j` is in the span of the monomials with no `ζ j` (`mem_pspan_of_mem_adjoin`). So its coefficients at the other monomials are `0` (`IsPBasisFamily.coeff_eq_zero_of_mem_pspan`). If `g` were in each `M_j`, all its coefficients but the first would be `0`, and `g` would be in `K^p`. For the exchange, `ζ j` and `g` are not in `M_j`, and their `p`-th powers are. So `X ^ p - ζ j ^ p` and `X ^ p - g ^ p` are irreducible over `M_j` (`X_pow_sub_C_irreducible_of_prime`), and `M_j(ζ j)` and `M_j(g)` have the degree `p` over `M_j` (`finrank_adjoin_pow`). Since `M_j(ζ j) = K`, also `M_j(g) = K`. So the `p`-monomials of the new family span `K`, and the count gives the linear independence.

Part 3 is Theorem 7.4.5 for the new `p`-basis and the family `δ` with the only entry `g' - g` at `j`. For part 4 and Corollary 7.4.7 the density gives elements close enough, with a distance `v y` for some `y ≠ 0` with a small value (`exists_rate_lt_one`). An automorphism that keeps the values maps the dense subfield `k(ζ)` to the dense subfield `k(ζ')`.

## The scope

* The constant of part 3 is the constant `Kc` of `T3RationalComplete.exists_algEquiv` for the new `p`-basis, with the same change of the condition as there: the condition is `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1` and `v (g' - g) ≤ η * v g`, in place of `ν(g' - g) > C_g`.
* The file does not prove the claims of Lemma 7.4.10 about the extension to `K(g^{1/p})`, and the claims of parts 1 and 4 that `k(ζ)` and `R(g₀^{1/p})` are in the Setting. Corollary 7.4.7 here stops before the last step, HR(`F`), which needs Theorem 7.4.2, part 2 (Theorem 6.11.2, part 2). Theorem 7.4.2 and Theorem 7.4.9 (Theorem 6.11.8) are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Corollary 7.4.7 (Corollary 6.11.6) and Lemma 7.4.10, parts 1 to 4 (Lemma 6.11.9), with the expansion (R2).
* The handbook, Volume 9, Section 6.11: Corollary 6.11.6 and Lemma 6.11.9.
* The handbook, Volume 9, Section 7.2: Lemma 7.2.2 (the closure of `K^p` and the exchange of `p`-independent families).
-/

open scoped NNReal Topology

open Polynomial Module

namespace Singularity

namespace T3RationalComplete

section Span

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (p) in
/-- **The span of the `p`-monomials with a given support.** For a family `w` and a set `s` of indices, the span over `K^p` of the `p`-monomials `pmon p w β` with `β i = 0` for each `i ∉ s`. -/
def pspan (w : ι → K) (s : Set ι) : Submodule (pthPowers K p) K :=
  Submodule.span (pthPowers K p) (pmon p w '' {β | ∀ i ∉ s, pexp β i = 0})

omit [CharP K p] [DecidableEq ι] in
/-- **A monomial with the support in `s` is in the span.** -/
theorem mon_mem_pspan (w : ι → K) (s : Set ι) {γ : ι → ℕ} (hγ : ∀ i ∉ s, γ i = 0) :
    mon w γ ∈ pspan p w s := by
  rw [mon_eq_pow_mul_pmon p w γ]
  have h : pmon p w (modP γ) ∈ pspan p w s :=
    Submodule.subset_span ⟨modP γ, fun i hi => by simp [pexp, modP, hγ i hi], rfl⟩
  exact Submodule.smul_mem _ (⟨mon w (divP p γ) ^ p, pow_mem_pthPowers p _⟩ : pthPowers K p) h

/-- **The span contains `1`.** -/
theorem one_mem_pspan (w : ι → K) (s : Set ι) : (1 : K) ∈ pspan p w s := by
  have h := mon_mem_pspan (p := p) w s (γ := 0) fun _ _ => rfl
  simpa [mon] using h

/-- **The span is closed under products.** -/
theorem mul_mem_pspan (w : ι → K) (s : Set ι) {x y : K} (hx : x ∈ pspan p w s)
    (hy : y ∈ pspan p w s) : x * y ∈ pspan p w s := by
  unfold pspan at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, hα, rfl⟩ := hx
      obtain ⟨β, hβ, rfl⟩ := hy
      rw [pmon_def, pmon_def, ← mon_add]
      exact mon_mem_pspan w s fun i hi => by simp only [Pi.add_apply, hα i hi, hβ i hi, add_zero]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

variable (p) in
/-- **The span as a subalgebra.** -/
def pspanAlg (w : ι → K) (s : Set ι) : Subalgebra (pthPowers K p) K :=
  (pspan p w s).toSubalgebra (one_mem_pspan w s) fun _ _ hx hy => mul_mem_pspan w s hx hy

/-- **The field `K^p(w i : i ∈ s)` is in the span.** Each element of `K^p(w i : i ∈ s)` is a combination over `K^p` of the `p`-monomials of `w` with the support in `s`. -/
theorem mem_pspan_of_mem_adjoin (w : ι → K) (s : Set ι) {x : K}
    (hx : x ∈ IntermediateField.adjoin (pthPowers K p) (w '' s)) : x ∈ pspan p w s := by
  have hle : Algebra.adjoin (pthPowers K p) (w '' s) ≤ pspanAlg p w s := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    show w i ∈ pspan p w s
    rw [← mon_single w i]
    refine mon_mem_pspan w s fun i' hi' => ?_
    have h : i' ≠ i := by
      rintro rfl
      exact hi' hi
    rw [Pi.single_eq_of_ne h]
  have hx' : x ∈ (IntermediateField.adjoin (pthPowers K p) (w '' s)).toSubalgebra := hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ =>
    (T3StepRankOne.isIntegral_pthPowers (p := p) y).isAlgebraic] at hx'
  exact hle hx'

omit [CharP K p] in
/-- **The `p`-monomial of one variable.** -/
theorem pmon_modP_single (ζ : ι → K) (j : ι) : pmon p ζ (modP (Pi.single j 1)) = ζ j := by
  have h := mon_eq_pow_mul_pmon p ζ (Pi.single j 1)
  have h0 : divP p (Pi.single j 1 : ι → ℕ) = 0 := by
    funext i
    simp only [divP, Pi.zero_apply]
    refine Nat.div_eq_of_lt (lt_of_le_of_lt ?_ hp.out.one_lt)
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [h0, mon_single] at h
  rw [h]
  simp [mon]

omit [Fintype ι] in
/-- **The exponent of one variable.** The exponent of `ζ j` in the `p`-monomial `ζ j` is `1`. -/
theorem pexp_modP_single (j : ι) : pexp (modP (p := p) (Pi.single j 1 : ι → ℕ)) j = 1 := by
  simp [pexp, modP, Nat.mod_eq_of_lt hp.out.one_lt]

end Span

section Degree

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **The degree of a simple extension of an intermediate field.** Let `E` be a field between `K^p` and `K`, and let `x ∉ E`. Then `[E(x) : E] = p`, since `X ^ p - x ^ p` is irreducible over `E`. -/
theorem finrank_adjoin_pow {E : IntermediateField (pthPowers K p) K} {x : K} (hx : x ∉ E) :
    finrank E (IntermediateField.adjoin E {x}) = p := by
  have hint : IsIntegral E x := (T3StepRankOne.isIntegral_pthPowers (p := p) x).tower_top
  have hmem : x ^ p ∈ E := E.algebraMap_mem ⟨x ^ p, pow_mem_pthPowers p x⟩
  have hirr : Irreducible (X ^ p - C (⟨x ^ p, hmem⟩ : E)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hx ?_
    have h : (b : K) = x := by
      refine frobenius_inj K p ?_
      rw [frobenius_def, frobenius_def]
      have h1 := congrArg Subtype.val hb
      simpa using h1
    rw [← h]
    exact b.2
  have hroot : aeval x (X ^ p - C (⟨x ^ p, hmem⟩ : E)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  rw [IntermediateField.adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hp.out.ne_zero),
    natDegree_X_pow_sub_C]

end Degree

section PBasis

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace IsPBasisFamily

variable {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

include hζ in
/-- **The coefficients of a multiple by a `p`-th power.** -/
theorem coeff_pow_mul (c x : K) : hζ.coeff (c ^ p * x) = c • hζ.coeff x := by
  refine hζ.coeff_eq ?_
  conv_lhs => rw [hζ.coeff_spec x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

include hζ in
/-- **The coefficients of a `p`-monomial.** -/
theorem coeff_pmon (α : ι → Fin p) : hζ.coeff (pmon p ζ α) = Pi.single α 1 := by
  refine hζ.coeff_eq ?_
  rw [Fintype.sum_eq_single α fun β hβ => by
    rw [Pi.single_eq_of_ne hβ, zero_pow hp.out.ne_zero, zero_mul]]
  rw [Pi.single_eq_same, one_pow, one_mul]

include hζ in
/-- **The coefficients of an element of the span.** If `x` is in the span of the `p`-monomials with the support in `s`, then the coefficient of `x` at each exponent `β` with `β i ≠ 0` for some `i ∉ s` is `0`. -/
theorem coeff_eq_zero_of_mem_pspan {s : Set ι} {x : K} (hx : x ∈ pspan p ζ s)
    {β : ι → Fin p} {i : ι} (hi : i ∉ s) (hβ : pexp β i ≠ 0) : hζ.coeff x β = 0 := by
  unfold pspan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    rw [hζ.coeff_pmon α, Pi.single_eq_of_ne]
    rintro rfl
    exact hβ (hα i hi)
  | zero => rw [hζ.coeff_zero]; rfl
  | add x y _ _ hx hy => rw [hζ.coeff_add, Pi.add_apply, hx, hy, add_zero]
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers a.2
    have e : a • x = c ^ p * x := by rw [hc]; rfl
    rw [e, hζ.coeff_pow_mul, Pi.smul_apply, hx, smul_zero]

include hζ in
/-- **An element outside `K^p` is outside some `M_j`.** Volume 9, Lemma 7.4.10, part 2, the first claim, of the handbook (Lemma 6.11.9, part 2). Let `ζ` be a finite `p`-basis of `K` and let `g ∉ K^p`. Then `g ∉ M_j = K^p(ζ_i : i ≠ j)` for some `j`. -/
theorem exists_not_mem_adjoin {g : K} (hg : g ∉ pthPowers K p) :
    ∃ j, g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ) := by
  by_contra h
  push Not at h
  apply hg
  have hc : ∀ β, β ≠ modP (0 : ι → ℕ) → hζ.coeff g β = 0 := by
    intro β hβ
    obtain ⟨i, hi⟩ : ∃ i, pexp β i ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hβ (funext fun i => Fin.ext (by simpa [modP, pexp] using h' i))
    exact hζ.coeff_eq_zero_of_mem_pspan (mem_pspan_of_mem_adjoin ζ {i}ᶜ (h i)) (by simp) hi
  rw [hζ.coeff_spec g, Fintype.sum_eq_single (modP (0 : ι → ℕ)) fun β hβ => by
    rw [hc β hβ, zero_pow hp.out.ne_zero, zero_mul], pmon_modP_zero, mul_one]
  exact pow_mem_pthPowers p _

include hζ in
/-- **An element of a `p`-basis is not in the field of the others.** -/
theorem not_mem_adjoin_compl (j : ι) :
    ζ j ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ) := by
  intro h
  have h1 := hζ.coeff_eq_zero_of_mem_pspan (mem_pspan_of_mem_adjoin ζ {j}ᶜ h) (i := j)
    (β := modP (Pi.single j 1)) (by simp) (by rw [pexp_modP_single]; exact one_ne_zero)
  rw [← pmon_modP_single (p := p) ζ j, hζ.coeff_pmon, Pi.single_eq_same] at h1
  exact one_ne_zero h1

include hζ in
/-- **The exchange.** Volume 9, Lemma 7.4.10, part 2, the second claim, of the handbook (Lemma 6.11.9, part 2). Let `ζ` be a finite `p`-basis of `K`, and let `g ∉ M_j = K^p(ζ_i : i ≠ j)`. Then the family that we get from `ζ` when we replace `ζ j` by `g` is a `p`-basis of `K`. -/
theorem update (j : ι) {g : K}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)) :
    IsPBasisFamily p (Function.update ζ j g) := by
  set E := IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)
  set w := Function.update ζ j g
  have htop1 : IntermediateField.adjoin E {ζ j} = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := pthPowers K p),
      IntermediateField.adjoin_adjoin_left, eq_top_iff]
    intro x _
    have hle : Submodule.span (pthPowers K p) (Set.range (pmon p ζ)) ≤
        (IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ ∪ {ζ j})).toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      show (∏ i, ζ i ^ pexp β i) ∈ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ ∪ {ζ j})
      refine prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin _ _ ?_) _
      by_cases h : i = j
      · exact Or.inr (by rw [h]; exact Set.mem_singleton _)
      · exact Or.inl ⟨i, h, rfl⟩
    exact hle (hζ.2 x)
  have hfin : FiniteDimensional E (IntermediateField.adjoin E {ζ j}) :=
    IntermediateField.adjoin.finiteDimensional
      (T3StepRankOne.isIntegral_pthPowers (p := p) (ζ j)).tower_top
  have hle : IntermediateField.adjoin E {g} ≤ IntermediateField.adjoin E {ζ j} := by
    rw [htop1]
    exact le_top
  have htop2 : IntermediateField.adjoin E {g} = ⊤ := by
    rw [IntermediateField.eq_of_le_of_finrank_eq hle
      (by rw [finrank_adjoin_pow hg, finrank_adjoin_pow (hζ.not_mem_adjoin_compl j)]), htop1]
  have hw : ∀ x : K, x ∈ IntermediateField.adjoin (pthPowers K p) (w '' Set.univ) := by
    intro x
    have h1 : (IntermediateField.adjoin E {g}).restrictScalars (pthPowers K p) = ⊤ := by
      rw [htop2, IntermediateField.restrictScalars_top]
    rw [IntermediateField.adjoin_adjoin_left] at h1
    have hx : x ∈ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ ∪ {g}) := by
      rw [h1]
      exact IntermediateField.mem_top
    refine IntermediateField.adjoin.mono _ _ _ ?_ hx
    rintro _ (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, Set.mem_univ i, Function.update_of_ne hi _ _⟩
    · exact ⟨j, Set.mem_univ j, Function.update_self _ _ _⟩
  have hspan : ⊤ ≤ Submodule.span (pthPowers K p) (Set.range (pmon p w)) := fun x _ =>
    Submodule.span_mono (Set.image_subset_range _ _) (mem_pspan_of_mem_adjoin w Set.univ (hw x))
  have hcard : Fintype.card (ι → Fin p) = finrank (pthPowers K p) K :=
    (finrank_eq_card_basis (Basis.mk hζ.1 fun x _ => hζ.2 x)).symm
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard,
    fun x => hspan Submodule.mem_top⟩

include hζ in
/-- **The entries of a `p`-basis are not `0`.** -/
theorem ne_zero (i : ι) : ζ i ≠ 0 := by
  rw [← pmon_modP_single (p := p) ζ i]
  exact hζ.1.ne_zero _

end IsPBasisFamily

section Valued

variable [Valued K ℝ≥0] [hK : (Valued.v : Valuation K ℝ≥0).IsNontrivial]

/-- **Elements of small value.** In a valued field of rank one, for each `ε > 0` there is `y ≠ 0` with `v y < ε`. -/
theorem exists_ne_zero_valuation_lt {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ y : K, y ≠ 0 ∧ Valued.v y < ε := by
  obtain ⟨x, hx0, hx1⟩ := hK.exists_val_nontrivial
  have hx : x ≠ 0 := (Valuation.ne_zero_iff _).mp hx0
  obtain ⟨u, hu0, hu1⟩ : ∃ u : K, u ≠ 0 ∧ Valued.v u < 1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hu1
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨u ^ n, pow_ne_zero _ hu0, by rwa [map_pow]⟩

omit [CharP K p] in
/-- **A small rate.** For each `Kc ≥ 1` there is `y ≠ 0` with `Kc ^ 2 * (Kc * v y) ^ (p - 1) < 1`. So `η = v y` satisfies the condition of `T3RationalComplete.exists_algEquiv`. -/
theorem exists_rate_lt_one {Kc : ℝ≥0} (hKc : 1 ≤ Kc) :
    ∃ y : K, y ≠ 0 ∧ Kc ^ 2 * (Kc * Valued.v y) ^ (p - 1) < 1 := by
  have hK0 : 0 < Kc := zero_lt_one.trans_le hKc
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_valuation_lt (K := K) (inv_pos.mpr (pow_pos hK0 3))
  refine ⟨y, hy0, ?_⟩
  have h3 : Kc ^ 3 * Valued.v y < 1 :=
    calc Kc ^ 3 * Valued.v y < Kc ^ 3 * (Kc ^ 3)⁻¹ := mul_lt_mul_of_pos_left hy (pow_pos hK0 3)
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hK0.ne')
  have hle : Kc * Valued.v y ≤ 1 :=
    (mul_le_mul_left (le_self_pow₀ hKc (by norm_num)) _).trans h3.le
  calc Kc ^ 2 * (Kc * Valued.v y) ^ (p - 1) ≤ Kc ^ 2 * (Kc * Valued.v y) :=
        mul_le_mul_right (pow_le_of_le_one zero_le hle
          (Nat.sub_ne_zero_of_lt hp.out.one_lt)) _
    _ = Kc ^ 3 * Valued.v y := by ring
    _ < 1 := h3

/-- **A closed set that contains a dense subfield is the whole field.** Let `E` be a dense subfield of a valued field `K` of rank one, and let `S` be a closed set with `E ⊆ S`. Then each element of `K` is in `S`. -/
theorem mem_of_isClosed_of_dense {E : Subfield K}
    (hE : DenseSubfield (Valued.v : Valuation K ℝ≥0) E) {S : Set K} (hS : IsClosed S)
    (hES : (E : Set K) ⊆ S) (z : K) : z ∈ S := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  refine hS.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_valuation_lt (K := K) (Real.toNNReal_pos.mpr hε)
  obtain ⟨c, hc, hzc⟩ := hE z y hy0
  refine ⟨c, hES hc, ?_⟩
  rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  calc ((Valued.v (z - c) : ℝ≥0) : ℝ) < (Valued.v y : ℝ≥0) := by exact_mod_cast hzc
    _ < ε := Real.lt_toNNReal_iff_coe_lt.mp hy

variable [CompleteSpace K]

/-- **A dense rational subfield gives a `p`-basis.** Volume 9, Lemma 7.4.10, part 1, of the handbook (Lemma 6.11.9, part 1), and the first claim of Corollary 7.4.7 (Corollary 6.11.6). Let `K` be a complete valued field of rank one and characteristic `p` with `[K : K^p] = p ^ n`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a family of `n` elements such that `k(ζ)` is dense in `K`. Then `ζ` is a `p`-basis of `K`. -/
theorem isPBasisFamily_of_dense (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] {ζ : ι → K}
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    (hdeg : finrank (pthPowers K p) K = p ^ Fintype.card ι) : IsPBasisFamily p ζ := by
  have hsub : ((IntermediateField.adjoin k (Set.range ζ)).toSubfield : Set K) ⊆
      (pspan p ζ Set.univ : Set K) := by
    intro x hx
    refine mem_pspan_of_mem_adjoin ζ Set.univ ?_
    rw [Set.image_univ]
    have hle : (IntermediateField.adjoin k (Set.range ζ)).toSubfield ≤
        (IntermediateField.adjoin (pthPowers K p) (Set.range ζ)).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | hx)
      · have hc : algebraMap k K c = algebraMap k K ((frobeniusEquiv k p).symm c) ^ p := by
          rw [← map_pow, frobeniusEquiv_symm_pow_p]
        rw [hc]
        exact (IntermediateField.adjoin (pthPowers K p) (Set.range ζ)).algebraMap_mem
          ⟨_, pow_mem_pthPowers p _⟩
      · exact IntermediateField.subset_adjoin _ _ hx
    exact hle hx
  have hfin : FiniteDimensional (pthPowers K p) (pspan p ζ Set.univ) :=
    FiniteDimensional.span_of_finite (pthPowers K p) (Set.toFinite _)
  have hclosed : IsClosed (pspan p ζ Set.univ : Set K) := T3CompletionDegree.isClosed_submodule _
  have hspan : ⊤ ≤ Submodule.span (pthPowers K p) (Set.range (pmon p ζ)) := fun x _ =>
    Submodule.span_mono (Set.image_subset_range _ _)
      (mem_of_isClosed_of_dense hd hclosed hsub x)
  have hcard : Fintype.card (ι → Fin p) = finrank (pthPowers K p) K := by
    rw [hdeg, Fintype.card_fun, Fintype.card_fin]
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard,
    fun x => hspan Submodule.mem_top⟩

/-- **A rational coordinate system is a `p`-basis.** Volume 9, Lemma 7.4.10, part 1, of the handbook (Lemma 6.11.9, part 1). Let `K` be a complete valued field of rank one and characteristic `p` in the analytic regime, `[K : K^p] = p ^ (m + 1)`, and let `ζ` be a rational coordinate system of `K` over a perfect field `k`. Then `ζ` is a `p`-basis of `K`. -/
theorem _root_.Singularity.IsRationalCoordinateSystem.isPBasisFamily (k : Type*) [Field k]
    [ExpChar k p] [PerfectRing k p] [Algebra k K] {m : ℕ} {ζ : Fin (m + 1) → K}
    (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    (hdeg : IsAnalyticRegime K p m) : IsPBasisFamily p ζ := by
  refine isPBasisFamily_of_dense k (fun z y hy => ?_) ?_
  · obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h => hy (congrArg Subtype.val h))
    exact ⟨c.1, hc, h⟩
  · rw [Fintype.card_fin]
    exact hdeg

variable {ζ : ι → K}

/-- **The automorphism that moves an element outside `M_j`.** Volume 9, Lemma 7.4.10, part 3, of the handbook (Lemma 6.11.9, part 3). Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ζ`, let `k` be a perfect field with an algebra map into `K`, and let `g ∉ M_j = K^p(ζ_i : i ≠ j)`. There is `Kc ≥ 1` with the following property. Let `η` satisfy `Kc ^ 2 * (Kc * η) ^ (p - 1) < 1`, and let `v (g' - g) ≤ η * v g`. Then some automorphism `φ` of `K` over `k` maps `g` to `g'`. It keeps the values, `v (φ x - x) ≤ Kc * η * v x` for each `x`, `φ` and its inverse are continuous, and `g' ∉ K^p`. -/
theorem exists_algEquiv_apply_eq (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] (hζ : IsPBasisFamily p ζ) {g : K} {j : ι}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)) :
    ∃ Kc : ℝ≥0, 1 ≤ Kc ∧ ∀ η : ℝ≥0, Kc ^ 2 * (Kc * η) ^ (p - 1) < 1 → ∀ g' : K,
      Valued.v (g' - g) ≤ η * Valued.v g →
      ∃ φ : K ≃ₐ[k] K, φ g = g' ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧
        (∀ x, Valued.v (φ x - x) ≤ Kc * η * Valued.v x) ∧ Continuous φ ∧
          Continuous φ.symm ∧ g' ∉ pthPowers K p := by
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv (hζ.update j hg) k
  refine ⟨Kc, h1, fun η hη g' hg' => ?_⟩
  obtain ⟨φ, hφζ, hv, hsub, hc, hc'⟩ := hKc η hη (Pi.single j (g' - g)) fun i => by
    by_cases h : i = j
    · rw [h, Pi.single_eq_same, Function.update_self]
      exact hg'
    · rw [Pi.single_eq_of_ne h, map_zero]
      exact zero_le
  have hφg : φ g = g' := by
    have h := hφζ j
    rw [Function.update_self, Pi.single_eq_same] at h
    rw [h]
    ring
  refine ⟨φ, hφg, hv, hsub, hc, hc', fun hp' => hg ?_⟩
  obtain ⟨b, hb⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers hp'
  have e : g = φ.symm b ^ p := by
    rw [← map_pow, hb, ← hφg, AlgEquiv.symm_apply_apply]
  have hgp : g ∈ pthPowers K p := by
    rw [e]
    exact pow_mem_pthPowers p _
  exact IntermediateField.algebraMap_mem _ (⟨g, hgp⟩ : pthPowers K p)

/-- **The element `g₀` of a dense subfield.** Volume 9, Lemma 7.4.10, part 4, of the handbook (Lemma 6.11.9, part 4), for a complete field. Let `K`, `ζ`, `k`, `g` and `j` be as in `exists_algEquiv_apply_eq`, and let `R` be a dense subfield of `K`. Then there is `g₀ ∈ R` with `v g₀ = v g` and `g₀ ∉ K^p`, and an automorphism `φ` of `K` over `k` that keeps the values maps `g` to `g₀`. -/
theorem exists_mem_algEquiv_apply_eq (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] (hζ : IsPBasisFamily p ζ) {g : K} {j : ι}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)) {R : Subfield K}
    (hR : DenseSubfield (Valued.v : Valuation K ℝ≥0) R) :
    ∃ g₀ ∈ R, Valued.v g₀ = Valued.v g ∧ g₀ ∉ pthPowers K p ∧
      ∃ φ : K ≃ₐ[k] K, φ g = g₀ ∧ (∀ x, Valued.v (φ x) = Valued.v x) ∧ Continuous φ ∧
        Continuous φ.symm := by
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv_apply_eq k hζ hg
  obtain ⟨y, hy0, hy⟩ := exists_rate_lt_one (K := K) (p := p) h1
  have hg0 : g ≠ 0 := fun h => hg (by rw [h]; exact zero_mem _)
  obtain ⟨c, hc, hgc⟩ := hR g (y * g) (mul_ne_zero hy0 hg0)
  have hcg : Valued.v (c - g) ≤ Valued.v y * Valued.v g := by
    rw [Valuation.map_sub_swap, ← map_mul]
    exact hgc.le
  obtain ⟨φ, hφg, hv, -, hφc, hφc', hcp⟩ := hKc _ hy c hcg
  refine ⟨c, hc, ?_, hcp, φ, hφg, hv, hφc, hφc'⟩
  rw [← hφg, hv]

/-- **Moving a dense rational subfield into a dense subfield.** Volume 9, Corollary 7.4.7 of the handbook (Corollary 6.11.6), for a complete field, without the last step HR(`F`). Let `K` be a complete valued field of rank one and characteristic `p` with `[K : K^p] = p ^ n`, let `k` be a perfect field with an algebra map into `K`, and let `ζ` be a family of `n` elements such that `k(ζ)` is dense in `K`. Let `R` be a dense subfield of `K`. Then there are `ζ' i ∈ R` with `v (ζ' i) = v (ζ i)` such that `k(ζ')` is dense in `K`, and an automorphism `φ` of `K` over `k` that keeps the values maps `ζ i` to `ζ' i` for each `i`. -/
theorem exists_dense_algEquiv (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K]
    (hd : DenseSubfield (Valued.v : Valuation K ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield)
    (hdeg : finrank (pthPowers K p) K = p ^ Fintype.card ι) {R : Subfield K}
    (hR : DenseSubfield (Valued.v : Valuation K ℝ≥0) R) :
    ∃ ζ' : ι → K, (∀ i, ζ' i ∈ R) ∧ (∀ i, Valued.v (ζ' i) = Valued.v (ζ i)) ∧
      DenseSubfield (Valued.v : Valuation K ℝ≥0)
        (IntermediateField.adjoin k (Set.range ζ')).toSubfield ∧
      ∃ φ : K ≃ₐ[k] K, (∀ i, φ (ζ i) = ζ' i) ∧ ∀ x, Valued.v (φ x) = Valued.v x := by
  have hζ : IsPBasisFamily p ζ := isPBasisFamily_of_dense k hd hdeg
  obtain ⟨Kc, h1, hKc⟩ := exists_algEquiv hζ k
  obtain ⟨y, hy0, hy⟩ := exists_rate_lt_one (K := K) (p := p) h1
  have hex : ∀ i, ∃ c ∈ R, Valued.v (ζ i - c) < Valued.v (y * ζ i) := fun i =>
    hR (ζ i) (y * ζ i) (mul_ne_zero hy0 (hζ.ne_zero i))
  choose ζ' hζ'R hζ' using hex
  obtain ⟨φ, hφ, hv, -, -, -⟩ := hKc _ hy (ζ' - ζ) fun i => by
    rw [Pi.sub_apply, Valuation.map_sub_swap, ← map_mul]
    exact (hζ' i).le
  have hφ' : ∀ i, φ (ζ i) = ζ' i := fun i => by
    rw [hφ i, Pi.sub_apply]
    ring
  have hmap : (IntermediateField.adjoin k (Set.range ζ)).map (φ : K →ₐ[k] K) =
      IntermediateField.adjoin k (Set.range ζ') := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact congrArg (fun S => IntermediateField.adjoin k (Set.range S)) (funext hφ')
  refine ⟨ζ', hζ'R, fun i => by rw [← hφ' i, hv], fun z y' hy' => ?_, φ, hφ', hv⟩
  have hy'' : φ.symm y' ≠ 0 := fun h => hy' (by rw [← φ.apply_symm_apply y', h, map_zero])
  obtain ⟨c, hc, hzc⟩ := hd (φ.symm z) (φ.symm y') hy''
  refine ⟨φ c, ?_, ?_⟩
  · show φ c ∈ IntermediateField.adjoin k (Set.range ζ')
    rw [← hmap, ← SetLike.mem_coe, IntermediateField.coe_map]
    exact ⟨c, hc, rfl⟩
  · calc Valued.v (z - φ c) = Valued.v (φ (φ.symm z - c)) := by
          rw [map_sub φ, AlgEquiv.apply_symm_apply]
      _ = Valued.v (φ.symm z - c) := hv _
      _ < Valued.v (φ.symm y') := hzc
      _ = Valued.v y' := by rw [← hv (φ.symm y'), AlgEquiv.apply_symm_apply]

end Valued

end PBasis

end T3RationalComplete

end Singularity
