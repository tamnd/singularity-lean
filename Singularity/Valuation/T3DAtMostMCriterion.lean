/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CaseDAtMostM
import Singularity.Valuation.T3DistanceBound
import Singularity.Valuation.T3RankOneDim

/-!
# The case `d ≤ m`: items 1 to 4 of Corollary 7.2.18

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves items 1 to 4 of Corollary 7.2.18 of Volume 9 of the handbook (Corollary 6.8.14). Let `(F, ν)` be in the Setting, with `[F̂ : F̂^p] = p ^ d`. These conditions are equivalent.

1. `d ≤ m`.
2. Some `x ∈ F^m` has values that are linearly independent over `ℚ` and satisfies `F ⊆ C_x`.
3. Some `z ∈ F^m` satisfies `F ⊆ C_z`.
4. There is a transcendence basis `ζ` of `F^h` over `k` for which `(ζ, ν)` is not analytically bounded. This is the same as saying that `(ζ, ν)` is analytically bounded for no such `ζ`.

## Main results

* `Singularity.T3DAtMostMCriterion.pDegree_completion_eq`: the completion `F̂` and the closure of `F` in `Ω` have the same `p`-degree.
* `Singularity.T3DAtMostMCriterion.le_of_forall_mem`: item 3 gives item 1, by Corollary 7.2.13.
* `Singularity.T3DAtMostMCriterion.tfae`: items 1, 2 and 3 are equivalent.
* `Singularity.T3DAtMostMCriterion.pDegree_completion_eq_iff_isAnalyticBound`: Theorem 7.2.15 in the Setting. `d = m + 1` if and only if `ζ` has an analytic bound.
* `Singularity.T3DAtMostMCriterion.le_iff_not_isAnalyticBound`: items 1 and 4 are equivalent. `d ≤ m` if and only if `ζ` has no analytic bound.
* `Singularity.T3DAtMostMCriterion.isAnalyticBound_iff`: the two forms of item 4 agree. If `ζ` and `ζ'` are two such families, then `ζ` has an analytic bound if and only if `ζ'` has one.

## The proof

Item 1 gives item 2 by Theorem 7.3.12 (`T3CaseDAtMostM.exists_good_x`). Item 2 gives item 3. Item 3 gives item 1 by Corollary 7.2.13 (`T3ClosurePDegree.finiteDimensional_and_pDegree_closure_le_of_subset`), applied to the image of `F` in `Ω`. The completion `F̂` is isomorphic to the closure of this image (`T3CompletionEmbedding.completionEquiv`), so the two have the same `p`-degree.

For item 4, the image of `F` in `Ω` is `k(x)` for a finite family `x`, because `F` is finitely generated over `k`. Theorem 7.2.15 has two parts: `d = m + 1` gives an analytic bound (`T3DistanceBound.exists_isAnalyticBound_valuationSubring`), and an analytic bound gives `d = m + 1` (`T3RankOneDim.pDegree_closure_eq_of_isAnalyticBound`). Lemma 7.2.3 (`T3CompletionDegree.exists_pDegree_completion_eq_pow`) gives `d ≤ m + 1`. So `d ≤ m` if and only if `d ≠ m + 1`, that is, if and only if `ζ` has no analytic bound.

## The scope

* The Setting enters as the hypotheses of `T3CaseDAtMostM.caseDAtMostM`. A transcendence basis `ζ` of `F^h` over `k` is a family of `m + 1` elements of `Ω` that is algebraically independent over `k`, lies in the closure `F̂` of `F`, and over which `F` is algebraic. This is the form of `T3DistanceBound.exists_isAnalyticBound`. The handbook asks that `ζ` lies in `F^h`, which lies in `F̂`.
* The last claim of the corollary, HR(`F`) when `d ≤ m`, is `T3CaseDAtMostM.caseDAtMostM`. M(`F`) is not proved here. It needs Proposition 3.50.7.
* Item 5 (`F̂ | F` is not separable) is not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.3, Corollary 7.2.13, Theorem 7.2.15 and Corollary 7.2.18 (Corollary 6.8.14).
* The handbook, Volume 9, Section 7.3: Theorem 7.3.12 (Theorem 6.8.3).
-/

open scoped NNReal

open Module Singularity.Algebra Singularity.T3CompletionEmbedding Singularity.T3PBasisChoice
  Singularity.T3ClosurePDegree Singularity.T3DenseGenerator Singularity.T3ClosureAction
  Singularity.T3CompletionDegree Singularity.T3AxSenTate Singularity.T3CaseDAtMostM

namespace Singularity

namespace T3DAtMostMCriterion

section Transfer

variable {F : Type*} [Field F] [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial]
  {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [Algebra F Ω] {p : ℕ}

/-- **The completion and the closure have the same `p`-degree.** Let `F → Ω` keep the values. Then `[F̂ : F̂^p]` is the `p`-degree of the closure of the image of `F` in `Ω`. -/
theorem pDegree_completion_eq (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y) :
    pDegree (UniformSpace.Completion F) p =
      pDegree (algebraMap F Ω).fieldRange.topologicalClosure p := by
  have := isNontrivial_of_valuation_eq hv
  exact pDegree_eq_of_ringEquiv
    (completionEquiv (algebraMap F Ω) (isUniformInducing_of_valuation_eq _ hv))

end Transfer

section Perfect

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ}

/-- **The image of a perfect field is perfect.** If each element of `k` is a `p`-th power, then each element of the image of `k` in `Ω` is the `p`-th power of an element of the image. -/
theorem exists_pow_eq_of_mem_fieldRange (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c) :
    ∀ x ∈ (algebraMap k Ω).fieldRange, ∃ y ∈ (algebraMap k Ω).fieldRange, y ^ p = x := by
  intro x hx
  obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨c', hc'⟩ := hkp c
  exact ⟨algebraMap k Ω c', RingHom.mem_fieldRange.2 ⟨c', rfl⟩, by rw [← map_pow, hc']⟩

end Perfect

section Main

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Valued F ℝ≥0]
  [(Valued.v : Valuation F ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

omit [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [Valued Ω ℝ≥0] [CompleteSpace Ω]
  [IsAlgClosed Ω] [CharP F p] hp in
/-- The image of `k` in `Ω` lies in the image of `F`. -/
theorem fieldRange_le_fieldRange :
    (algebraMap k Ω).fieldRange ≤ (algebraMap F Ω).fieldRange := by
  intro z hz
  obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hz
  exact RingHom.mem_fieldRange.2 ⟨algebraMap k F c, (IsScalarTower.algebraMap_apply k F Ω c).symm⟩

omit [CompleteSpace Ω] [IsAlgClosed Ω] [CharP F p] hp [IsScalarTower k F Ω] in
/-- The valuation of the image of `F` in `Ω` is not trivial. -/
theorem exists_mem_fieldRange (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y) :
    ∃ y ∈ (algebraMap F Ω).fieldRange, Valued.v y ≠ 0 ∧ Valued.v y ≠ 1 := by
  obtain ⟨a, ha0, ha1⟩ :=
    (Valuation.IsNontrivial.exists_val_nontrivial : ∃ a : F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
  exact ⟨algebraMap F Ω a, RingHom.mem_fieldRange.2 ⟨a, rfl⟩, by rw [hv]; exact ha0,
    by rw [hv]; exact ha1⟩

/-- **Item 3 gives item 1** (Volume 9, Corollary 7.2.18 of the handbook, which is Corollary 6.8.14). Let `k` be perfect, let `F → Ω` keep the values, and let `[F̂ : F̂^p] = p ^ d`. If `F ⊆ C_z` for a family `z` of `m` elements of `F`, then `d ≤ m`. This is Corollary 7.2.13 for the image of `F` in `Ω`. -/
theorem le_of_forall_mem [DecidableEq F] {m d : ℕ} (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d) (z : Fin m → F)
    (hC : ∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
      (algebraicClosure (imageField (Ω := Ω)
        (IntermediateField.adjoin k ((Finset.univ.image z : Finset F) : Set F))) Ω)) :
    d ≤ m := by
  have := isNontrivial_of_valuation_eq hv
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hFC : ((algebraMap F Ω).fieldRange : Set Ω) ⊆
      closure (algClosure (genField (algebraMap k Ω).fieldRange
        fun i => algebraMap F Ω (z i)) : Set Ω) := by
    intro w hw
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hw
    have h := hC y
    rwa [mem_fieldClosure_algebraicClosure_iff, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, imageField_adjoin_eq_genField] at h
  obtain ⟨-, hle⟩ := finiteDimensional_and_pDegree_closure_le_of_subset (p := p)
    (exists_pow_eq_of_mem_fieldRange hkp) _ fieldRange_le_fieldRange
    (fun i => RingHom.mem_fieldRange.2 ⟨z i, rfl⟩) (exists_mem_fieldRange hv) hFC
  rw [← pDegree_completion_eq hv, hd] at hle
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle

/-- **Items 1, 2 and 3 of Corollary 7.2.18** (Volume 9 of the handbook, which is Corollary 6.8.14). Let `(F, ν)` be in the Setting, as in `T3CaseDAtMostM.caseDAtMostM`, and let `[F̂ : F̂^p] = p ^ d`. These statements are equivalent: (1) `d ≤ m`; (2) some `x ∈ F^m` has values that are linearly independent over `ℚ` and satisfies `F ⊆ C_x`; (3) some `z ∈ F^m` satisfies `F ⊆ C_z`. -/
theorem tfae [DecidableEq F] {m d : ℕ} (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (algebraMap k F c) = 1)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (htrdeg : Algebra.trdeg k F ≤ m + 1) (hm : IsAnalyticRegime F p m)
    (hd : pDegree (UniformSpace.Completion F) p = p ^ d)
    (hrk : ∃ e : Fin m → F, (∀ i, e i ≠ 0) ∧ LinearIndependent ℚ fun i => logValue (e i))
    (hrank : ∀ e : Fin (m + 1) → F, ¬ LinearIndependent ℚ fun i => logValue (e i))
    (hΩval : ∀ y : Ω, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ z : F, Valued.v y ^ n = Valued.v z)
    (hΩres : ∀ y : Ω, Valued.v y = 1 → ∃ c : k, Valued.v (y - algebraMap k Ω c) < 1) :
    List.TFAE
      [d ≤ m,
        ∃ x : Fin m → F, LinearIndependent ℚ (fun i => logValue (x i)) ∧
          ∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
            (algebraicClosure (imageField (Ω := Ω)
              (IntermediateField.adjoin k ((Finset.univ.image x : Finset F) : Set F))) Ω),
        ∃ z : Fin m → F,
          ∀ y : F, algebraMap F Ω y ∈ fieldClosure (Valued.v : Valuation Ω ℝ≥0)
            (algebraicClosure (imageField (Ω := Ω)
              (IntermediateField.adjoin k ((Finset.univ.image z : Finset F) : Set F))) Ω)] := by
  tfae_have 1 → 2 := fun hdm => by
    obtain ⟨x, -, hli, -, -, -, hC⟩ :=
      exists_good_x hv hk hfg htrdeg hm hd hdm hrk hrank hΩval hΩres
    exact ⟨x, hli, hC⟩
  tfae_have 2 → 3 := fun ⟨x, _, hC⟩ => ⟨x, hC⟩
  tfae_have 3 → 1 := fun ⟨z, hC⟩ => le_of_forall_mem hkp hv hd z hC
  tfae_finish

omit [Valued F ℝ≥0] [(Valued.v : Valuation F ℝ≥0).IsNontrivial] [Valued Ω ℝ≥0] [CompleteSpace Ω]
  [IsAlgClosed Ω] [CharP F p] in
/-- **The image of `F` is `k(x)`.** If `F` is finitely generated over `k`, then its image in `Ω` is the field `k(x)` of a finite family `x` of elements of `Ω`. -/
theorem exists_genField_eq (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤) :
    ∃ (r : ℕ) (x : Fin r → Ω),
      genField (algebraMap k Ω).fieldRange x = (algebraMap F Ω).fieldRange := by
  obtain ⟨T, hT⟩ := hfg
  refine ⟨T.card, fun i => algebraMap F Ω (T.equivFin.symm i), ?_⟩
  have hr : Set.range (fun i => algebraMap F Ω (T.equivFin.symm i)) =
      algebraMap F Ω '' (T : Set F) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (T.equivFin.symm i).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨T.equivFin ⟨y, hy⟩, by simp⟩
  rw [genField, hr, ← imageField_adjoin (k := k) (Ω := Ω) (T : Set F), hT]
  show (⊤ : IntermediateField k F).toSubfield.map (algebraMap F Ω) = _
  rw [IntermediateField.top_toSubfield, RingHom.fieldRange_eq_map]

/-- **Theorem 7.2.15 in the Setting** (Volume 9 of the handbook, which is Theorem 6.8.12). Let `k` be perfect, let `F` be finitely generated over `k`, and let `F → Ω` keep the values. Let `ζ = (ζ_0, ..., ζ_m)` be algebraically independent over `k`, with `ζ_j ∈ F̂` for each `j` and `F` algebraic over `k(ζ)`. Then `[F̂ : F̂^p] = p ^ (m + 1)` if and only if `ζ` has an analytic bound. -/
theorem pDegree_completion_eq_iff_isAnalyticBound {m : ℕ} (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤) (ζ : Fin (m + 1) → Ω)
    (hζ : AlgebraicIndependent (algebraMap k Ω).fieldRange ζ)
    (hζF : ∀ j, ζ j ∈ (algebraMap F Ω).fieldRange.topologicalClosure)
    (hFζ : (algebraMap F Ω).fieldRange ≤ algClosure (genField (algebraMap k Ω).fieldRange ζ)) :
    pDegree (UniformSpace.Completion F) p = p ^ (m + 1) ↔
      ∃ c : Fin (m + 1) → Ω, (∀ i, c i ≠ 0) ∧ T3QuotedInputs.IsAnalyticBound
        (algebraMap k Ω).fieldRange (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c := by
  have := isNontrivial_of_valuation_eq hv
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have hk' := exists_pow_eq_of_mem_fieldRange (Ω := Ω) hkp
  have hFv := exists_mem_fieldRange hv
  rw [pDegree_completion_eq hv]
  constructor
  · intro hd
    exact T3DistanceBound.exists_isAnalyticBound_valuationSubring hk' ζ hζ fieldRange_le_fieldRange
      hζF hFζ hFv hd
  · rintro ⟨c, hc0, hb⟩
    obtain ⟨r, x, hx⟩ := exists_genField_eq (Ω := Ω) hfg
    rw [← hx] at hζF hFζ hFv ⊢
    exact T3RankOneDim.pDegree_closure_eq_of_isAnalyticBound hk' x hζ hζF hFζ hFv hc0 hb

/-- **Items 1 and 4 of Corollary 7.2.18** (Volume 9 of the handbook, which is Corollary 6.8.14). Let `k` be perfect, let `F` be finitely generated over `k` with `[F : F^p] = p ^ (m + 1)`, let `F → Ω` keep the values, and let `[F̂ : F̂^p] = p ^ d`. Let `ζ = (ζ_0, ..., ζ_m)` be algebraically independent over `k`, with `ζ_j ∈ F̂` for each `j` and `F` algebraic over `k(ζ)`. Then `d ≤ m` if and only if `ζ` has no analytic bound. -/
theorem le_iff_not_isAnalyticBound {m d : ℕ} (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    (hm : IsAnalyticRegime F p m) (hd : pDegree (UniformSpace.Completion F) p = p ^ d)
    (ζ : Fin (m + 1) → Ω) (hζ : AlgebraicIndependent (algebraMap k Ω).fieldRange ζ)
    (hζF : ∀ j, ζ j ∈ (algebraMap F Ω).fieldRange.topologicalClosure)
    (hFζ : (algebraMap F Ω).fieldRange ≤ algClosure (genField (algebraMap k Ω).fieldRange ζ)) :
    d ≤ m ↔ ¬ ∃ c : Fin (m + 1) → Ω, (∀ i, c i ≠ 0) ∧ T3QuotedInputs.IsAnalyticBound
        (algebraMap k Ω).fieldRange (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c := by
  rw [← pDegree_completion_eq_iff_isAnalyticBound hkp hv hfg ζ hζ hζF hFζ, hd]
  obtain ⟨d', hd'm, hd', -⟩ := exists_pDegree_completion_eq_pow hm
  have hdd : d = d' := Nat.pow_right_injective hp.out.two_le (hd.symm.trans hd')
  constructor
  · intro h heq
    have := Nat.pow_right_injective hp.out.two_le heq
    omega
  · intro h
    by_contra h'
    exact h (congrArg (p ^ ·) (by omega))

variable (p) in
/-- **The two forms of item 4 of Corollary 7.2.18** (Volume 9 of the handbook, which is Corollary 6.8.14). Let `ζ` and `ζ'` be two families as in `le_iff_not_isAnalyticBound`. Then `ζ` has an analytic bound if and only if `ζ'` has one. So some such family has no analytic bound if and only if no such family has one. -/
theorem isAnalyticBound_iff {m : ℕ} (hkp : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hv : ∀ y : F, Valued.v (algebraMap F Ω y) = Valued.v y)
    (hfg : ∃ T : Finset F, IntermediateField.adjoin k (T : Set F) = ⊤)
    {ζ ζ' : Fin (m + 1) → Ω} (hζ : AlgebraicIndependent (algebraMap k Ω).fieldRange ζ)
    (hζF : ∀ j, ζ j ∈ (algebraMap F Ω).fieldRange.topologicalClosure)
    (hFζ : (algebraMap F Ω).fieldRange ≤ algClosure (genField (algebraMap k Ω).fieldRange ζ))
    (hζ' : AlgebraicIndependent (algebraMap k Ω).fieldRange ζ')
    (hζF' : ∀ j, ζ' j ∈ (algebraMap F Ω).fieldRange.topologicalClosure)
    (hFζ' : (algebraMap F Ω).fieldRange ≤ algClosure (genField (algebraMap k Ω).fieldRange ζ')) :
    (∃ c : Fin (m + 1) → Ω, (∀ i, c i ≠ 0) ∧ T3QuotedInputs.IsAnalyticBound
        (algebraMap k Ω).fieldRange (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ c) ↔
      ∃ c : Fin (m + 1) → Ω, (∀ i, c i ≠ 0) ∧ T3QuotedInputs.IsAnalyticBound
        (algebraMap k Ω).fieldRange (Valued.v : Valuation Ω ℝ≥0).valuationSubring ζ' c := by
  rw [← pDegree_completion_eq_iff_isAnalyticBound (p := p) hkp hv hfg ζ hζ hζF hFζ,
    ← pDegree_completion_eq_iff_isAnalyticBound (p := p) hkp hv hfg ζ' hζ' hζF' hFζ']

end Main

end T3DAtMostMCriterion

end Singularity
