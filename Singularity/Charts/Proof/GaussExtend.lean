/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.GaussNear

/-!
# Extending an embedding across a Gauss tuple

Let `F` be a subfield of `Ω = HahnSeries ℝ κ`, `a` a Gauss tuple of positive radii `c` over `F`,
and `P : F → Ω` a `k`-embedding, which need not be isometric. If `a'` is a Gauss tuple of the same
radii over the image `P(F)`, then `P` extends to a `k`-embedding of `F(a)` that sends `a` to `a'`.

* `Charts.eval₂Hom_injective_of_isGaussTuple_fieldRange`: for a Gauss tuple `a` of positive radii
  over the image `ψ(L)` of a `k`-embedding `ψ`, evaluation along `ψ` at `a` is injective on
  polynomials over `L`.
* `Charts.exists_extend_adjoinTuple_of_isGaussTuple`: the extension.

## The proofs

A Gauss tuple of positive radii is algebraically independent, so `F(a)` is the field of rational
functions over `F` in the variables `T_i` (`Charts.adjoinTupleEquiv`). If the evaluation
`p ↦ p^P(a')` sends `p` to `0`, the Gauss property over `P(F)` gives `|P(p_d)| c^d = 0` for every
`d`, so every coefficient of `p` is `0`. So the evaluation is injective and lifts to the field of rational
functions, which is the extension.

This is part of the row 4 port of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : Type*} [Field L] [Algebra k L] {ι : Type*}

/-- For a Gauss tuple `a` of positive radii `c` over the image `ψ(L)` of a `k`-embedding `ψ`, the
evaluation `p ↦ p^ψ(a)` is injective on polynomials over `L`. -/
theorem eval₂Hom_injective_of_isGaussTuple_fieldRange {ψ : L →ₐ[k] HahnSeries ℝ κ}
    {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (h : IsGaussTuple ψ.fieldRange a c)
    (hc : ∀ i, 0 < c i) :
    Function.Injective (MvPolynomial.eval₂Hom (ψ : L →+* HahnSeries ℝ κ) a) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hsup := (isGaussTuple_fieldRange_iff ψ a c).1 h p
  rw [MvPolynomial.coe_eval₂Hom] at hp
  rw [hp, map_zero] at hsup
  by_contra hp0
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hp0
  have hle : absVal (ψ (p.coeff d)) * d.prod (fun i e => c i ^ e) ≤ 0 := by
    rw [hsup]
    exact Finset.le_sup (f := fun d => absVal (ψ (p.coeff d)) * d.prod fun i e => c i ^ e)
      (MvPolynomial.mem_support_iff.2 hd)
  rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h1 | h1
  · exact hd ((map_eq_zero ψ).1 ((Valuation.zero_iff _).1 h1))
  · rw [Finsupp.prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, -, hi⟩ := h1
    exact (pow_ne_zero _ (hc i).ne') hi

/-- **Extending an embedding across a Gauss tuple.** Let `a` be a Gauss tuple of positive radii `c`
over `F`, and `P : F → Ω` a `k`-embedding. If `a'` is a Gauss tuple of radii `c` over `P(F)`, then
`P` extends to a `k`-embedding `Pa` of `F(a)` with `Pa(a_i) = a'_i`. -/
theorem exists_extend_adjoinTuple_of_isGaussTuple {F : IntermediateField k (HahnSeries ℝ κ)}
    {a a' : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (hc : ∀ i, 0 < c i) (hF : IsGaussTuple F a c)
    (P : F →ₐ[k] HahnSeries ℝ κ) (hP : IsGaussTuple P.fieldRange a' c) :
    ∃ Pa : adjoinTuple F a →ₐ[k] HahnSeries ℝ κ,
      (∀ f : F, Pa (IntermediateField.inclusion (le_adjoinTuple F a) f) = P f) ∧
      ∀ i, Pa ⟨a i, mem_adjoinTuple F a i⟩ = a' i := by
  have hind := hF.algebraicIndependent hc
  have hinj := eval₂Hom_injective_of_isGaussTuple_fieldRange hP hc
  let φ : adjoinTuple F a →+* HahnSeries ℝ κ :=
    (IsFractionRing.lift (K := FractionRing (MvPolynomial ι F)) hinj).comp
      (adjoinTupleEquiv hind : adjoinTuple F a →+* FractionRing (MvPolynomial ι F))
  have hφF : ∀ f : F, φ (inclAdjoinTuple F a f) = P f := fun f => by
    simp only [φ, RingHom.comp_apply, RingHom.coe_coe, adjoinTupleEquiv_incl,
      IsFractionRing.lift_algebraMap, MvPolynomial.eval₂Hom_C]
  refine ⟨{ φ with commutes' := fun r => ?_ }, hφF, fun i => ?_⟩
  · have hr : algebraMap k (adjoinTuple F a) r = inclAdjoinTuple F a (algebraMap k F r) := rfl
    change φ _ = _
    rw [hr, hφF, P.commutes]
  · change φ (genAdjoinTuple F a i) = a' i
    simp only [φ, RingHom.comp_apply, RingHom.coe_coe, adjoinTupleEquiv_gen,
      IsFractionRing.lift_algebraMap, MvPolynomial.eval₂Hom_X']

end Singularity.Charts
