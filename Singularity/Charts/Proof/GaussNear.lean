/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTuple

/-!
# Gauss tuples over the image of an embedding, and near embeddings

A Gauss tuple is defined over a subfield of `Ω = HahnSeries ℝ κ` (`Charts.IsGaussTuple`). For a
`k`-embedding `ψ : L → Ω` of an abstract field `L`, a tuple `a` is a Gauss tuple of radii `c` over
the image `ψ(L)` exactly when `|∑_d ψ(p_d) a^d| = max_d |ψ(p_d)| c^d` for every polynomial `p` over
`L`, because every polynomial over `ψ(L)` is the image of a unique polynomial over `L`. This file
proves that translation and uses it to show that the Gauss property survives a change of the
embedding by one that is uniformly near it.

## Main results

* `Charts.isGaussTuple_fieldRange_iff`: a Gauss tuple over `ψ(L)`, in terms of polynomials over
  `L`.
* `Charts.absVal_eval₂_le_of_isGaussTuple_fieldRange`: for a Gauss tuple `a` of radii `c` over
  `ψ(L)` and `|z_i| ≤ c_i`, `|p^ψ(z)| ≤ |p^ψ(a)|` for every polynomial `p` over `L`.
* `Charts.isGaussTuple_fieldRange_of_near`: let `ψ₁, ψ₂ : L → Ω` be `k`-embeddings with
  `|ψ₂ x - ψ₁ x| ≤ θ |ψ₁ x|` for all `x ∈ L`, for one `θ < 1`. A Gauss tuple of radii `c` over
  `ψ₁(L)` is a Gauss tuple of radii `c` over `ψ₂(L)`.
* `Charts.IsGaussTuple.of_near`: the case `ψ₁ = id` of a subfield `F`, for an embedding
  `φ : F → Ω` with `|φ x - x| ≤ θ |x|`.

## Proof outline

For a polynomial `p` over `L`, the values `|ψ₂(p_d)|` and `|ψ₁(p_d)|` agree, since the two differ
by at most `θ |ψ₁(p_d)|` with `θ < 1`. The difference `p^ψ₂(a) - p^ψ₁(a)` is the sum of the terms
`(ψ₂(p_d) - ψ₁(p_d)) a^d`, each of absolute value at most `θ |ψ₁(p_d)| c^d ≤ θ |p^ψ₁(a)|`, where
the last step is the Gauss property for `ψ₁`. So `|p^ψ₂(a)| = |p^ψ₁(a)| = max_d |ψ₂(p_d)| c^d`.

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

section FieldRange

variable (ψ : L →ₐ[k] HahnSeries ℝ κ)

/-- The embedding `ψ`, with values in its image `ψ(L)`. -/
private noncomputable def toFieldRange : L →+* ψ.fieldRange :=
  (ψ : L →+* HahnSeries ℝ κ).codRestrict ψ.fieldRange fun x => ⟨x, rfl⟩

private theorem coe_toFieldRange (x : L) : (toFieldRange ψ x : HahnSeries ℝ κ) = ψ x :=
  rfl

private theorem toFieldRange_injective : Function.Injective (toFieldRange ψ) := fun _ _ h =>
  ψ.toRingHom.injective (congrArg Subtype.val h)

private theorem toFieldRange_surjective : Function.Surjective (toFieldRange ψ) := by
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

/-- Evaluating the image over `ψ(L)` of a polynomial over `L` is evaluating it along `ψ`. -/
private theorem aeval_map_toFieldRange (z : ι → HahnSeries ℝ κ) (p : MvPolynomial ι L) :
    MvPolynomial.aeval z (MvPolynomial.map (toFieldRange ψ) p) =
      MvPolynomial.eval₂ (ψ : L →+* HahnSeries ℝ κ) z p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rfl

/-- The Gauss norm of the image over `ψ(L)` of a polynomial over `L`. -/
private theorem gaussNorm_map_toFieldRange (c : ι → ℝ≥0) (p : MvPolynomial ι L) :
    gaussNorm (MvPolynomial.map (toFieldRange ψ) p) c =
      p.support.sup fun d => absVal (ψ (p.coeff d)) * d.prod fun i e => c i ^ e := by
  rw [gaussNorm, MvPolynomial.support_map_of_injective _ (toFieldRange_injective ψ)]
  rfl

/-- **Gauss tuples over the image of an embedding.** The tuple `a` is a Gauss tuple of radii `c`
over `ψ(L)` exactly when `|p^ψ(a)| = max_d |ψ(p_d)| c^d` for every polynomial `p` over `L`. -/
theorem isGaussTuple_fieldRange_iff (a : ι → HahnSeries ℝ κ) (c : ι → ℝ≥0) :
    IsGaussTuple ψ.fieldRange a c ↔ ∀ p : MvPolynomial ι L,
      absVal (MvPolynomial.eval₂ (ψ : L →+* HahnSeries ℝ κ) a p) =
        p.support.sup fun d => absVal (ψ (p.coeff d)) * d.prod fun i e => c i ^ e := by
  constructor
  · intro h p
    rw [← aeval_map_toFieldRange, ← gaussNorm_map_toFieldRange]
    exact h _
  · intro h P
    obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ (toFieldRange_surjective ψ) P
    change _ = gaussNorm _ c
    rw [aeval_map_toFieldRange, gaussNorm_map_toFieldRange]
    exact h p

/-- For a Gauss tuple `a` of radii `c` over `ψ(L)` and a point `z` with `|z_i| ≤ c_i`,
`|p^ψ(z)| ≤ |p^ψ(a)|` for every polynomial `p` over `L`. -/
theorem absVal_eval₂_le_of_isGaussTuple_fieldRange {a z : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (h : IsGaussTuple ψ.fieldRange a c) (hz : ∀ i, absVal (z i) ≤ c i) (p : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ (ψ : L →+* HahnSeries ℝ κ) z p) ≤
      absVal (MvPolynomial.eval₂ (ψ : L →+* HahnSeries ℝ κ) a p) := by
  rw [← aeval_map_toFieldRange, ← aeval_map_toFieldRange, h]
  exact absVal_aeval_le_gaussNorm hz _

end FieldRange

/-- **Gauss tuples and near embeddings.** Let `ψ₁, ψ₂ : L → Ω` be `k`-embeddings with
`|ψ₂ x - ψ₁ x| ≤ θ |ψ₁ x|` for every `x ∈ L`, for one `θ < 1`. A Gauss tuple of radii `c` over
`ψ₁(L)` is a Gauss tuple of radii `c` over `ψ₂(L)`. -/
theorem isGaussTuple_fieldRange_of_near {ψ₁ ψ₂ : L →ₐ[k] HahnSeries ℝ κ}
    {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (h : IsGaussTuple ψ₁.fieldRange a c)
    {θ : ℝ≥0} (hθ : θ < 1) (hn : ∀ x : L, absVal (ψ₂ x - ψ₁ x) ≤ θ * absVal (ψ₁ x)) :
    IsGaussTuple ψ₂.fieldRange a c := by
  classical
  have hG := (isGaussTuple_fieldRange_iff ψ₁ a c).1 h
  -- The two embeddings have the same absolute values.
  have hval : ∀ x : L, absVal (ψ₂ x) = absVal (ψ₁ x) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hpos : 0 < absVal (ψ₁ x) :=
      (Valuation.pos_iff absVal).2 ((map_ne_zero_iff _ ψ₁.toRingHom.injective).2 hx)
    exact Valuation.map_eq_of_sub_lt absVal ((hn x).trans_lt (mul_lt_of_lt_one_left hpos hθ))
  refine (isGaussTuple_fieldRange_iff ψ₂ a c).2 fun p => ?_
  set S := p.support.sup fun d => absVal (ψ₁ (p.coeff d)) * d.prod fun i e => c i ^ e
  have hS₂ : (p.support.sup fun d => absVal (ψ₂ (p.coeff d)) * d.prod fun i e => c i ^ e) = S :=
    Finset.sup_congr rfl fun d _ => by rw [hval]
  rw [hS₂]
  -- The values of `p` along the two embeddings differ by at most `θ S`.
  have hdiff : absVal (MvPolynomial.eval₂ (ψ₂ : L →+* HahnSeries ℝ κ) a p -
      MvPolynomial.eval₂ (ψ₁ : L →+* HahnSeries ℝ κ) a p) ≤ θ * S := by
    rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_le absVal fun d hd => ?_
    rw [← sub_mul, map_mul, map_prod]
    have hprod : (∏ i ∈ d.support, absVal (a i ^ d i)) = d.prod fun i e => c i ^ e :=
      Finset.prod_congr rfl fun i _ => by rw [map_pow, h.absVal_eq i]
    rw [hprod, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom]
    calc absVal (ψ₂ (p.coeff d) - ψ₁ (p.coeff d)) * (d.prod fun i e => c i ^ e)
        ≤ θ * absVal (ψ₁ (p.coeff d)) * (d.prod fun i e => c i ^ e) :=
          mul_le_mul_of_nonneg_right (hn _) zero_le
      _ = θ * (absVal (ψ₁ (p.coeff d)) * d.prod fun i e => c i ^ e) := mul_assoc _ _ _
      _ ≤ θ * S := mul_le_mul_of_nonneg_left
          (Finset.le_sup (f := fun d => absVal (ψ₁ (p.coeff d)) * d.prod fun i e => c i ^ e) hd)
          zero_le
  have hS₁ : S = absVal (MvPolynomial.eval₂ (ψ₁ : L →+* HahnSeries ℝ κ) a p) := (hG p).symm
  rw [hS₁] at hdiff ⊢
  rcases eq_or_ne (absVal (MvPolynomial.eval₂ (ψ₁ : L →+* HahnSeries ℝ κ) a p)) 0 with h0 | h0
  · rw [h0, mul_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at hdiff
    rw [hdiff]
  · exact Valuation.map_eq_of_sub_lt absVal
      (hdiff.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hθ))

/-- **Gauss tuples and embeddings near the inclusion.** Let `φ : F → Ω` be a `k`-embedding of a
subfield `F` with `|φ x - x| ≤ θ |x|` for every `x ∈ F`, for one `θ < 1`. A Gauss tuple of radii
`c` over `F` is a Gauss tuple of radii `c` over `φ(F)`. -/
theorem IsGaussTuple.of_near {F : IntermediateField k (HahnSeries ℝ κ)}
    {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (h : IsGaussTuple F a c) (φ : F →ₐ[k] HahnSeries ℝ κ)
    {θ : ℝ≥0} (hθ : θ < 1) (hn : ∀ x : F, absVal (φ x - (x : HahnSeries ℝ κ)) ≤ θ * absVal (x : HahnSeries ℝ κ)) :
    IsGaussTuple φ.fieldRange a c := by
  refine isGaussTuple_fieldRange_of_near (ψ₁ := F.val) ?_ hθ hn
  rwa [IntermediateField.fieldRange_val]

end Singularity.Charts
