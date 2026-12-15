/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Defs
import Singularity.Charts.Proof.MoveExtend
import Singularity.Flows.Proof.Large.Close
import Singularity.Flows.Proof.Large.GaussPoint

/-!
# Graded-trivial automorphisms matching same-graded points

Part S3 of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Let `c` be a Gauss point of absolute value at most `1` over the image of a point
`P₀ : K → Ω`, and let `W₀` be a point with the leading terms of `P₀`. Then a polynomial over `K`
changes by less than its size when its coefficients move from `P₀` to `W₀`, and a graded-trivial
`k`-automorphism of `Ω` carries `P₀` to `W₀` and fixes `c`.

## Main statements

* `Singularity.Charts.Letter.absVal_eval₂_sub_lt_of_isGaussPoint`:
  `|a^{W₀}(c) - a^{P₀}(c)| < |a^{P₀}(c)|` for every nonzero polynomial `a` over `K`.
* `Singularity.Charts.Letter.exists_grTrivialAut_comp_eq_of_sameGraded`: some `γ` in
  `grTrivialAut k κ` has `γ ∘ P₀ = W₀` and `γ (c i) = c i` for every `i`.

## Proof outline

For the bound, `a^{W₀}(c) - a^{P₀}(c)` is the sum of the terms `(W₀ a_d - P₀ a_d) c^d`. Each is
smaller than `|P₀ a_d|`, which the Gauss point bounds by `|a^{P₀}(c)|`. For the automorphism, the
bound makes the evaluations at `(P₀, c)` and `(W₀, c)` injective, so they extend to the field of
fractions of `K[X]`, and the two extensions stay close there because quotients of close elements
are close. Main's `Singularity.Charts.exists_gradedTrivial_comp_eq` then gives the automorphism,
and it is `k`-linear because both extensions agree on `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-- **Same-graded points at a Gauss point.** If `c` is a Gauss point of absolute value at most `1`
over `P₀(K)` and `W₀` has the leading terms of `P₀`, then moving the coefficients of a nonzero
polynomial `a` over `K` from `P₀` to `W₀` changes `a(c)` by less than `|a^{P₀}(c)|`. -/
theorem absVal_eval₂_sub_lt_of_isGaussPoint {m : ℕ} {P₀ W₀ : K →ₐ[k] Ω} {c : Fin m → Ω}
    (hc : ∀ i, absVal (c i) ≤ 1) (hg : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c)
    (hs : SameGraded P₀ W₀) {a : MvPolynomial (Fin m) K} (ha : a ≠ 0) :
    absVal (eval₂ (W₀ : K →+* Ω) c a - eval₂ (P₀ : K →+* Ω) c a) <
      absVal (eval₂ (P₀ : K →+* Ω) c a) := by
  set S := absVal (eval₂ (P₀ : K →+* Ω) c a)
  let f : K →+* P₀.fieldRange.toSubfield :=
    (P₀ : K →+* Ω).codRestrict _ fun x => P₀.mem_fieldRange.2 ⟨x, rfl⟩
  have hcoeff : ∀ d, absVal (P₀ (a.coeff d)) ≤ S := fun d => by
    have h := hg (MvPolynomial.map f a) d
    rwa [coeff_map, aeval_def, eval₂_map] at h
  obtain ⟨d₀, hd₀⟩ := ne_zero_iff.1 ha
  have hS : S ≠ 0 := ((absVal.pos_iff.2 ((map_ne_zero P₀).2 hd₀)).trans_le (hcoeff d₀)).ne'
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt absVal hS fun d hd => ?_
  have hd' := mem_support_iff.1 hd
  rw [← sub_mul, map_mul]
  refine (mul_le_of_le_one_right' ?_).trans_lt ((hs _ hd').trans_le (hcoeff d))
  rw [map_prod]
  exact Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hc i) _

/-- **A graded-trivial automorphism matching same-graded points.** If `c` is a Gauss point of
absolute value at most `1` over `P₀(K)` and `W₀` has the leading terms of `P₀`, then some
graded-trivial `k`-automorphism `γ` of `Ω` has `γ ∘ P₀ = W₀` and fixes every `c i`. -/
theorem exists_grTrivialAut_comp_eq_of_sameGraded {p : ℕ} [Fact p.Prime] [CharP k p]
    [IsAlgClosed κ] (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) {m : ℕ} {P₀ W₀ : K →ₐ[k] Ω}
    {c : Fin m → Ω} (hc : ∀ i, absVal (c i) ≤ 1)
    (hg : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c) (hs : SameGraded P₀ W₀) :
    ∃ γ ∈ grTrivialAut k κ, (∀ f, γ (P₀ f) = W₀ f) ∧ ∀ i, γ (c i) = c i := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  let A := MvPolynomial (Fin m) K
  have hlt : ∀ a : A, a ≠ 0 → absVal (eval₂ (W₀ : K →+* Ω) c a - eval₂ (P₀ : K →+* Ω) c a) <
      absVal (eval₂ (P₀ : K →+* Ω) c a) :=
    fun a ha => absVal_eval₂_sub_lt_of_isGaussPoint hc hg hs ha
  have hne : ∀ a : A, a ≠ 0 → eval₂ (P₀ : K →+* Ω) c a ≠ 0 := fun a ha =>
    absVal.ne_zero_iff.1 (lt_of_le_of_lt zero_le (hlt a ha)).ne'
  have hne₂ : ∀ a : A, a ≠ 0 → eval₂ (W₀ : K →+* Ω) c a ≠ 0 := fun a ha => by
    rw [← absVal.ne_zero_iff, absVal.map_eq_of_sub_lt (hlt a ha), absVal.ne_zero_iff]
    exact hne a ha
  have hinj : ∀ ev : A →+* Ω, (∀ a, a ≠ 0 → ev a ≠ 0) → Function.Injective ev := fun ev h =>
    (injective_iff_map_eq_zero ev).2 fun a ha => Classical.byContradiction fun h' => h a h' ha
  let η : FractionRing A →+* Ω := IsFractionRing.lift (hinj (eval₂Hom (P₀ : K →+* Ω) c) hne)
  let φ : FractionRing A →+* Ω := IsFractionRing.lift (hinj (eval₂Hom (W₀ : K →+* Ω) c) hne₂)
  have hη : ∀ a, η (algebraMap A _ a) = eval₂ (P₀ : K →+* Ω) c a :=
    IsFractionRing.lift_algebraMap _
  have hφ : ∀ a, φ (algebraMap A _ a) = eval₂ (W₀ : K →+* Ω) c a :=
    IsFractionRing.lift_algebraMap _
  obtain ⟨g, hgt, hge⟩ := Charts.exists_gradedTrivial_comp_eq (p := p) h0 η φ fun x hx => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx (by simp)
    rw [map_div₀ φ, map_div₀ η, hη, hη, hφ, hφ]
    exact LargeField.valuation_div_sub_div_lt (hne a ha0) (hne b hb0) (hlt a ha0) (hlt b hb0)
  have hP : ∀ f : K, g (P₀ f) = W₀ f := fun f => by
    have h := hge (algebraMap A _ (C f))
    rwa [hη, hφ, eval₂_C, eval₂_C] at h
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun r => ?_, Subgroup.mem_comap.2 hgt, hP, fun i => ?_⟩
  · simpa only [AlgHom.commutes] using hP (algebraMap k K r)
  · have h := hge (algebraMap A _ (X i))
    rwa [hη, hφ, eval₂_X, eval₂_X] at h

end Singularity.Charts.Letter
