/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1Final

/-!
# The irrational case of Case 1 for Target T1: a dominant index `p ^ n`

This file is part of the Lean proof of Target T1 (milestone S10, issue #509). It works on the hypothesis `Singularity.T1CaseOne.CaseOneIrrational` (Volume 9, Theorem 4.4.4 of the handbook, the proof, Case 1, when the distance `λ` is not in `QΓ`). It proves that a dominant index `J = p ^ n` with `n ≥ 1` has a dominant value in `pΓ` (Lemma X below). It reduces `CaseOneIrrational` to the named hypothesis `OddDominantRepresentative`.

## The setting

Let `B = k(z)^h` be the henselian monomial base in an algebraically closed field `Ω` of characteristic `p`, let `t = θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. The valuations are multiplicative: a small value is a large additive value. In the irrational case, the values `w(t - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. So no value is the minimum, and some `y ≠ 0` has `w(y) ≤ w(t - b)` for each `b ∈ B`. Let `g ∈ B[X]` with `g(t) = ℘(ϑ)`, where `ϑ = θ - c` with `c ∈ L` and `℘(X) = X ^ p - X`. Write `G_j` for the Hasse derivative `g^[j](t)` and `β_j = w(G_j)`.

The real number `λ` is not available in the value group. So we write the dominance of an index `J` in the cut form: for each other index `j` there is a point `a ∈ B` such that `β_j w(t - b₁) ^ j < β_J w(t - b) ^ J` for all `b₁, b ∈ B` with `b₁` nearer to `t` than `a`. In additive notation, this is `β_j + jλ > β_J + Jλ`. The weights of two different indices are never equal in the irrational case, so this form needs no tie hypothesis.

## Lemma X

Let `J = p ^ n` with `n ≥ 1` be dominant in the cut form, with `G_J ≠ 0`. Then `β_J` is the `p`-th power of a value of `B`.

The proof follows `Singularity.T1SubCaseTwoB.exists_valuation_eq_pow`, with the cut in place of the greatest lower bound.

1. The base is algebraically maximal, so `β_J w(t - b) ^ J > 1` for each `b ∈ B`. Otherwise, at a point `b₁` near `t` all the weights are smaller than `1`, and `w(℘(ϑ) - g(b₁)) < 1`. That is false (Lemma 4.2.30 (2), `Singularity.T1DominanceOffValue.one_le_valuation_sub_of_isAlgebraicallyMaximalIn`).
2. Assume that `β_J` is not a `p`-th power of a value of `B`. Write `β_J = w(z ^ m₀)`, with `m₀` not a `p`-th power. A residue `c₀ ∈ k` gives `κ₀ = c₀ z ^ m₀` with `w(G_J - κ₀) < β_J`. The monomial `κ₀` must be chosen before the point `b₁`.
3. The value group has rank `1`. So for each `ρ < 1` some `b₁ ∈ B` has `ρ w(t - b₁) ≤ w(t - b)` for each `b ∈ B` (`exists_mul_le_of_lowerBound`). With the cut form, a point `b₁` near `t` gives `w(g(t) - g(b₁) - κ₀ (t - b₁) ^ J) < β_J w(t - b) ^ J` for each `b ∈ B`.
4. As in Sub-case 2b, an odd sum `F` near the odd part of `g(b₁)` has `w(F + κ₀ (t - b₁) ^ J) ≤ β_J w(t - b) ^ J` for each `b ∈ B`. Otherwise `℘(ϑ - E)` has the value of a nonzero odd sum, and this value is larger than `1`. Then it is `w(ϑ - E) ^ p`, the `p`-th power of a value of a monomial. That is not possible.
5. Multiply by `κ₁ = κ₀⁻¹`: `D = (t - b₁) ^ J + κ₁ F` has `w(D) ≤ w(t - b) ^ J` for each `b ∈ B`. A `J`-th root `ϖ` of `D` (or `y` if `D = 0`) has `w(ϖ) ≤ w(t - b)` for each `b`. The descent by `p`-th powers (`Singularity.T1SubCaseTwoB.exists_sub_le_of_pow_sub_le`) gives `T ∈ B` with `w(t - b₁ - T) ≤ w(ϖ)`. So `b₁ + T` attains the minimum, which is false.

The last step does not use the algebraic maximality of `B`.

## Main definitions

* `OddDominantRepresentative p r`: in the irrational case, some representative `g` has an index `J` with `G_J ≠ 0` that is dominant in the cut form, and `J = 1`, or `J = p ^ (e + 1)` and `β_J` is not the `p`-th power of a value of `B`.

## Main results

* `exists_mul_le_of_lowerBound`: if the values `w(t - b)` have a nonzero lower bound, then for each `ρ < 1` some `b₁` has `ρ w(t - b₁) ≤ w(t - b)` for each `b`.
* `exists_near_mul_pow_lt`: if `u < v` and no value `w(t - b)` is the minimum, then `u w(t - b₁) ^ J < v w(t - b) ^ J` for all `b` and all `b₁` near `t`.
* `exists_near_forall`: finitely many properties that hold near `t` hold together near `t`.
* `exists_valuation_eq_pow_of_cut`: Lemma X over a union base, in the cut form.
* `exists_lowerBound_of_not_isGLB`, `exists_lt_of_not_isGLB`: in the irrational case, the values `w(t - b)` have a nonzero lower bound and no minimum.
* `one_lt_mul_pow_of_cut`: over a general base, `w(f(t) - b) ≥ 1` for each `b ∈ B` gives `β_J w(t - b) ^ J > 1` for a dominant index `J` (step 1).
* `exists_valuation_eq_pow_of_not_isGLB`: Lemma X over a union base in the irrational case, with no reference to `k(z)^h`. Target T2 can use it with `Singularity.T2DefectStep.one_le_valuation_sub_of_isAlgebraicallyMaximalIn`.
* `valuation_eq_pow_of_not_isGLB`: Lemma X for Target T1 in the irrational case, the specialization to `B = k(z)^h`.
* `caseOneIrrational_of_oddDominantRepresentative`: `OddDominantRepresentative p r` implies `CaseOneIrrational p r`.
* `localUniformizationDefectOneFinitelyGenerated_of_oddDominantRepresentative`: for a prime `p`, `OddDominantRepresentative p r` and `CaseOneRational p r` give the statement of Target T1.

## What is not proved

* `OddDominantRepresentative` is not proved. In the handbook it is the reduction (Lemmas 4.2.29 and 4.2.19), the Frobenius reduction of Section 4.3 over the radical base `B(z^(1/p^E))` at a good centre (Definition 4.3.10, Proposition 4.3.10), the component bound of Corollary 4.3.11 (5) and Case 1 of the proof of Theorem 4.4.4. They give the first alternative `J = 1`. The second alternative is the output of an elementary route over `B`, where an odd part gives the dominant index. The good centre over `B` is not proved on that route.
* The descent `g - ℘(y (X - a) ^ (J / p))` at a fixed dominant index does not terminate in general. Lemma X gives one step. The steps can go on without end, and then the partial sums are of transcendental type. So this file does not use the descent.
* `CaseOneIrrational` and `CaseOneRational` are not proved.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4, the proof, Cases 1 and 2, Example 4.4.14 and the paragraph after it, Section 4.3 (Lemma 4.3.9, Definition 4.3.10, Proposition 4.3.10, Corollary 4.3.11), Lemmas 4.2.19, 4.2.29, 4.2.30 and 5.3.1, and Volume 5, Corollary 4.5.6.
-/

open Polynomial IntermediateField

namespace Singularity.T1CaseOneIrrational

open T1DescentAssembly T1DefectStep T1DominanceOffValue T1DominanceOffCases T1OddPart
  T1SubCaseTwoB T2Assembly T2SupportSequence

universe u

/-! ### Points near `t` -/

section Near

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {S : Type*} [SetLike S Ω]

omit [IsAlgClosed Ω] in
/-- **An almost best point** (rank `1`). Let `w(y) ≤ w(t - b)` for each `b ∈ B`, with `y ≠ 0`, and let `ρ < 1`. Then some `b₁ ∈ B` has `ρ w(t - b₁) ≤ w(t - b)` for each `b ∈ B`. Otherwise there are points `b` with `w(t - b) ≤ ρ ^ n w(t)` for each `n`, and the archimedean property gives a contradiction with `w(y) ≤ w(t - b)`. -/
theorem exists_mul_le_of_lowerBound
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : S} (hB0 : (0 : Ω) ∈ B) {t y : Ω} (hy : y ≠ 0)
    (hlow : ∀ b ∈ B, W.valuation y ≤ W.valuation (t - b)) {ρ : W.ValueGroup} (hρ : ρ < 1) :
    ∃ b₁ ∈ B, ∀ b ∈ B, ρ * W.valuation (t - b₁) ≤ W.valuation (t - b) := by
  by_contra hno
  push Not at hno
  have ht : t ≠ 0 := by
    intro h
    have h0 := hlow 0 hB0
    rw [h, sub_zero, map_zero] at h0
    exact hy ((W.valuation.zero_iff).1 (le_antisymm h0 zero_le))
  have hiter : ∀ n : ℕ, ∃ b ∈ B, W.valuation (t - b) ≤ ρ ^ n * W.valuation t := by
    intro n
    induction n with
    | zero => exact ⟨0, hB0, by rw [sub_zero, pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨b, hb, hbn⟩ := ih
      obtain ⟨b', hb', hlt⟩ := hno b hb
      refine ⟨b', hb', hlt.le.trans ?_⟩
      rw [pow_succ, mul_comm (ρ ^ n) ρ, mul_assoc]
      exact mul_le_mul' le_rfl hbn
  obtain ⟨e, he⟩ := W.valuation_surjective ρ
  have htv : W.valuation t ≠ 0 := (W.valuation.ne_zero_iff).2 ht
  obtain ⟨n, hn⟩ := harch e (y * t⁻¹) (by rw [he]; exact hρ) (mul_ne_zero hy (inv_ne_zero ht))
  rw [he, map_mul, map_inv₀] at hn
  obtain ⟨b, hb, hbn⟩ := hiter n
  have h1 : ρ ^ n * W.valuation t < W.valuation y :=
    calc ρ ^ n * W.valuation t < W.valuation y * (W.valuation t)⁻¹ * W.valuation t :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.2 htv)
      _ = W.valuation y := by rw [mul_assoc, inv_mul_cancel₀ htv, mul_one]
  exact absurd ((hlow b hb).trans hbn) (not_le.2 h1)

/-- **A strict comparison near `t`.** Let `w(y) ≤ w(t - b)` for each `b ∈ B`, with `y ≠ 0`, let no value `w(t - b)` be the minimum, and let `u < v` and `J ≠ 0`. Then some `a ∈ B` has `u w(t - b₁) ^ J < v w(t - b) ^ J` for all `b₁, b ∈ B` with `w(t - b₁) ≤ w(t - a)`. The proof takes a `J`-th root `ρ` of `u / v` in `Ω`. -/
theorem exists_near_mul_pow_lt
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {B : S} (hB0 : (0 : Ω) ∈ B) {t y : Ω} (hy : y ≠ 0)
    (hlow : ∀ b ∈ B, W.valuation y ≤ W.valuation (t - b))
    (hmin : ∀ b₀ ∈ B, ∃ b ∈ B, W.valuation (t - b) < W.valuation (t - b₀))
    {u v : W.ValueGroup} (huv : u < v) {J : ℕ} (hJ : J ≠ 0) :
    ∃ a ∈ B, ∀ b₁ ∈ B, W.valuation (t - b₁) ≤ W.valuation (t - a) →
      ∀ b ∈ B, u * W.valuation (t - b₁) ^ J < v * W.valuation (t - b) ^ J := by
  have hv0 : v ≠ 0 := (zero_le.trans_lt huv).ne'
  have hy0 : W.valuation y ≠ 0 := (W.valuation.ne_zero_iff).2 hy
  by_cases hu : u = 0
  · refine ⟨0, hB0, fun b₁ _ _ b hb => ?_⟩
    rw [hu, zero_mul]
    exact zero_lt_iff.2 (mul_ne_zero hv0
      (pow_ne_zero J fun h => hy0 (le_antisymm (h ▸ hlow b hb) zero_le)))
  obtain ⟨ω, hω⟩ := W.valuation_surjective (u * v⁻¹)
  obtain ⟨ω', hω'⟩ := IsAlgClosed.exists_pow_nat_eq ω (Nat.pos_of_ne_zero hJ)
  have hρJ : W.valuation ω' ^ J = u * v⁻¹ := by rw [← map_pow, hω', hω]
  have hρ1 : W.valuation ω' < 1 := by
    refine lt_of_pow_lt_pow_left₀ J zero_le ?_
    rw [hρJ, one_pow]
    calc u * v⁻¹ < v * v⁻¹ := mul_lt_mul_of_pos_right huv (zero_lt_iff.2 (inv_ne_zero hv0))
      _ = 1 := mul_inv_cancel₀ hv0
  have hρ0 : W.valuation ω' ≠ 0 := fun h => hu (by
    rw [← inv_mul_cancel_right₀ hv0 u, ← hρJ, h, zero_pow hJ, zero_mul])
  obtain ⟨a₀, ha₀, ha₀le⟩ := exists_mul_le_of_lowerBound harch hB0 hy hlow hρ1
  obtain ⟨a, ha, hlt⟩ := hmin a₀ ha₀
  refine ⟨a, ha, fun b₁ _ hle b hb => ?_⟩
  have h1 : W.valuation ω' * W.valuation (t - b₁) < W.valuation (t - b) :=
    calc W.valuation ω' * W.valuation (t - b₁) ≤ W.valuation ω' * W.valuation (t - a) :=
          mul_le_mul' le_rfl hle
      _ < W.valuation ω' * W.valuation (t - a₀) := mul_lt_mul_of_pos_left hlt (zero_lt_iff.2 hρ0)
      _ ≤ W.valuation (t - b) := ha₀le b hb
  have h2 := pow_lt_pow_left₀ h1 zero_le hJ
  rw [mul_pow, hρJ] at h2
  have hvu : v * (u * v⁻¹) = u := by
    rw [mul_comm u, ← mul_assoc, mul_inv_cancel₀ hv0, one_mul]
  calc u * W.valuation (t - b₁) ^ J = v * (u * v⁻¹ * W.valuation (t - b₁) ^ J) := by
        rw [← mul_assoc, hvu]
    _ < v * W.valuation (t - b) ^ J := mul_lt_mul_of_pos_left h2 (zero_lt_iff.2 hv0)

omit [IsAlgClosed Ω] in
/-- **Finitely many properties near `t`.** If each index of a finite set has a point `a_j ∈ B` such that its property holds at each point `b₁ ∈ B` nearer to `t` than `a_j`, then one point serves for all the indices. It is the point `a_j` nearest to `t`. -/
theorem exists_near_forall {ι : Type*} {B : S} (hB0 : (0 : Ω) ∈ B) {t : Ω} (s : Finset ι)
    (P : ι → Ω → Prop)
    (h : ∀ j ∈ s, ∃ a ∈ B, ∀ b₁ ∈ B, W.valuation (t - b₁) ≤ W.valuation (t - a) → P j b₁) :
    ∃ a ∈ B, ∀ j ∈ s, ∀ b₁ ∈ B, W.valuation (t - b₁) ≤ W.valuation (t - a) → P j b₁ := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0, hB0, fun j hj => by simp at hj⟩
  | insert i s _ ih =>
    intro h
    obtain ⟨a₁, ha₁, h₁⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨a₂, ha₂, h₂⟩ := h i (Finset.mem_insert_self i s)
    rcases le_total (W.valuation (t - a₁)) (W.valuation (t - a₂)) with hle | hle
    · refine ⟨a₁, ha₁, fun j hj b₁ hb₁ hb => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h₂ b₁ hb₁ (hb.trans hle)
      · exact h₁ j hj b₁ hb₁ hb
    · refine ⟨a₂, ha₂, fun j hj b₁ hb₁ hb => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h₂ b₁ hb₁ hb
      · exact h₁ j hj b₁ hb₁ (hb.trans hle)


omit [IsAlgClosed Ω] in
/-- **A nonzero lower bound.** If the values `w(t - b)` with `b ∈ B` have no greatest lower bound in the value group, then some `y ≠ 0` has `w(y) ≤ w(t - b)` for each `b ∈ B`. Otherwise `0` is the greatest lower bound. -/
theorem exists_lowerBound_of_not_isGLB {B : S} {t : Ω}
    (hirr : ∀ ℓ : W.ValueGroup, ¬ IsGLB (Set.range fun b : B => W.valuation (t - b)) ℓ) :
    ∃ y : Ω, y ≠ 0 ∧ ∀ b ∈ B, W.valuation y ≤ W.valuation (t - b) := by
  by_contra hno
  push Not at hno
  refine hirr 0 ⟨by rintro _ ⟨b, rfl⟩; exact zero_le, fun x hx => ?_⟩
  by_contra hx0
  push Not at hx0
  obtain ⟨u, hu⟩ := W.valuation_surjective x
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    exact hx0.ne hu
  obtain ⟨b, hb, hbu⟩ := hno u hu0
  exact absurd (hx ⟨⟨b, hb⟩, rfl⟩) (not_le.2 (hu ▸ hbu))

omit [IsAlgClosed Ω] in
/-- **No minimum.** If the values `w(t - b)` with `b ∈ B` have no greatest lower bound in the value group, then none of them is the minimum. -/
theorem exists_lt_of_not_isGLB {B : S} {t : Ω}
    (hirr : ∀ ℓ : W.ValueGroup, ¬ IsGLB (Set.range fun b : B => W.valuation (t - b)) ℓ) :
    ∀ b₀ ∈ B, ∃ b ∈ B, W.valuation (t - b) < W.valuation (t - b₀) := by
  intro b₀ hb₀
  by_contra hno
  push Not at hno
  exact hirr _ (IsLeast.isGLB ⟨⟨⟨b₀, hb₀⟩, rfl⟩, by rintro _ ⟨b, rfl⟩; exact hno b b.2⟩)

omit [IsAlgClosed Ω] in
/-- **The dominant weight is larger than `1`** (Lemma 4.2.30 (2) in the cut form). Let `f ∈ Ω[X]` map `B` into `B`, let `w(f(t) - b) ≥ 1` for each `b ∈ B`, and let no value `w(t - b)` be the minimum. Let the index `J ≠ 0` with `G_J = f^[J](t) ≠ 0` be dominant in the cut form. Then `β_J w(t - b) ^ J > 1` for each `b ∈ B`. Otherwise all the weights at a point `b₁` near `t` are smaller than `1`, and the Taylor formula gives `w(f(t) - f(b₁)) < 1`. -/
theorem one_lt_mul_pow_of_cut {B : S} (hB0 : (0 : Ω) ∈ B) {t : Ω}
    (hmin : ∀ b₀ ∈ B, ∃ b ∈ B, W.valuation (t - b) < W.valuation (t - b₀))
    (f : Polynomial Ω) (hfB : ∀ b ∈ B, f.eval b ∈ B) (hAS : ∀ b ∈ B, 1 ≤ W.valuation (f.eval t - b))
    {J : ℕ} (hJ : J ≠ 0) (hGJ : (hasseDeriv J f).eval t ≠ 0)
    (hdom : ∀ j ∈ (Finset.Icc 1 f.natDegree).erase J, ∃ a ∈ B, ∀ b₁ ∈ B,
      W.valuation (t - b₁) ≤ W.valuation (t - a) → ∀ b ∈ B,
        W.valuation ((hasseDeriv j f).eval t) * W.valuation (t - b₁) ^ j <
          W.valuation ((hasseDeriv J f).eval t) * W.valuation (t - b) ^ J) :
    ∀ b ∈ B, 1 < W.valuation ((hasseDeriv J f).eval t) * W.valuation (t - b) ^ J := by
  intro b₀ hb₀
  by_contra h0
  push Not at h0
  have hβ0 : W.valuation ((hasseDeriv J f).eval t) ≠ 0 := (W.valuation.ne_zero_iff).2 hGJ
  obtain ⟨b₂, hb₂, hlt₂⟩ := hmin b₀ hb₀
  obtain ⟨a, ha, h₁⟩ := exists_near_forall hB0 _ _ hdom
  obtain ⟨b₁, hb₁, hb₁a, hb₁b₂⟩ : ∃ b₁ ∈ B, W.valuation (t - b₁) ≤ W.valuation (t - a) ∧
      W.valuation (t - b₁) ≤ W.valuation (t - b₂) := by
    rcases le_total (W.valuation (t - a)) (W.valuation (t - b₂)) with h | h
    · exact ⟨a, ha, le_rfl, h⟩
    · exact ⟨b₂, hb₂, h, le_rfl⟩
  have e := eval_sub_eval_eq_sum_hasseDeriv f (le_refl f.natDegree) t b₁
  have hlt : W.valuation (f.eval t - f.eval b₁) < 1 := by
    rw [Valuation.map_sub_swap, e]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    by_cases hjJ : j = J
    · rw [hjJ]
      calc W.valuation ((hasseDeriv J f).eval t) * W.valuation (t - b₁) ^ J
          < W.valuation ((hasseDeriv J f).eval t) * W.valuation (t - b₀) ^ J :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hb₁b₂.trans_lt hlt₂) zero_le hJ)
              (zero_lt_iff.2 hβ0)
        _ ≤ 1 := h0
    · exact (h₁ j (Finset.mem_erase.2 ⟨hjJ, hj⟩) b₁ hb₁ hb₁a b₀ hb₀).trans_le h0
  exact absurd (hAS _ (hfB b₁ hb₁)) (not_le.2 hlt)

end Near

/-! ### Lemma X over a union base -/

section Core

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {G : Type*} [CommGroup G] {φ : G →* Ωˣ} {p : ℕ} [Fact p.Prime]
  [CharP Ω p]

/-- **Lemma X over a union base** (the cut form). Let `B` be the union base of `φ`, and let `E ⊇ B` be a field whose nonzero values are values of `B`. Let `t, ϑ ∈ E`, let `w(y) ≤ w(t - b)` for each `b ∈ B` with `y ≠ 0`, and let no value `w(t - b)` be the minimum. Let `f ∈ Ω[X]` map `B` into `B`, with `f(t) = ϑ ^ p - ϑ` and with the Hasse derivatives `G_j = f^[j](t)` in `E`. Let `J = p ^ n` with `n ≥ 1`, let `β_J w(t - b) ^ J > 1` for each `b ∈ B`, and let `J` be dominant in the cut form: for each other index `j ≤ deg f` some `a ∈ B` has `β_j w(t - b₁) ^ j < β_J w(t - b) ^ J` for all `b₁, b ∈ B` with `b₁` nearer to `t` than `a`. Then `β_J = w(G_J)` is the `p`-th power of a value of `B`. The proof is in the module docstring. -/
theorem exists_valuation_eq_pow_of_cut {n : ℕ}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω))
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hres : ∀ y : Ω, W.valuation y = 1 → ∃ c : k, W.valuation (y - algebraMap k Ω c) < 1)
    {E : IntermediateField k Ω} (hBE : unionBase k W φ ≤ E)
    (hval : ∀ u ∈ E, u ≠ 0 → ∃ c ∈ unionBase k W φ, W.valuation u = W.valuation c)
    {t ϑ : Ω} (ht : t ∈ E) (hϑ : ϑ ∈ E) {y : Ω} (hy : y ≠ 0)
    (hlow : ∀ b ∈ unionBase k W φ, W.valuation y ≤ W.valuation (t - b))
    (hmin : ∀ b₀ ∈ unionBase k W φ, ∃ b ∈ unionBase k W φ,
      W.valuation (t - b) < W.valuation (t - b₀))
    (f : Polynomial Ω) (hfB : ∀ b ∈ unionBase k W φ, f.eval b ∈ unionBase k W φ)
    (hfE : ∀ j, (hasseDeriv j f).eval t ∈ E) (hf : f.eval t = ϑ ^ p - ϑ) (hn : 1 ≤ n)
    (hneg : ∀ b ∈ unionBase k W φ,
      1 < W.valuation ((hasseDeriv (p ^ n) f).eval t) * W.valuation (t - b) ^ (p ^ n))
    (hdom : ∀ j ∈ (Finset.Icc 1 f.natDegree).erase (p ^ n), ∃ a ∈ unionBase k W φ,
      ∀ b₁ ∈ unionBase k W φ, W.valuation (t - b₁) ≤ W.valuation (t - a) →
        ∀ b ∈ unionBase k W φ, W.valuation ((hasseDeriv j f).eval t) * W.valuation (t - b₁) ^ j <
          W.valuation ((hasseDeriv (p ^ n) f).eval t) * W.valuation (t - b) ^ (p ^ n)) :
    ∃ c ∈ unionBase k W φ, W.valuation ((hasseDeriv (p ^ n) f).eval t) = W.valuation c ^ p := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℕ → Ω, ∀ j, (hasseDeriv j f).eval t = Gf j := ⟨_, fun _ => rfl⟩
  simp only [hGf] at hfE hneg hdom ⊢
  obtain ⟨J, hJ⟩ : ∃ J, J = p ^ n := ⟨_, rfl⟩
  rw [← hJ] at hneg hdom ⊢
  set B := unionBase k W φ with hB
  set N := f.natDegree with hN
  have hB0 : (0 : Ω) ∈ B := zero_mem _
  have hJ0 : J ≠ 0 := by rw [hJ]; exact (pow_pos hp.pos n).ne'
  have hβ0 : W.valuation (Gf J) ≠ 0 := fun h => by
    have h0 := hneg 0 hB0
    rw [h, zero_mul] at h0
    exact not_lt.2 zero_le h0
  have hGJ0 : Gf J ≠ 0 := fun h => hβ0 (by rw [h, map_zero])
  have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.2 hJ0
  have hJq : J = p ^ (n - 1) * p := by rw [hJ, ← pow_succ, Nat.sub_add_cancel hn]
  have hne : ∀ b ∈ B, t - b ≠ 0 := fun b hb h0 => by
    have h1 := hlow b hb
    rw [h0, map_zero] at h1
    exact hy ((W.valuation.zero_iff).1 (le_antisymm h1 zero_le))
  by_contra hcon
  push Not at hcon
  -- The values of `E` are values of monomials.
  have hvalφ : ∀ u ∈ E, u ≠ 0 → ∃ m : G, W.valuation u = W.valuation (φ m : Ω) := by
    intro u hu hu0
    obtain ⟨c, hc, hcu⟩ := hval u hu hu0
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hcu
      exact hu0 ((W.valuation.zero_iff).1 hcu)
    obtain ⟨-, m, -, hm, -⟩ :=
      T2TieOddDistance.exists_monomial_valuation_sub_lt harch hk hinj hc hc0
    exact ⟨m, hcu.trans hm.symm⟩
  -- Step 1: the monomial `κ₀ = c₀ x ^ m₀`, chosen before the point `b₁`.
  obtain ⟨m₀, hm₀⟩ := hvalφ _ (hfE J) hGJ0
  have hm₀odd : ∀ v : G, m₀ ≠ v ^ p := by
    rintro v rfl
    apply hcon _ (mem_unionBase (k := k) (W := W) φ v)
    rw [hm₀, map_pow φ, Units.val_pow_eq_pow_val, map_pow]
  have hu : ((φ m₀⁻¹ : Ωˣ) : Ω) * (φ m₀ : Ω) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hy1 : W.valuation (Gf J * (φ m₀⁻¹ : Ω)) = 1 := by
    rw [map_mul, hm₀, mul_comm, ← map_mul, hu, map_one]
  obtain ⟨c₀, hc₀⟩ := hres _ hy1
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hy1] at hc₀
    exact lt_irrefl _ hc₀
  obtain ⟨κ₀, hκ₀def⟩ : ∃ κ₀ : Ω, κ₀ = algebraMap k Ω c₀ * (φ m₀ : Ω) := ⟨_, rfl⟩
  have hκ₀ : W.valuation κ₀ = W.valuation (Gf J) := by
    rw [hκ₀def, map_mul, hk c₀ hc₀0, one_mul, hm₀]
  have hδ : W.valuation (Gf J - κ₀) < W.valuation (Gf J) := by
    have h : Gf J - κ₀ = (Gf J * (φ m₀⁻¹ : Ω) - algebraMap k Ω c₀) * (φ m₀ : Ω) := by
      rw [hκ₀def]
      linear_combination (-Gf J) * hu
    rw [h, map_mul, ← hm₀]
    calc _ < 1 * W.valuation (Gf J) := mul_lt_mul_of_pos_right hc₀ (zero_lt_iff.2 hβ0)
      _ = _ := one_mul _
  have hJN : J ≤ N := by
    by_contra h
    push Not at h
    apply hGJ0
    rw [← hGf J, hasseDeriv_eq_zero_of_lt_natDegree f J h, eval_zero]
  -- Step 2: the point `b₁` and the Taylor formula.
  obtain ⟨a₁, ha₁, h₁⟩ := exists_near_forall (W := W) hB0 ((Finset.Icc 1 N).erase J) _ hdom
  obtain ⟨a₂, ha₂, h₂⟩ := exists_near_mul_pow_lt harch hB0 hy hlow hmin hδ hJ0
  obtain ⟨b₁, hb₁, hb₁a₁, hb₁a₂⟩ : ∃ b₁ ∈ B, W.valuation (t - b₁) ≤ W.valuation (t - a₁) ∧
      W.valuation (t - b₁) ≤ W.valuation (t - a₂) := by
    rcases le_total (W.valuation (t - a₁)) (W.valuation (t - a₂)) with h | h
    · exact ⟨a₁, ha₁, le_rfl, h⟩
    · exact ⟨a₂, ha₂, h, le_rfl⟩
  have hR1 : ∀ b ∈ B, W.valuation (f.eval t - f.eval b₁ - κ₀ * (t - b₁) ^ J) <
      W.valuation (Gf J) * W.valuation (t - b) ^ J := by
    intro b hb
    have e := eval_sub_eval_eq_sum_hasseDeriv f (le_refl N) t b₁
    simp only [hGf] at e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.2 ⟨hJ1, hJN⟩)] at e
    have hsgn : (b₁ - t) ^ J = -(t - b₁) ^ J := by
      rw [hJ, sub_pow_char_pow, sub_pow_char_pow]
      ring
    have h : f.eval t - f.eval b₁ - κ₀ * (t - b₁) ^ J = (Gf J - κ₀) * (t - b₁) ^ J -
        ∑ j ∈ (Finset.Icc 1 N).erase J, Gf j * (b₁ - t) ^ j := by
      linear_combination (-1 : Ω) * e - Gf J * hsgn
    rw [h]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      exact h₂ b₁ hb₁ hb₁a₂ b hb
    · refine Valuation.map_sum_lt _ (zero_lt_one.trans (hneg b hb)).ne' fun j hj => ?_
      rw [map_mul, map_pow, Valuation.map_sub_swap]
      exact h₁ j hj b₁ hb₁ hb₁a₁ b hb
  -- Step 3: a finite sum near `f(b₁)` and its odd part `F`.
  obtain ⟨d₁, hd₁⟩ := exists_eval_sub_lt harch hk hinj (hfB b₁ hb₁) one_ne_zero
  rw [map_one] at hd₁
  obtain ⟨F, hFodd, hFred⟩ := T2TieOddDistance.exists_reduction (φ := φ) harch hk hroot d₁
  have hFB : F ∈ B := by
    obtain ⟨dF, rfl, -⟩ := hFodd
    exact T2TieOddDistance.eval_mem_unionBase dF
  have key : ∀ b ∈ B, W.valuation (F + κ₀ * (t - b₁) ^ J) ≤
      W.valuation (Gf J) * W.valuation (t - b) ^ J := by
    intro b hb
    have hγ1 := hneg b hb
    obtain ⟨dQ, hdQ⟩ := exists_eval_sub_lt harch hk hinj (pow_mem (sub_mem hb hb₁) (p ^ (n - 1)))
      (pow_ne_zero (p ^ (n - 1)) (hne b hb))
    rw [map_pow] at hdQ
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = MonomialSum.eval φ dQ := ⟨_, rfl⟩
    rw [← hQ] at hdQ
    obtain ⟨E₀, hE₀, hE₀lt⟩ := hFred _ hγ1
    have hO : T2TieOddDistance.IsOdd k φ p (F + κ₀ * Q ^ p) := by
      refine hFodd.add ?_
      rw [hκ₀def, hQ]
      exact T2TieOddDistance.isOdd_mul_pow hm₀odd c₀ dQ
    have h1 : (t - b₁) ^ (p ^ (n - 1)) =
        (t - b) ^ (p ^ (n - 1)) + ((b - b₁) ^ (p ^ (n - 1)) - Q) + Q := by
      rw [show t - b₁ = (t - b) + (b - b₁) by ring, add_pow_char_pow]
      ring
    have hT : (t - b₁) ^ J = ((t - b) ^ (p ^ (n - 1))) ^ p +
        ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p + Q ^ p := by
      rw [hJq, pow_mul, h1, add_pow_char, add_pow_char]
    have h4 : W.valuation (κ₀ * ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p) <
        W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [map_mul, map_pow, hκ₀]
      calc W.valuation (Gf J) * W.valuation ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p
          < W.valuation (Gf J) * (W.valuation (t - b) ^ (p ^ (n - 1))) ^ p :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hdQ zero_le hp.ne_zero)
              (zero_lt_iff.2 hβ0)
        _ = _ := by rw [← pow_mul, ← hJq]
    have hmain : W.valuation (κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p) =
        W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [map_mul, hκ₀, map_pow, map_pow, ← pow_mul, ← hJq]
    obtain ⟨S, hS⟩ : ∃ S : Ω, S = (f.eval t - f.eval b₁ - κ₀ * (t - b₁) ^ J) +
        (f.eval b₁ - MonomialSum.eval φ d₁) + (MonomialSum.eval φ d₁ - (E₀ ^ p - E₀) - F) +
        κ₀ * ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p := ⟨_, rfl⟩
    have hSlt : W.valuation S < W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      rw [hS]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
        (hR1 b hb) (hd₁.trans hγ1)) hE₀lt) h4
    have hX : (ϑ - E₀) ^ p - (ϑ - E₀) =
        (F + κ₀ * Q ^ p) + (κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p + S) := by
      rw [sub_pow_char, hS]
      linear_combination (-1 : Ω) * hf + κ₀ * hT
    have hOle : W.valuation (F + κ₀ * Q ^ p) ≤ W.valuation (Gf J) * W.valuation (t - b) ^ J := by
      by_contra hgt
      push Not at hgt
      have hrest : W.valuation (κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p + S) <
          W.valuation (F + κ₀ * Q ^ p) :=
        (Valuation.map_add _ _ _).trans_lt (max_lt (hmain.le.trans_lt hgt) (hSlt.trans hgt))
      have hwp : W.valuation ((ϑ - E₀) ^ p - (ϑ - E₀)) = W.valuation (F + κ₀ * Q ^ p) := by
        rw [hX]
        exact Valuation.map_add_eq_of_lt_left _ hrest
      have hO0 : F + κ₀ * Q ^ p ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hgt
        exact not_lt.2 zero_le hgt
      have h1' : 1 < W.valuation ((ϑ - E₀) ^ p - (ϑ - E₀)) := by
        rw [hwp]
        exact hγ1.trans hgt
      have hpowv := valuation_pow_eq_of_one_lt_valuation_pow_sub_self W.valuation hp.two_le h1'
      have hX0 : ϑ - E₀ ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero, sub_zero, map_zero] at h1'
        exact not_lt.2 zero_le h1'
      obtain ⟨v, hv⟩ := hvalφ _ (sub_mem hϑ (hBE hE₀)) hX0
      apply T2TieOddDistance.valuation_ne_pow_of_isOdd harch hk hinj hO hO0 (mem_unionBase φ v)
      rw [← hwp, ← hpowv, hv]
    have hfin : F + κ₀ * (t - b₁) ^ J = (F + κ₀ * Q ^ p) + κ₀ * ((t - b) ^ (p ^ (n - 1))) ^ p +
        κ₀ * ((b - b₁) ^ (p ^ (n - 1)) - Q) ^ p := by
      rw [hT]
      ring
    rw [hfin]
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
      (max_le hOle hmain.le)) h4.le)
  -- Step 4: multiply by `κ₁ = κ₀⁻¹`, take a `J`-th root and descend.
  obtain ⟨κ₁, hκ₁def⟩ : ∃ κ₁ : Ω, κ₁ = algebraMap k Ω c₀⁻¹ * (φ m₀⁻¹ : Ω) := ⟨_, rfl⟩
  have hκκ : κ₁ * κ₀ = 1 := by
    rw [hκ₁def, hκ₀def, show algebraMap k Ω c₀⁻¹ * (φ m₀⁻¹ : Ω) * (algebraMap k Ω c₀ * φ m₀) =
      algebraMap k Ω (c₀⁻¹ * c₀) * ((φ m₀⁻¹ : Ω) * φ m₀) by rw [map_mul]; ring,
      inv_mul_cancel₀ hc₀0, map_one, hu, one_mul]
  have hκ₁B : κ₁ ∈ B := by
    rw [hκ₁def]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_unionBase φ _)
  have hκ₁v : W.valuation κ₁ * W.valuation (Gf J) = 1 := by
    rw [← hκ₀, ← map_mul, hκκ, map_one]
  obtain ⟨D, hD⟩ : ∃ D : Ω, D = (t - b₁) ^ (p ^ n) - -(κ₁ * F) := ⟨_, rfl⟩
  have hDle : ∀ b ∈ B, W.valuation D ≤ W.valuation (t - b) ^ J := by
    intro b hb
    rw [hD, ← hJ, show (t - b₁) ^ J - -(κ₁ * F) = κ₁ * (F + κ₀ * (t - b₁) ^ J) by
      linear_combination (-(t - b₁) ^ J) * hκκ, map_mul]
    calc W.valuation κ₁ * W.valuation (F + κ₀ * (t - b₁) ^ J)
        ≤ W.valuation κ₁ * (W.valuation (Gf J) * W.valuation (t - b) ^ J) :=
          mul_le_mul' le_rfl (key b hb)
      _ = W.valuation (t - b) ^ J := by rw [← mul_assoc, hκ₁v, one_mul]
  obtain ⟨ϖ, hϖ0, hϖD, hϖlow⟩ : ∃ ϖ : Ω, ϖ ≠ 0 ∧ W.valuation D ≤ W.valuation ϖ ^ (p ^ n) ∧
      ∀ b ∈ B, W.valuation ϖ ≤ W.valuation (t - b) := by
    by_cases hD0 : D = 0
    · exact ⟨y, hy, by rw [hD0, map_zero]; exact zero_le, hlow⟩
    · obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq D (pow_pos hp.pos n)
      have hϖ0 : ϖ ≠ 0 := by
        rintro rfl
        rw [zero_pow (pow_pos hp.pos n).ne'] at hϖ
        exact hD0 hϖ.symm
      refine ⟨ϖ, hϖ0, le_of_eq (by rw [← map_pow, hϖ]), fun b hb => ?_⟩
      refine le_of_pow_le_pow_left₀ hJ0 zero_le ?_
      calc W.valuation ϖ ^ J = W.valuation D := by rw [← map_pow, hJ, hϖ]
        _ ≤ _ := hDle b hb
  obtain ⟨T, hT, hle'⟩ := exists_sub_le_of_pow_sub_le harch hk hinj hroot hBE hvalφ hϖ0 n
    (t - b₁) (sub_mem ht (hBE hb₁)) _ (neg_mem (mul_mem hκ₁B hFB)) (by rw [← hD]; exact hϖD)
  obtain ⟨b, hb, hlt⟩ := hmin (b₁ + T) (add_mem hb₁ hT)
  rw [show t - (b₁ + T) = t - b₁ - T by ring] at hlt
  exact absurd (hϖlow b hb) (not_le.2 (hlt.trans_le hle'))


/-- **Lemma X over a union base** (the irrational case). Let `B` be the union base of `φ`, and let the values `w(t - b)` with `b ∈ B` have no greatest lower bound in the value group. Let `f ∈ Ω[X]` be as in `exists_valuation_eq_pow_of_cut`, with `w(f(t) - b) ≥ 1` for each `b ∈ B` (Lemma 4.2.30 (2), from the algebraic maximality of `B`). Let `J = p ^ n` with `n ≥ 1` and `G_J ≠ 0` be dominant in the cut form. Then `β_J` is the `p`-th power of a value of `B`. This form does not use the base `k(z)^h` of Target T1. -/
theorem exists_valuation_eq_pow_of_not_isGLB {n : ℕ}
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hinj : Function.Injective fun u => W.valuation (φ u : Ω))
    (hroot : ∀ c : k, ∃ c' : k, c' ^ p = c)
    (hres : ∀ y : Ω, W.valuation y = 1 → ∃ c : k, W.valuation (y - algebraMap k Ω c) < 1)
    {E : IntermediateField k Ω} (hBE : unionBase k W φ ≤ E)
    (hval : ∀ u ∈ E, u ≠ 0 → ∃ c ∈ unionBase k W φ, W.valuation u = W.valuation c)
    {t ϑ : Ω} (ht : t ∈ E) (hϑ : ϑ ∈ E)
    (hirr : ∀ ℓ : W.ValueGroup,
      ¬ IsGLB (Set.range fun b : unionBase k W φ => W.valuation (t - b)) ℓ)
    (f : Polynomial Ω) (hfB : ∀ b ∈ unionBase k W φ, f.eval b ∈ unionBase k W φ)
    (hfE : ∀ j, (hasseDeriv j f).eval t ∈ E) (hf : f.eval t = ϑ ^ p - ϑ) (hn : 1 ≤ n)
    (hAS : ∀ b ∈ unionBase k W φ, 1 ≤ W.valuation (f.eval t - b))
    (hGJ : (hasseDeriv (p ^ n) f).eval t ≠ 0)
    (hdom : ∀ j ∈ (Finset.Icc 1 f.natDegree).erase (p ^ n), ∃ a ∈ unionBase k W φ,
      ∀ b₁ ∈ unionBase k W φ, W.valuation (t - b₁) ≤ W.valuation (t - a) →
        ∀ b ∈ unionBase k W φ, W.valuation ((hasseDeriv j f).eval t) * W.valuation (t - b₁) ^ j <
          W.valuation ((hasseDeriv (p ^ n) f).eval t) * W.valuation (t - b) ^ (p ^ n)) :
    ∃ c ∈ unionBase k W φ, W.valuation ((hasseDeriv (p ^ n) f).eval t) = W.valuation c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨y, hy, hlow⟩ := exists_lowerBound_of_not_isGLB hirr
  have hmin := exists_lt_of_not_isGLB hirr
  have hneg := one_lt_mul_pow_of_cut (zero_mem (unionBase k W φ)) hmin f hfB hAS
    (pow_pos hp.pos n).ne' hGJ hdom
  exact exists_valuation_eq_pow_of_cut harch hk hinj hroot hres hBE hval ht hϑ hy hlow hmin f hfB
    hfE hf hn hneg hdom

end Core

/-! ### Lemma X for Target T1 -/

section T1

-- The base `B = k(z)^h` in the statements below.
set_option hygiene false in
local notation "𝔹" => henselization W.valuation (adjoin k (Set.range z))

variable {k K Ω : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Ω]
  [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω}
  {r p : ℕ}

/-- **Lemma X for Target T1** (the irrational case). Let the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. Let `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L`, let `J = p ^ (e + 1)` with `G_J ≠ 0`, and let `J` be dominant in the cut form. Then `β_J` is the `p`-th power of a value of `B`.

The proof. The values `w(θ₀ - b)` have a nonzero lower bound, because `0` is not their greatest lower bound, and they have no minimum. The base is algebraically maximal (`Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`), so `β_J w(θ₀ - b) ^ J > 1` for each `b ∈ B`: otherwise all the weights at a point near `θ₀` are smaller than `1`, which contradicts Lemma 4.2.30 (2). Then `exists_valuation_eq_pow_of_cut` applies to the union base of the Laurent monomials. -/
theorem valuation_eq_pow_of_not_isGLB [CharP k p] (hS : IsT1Setting r k K Ω V W)
    {z : Fin r → Ω} {L : IntermediateField k Ω} {θ₀ θ : Ω} (hz : HasFreeValues W z)
    (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (hirr : ∀ ℓ : W.ValueGroup,
      ¬ IsGLB (Set.range fun b : 𝔹 => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ)
    {c : Ω} (hc : c ∈ L) (g : 𝔹[X]) (hg : aeval θ₀ g = (θ - c) ^ p - (θ - c)) (e : ℕ)
    (hJ0 : aeval θ₀ (hasseDeriv (p ^ (e + 1)) g) ≠ 0)
    (hdom : ∀ j ∈ (Finset.Icc 1 g.natDegree).erase (p ^ (e + 1)), ∃ a : 𝔹, ∀ b₁ : 𝔹,
      W.valuation (θ₀ - algebraMap _ Ω b₁) ≤ W.valuation (θ₀ - algebraMap _ Ω a) → ∀ b : 𝔹,
        W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap _ Ω b₁) ^ j <
          W.valuation (aeval θ₀ (hasseDeriv (p ^ (e + 1)) g)) *
            W.valuation (θ₀ - algebraMap _ Ω b) ^ (p ^ (e + 1))) :
    ∃ b : 𝔹, W.valuation (aeval θ₀ (hasseDeriv (p ^ (e + 1)) g)) =
      W.valuation (algebraMap _ Ω b) ^ p := by
  classical
  have hp : p.Prime := prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hBL : 𝔹 ≤ L := base_le_of_isCoordinate hC
  have hindep := T1DominanceInputs.algebraicIndependent_of_isCoordinate hC
  have hz0 : ∀ i, z i ≠ 0 := hindep.ne_zero
  have hmax := isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS hindep hz
  have hU := unionBase_monomialHom (k := k) W hz0
  have hLE : L ≤ L ⊔ adjoin k {θ} := le_sup_left
  have hGf : ∀ j, (hasseDeriv j (g.map (algebraMap 𝔹 Ω))).eval θ₀ = aeval θ₀ (hasseDeriv j g) :=
    fun j => by rw [hasseDeriv_map, eval_map_algebraMap]
  obtain ⟨b, hb, hbv⟩ := exists_valuation_eq_pow_of_not_isGLB (k := k) (W := W)
    (φ := monomialHom z hz0) (p := p) (n := e + 1)
    (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hS.comap_eq hS.data.ringKrullDim_eq he hy)
    (fun c hc => valuation_algebraMap_eq_one_of_isT1Setting hS hc)
    (injective_valuation_monomialHom hz hz0) (fun c => IsAlgClosed.exists_pow_nat_eq c hp.pos)
    (fun y hy => T1TieValue.exists_valuation_sub_lt_one_of_isT1Setting hS hy.le)
    (E := L ⊔ adjoin k {θ}) (by rw [hU]; exact hBL.trans hLE)
    (fun u hu hu0 => by
      obtain ⟨b, hb, hbu⟩ := value_of_isDefectStep hC hD u hu hu0
      exact ⟨b, by rw [hU]; exact hb, hbu⟩)
    (hLE hC.mem) (sub_mem (le_sup_right (a := L) (mem_adjoin_simple_self k θ)) (hLE hc))
    (by rw [hU]; exact hirr) (g.map (algebraMap 𝔹 Ω))
    (fun b hb => by
      rw [hU] at hb ⊢
      rw [eval_map_algebraMap, show b = algebraMap 𝔹 Ω ⟨b, hb⟩ from rfl,
        aeval_algebraMap_apply_eq_algebraMap_eval]
      exact (g.eval ⟨b, hb⟩).2)
    (fun j => by rw [hGf]; exact hLE (aeval_mem_of_isCoordinate hC _))
    (by rw [eval_map_algebraMap]; exact hg) (by omega)
    (fun b hb => by
      rw [hU] at hb
      rw [eval_map_algebraMap, hg]
      exact one_le_valuation_sub_of_isAlgebraicallyMaximalIn hmax hC hD hc ⟨b, hb⟩)
    (by rw [hGf]; exact hJ0)
    (fun j hj => by
      rw [natDegree_map] at hj
      obtain ⟨a, ha⟩ := hdom j hj
      refine ⟨a, by rw [hU]; exact a.2, fun b₁ hb₁ hle b hb => ?_⟩
      rw [hGf, hGf]
      rw [hU] at hb₁ hb
      exact ha ⟨b₁, hb₁⟩ hle ⟨b, hb⟩)
  exact ⟨⟨b, by rw [← hU]; exact hb⟩, by rw [← hGf]; exact hbv⟩

end T1

/-! ### The reduction of the irrational case -/

/-- **A representative with an odd dominant index** (Volume 9, Theorem 4.4.4, the proof, Case 1, for `λ ∉ QΓ`). Let the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. Then there are `c ∈ L`, `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` and an index `1 ≤ J ≤ deg g` with `G_J ≠ 0` with these properties.

* `J` is dominant in the cut form: for each other index `j ≤ deg g` some `a ∈ B` has `β_j w(θ₀ - b₁) ^ j < β_J w(θ₀ - b) ^ J` for all `b₁, b ∈ B` with `w(θ₀ - b₁) ≤ w(θ₀ - a)`.
* `J = 1`, or `J = p ^ (e + 1)` and `β_J` is not the `p`-th power of a value of `B`.

In the handbook, the Frobenius reduction at a good centre over the radical base (Definition 4.3.10, Proposition 4.3.10, Corollary 4.3.11 (5)) and Case 1 give the representative `f^0` with `J = 1`. Lemma X (`valuation_eq_pow_of_not_isGLB`) excludes the second alternative. So the hypothesis asks for no more than `CaseOneIrrational`. -/
def OddDominantRepresentative (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ ∃ J ∈ Finset.Icc 1 g.natDegree,
            aeval θ₀ (hasseDeriv J g) ≠ 0 ∧
            (∀ j ∈ (Finset.Icc 1 g.natDegree).erase J,
              ∃ a : henselization W.valuation (adjoin k (Set.range z)),
                ∀ b₁ : henselization W.valuation (adjoin k (Set.range z)),
                  W.valuation (θ₀ - algebraMap _ Ω b₁) ≤ W.valuation (θ₀ - algebraMap _ Ω a) →
                    ∀ b : henselization W.valuation (adjoin k (Set.range z)),
                      W.valuation (aeval θ₀ (hasseDeriv j g)) *
                          W.valuation (θ₀ - algebraMap _ Ω b₁) ^ j <
                        W.valuation (aeval θ₀ (hasseDeriv J g)) *
                          W.valuation (θ₀ - algebraMap _ Ω b) ^ J) ∧
            (J = 1 ∨ ∃ e : ℕ, J = p ^ (e + 1) ∧
              ∀ b : henselization W.valuation (adjoin k (Set.range z)),
                W.valuation (aeval θ₀ (hasseDeriv J g)) ≠ W.valuation (algebraMap _ Ω b) ^ p)

/-- **The irrational case from an odd dominant index.** `OddDominantRepresentative p r` implies `Singularity.T1CaseOne.CaseOneIrrational p r`. If `J = 1`, the cut form at `b₁ = b = a` gives `β_j w(θ₀ - a) ^ (j - 1) < β_1`. If `J = p ^ (e + 1)`, Lemma X (`valuation_eq_pow_of_not_isGLB`) says that `β_J` is the `p`-th power of a value of `B`, which is false. -/
theorem caseOneIrrational_of_oddDominantRepresentative {p r : ℕ}
    (h : OddDominantRepresentative.{u} p r) : T1CaseOne.CaseOneIrrational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hirr
  obtain ⟨c, hc, g, hg, J, hJ, hJ0, hdom, hJ1 | ⟨e, rfl, hodd⟩⟩ :=
    h k K Ω V W hS z L θ₀ θ hz hC hD hirr
  · subst hJ1
    refine ⟨c, hc, g, hg, hJ0, fun j hj => ?_⟩
    obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.1 hj
    obtain ⟨a, ha⟩ := hdom j (Finset.mem_erase.2 ⟨by omega, Finset.mem_Icc.2 ⟨by omega, hjN⟩⟩)
    refine ⟨a, ?_⟩
    have hlt := ha a le_rfl a
    by_contra hge
    push Not at hge
    refine not_le.2 hlt ?_
    calc W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ 1
        ≤ W.valuation (aeval θ₀ (hasseDeriv j g)) *
            W.valuation (θ₀ - algebraMap _ Ω a) ^ (j - 1) *
              W.valuation (θ₀ - algebraMap _ Ω a) := by
          rw [pow_one]
          exact mul_le_mul' hge le_rfl
      _ = W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
  · obtain ⟨b, hb⟩ := valuation_eq_pow_of_not_isGLB hS hz hC hD hirr hc g hg e hJ0 hdom
    exact absurd hb (hodd b)

/-- **The dominant index theorem off the values from an odd dominant index.** `OddDominantRepresentative p r` and `Singularity.T1CaseOne.CaseOneRational p r` imply `Singularity.T1DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_oddDominantRepresentative {p r : ℕ}
    (hI : OddDominantRepresentative.{u} p r) (hR : T1CaseOne.CaseOneRational.{u} p r) :
    DominanceOffValue.{u} p r :=
  dominanceOffValue_of_caseOne_cases (caseOneIrrational_of_oddDominantRepresentative hI) hR

/-- **Target T1 from an odd dominant index.** For a prime `p`, the hypotheses `OddDominantRepresentative p r` and `Singularity.T1CaseOne.CaseOneRational p r` give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`). This is not a proof of Target T1, because the two hypotheses are not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_oddDominantRepresentative (p r : ℕ)
    [Fact p.Prime] (hI : OddDominantRepresentative.{u} p r)
    (hR : T1CaseOne.CaseOneRational.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  T1Final.localUniformizationDefectOneFinitelyGenerated_of_caseOne p r
    (caseOneIrrational_of_oddDominantRepresentative hI) hR

end Singularity.T1CaseOneIrrational
