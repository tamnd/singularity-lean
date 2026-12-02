/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DominanceOffCases

/-!
# The dichotomy of Case 1 off the values for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It splits the hypothesis `Singularity.T1DominanceOffValue.CaseOneDichotomy` (Volume 9, Theorem 4.4.4 of the handbook, the reduction and Case 1, for the instances off the values) into its two cases. Each case is a named hypothesis. In the case where the greatest lower bound exists, the hypothesis has the limit form of the handbook. The file proves that the two hypotheses together are equivalent to `CaseOneDichotomy`.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω` with a valuation `w`. Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be an Artin-Schreier defect step. Write `℘(x) = x^p - x`. A representative is a polynomial `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L`. Write `β_j = w(g_j(θ₀))` for the values of the Hasse derivatives `g_j` of `g`. We use multiplicative notation: a smaller value means that two elements are nearer. Off the values, no `y₀ ∈ B` has as its value the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b ∈ B`. There are two cases.

* The irrational case. The bound `ℓ` does not exist in the value group of `Ω`. In additive notation, the distance `λ` is not in `QΓ`.
* The rational case. The bound `ℓ` exists. It is not `0`, because the distance of `θ₀` to `B` is finite. So `ℓ = w(ϖ)` for some `ϖ ≠ 0` in `Ω`. In additive notation, `λ ∈ QΓ` and `λ ∉ Γ`.

## Main definitions

* `CaseOneIrrational p r`: the irrational case of the dichotomy of Case 1. Some representative `g` has `g_1(θ₀) ≠ 0`, and for each `j ≥ 2` some point `a ∈ B` has `β_j w(θ₀ - a)^(j - 1) < β_1`. In the handbook, this is `J(f^0) = 1`.
* `CaseOneRational p r`: the rational case of the dichotomy of Case 1, in the limit form. Some representative `g` has `g_1(θ₀) ≠ 0` and `β_j ℓ^(j - 1) < β_1` for each `j ≥ 2`, or `β_j ℓ^j ≤ 1` for each `j ≥ 1`. In the handbook, this is `J(f^0) = 1` if `μ' < 0`, and `β_j + jλ ≥ 0` for each `j ≥ 1` if `μ' = 0`.

## Main results

* `exists_forall_mul_pow_lt`: if each index of a finite set has a point where its weight is smaller than `x`, then one point serves for all the indices.
* `exists_mul_pow_lt_of_isGLB`: if `ℓ` is the greatest lower bound of the values `w(t - a)` and `β ℓ^j < x` with `j ≠ 0`, then `β w(t - a)^j < x` for some `a`. The proof takes a `j`-th root in `Ω`.
* `isGLB_ne_zero`: the greatest lower bound of the values `w(θ₀ - b)` is not `0`.
* `caseOneDichotomy_of_cases`: `CaseOneIrrational p r` and `CaseOneRational p r` imply `CaseOneDichotomy p r`.
* `caseOneDichotomy_iff`: `CaseOneDichotomy p r` is equivalent to `CaseOneIrrational p r` and `CaseOneRational p r` together. So the two hypotheses ask for no more than `CaseOneDichotomy`.
* `dominanceOffValue_of_caseOne_cases`: `CaseOneIrrational p r`, `CaseOneRational p r` and `Singularity.T1DominanceOffCases.SubCaseTwoB p r` imply `Singularity.T1DefectStep.DominanceOffValue p r`.

## The proof

In the rational case, the limit form gives the point form. Let `β_j ℓ^(j - 1) < β_1` for each `j ≥ 2`. For each `j`, the value group of `Ω` is divisible, so `β_j ℓ^(j - 1) < β_1` gives a point `a_j` with `β_j w(θ₀ - a_j)^(j - 1) < β_1`. The point `a_j` nearest to `θ₀` serves for all the indices. The same argument with `x > 1` in place of `β_1` gives the second alternative. The converse is direct: `ℓ ≤ w(θ₀ - a)` for each `a`, and `Singularity.T1DominanceOffValue.mul_pow_le_one_of_isGLB`.

In the irrational case, the per-index form gives the point form by the same choice of the nearest point. For the converse, the base is algebraically maximal (`Singularity.T1DominanceOffCases.baseAlgebraicallyMaximal_holds`), so a representative with a distance at least `0` gives a contradiction (`Singularity.T1DominanceOffValue.exists_dominant_of_not_isGLB`). So in the irrational case only the first alternative of `CaseOneDichotomy` can occur, and the hypothesis `CaseOneIrrational` does not contain the second one.

## What is not proved

* `CaseOneIrrational` is not proved. In the handbook it is the reduction (Lemmas 4.2.29 and 4.2.19), the Frobenius reduction of Section 4.3 over the radical base `B(z^(1/p^E))` with a good centre (Proposition 4.3.10), the component bound of Corollary 4.3.11 (5), and Case 1 of the proof of Theorem 4.4.4. The paragraph after Example 4.4.14 says that this case does not use Theorem 4.4.2, because no two limit weights `β_j + jλ` are equal. The descent `g - ℘(δ X^(J/p))` of Sub-case 2a and the argument of Lemma 4.2.27 give one step of an elementary proof. They do not give the termination of the descent: each step makes `μ'` larger, but `μ'` need not reach a maximum. The handbook gets the termination from the Frobenius reduction, which is not formalized in this setting.
* `CaseOneRational` is not proved. It contains the same steps, and in addition Theorem 4.4.2 to exclude a tie of the index `1` with an index `j ≥ 2`. Theorem 4.4.2 uses the tame base change `K' = K(x^λ)` (Lemmas 4.3.4 and 4.4.11). Kernel 13 (`Singularity.exists_dominantIndex_one_of_descent_of_radical`) needs `ℓ` in the value group of the field of roots, which is false off the values.
* `SubCaseTwoB` is not proved here.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4 (the proof, the reduction and Case 1), Theorem 4.4.2, Example 4.4.14 and the paragraph after it, Lemmas 4.2.19, 4.2.27 and 4.2.29, Proposition 4.3.10 and Corollary 4.3.11, and Volume 5, Corollary 4.5.6.
-/

namespace Singularity.T1CaseOne

open Polynomial IntermediateField T1DescentAssembly T1DefectStep T1DominanceOffValue
  T1DominanceOffCases

universe u

section Weights

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  (w : Valuation Ω Γ₀)

/-- **A common point.** Let `β_j ∈ Γ₀` and `e_j ∈ ℕ` for each index `j`. If each index `j` of a finite set has a point `a_j` with `β_j w(t - a_j)^(e_j) < x`, then one point serves for all the indices. It is the point `a_j` nearest to `t`. -/
theorem exists_forall_mul_pow_lt {t : Ω} {s : Finset ℕ} (β : ℕ → Γ₀) (e : ℕ → ℕ) (x : Γ₀)
    (h : ∀ j ∈ s, ∃ a : K, β j * w (t - algebraMap K Ω a) ^ e j < x) :
    ∃ a : K, ∀ j ∈ s, β j * w (t - algebraMap K Ω a) ^ e j < x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, fun j hj => by simp at hj⟩
  choose! b hb using h
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image s (fun j => w (t - algebraMap K Ω (b j))) hs
  exact ⟨b i, fun j hj =>
    (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hmin j hj) (e j))).trans_lt (hb j hj)⟩

end Weights

section Bound

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω) {K : Type*} [Field K]
  [Algebra K Ω]

/-- **A point from the greatest lower bound.** Let `Ω` be algebraically closed, and let `ℓ` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. If `β ℓ^j < x` with `j ≠ 0`, then `β w(t - a)^j < x` for some `a ∈ K`. The proof takes a `j`-th root `ρ` of an element of value `x / β`. Then `ℓ < w(ρ)`, so some `a` has `w(t - a) < w(ρ)`. -/
theorem exists_mul_pow_lt_of_isGLB {t : Ω} {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K Ω a)) ℓ)
    {β x : W.ValueGroup} {j : ℕ} (hj : j ≠ 0) (h : β * ℓ ^ j < x) :
    ∃ a : K, β * W.valuation (t - algebraMap K Ω a) ^ j < x := by
  by_cases hβ : β = 0
  · refine ⟨0, ?_⟩
    rw [hβ, zero_mul] at h ⊢
    exact h
  obtain ⟨u, hu⟩ := W.valuation_surjective (x * β⁻¹)
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hj)
  have hρj : W.valuation ρ ^ j = x * β⁻¹ := by rw [← map_pow, hρ, hu]
  have hℓ : ℓ ^ j < W.valuation ρ ^ j := by
    rw [hρj, lt_mul_inv_iff₀ (zero_lt_iff.2 hβ), mul_comm (ℓ ^ j)]
    exact h
  have hℓρ : ℓ < W.valuation ρ := lt_of_pow_lt_pow_left₀ j zero_le hℓ
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ : ∃ s ∈ Set.range fun a : K => W.valuation (t - algebraMap K Ω a),
      s < W.valuation ρ := by
    by_contra hcon
    push Not at hcon
    exact not_le.2 hℓρ (hglb.2 fun s hs => hcon s hs)
  refine ⟨a, ?_⟩
  have h1 : W.valuation (t - algebraMap K Ω a) ^ j < x * β⁻¹ :=
    hρj ▸ pow_lt_pow_left₀ ha zero_le hj
  rw [lt_mul_inv_iff₀ (zero_lt_iff.2 hβ), mul_comm] at h1
  exact h1

/-- **The first alternative in point form.** Let `ℓ` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. If `β_j ℓ^(j - 1) < β_1` for `2 ≤ j ≤ deg g`, then some `a ∈ K` has `β_j w(t - a)^(j - 1) < β_1` for `2 ≤ j ≤ deg g`. -/
theorem exists_dominant_of_isGLB {t : Ω} {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K Ω a)) ℓ) (g : K[X])
    (h : ∀ j ∈ Finset.Icc 2 g.natDegree,
      W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ (j - 1) <
        W.valuation (aeval t (hasseDeriv 1 g))) :
    ∃ a : K, ∀ j ∈ Finset.Icc 2 g.natDegree,
      W.valuation (aeval t (hasseDeriv j g)) * W.valuation (t - algebraMap K Ω a) ^ (j - 1) <
        W.valuation (aeval t (hasseDeriv 1 g)) :=
  exists_forall_mul_pow_lt W.valuation (fun j => W.valuation (aeval t (hasseDeriv j g)))
    (fun j => j - 1) _ fun j hj =>
      exists_mul_pow_lt_of_isGLB W hglb (by have := (Finset.mem_Icc.1 hj).1; omega) (h j hj)

/-- **The second alternative in point form.** Let `ℓ` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. If `β_j ℓ^j ≤ 1` for `1 ≤ j ≤ deg g`, then for each `x > 1` some `a ∈ K` has `β_j w(t - a)^j < x` for `1 ≤ j ≤ deg g`. -/
theorem forall_exists_lt_of_isGLB {t : Ω} {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K Ω a)) ℓ) (g : K[X])
    (h : ∀ j ∈ Finset.Icc 1 g.natDegree, W.valuation (aeval t (hasseDeriv j g)) * ℓ ^ j ≤ 1) :
    ∀ x : W.ValueGroup, 1 < x → ∃ a : K, ∀ j ∈ Finset.Icc 1 g.natDegree,
      W.valuation (aeval t (hasseDeriv j g)) * W.valuation (t - algebraMap K Ω a) ^ j < x :=
  fun x hx => exists_forall_mul_pow_lt W.valuation
    (fun j => W.valuation (aeval t (hasseDeriv j g))) (fun j => j) x fun j hj =>
      exists_mul_pow_lt_of_isGLB W hglb (by have := (Finset.mem_Icc.1 hj).1; omega)
        ((h j hj).trans_lt hx)

end Bound

section Core

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {n : ℕ}
  {z : Fin n → Ω} {L : IntermediateField k Ω} {θ₀ : Ω}

/-- **The greatest lower bound is not `0`.** Let `θ₀` be a coordinate of `L` over `B`. If `ℓ` is the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`, then `ℓ ≠ 0`. The reason is that the distance of `θ₀` to `B` is finite (`IsCoordinate.distance`). -/
theorem isGLB_ne_zero (hC : IsCoordinate k W z L θ₀) {ℓ : W.ValueGroup}
    (hglb : IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
      W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) : ℓ ≠ 0 := by
  obtain ⟨y, hy0, hy⟩ := hC.distance
  intro hℓ
  have h : W.valuation y ≤ ℓ := hglb.2 (by
    rintro _ ⟨b, rfl⟩
    exact hy b b.2)
  rw [hℓ] at h
  exact hy0 ((Valuation.zero_iff _).1 (le_antisymm h zero_le))

end Core

section Hypotheses

/-- **The irrational case of the dichotomy of Case 1** (Volume 9, Theorem 4.4.4, the proof: the reduction, the components and Case 1, for `λ ∉ QΓ`). Let the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. Then there are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` and `g_1(θ₀) ≠ 0` such that for each `j ≥ 2` some `a ∈ B` has `β_j w(θ₀ - a)^(j - 1) < β_1`.

In the handbook, the representative is `f^0`. If `λ ∉ QΓ`, then `μ' < 0`, and Case 1 gives `J(f^0) = 1`. No two limit weights `β_j + jλ` are equal, so Theorem 4.4.2 is not used (the paragraph after Example 4.4.14). -/
def CaseOneIrrational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ ℓ : W.ValueGroup,
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) ℓ) →
        ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
            ∀ j ∈ Finset.Icc 2 g.natDegree,
              ∃ a : henselization W.valuation (adjoin k (Set.range z)),
                W.valuation (aeval θ₀ (hasseDeriv j g)) *
                    W.valuation (θ₀ - algebraMap _ Ω a) ^ (j - 1) <
                  W.valuation (aeval θ₀ (hasseDeriv 1 g))

/-- **The rational case of the dichotomy of Case 1** (Volume 9, Theorem 4.4.4, the proof: the reduction, the components and Case 1 with Theorem 4.4.2, for `λ ∈ QΓ` and `λ ∉ Γ`). Off the values, let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be `ℓ = w(ϖ)` with `ϖ ∈ Ω`. Then there are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` such that `g_1(θ₀) ≠ 0` and `β_j ℓ^(j - 1) < β_1` for each `j ≥ 2`, or `β_j ℓ^j ≤ 1` for each `j ≥ 1`.

In the handbook, the representative is `f^0`. If `μ' < 0`, Case 1 gives `J(f^0) = 1`, with Theorem 4.4.2 to exclude a tie. If `μ' = 0`, the part (a) gives `λ_{f^0(t)} ≥ 0`, and Lemma 4.2.26 gives `β_j + jλ ≥ 0` for each `j ≥ 1`. -/
def CaseOneRational (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
          ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
              ((aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
                ∀ j ∈ Finset.Icc 2 g.natDegree,
                  W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ (j - 1) <
                    W.valuation (aeval θ₀ (hasseDeriv 1 g))) ∨
              ∀ j ∈ Finset.Icc 1 g.natDegree,
                W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1)

end Hypotheses

section Reduction

variable {p r : ℕ}

/-- **The dichotomy of Case 1 from its two cases.** `CaseOneIrrational p r` and `CaseOneRational p r` imply `Singularity.T1DominanceOffValue.CaseOneDichotomy p r`. -/
theorem caseOneDichotomy_of_cases (hI : CaseOneIrrational.{u} p r)
    (hR : CaseOneRational.{u} p r) : CaseOneDichotomy.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hoff
  by_cases hex : ∃ ℓ : W.ValueGroup,
      IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) ℓ
  · -- The rational case.
    obtain ⟨ℓ, hglb⟩ := hex
    obtain ⟨ϖ, rfl⟩ := W.valuation_surjective ℓ
    have hϖ0 : ϖ ≠ 0 := fun h => isGLB_ne_zero hC hglb (by rw [h, map_zero])
    obtain ⟨c, hc, g, hg, hdom | hnn⟩ := hR k K Ω V W hS z L θ₀ θ hz hC hD hoff ϖ hϖ0 hglb
    · obtain ⟨a, ha⟩ := exists_dominant_of_isGLB W hglb g hdom.2
      exact ⟨c, hc, g, hg, Or.inl ⟨hdom.1, a, ha⟩⟩
    · exact ⟨c, hc, g, hg, Or.inr (forall_exists_lt_of_isGLB W hglb g hnn)⟩
  · -- The irrational case.
    push Not at hex
    obtain ⟨c, hc, g, hg, h1, hj⟩ := hI k K Ω V W hS z L θ₀ θ hz hC hD hex
    obtain ⟨a, ha⟩ := exists_forall_mul_pow_lt W.valuation
      (fun j => W.valuation (aeval θ₀ (hasseDeriv j g))) (fun j => j - 1) _ hj
    exact ⟨c, hc, g, hg, Or.inl ⟨h1, a, ha⟩⟩

/-- **The irrational case from the dichotomy.** `Singularity.T1DominanceOffValue.CaseOneDichotomy p r` implies `CaseOneIrrational p r`. The second alternative of the dichotomy does not occur in the irrational case, because the base is algebraically maximal. -/
theorem caseOneIrrational_of_caseOneDichotomy (h : CaseOneDichotomy.{u} p r) :
    CaseOneIrrational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hirr
  obtain ⟨c, hc, g, hg, h1, a, ha⟩ := exists_dominant_of_not_isGLB
    (baseAlgebraicallyMaximal_holds p r k K Ω V W (prime_of_isDefectStep hD) hS z
      (AlgebraicIndependent.option_iff.1 hC.algebraicIndependent).1 hz) hC hD hirr
    (h k K Ω V W hS z L θ₀ θ hz hC hD fun _ _ _ hG => hirr _ hG)
  exact ⟨c, hc, g, hg, h1, fun j hj => ⟨a, ha j hj⟩⟩

/-- **The rational case from the dichotomy.** `Singularity.T1DominanceOffValue.CaseOneDichotomy p r` implies `CaseOneRational p r`. The point form gives the limit form, because `ℓ ≤ w(θ₀ - a)` for each `a ∈ B`. -/
theorem caseOneRational_of_caseOneDichotomy (h : CaseOneDichotomy.{u} p r) :
    CaseOneRational.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hoff ϖ _ hglb
  obtain ⟨c, hc, g, hg, ⟨h1, a, ha⟩ | hnn⟩ := h k K Ω V W hS z L θ₀ θ hz hC hD hoff
  · refine ⟨c, hc, g, hg, Or.inl ⟨h1, fun j hj => ?_⟩⟩
    exact (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hglb.1 ⟨a, rfl⟩) _)).trans_lt (ha j hj)
  · exact ⟨c, hc, g, hg, Or.inr fun j hj =>
      mul_pow_le_one_of_isGLB W.valuation hglb fun x hx => (hnn x hx).imp fun a ha => ha j hj⟩

/-- **The dichotomy of Case 1 is its two cases.** `Singularity.T1DominanceOffValue.CaseOneDichotomy p r` holds if and only if `CaseOneIrrational p r` and `CaseOneRational p r` hold. -/
theorem caseOneDichotomy_iff :
    CaseOneDichotomy.{u} p r ↔ CaseOneIrrational.{u} p r ∧ CaseOneRational.{u} p r :=
  ⟨fun h => ⟨caseOneIrrational_of_caseOneDichotomy h, caseOneRational_of_caseOneDichotomy h⟩,
    fun h => caseOneDichotomy_of_cases h.1 h.2⟩

/-- **The dominant index theorem off the values from the cases.** `CaseOneIrrational p r`, `CaseOneRational p r` and `Singularity.T1DominanceOffCases.SubCaseTwoB p r` imply `Singularity.T1DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_caseOne_cases (hI : CaseOneIrrational.{u} p r)
    (hR : CaseOneRational.{u} p r) (h2b : SubCaseTwoB.{u} p r) : DominanceOffValue.{u} p r :=
  dominanceOffValue_of_caseOne_of_subCaseTwoB (caseOneDichotomy_of_cases hI hR) h2b

end Reduction

end Singularity.T1CaseOne
