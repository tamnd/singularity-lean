/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T1DefectStep

/-!
# The dominant index theorem off the values for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It reduces the hypothesis `Singularity.T1DefectStep.DominanceOffValue` of `Singularity.Valuation.T1DefectStep` (Volume 9, Theorem 4.4.4 of the handbook, for the instances that kernel 13 does not cover) to algebraic maximality of the base and to two named hypotheses. Each hypothesis is one part of the proof of Theorem 4.4.4.

## The setting

Let `B = k(z)^h` be a henselian monomial base in an algebraically closed field `Ω` with a valuation `w`. Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be an Artin-Schreier defect step. Write `℘(x) = x^p - x`. A representative is a polynomial `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L`. Write `β_j = w(g_j(θ₀))` for the values of the Hasse derivatives `g_j` of `g`. We use multiplicative notation: a smaller value means that two elements are nearer.

The instances off the values are the instances where no `y₀ ∈ B` has as its value the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b ∈ B`. The field `Ω` is algebraically closed, so its value group is divisible. There are two cases.

* The bound `ℓ` exists in the value group of `Ω`. Then `ℓ = w(ϖ)` for some `ϖ ∈ Ω`, and `ℓ` is not a value of `B`. In additive notation, the distance `λ` is in `QΓ` and not in `Γ`.
* The bound `ℓ` does not exist in the value group of `Ω`. In additive notation, `λ` is not in `QΓ`.

The weight of the index `j` at a point `a ∈ B` is `β_j w(θ₀ - a)^j`. The distance of `g` is at least `0` (in additive notation) if for each `x > 1` some `a ∈ B` has all the weights of the indices `j ≥ 1` smaller than `x`. This is the point form of `β_j ℓ^j ≤ 1` for each `j ≥ 1`, and it has a meaning also if `ℓ` does not exist.

## Main definitions

* `BaseAlgebraicallyMaximal p r`: in the setting of Target T1 with a prime `p`, the base `B = k(z)^h` is algebraically maximal in `Ω`. It is the statement of `Singularity.T1Perturbation.MonomialBaseMaximal`. Pull request #575 proves it.
* `CaseOneDichotomy p r`: the reduction and Case 1 of the proof of Theorem 4.4.4, for the instances off the values. There is a representative `g` with the dominant index `J(g) = 1` in point form, or with a distance at least `0`.
* `CaseTwoOffValue p r`: Case 2 of the proof of Theorem 4.4.4 (Sub-cases 2a and 2b), for the instances off the values where `ℓ = w(ϖ)` exists. No representative has all its weights at `ℓ` at most `1`, the weight of the index `1` smaller than `1`, and the weight of some index `j ≥ 2` equal to `1`.

## Main results

* `valuation_aeval_sub_lt_one`: if all the weights of `g` at `a` are smaller than `1`, then `w(g(θ₀) - g(a)) < 1`.
* `isGLB_of_forall_one_le`: if all the weights of the index `j` are at least `1` and come near `1`, then `ℓ` is the value of a `j`-th root `ϖ` of `1 / g_j(θ₀)`.
* `one_le_valuation_sub_of_isAlgebraicallyMaximalIn`: Lemma 4.2.30 (2) from algebraic maximality. If `B` is algebraically maximal in `Ω`, then `w(℘(θ - c) - b) ≥ 1` for each `c ∈ L` and `b ∈ B`.
* `false_of_forall_lt`: off the values, a representative with a distance at least `0` gives a contradiction, under `CaseTwoOffValue` for this instance.
* `exists_dominant_of_not_isGLB`: if `ℓ` does not exist in the value group, then the conclusion of `DominanceOffValue` follows from algebraic maximality and the dichotomy of Case 1 alone.
* `dominanceOffValue_of_cases`: `BaseAlgebraicallyMaximal p r`, `CaseOneDichotomy p r` and `CaseTwoOffValue p r` imply `DominanceOffValue p r`.

## The proof

Let `g` be a representative with a distance at least `0`.

* The positive distance. Assume that each index `j ≥ 1` has a point `a_j` with a weight smaller than `1`. Take the point `a` among the `a_j` that is nearest to `θ₀`. The weights increase with `w(θ₀ - a)`, so all the weights at `a` are smaller than `1`. The Taylor formula `g(a) - g(θ₀) = ∑_j g_j(θ₀) (a - θ₀)^j` gives `w(g(θ₀) - g(a)) < 1`, with `g(a) ∈ B`. This is false by Lemma 4.2.30 (2). We prove Lemma 4.2.30 (2) from algebraic maximality. Assume `w(℘(θ - c) - b) < 1`. The field `L` is henselian, so `℘(θ - c) - b = ℘(y)` with `y ∈ L`. Put `η = θ - c - y`. Then `℘(η) = b ∈ B`. The field `B(η)` lies in `L(θ)`, so it is algebraic and immediate over `B`. Thus `η ∈ B ⊆ L`, and `θ = η + c + y ∈ L`. This is false.
* The dangerous index. So some index `j ≥ 1` has all its weights at least `1`. The weights of `j` also come near `1`, because the distance is at least `0`. Let `ϖ^j = 1 / g_j(θ₀)`. Then `ℓ = w(ϖ)` is the greatest lower bound. If `j = 1`, then `ϖ ∈ L`, and `w(ϖ)` is the value of some `b ∈ B`, because `L/B` is immediate. This is false off the values. So the index `1` is not dangerous, and `j ≥ 2`.
* Case 2. Each weight at `ℓ` is at most `1`, the weight of the index `1` at `ℓ` is smaller than `1`, and the weight of `j` at `ℓ` is `1`. This is the situation of Case 2 of the proof of Theorem 4.4.4 with `J ≥ 2`, and `CaseTwoOffValue` excludes it.

If `ℓ` does not exist in the value group, then no index is dangerous, and the first step alone gives the contradiction. So in this case `CaseTwoOffValue` is not used.

## The tame base change

Volume 9, Theorem 4.4.2 uses the tame base change `K' = K(x^λ)` (Lemmas 4.3.4 and 4.4.11). It reduces the case `λ ∈ QΓ` to the case `λ ∈ Γ'`. In the proof of Theorem 4.4.4 the base change occurs only in Case 1, inside Theorem 4.4.2, to prove the value statement `β_J ∈ pΓ`. This statement goes down to `K` without loss. A reduction of `DominanceOffValue` to `DominanceAtValue` over `B' = B(ϖ)` is not shorter. The representative over `B'` is a polynomial over `B'`, and its component of degree `0` keeps `℘` and the bounds for `j ≥ 2`, but its value `β_1` need not be in `Γ`. The repair is the argument with the components in Case 1 (Corollary 4.3.11 (5)). So this file does not use the base change.

## What is not proved

* `CaseOneDichotomy` is not proved here. It contains the reduction (Lemmas 4.2.29 and 4.2.19), the Frobenius reduction of Section 4.3, the components (a) and (b), and Case 1 with Theorem 4.4.2.
* `CaseTwoOffValue` is not proved here. It is Sub-case 2a (the descent of `J` with `℘(b X^{J/p})`) and Sub-case 2b (Lemma 4.4.3 and Corollary 4.2.37).
* `BaseAlgebraicallyMaximal` is not proved here. It is the statement of `Singularity.T1Perturbation.MonomialBaseMaximal` (Volume 5, Corollary 4.5.6). The file `Singularity.Valuation.T1DominanceOffCases` proves it from `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting` (`Singularity.T1DominanceOffCases.baseAlgebraicallyMaximal_holds`). That file also reduces `CaseTwoOffValue` to Sub-case 2b.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Theorem 4.4.4 (the proof, Cases 1 and 2), Theorem 4.4.2, Lemmas 4.2.26, 4.2.27 and 4.2.30, and Volume 5, Corollary 4.5.6.
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Theorem 3.
-/

namespace Singularity.T1DominanceOffValue

open Polynomial IntermediateField T1DescentAssembly T1DefectStep

universe u

section Weights

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  (w : Valuation Ω Γ₀)

/-- **All weights smaller than `1` at a point.** Let `g ∈ K[X]` and `a ∈ K`. If `w(g_j(t)) w(t - a)^j < 1` for `1 ≤ j ≤ deg g`, then `w(g(t) - g(a)) < 1`. The proof is the Taylor formula of `g` at `t`. -/
theorem valuation_aeval_sub_lt_one {t : Ω} (g : K[X]) {a : K}
    (h : ∀ j ∈ Finset.Icc 1 g.natDegree,
      w (aeval t (hasseDeriv j g)) * w (t - algebraMap K Ω a) ^ j < 1) :
    w (aeval t g - algebraMap K Ω (g.eval a)) < 1 := by
  have e := eval_sub_eval_eq_sum (g.map (algebraMap K Ω)) t (algebraMap K Ω a)
  rw [eval_map_algebraMap, eval_map_algebraMap, natDegree_map,
    aeval_algebraMap_apply_eq_algebraMap_eval] at e
  rw [Valuation.map_sub_swap, e]
  refine Valuation.map_sum_lt w one_ne_zero fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [hasseDeriv_map, eval_map_algebraMap, map_mul, map_pow,
    Valuation.map_sub_swap w (algebraMap K Ω a) t]
  exact h (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

/-- **A common point.** If each index `j` of a finite set has a point `a_j` where its weight is smaller than `1`, then one point serves for all the indices. It is the point `a_j` nearest to `t`. -/
theorem exists_forall_lt_one {t : Ω} (g : K[X]) {s : Finset ℕ}
    (h : ∀ j ∈ s, ∃ a : K, w (aeval t (hasseDeriv j g)) * w (t - algebraMap K Ω a) ^ j < 1) :
    ∃ a : K, ∀ j ∈ s, w (aeval t (hasseDeriv j g)) * w (t - algebraMap K Ω a) ^ j < 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, fun j hj => by simp at hj⟩
  choose! b hb using h
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image s (fun j => w (t - algebraMap K Ω (b j))) hs
  exact ⟨b i, fun j hj =>
    (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hmin j hj) j)).trans_lt (hb j hj)⟩

/-- **A dangerous index gives the greatest lower bound.** Let `j ≠ 0`, and let `w(ϖ)^j β = 1`. Assume that `β w(t - a)^j ≥ 1` for each `a ∈ K`, and that for each `x > 1` some `a` has `β w(t - a)^j < x`. Then `w(ϖ)` is the greatest lower bound of the values `w(t - a)` with `a ∈ K`. -/
theorem isGLB_of_forall_one_le {t : Ω} {j : ℕ} (hj : j ≠ 0) {β : Γ₀} {ϖ : Ω}
    (hϖ : w ϖ ^ j * β = 1) (hge : ∀ a : K, 1 ≤ β * w (t - algebraMap K Ω a) ^ j)
    (hnear : ∀ x, 1 < x → ∃ a : K, β * w (t - algebraMap K Ω a) ^ j < x) :
    IsGLB (Set.range fun a : K => w (t - algebraMap K Ω a)) (w ϖ) := by
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hϖ
    exact zero_ne_one hϖ
  have hϖ0 : w ϖ ≠ 0 := by
    intro h
    rw [h, zero_pow hj, zero_mul] at hϖ
    exact zero_ne_one hϖ
  have hpow : w ϖ ^ j = β⁻¹ := eq_inv_of_mul_eq_one_left hϖ
  refine ⟨?_, fun y hy => ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine le_of_pow_le_pow_left₀ hj zero_le ?_
    calc w ϖ ^ j = β⁻¹ * 1 := by rw [hpow, mul_one]
      _ ≤ β⁻¹ * (β * w (t - algebraMap K Ω a) ^ j) := mul_le_mul' le_rfl (hge a)
      _ = w (t - algebraMap K Ω a) ^ j := by rw [← mul_assoc, inv_mul_cancel₀ hβ0, one_mul]
  · by_contra hlt
    push Not at hlt
    have hx : 1 < (y * (w ϖ)⁻¹) ^ j :=
      one_lt_pow₀ (by rwa [lt_mul_inv_iff₀ (zero_lt_iff.2 hϖ0), one_mul]) hj
    obtain ⟨a, ha⟩ := hnear _ hx
    have hya : y ≤ w (t - algebraMap K Ω a) := hy ⟨a, rfl⟩
    have h : β * y ^ j < β * y ^ j :=
      calc β * y ^ j ≤ β * w (t - algebraMap K Ω a) ^ j :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hya j)
        _ < (y * (w ϖ)⁻¹) ^ j := ha
        _ = β * y ^ j := by rw [mul_pow, inv_pow, hpow, inv_inv, mul_comm]
    exact lt_irrefl _ h

/-- **The weights at the greatest lower bound.** Let `ℓ` be the greatest lower bound of the values `w(t - a)` with `a ∈ K`. If for each `x > 1` some `a` has `β w(t - a)^j < x`, then `β ℓ^j ≤ 1`. -/
theorem mul_pow_le_one_of_isGLB {t : Ω} {ℓ : Γ₀}
    (hglb : IsGLB (Set.range fun a : K => w (t - algebraMap K Ω a)) ℓ) {β : Γ₀} {j : ℕ}
    (hnear : ∀ x, 1 < x → ∃ a : K, β * w (t - algebraMap K Ω a) ^ j < x) : β * ℓ ^ j ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hnear _ h
  exact absurd ha (not_lt.2 (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hglb.1 ⟨a, rfl⟩) j)))

end Weights

section Core

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {n : ℕ} {z : Fin n → Ω} {L : IntermediateField k Ω} {θ₀ θ : Ω}
  {p : ℕ}

/-- The value of a polynomial over the base `B` at a coordinate `θ₀` of `L` lies in `L`. -/
theorem aeval_mem_of_isCoordinate (hC : IsCoordinate k W z L θ₀)
    (q : (henselization W.valuation (adjoin k (Set.range z)))[X]) : aeval θ₀ q ∈ L := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (base_le_of_isCoordinate hC (q.coeff i).2) (pow_mem hC.mem i)

/-- **Lemma 4.2.30 (2) from algebraic maximality.** Let `B = k(z)^h` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Then `w(℘(θ - c) - b) ≥ 1` for each `c ∈ L` and `b ∈ B`. In additive notation, the distance of `℘(θ - c)` to `B` is at most `0`.

The proof. Assume `w(℘(θ - c) - b) < 1`. The field `L` is henselian, so `℘(θ - c) - b = ℘(y)` for some `y ∈ L`. Put `η = θ - c - y`. Then `℘(η) = b`, so `η` is algebraic over `B`. The field `B(η)` lies in `L(θ)`, so each of its values and residues is one of `B`. Algebraic maximality gives `η ∈ B ⊆ L`, so `θ = η + c + y ∈ L`. This is false. -/
theorem one_le_valuation_sub_of_isAlgebraicallyMaximalIn [CharP k p]
    (hM : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ) {c : Ω} (hc : c ∈ L)
    (b : henselization W.valuation (adjoin k (Set.range z))) :
    1 ≤ W.valuation ((θ - c) ^ p - (θ - c) - algebraMap _ Ω b) := by
  have hp := prime_of_isDefectStep hD
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hBL := base_le_of_isCoordinate hC
  have hbL : (b : Ω) ∈ L := hBL b.2
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = (θ - c) ^ p - (θ - c) := ⟨_, rfl⟩
  rw [← hu]
  have huL : u ∈ L := by
    have h := sub_mem hD.artinSchreier (sub_mem (pow_mem hc p) hc)
    rw [hu, sub_pow_char]
    convert h using 1
    ring
  by_contra hlt
  push Not at hlt
  -- The Hensel step in `L`.
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : HenselianLocalRing (W.valuation.comap (algebraMap L Ω)).valuationSubring :=
    isHenselianIn_of_isCoordinate hC
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.valuation.comap (algebraMap L Ω)) (p := p) (E := ⟨u - b, sub_mem huL hbL⟩) hlt
  have hyΩ : (y : Ω) ^ p - y = u - b := congrArg Subtype.val hy
  -- The element `η = θ - c - y` has `℘(η) = b`.
  set η := θ - c - (y : Ω) with hη
  have hηp : η ^ p - η = b := by
    have h : (θ - c - (y : Ω)) ^ p = (θ - c) ^ p - (y : Ω) ^ p := sub_pow_char (θ - c) (y : Ω)
    rw [hη]
    linear_combination h - hu - hyΩ
  -- The field `L(θ)` contains `B` and `η`.
  have hθF : θ ∈ L ⊔ adjoin k {θ} :=
    (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ}) (mem_adjoin_simple_self k θ)
  have hLF : L ≤ L ⊔ adjoin k {θ} := le_sup_left
  have hBF := hBL.trans hLF
  have hηF : η ∈ extendScalars hBF :=
    sub_mem (sub_mem hθF (hLF hc)) (hLF y.2)
  set E : IntermediateField (henselization W.valuation (adjoin k (Set.range z))) Ω :=
    IntermediateField.adjoin _ {η} with hE
  have hEF : E ≤ extendScalars hBF := adjoin_simple_le_iff.2 hηF
  -- The field `E = B(η)` is algebraic over `B`.
  have hint : IsIntegral (henselization W.valuation (adjoin k (Set.range z))) η := by
    refine (isAlgebraic_of_aeval_eq_mem (X ^ p - X : k[X]) ?_ b.2 ?_).isIntegral
    · rw [natDegree_X_pow_sub_X hp.two_le]
      exact hp.pos
    · simpa using hηp
  have halg : Algebra.IsAlgebraic (henselization W.valuation (adjoin k (Set.range z))) E := by
    have := adjoin.finiteDimensional hint
    exact Algebra.IsAlgebraic.of_finite _ _
  -- The field `E` is immediate over `B`.
  have himm : IsImmediateIn W.valuation E := by
    refine ⟨fun x hx hx0 => ?_, fun x hx hx1 => ?_⟩
    · obtain ⟨b', hb', h⟩ := value_of_isDefectStep hC hD x (hEF hx) hx0
      exact ⟨⟨b', hb'⟩, h⟩
    · obtain ⟨b', hb', h⟩ := residue_of_isDefectStep hC hD x (hEF hx) hx1
      exact ⟨⟨b', hb'⟩, h⟩
  have hbot := hM E halg himm
  have hηE : η ∈ E := mem_adjoin_simple_self _ η
  rw [hbot, mem_bot] at hηE
  obtain ⟨b', hb'⟩ := hηE
  have hηL : η ∈ L := by
    rw [← hb']
    exact hBL b'.2
  refine hD.not_mem ?_
  have h := add_mem (add_mem hηL y.2) hc
  convert h using 1
  rw [hη]
  ring

/-- **No representative of distance at least `0` off the values.** Let `B = k(z)^h` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, let `L(θ)/L` be a defect step, and let no `y₀ ∈ B` have as its value the greatest lower bound of the values `w(θ₀ - b)`. Assume the conclusion of Case 2 of Theorem 4.4.4 for this instance (`htwo`). Let `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)`, and assume that for each `x > 1` some `a ∈ B` has `w(g_j(θ₀)) w(θ₀ - a)^j < x` for `1 ≤ j ≤ deg g`. Then we have a contradiction. -/
theorem false_of_forall_lt [CharP k p]
    (hM : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (hoff : ∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀))
    (htwo : ∀ ϖ : Ω, ϖ ≠ 0 →
      IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
      ∀ c ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
        aeval θ₀ g = (θ - c) ^ p - (θ - c) →
        (∀ j ∈ Finset.Icc 1 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1) →
        W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation ϖ < 1 →
        (∃ j ∈ Finset.Icc 2 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j = 1) → False)
    {c : Ω} (hc : c ∈ L) {g : (henselization W.valuation (adjoin k (Set.range z)))[X]}
    (hg : aeval θ₀ g = (θ - c) ^ p - (θ - c))
    (hnn : ∀ x : W.ValueGroup, 1 < x →
      ∃ a : henselization W.valuation (adjoin k (Set.range z)),
        ∀ j ∈ Finset.Icc 1 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x) :
    False := by
  have hnear : ∀ j ∈ Finset.Icc 1 g.natDegree, ∀ x, 1 < x →
      ∃ a : henselization W.valuation (adjoin k (Set.range z)),
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x :=
    fun j hj x hx => (hnn x hx).imp fun a ha => ha j hj
  -- A dangerous index gives the greatest lower bound.
  have hglb : ∀ j ∈ Finset.Icc 1 g.natDegree,
      (∀ a : henselization W.valuation (adjoin k (Set.range z)),
        1 ≤ W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j) →
      ∃ ϖ : Ω, ϖ ≠ 0 ∧ ϖ ^ j * aeval θ₀ (hasseDeriv j g) = 1 ∧
        IsGLB (Set.range fun a : henselization W.valuation (adjoin k (Set.range z)) =>
          W.valuation (θ₀ - algebraMap _ Ω a)) (W.valuation ϖ) := by
    intro j hj hge
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.1 hj).1
      omega
    have hgj : aeval θ₀ (hasseDeriv j g) ≠ 0 := by
      intro h0
      have h := hge 0
      rw [h0, map_zero, zero_mul] at h
      exact not_le.2 zero_lt_one h
    obtain ⟨ϖ, hϖ⟩ :=
      IsAlgClosed.exists_pow_nat_eq (aeval θ₀ (hasseDeriv j g))⁻¹ (Nat.pos_of_ne_zero hj0)
    have hϖ1 : ϖ ^ j * aeval θ₀ (hasseDeriv j g) = 1 := by rw [hϖ, inv_mul_cancel₀ hgj]
    have hϖ0 : ϖ ≠ 0 := by
      rintro rfl
      rw [zero_pow hj0, zero_mul] at hϖ1
      exact zero_ne_one hϖ1
    refine ⟨ϖ, hϖ0, hϖ1, isGLB_of_forall_one_le W.valuation hj0 ?_ hge (hnear j hj)⟩
    rw [← map_pow, ← map_mul, hϖ1, map_one]
  -- The index `1` is not dangerous, because `L/B` is immediate.
  have hone : 1 ≤ g.natDegree → ∃ a : henselization W.valuation (adjoin k (Set.range z)),
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ 1 < 1 := by
    intro h1
    by_contra hcon
    push Not at hcon
    obtain ⟨ϖ, hϖ0, hϖ1, hG⟩ := hglb 1 (Finset.mem_Icc.2 ⟨le_rfl, h1⟩) hcon
    rw [pow_one] at hϖ1
    have hϖL : ϖ ∈ L := by
      rw [eq_inv_of_mul_eq_one_left hϖ1]
      exact inv_mem (aeval_mem_of_isCoordinate hC _)
    obtain ⟨b, hb, hwb⟩ := hC.value ϖ hϖL hϖ0
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hwb
      exact hϖ0 hwb
    rw [hwb] at hG
    exact hoff b hb hb0 hG
  by_cases hall : ∀ j ∈ Finset.Icc 1 g.natDegree,
      ∃ a : henselization W.valuation (adjoin k (Set.range z)),
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j < 1
  · -- All weights are smaller than `1` at one point. This contradicts Lemma 4.2.30 (2).
    obtain ⟨a, ha⟩ := exists_forall_lt_one W.valuation g hall
    have h1 := valuation_aeval_sub_lt_one W.valuation g ha
    rw [hg] at h1
    exact not_le.2 h1 (one_le_valuation_sub_of_isAlgebraicallyMaximalIn hM hC hD hc _)
  · -- A dangerous index `j ≥ 2`. This is Case 2.
    push Not at hall
    obtain ⟨j, hj, hge⟩ := hall
    obtain ⟨ϖ, hϖ0, hϖ1, hG⟩ := hglb j hj hge
    have hjD := Finset.mem_Icc.1 hj
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      obtain ⟨a, ha⟩ := hone hjD.2
      exact not_le.2 ha (hge a)
    refine htwo ϖ hϖ0 hG c hc g hg
      (fun i hi => mul_pow_le_one_of_isGLB W.valuation hG (hnear i hi)) ?_
      ⟨j, Finset.mem_Icc.2 ⟨hj2, hjD.2⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hone (by have := hjD.2; omega)
      rw [pow_one] at ha
      exact (mul_le_mul' le_rfl (hG.1 ⟨a, rfl⟩)).trans_lt ha
    · rw [← map_pow, ← map_mul, mul_comm, hϖ1, map_one]

/-- **The conclusion from the dichotomy of Case 1.** Under the hypotheses of `false_of_forall_lt`, a representative with the dominance in point form or with a distance at least `0` gives the conclusion of `Singularity.T1DefectStep.DominanceOffValue` for this instance. -/
theorem exists_dominant_of_caseOne [CharP k p]
    (hM : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (hoff : ∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀))
    (htwo : ∀ ϖ : Ω, ϖ ≠ 0 →
      IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
      ∀ c ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
        aeval θ₀ g = (θ - c) ^ p - (θ - c) →
        (∀ j ∈ Finset.Icc 1 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1) →
        W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation ϖ < 1 →
        (∃ j ∈ Finset.Icc 2 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j = 1) → False)
    (hone : ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
      aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
        ((aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
          ∃ a : henselization W.valuation (adjoin k (Set.range z)),
            ∀ j ∈ Finset.Icc 2 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 g))) ∨
        ∀ x : W.ValueGroup, 1 < x →
          ∃ a : henselization W.valuation (adjoin k (Set.range z)),
            ∀ j ∈ Finset.Icc 1 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) *
                W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x)) :
    ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
      aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
      ∃ a : henselization W.valuation (adjoin k (Set.range z)),
        ∀ j ∈ Finset.Icc 2 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
            W.valuation (aeval θ₀ (hasseDeriv 1 g)) := by
  obtain ⟨c, hc, g, hg, hdom | hnn⟩ := hone
  · exact ⟨c, hc, g, hg, hdom⟩
  · exact (false_of_forall_lt hM hC hD hoff htwo hc hg hnn).elim

/-- **The irrational case.** Let `B = k(z)^h` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Assume that the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. In additive notation, the distance `λ` is not in `QΓ`. Then the dichotomy of Case 1 alone gives the conclusion of `Singularity.T1DefectStep.DominanceOffValue` for this instance. Case 2 does not occur. -/
theorem exists_dominant_of_not_isGLB [CharP k p]
    (hM : IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z)))
      W.valuation)
    (hC : IsCoordinate k W z L θ₀) (hD : IsDefectStep p k W L θ)
    (hirr : ∀ ℓ : W.ValueGroup,
      ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
        W.valuation (θ₀ - algebraMap _ Ω b)) ℓ)
    (hone : ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
      aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
        ((aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
          ∃ a : henselization W.valuation (adjoin k (Set.range z)),
            ∀ j ∈ Finset.Icc 2 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 g))) ∨
        ∀ x : W.ValueGroup, 1 < x →
          ∃ a : henselization W.valuation (adjoin k (Set.range z)),
            ∀ j ∈ Finset.Icc 1 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) *
                W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x)) :
    ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
      aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧ aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
      ∃ a : henselization W.valuation (adjoin k (Set.range z)),
        ∀ j ∈ Finset.Icc 2 g.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
            W.valuation (aeval θ₀ (hasseDeriv 1 g)) :=
  exists_dominant_of_caseOne hM hC hD (fun _ _ _ h => hirr _ h)
    (fun _ _ h => absurd h (hirr _)) hone

end Core

section Hypotheses

/-- **The henselian monomial base is algebraically maximal** (Volume 5, Corollary 4.5.6 of the handbook). In the setting of Target T1, let `z_1, ..., z_r ∈ Ω` be algebraically independent over `k` with values that are linearly independent over `ℤ`. Then `B = k(z)^h` is algebraically maximal in `Ω`. For a prime `p` this is the statement of `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting` of `Singularity/Valuation/T1MonomialAlgMax.lean` (pull request #575), which proves `Singularity.T1Perturbation.MonomialBaseMaximal`. -/
def BaseAlgebraicallyMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    p.Prime → IsT1Setting r k K Ω V W → ∀ z : Fin r → Ω, AlgebraicIndependent k z →
      HasFreeValues W z → IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range z))) W.valuation

/-- **The dichotomy of Case 1** (Volume 9, Theorem 4.4.4, the proof: the reduction, the components (a) and (b), and Case 1 with Theorem 4.4.2). Off the values, there are `c ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` such that the dominant index `J(g)` is `1` in point form, or the distance of `g` is at least `0` in point form.

In the handbook, the representative is `f^0`. If `μ' < 0`, Case 1 gives `J(f^0) = 1`. If `μ' = 0`, the part (a) gives `λ_{f^0(t)} ≥ 0`, and Lemma 4.2.26 gives `β_j + jλ ≥ 0` for each `j ≥ 1`. -/
def CaseOneDichotomy (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (z : Fin r → Ω) (L : IntermediateField k Ω) (θ₀ θ : Ω),
      HasFreeValues W z → IsCoordinate k W z L θ₀ → IsDefectStep p k W L θ →
        (∀ y₀ ∈ henselization W.valuation (adjoin k (Set.range z)), y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : henselization W.valuation (adjoin k (Set.range z)) =>
            W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀)) →
        ∃ c ∈ L, ∃ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
          aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
            ((aeval θ₀ (hasseDeriv 1 g) ≠ 0 ∧
              ∃ a : henselization W.valuation (adjoin k (Set.range z)),
                ∀ j ∈ Finset.Icc 2 g.natDegree,
                  W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - a) ^ (j - 1) <
                    W.valuation (aeval θ₀ (hasseDeriv 1 g))) ∨
            ∀ x : W.ValueGroup, 1 < x →
              ∃ a : henselization W.valuation (adjoin k (Set.range z)),
                ∀ j ∈ Finset.Icc 1 g.natDegree,
                  W.valuation (aeval θ₀ (hasseDeriv j g)) *
                    W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x)

/-- **Case 2 off the values** (Volume 9, Theorem 4.4.4, the proof, Case 2 with Sub-cases 2a and 2b). Off the values, let the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B` be `w(ϖ)` with `ϖ ∈ Ω`. Then no `g ∈ B[X]` with `g(θ₀) = ℘(θ - c)` for some `c ∈ L` has `β_j w(ϖ)^j ≤ 1` for each `j ≥ 1`, `β_1 w(ϖ) < 1`, and `β_j w(ϖ)^j = 1` for some `j ≥ 2`.

In the handbook, this `g` is a representative `f_1` with `λ_{f_1(t)} = 0` and `J(f_1) ≥ 2`. Sub-case 2a lowers `J` with `℘(b X^{J/p})` if `β_J ∈ pΓ`. Sub-case 2b gives a contradiction with the defect if `β_J ∉ pΓ`, by Lemma 4.4.3 and Corollary 4.2.37. At the end `J = 1`, and then `λ = -β_1 ∈ Γ`, which is false off the values. -/
def CaseTwoOffValue (p r : ℕ) : Prop :=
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
          ∀ c ∈ L, ∀ g : (henselization W.valuation (adjoin k (Set.range z)))[X],
            aeval θ₀ g = (θ - c) ^ p - (θ - c) →
            (∀ j ∈ Finset.Icc 1 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j ≤ 1) →
            W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation ϖ < 1 →
            (∃ j ∈ Finset.Icc 2 g.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation ϖ ^ j = 1) → False

end Hypotheses

section Reduction

variable {p r : ℕ}

/-- **The dominant index theorem off the values from its two cases.** `BaseAlgebraicallyMaximal p r`, `CaseOneDichotomy p r` and `CaseTwoOffValue p r` imply `Singularity.T1DefectStep.DominanceOffValue p r`. -/
theorem dominanceOffValue_of_cases (hM : BaseAlgebraicallyMaximal.{u} p r)
    (h₁ : CaseOneDichotomy.{u} p r) (h₂ : CaseTwoOffValue.{u} p r) :
    DominanceOffValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hoff
  exact exists_dominant_of_caseOne
    (hM k K Ω V W (prime_of_isDefectStep hD) hS z
      (AlgebraicIndependent.option_iff.1 hC.algebraicIndependent).1 hz) hC hD
    hoff (h₂ k K Ω V W hS z L θ₀ θ hz hC hD hoff) (h₁ k K Ω V W hS z L θ₀ θ hz hC hD hoff)

end Reduction

end Singularity.T1DominanceOffValue
