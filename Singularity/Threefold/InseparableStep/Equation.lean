/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DegreePSteps
import Singularity.Valuation.UniformizationCorollaries
import Singularity.Valuation.Temkin.PthRootRamified

/-!
# The equation `z ^ p + g` of a purely inseparable step

In Step 3 of the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook, [CP19, Proposition 4.10]), a purely inseparable extension `L/K` of degree `p` of function fields of characteristic `p` is written as `K(θ)` with `θ ^ p = x` and `x` in a regular local ring `S` with fraction field `K`. The equation of the step is then `z ^ p - x`, that is `z ^ p + g` with `g = -x ∈ S`. This is case 1 of Theorem 1.2.6 of Volume 6. This file proves the algebra of this passage.

## Main results

* `Singularity.exists_adjoin_eq_top_of_finrank_eq_prime`: a purely inseparable extension `L/K` of degree `p` is `K(θ)` with `θ ∉ K`, `θ ^ p = a ∈ K` and minimal polynomial `X ^ p - a`, and `θ` can be chosen in the unique extension `W` of a given valuation subring `V` of `K`.
* `Singularity.adjoin_simple_algebraMap_mul_eq` and `Singularity.exists_mul_pow_eq_algebraMap`: if `S` is a domain with fraction field `K` and `c ^ p = a ∈ K`, then there is `s ∈ S`, `s ≠ 0`, with `(s c) ^ p ∈ S` and `K(s c) = K(c)`. If `a = x / y`, take `s = y`; then `(y c) ^ p = y ^ (p - 1) x`. This clears the denominators of the equation.
* `Singularity.exists_X_pow_sub_C_model`: the two results together. If `S` lies in `V`, then `L = K(θ)` with `θ ∈ W`, `θ ^ p = b ∈ S` and minimal polynomial `X ^ p - b` over `K`.
* `Singularity.exists_algebraMap_eq_of_isIntegral_of_pow_eq`: if `S` is integrally closed, `c` is integral over `S` and `c ^ p = a ∈ K`, then `a ∈ S`. So a generator that is integral over `S` gives an equation over `S` with no change of the generator.
* `Singularity.eq_X_pow_sub_C_of_monic` and `Singularity.eq_X_pow_add_C_of_aeval_eq_zero`: each monic equation of degree `p` of `c` is `X ^ p - a`. Over a subring `S` of `K` it is `z ^ p + g` with `g ∈ S` and `g = -a`. So the coefficients `f_1, ..., f_{p-1}` of Theorem 1.2.6 are zero for each monic equation of degree `p` of a generator.
* `Singularity.exists_pow_eq_sum_pow_mul_of_mem_adjoin` and `Singularity.eq_sum_pow_mul_of_pow_eq`: if `θ ^ p = f`, each `y ∈ K(θ)` has `y ^ p = ∑_{i < p} a_i ^ p f ^ i` with `a_i ∈ K`. So the constant term of the equation of another generator lies in `K ^ p [f]`.

## What is not proved

The reduction itself (Volume 6, Proposition 2.2.1) is not proved. These parts are missing.

* Theorem 1.2.6 of Volume 6 [CP19, Theorem 1.5], local uniformization for the equations of degree `p`. It is the hypothesis of the reduction.
* The choice of a regular local ring `S` of dimension 3 in `V`, and the passage to its completion `k[[x, y, w]]`. This file takes `S` as a hypothesis and does not bound orders. The bound on the order of `g` after one blowup at the origin of a chart is in `Singularity/Threefold/InseparableStep/Chart.lean`. The bound at the other points of the exceptional divisor is not proved for power series. The cleaning of `g` by `z ↦ z + φ` with `φ` a power series is in `Singularity/Threefold/InseparableStep/Clean.lean`.
* The patching of Zariski, Steps 1 and 2 of the reduction (the tame part and the Artin-Schreier steps), and a model of `K(θ)` that contains a given finite subset of `W`.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
-/

open Polynomial IntermediateField Module Finset

namespace Singularity

section Generator

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **A purely inseparable step of degree `p` (Volume 6, Proposition 2.2.1, Step 3).** Let `L/K` be a purely inseparable extension of degree `p` in characteristic `p`, and let `V` be a valuation subring of `K`. Then there are the unique extension `W` of `V` to `L` and `θ ∈ W` with `θ ∉ K`, `θ ^ p = a ∈ K`, `L = K(θ)` and minimal polynomial `X ^ p - a`. -/
theorem exists_adjoin_eq_top_of_finrank_eq_prime [FiniteDimensional K L]
    [IsPurelyInseparable K L] (V : ValuationSubring K) (hL : finrank K L = p) :
    ∃ (W : ValuationSubring L) (θ : L) (a : K), W.comap (algebraMap K L) = V ∧ θ ∈ W ∧
      θ ^ p = algebraMap K L a ∧ θ ∉ Set.range (algebraMap K L) ∧ K⟮θ⟯ = ⊤ ∧
      minpoly K θ = X ^ p - C a := by
  obtain ⟨W, hW, -, r, E, θ, hE0, hEr, hfin, hstep⟩ :=
    exists_purelyInseparable_tower (L := L) p V
  have hr : r = 1 := by
    have h1 : p ^ r = p ^ 1 := by rw [← hfin, hL, pow_one]
    exact Nat.pow_right_injective hp.out.two_le h1
  subst hr
  obtain ⟨hE1, hθE, hθp, -, hθW⟩ := hstep 0 Nat.one_pos
  rw [hE0, Nat.zero_add, hEr, bot_sup_eq] at hE1
  rw [hE0, IntermediateField.mem_bot] at hθE
  rw [hE0] at hθp
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hθp
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact ⟨W, θ 0, a, hW, hθW, ha.symm, hθE, hE1.symm, minpoly_eq_X_pow_sub_C hp.out ha.symm hθE⟩

end Generator

section Denominator

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Multiplication of the generator by a nonzero element `t` of `K` does not change the field: `K(t c) = K(c)`. -/
theorem adjoin_simple_algebraMap_mul_eq {t : K} (ht : t ≠ 0) (c : L) :
    K⟮algebraMap K L t * c⟯ = K⟮c⟯ := by
  refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
    (mul_mem (IntermediateField.algebraMap_mem _ t) (IntermediateField.mem_adjoin_simple_self K c)))
    (IntermediateField.adjoin_simple_le_iff.mpr ?_)
  have h := mul_mem ((K⟮algebraMap K L t * c⟯).algebraMap_mem t⁻¹)
    (IntermediateField.mem_adjoin_simple_self K (algebraMap K L t * c))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul] at h

/-- **Clearing the denominators of a purely inseparable equation.** Let `S` be a domain with fraction field `K`, and let `c ^ p = a ∈ K`. Write `a = x / y` with `x, y ∈ S`. Then `(y c) ^ p = y ^ (p - 1) x ∈ S` and `K(y c) = K(c)`. So the step is given by an equation `z ^ p - b` with `b ∈ S`. -/
theorem exists_mul_pow_eq_algebraMap {p : ℕ} {S : Type*} [CommRing S] [IsDomain S] [Algebra S K]
    [IsFractionRing S K] (hp : p ≠ 0) {c : L} {a : K} (hc : c ^ p = algebraMap K L a) :
    ∃ s b : S, algebraMap S K s ≠ 0 ∧
      (algebraMap K L (algebraMap S K s) * c) ^ p = algebraMap K L (algebraMap S K b) ∧
      K⟮algebraMap K L (algebraMap S K s) * c⟯ = K⟮c⟯ := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective S a
  have hyK : algebraMap S K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  have hxa : algebraMap S K x = a * algebraMap S K y := (div_eq_iff hyK).mp hxy
  have key : algebraMap S K (y ^ (p - 1) * x) = algebraMap S K y ^ p * a := by
    rw [map_mul, map_pow, hxa, ← pow_sub_one_mul hp (algebraMap S K y)]
    ring
  refine ⟨y, y ^ (p - 1) * x, hyK, ?_, adjoin_simple_algebraMap_mul_eq hyK c⟩
  rw [key, map_mul, map_pow, mul_pow, hc]

/-- **An integral generator gives an equation over `S`.** Let `S` be an integrally closed domain with fraction field `K`, and let `c` be integral over `S` with `c ^ p = a ∈ K`. Then `a ∈ S`. -/
theorem exists_algebraMap_eq_of_isIntegral_of_pow_eq {p : ℕ} {S : Type*} [CommRing S]
    [IsDomain S] [IsIntegrallyClosed S] [Algebra S K] [IsFractionRing S K] [Algebra S L]
    [IsScalarTower S K L] {c : L} {a : K} (hint : IsIntegral S c)
    (hc : c ^ p = algebraMap K L a) : ∃ b : S, algebraMap S K b = a := by
  have ha : IsIntegral S (IsScalarTower.toAlgHom S K L a) := by
    rw [IsScalarTower.toAlgHom_apply, ← hc]
    exact hint.pow p
  exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff (IsScalarTower.toAlgHom S K L)
    (fun x y hxy => (algebraMap K L).injective hxy)).mp ha)

end Denominator

section Model

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- **The equation of Step 3 over a ring `S` (Volume 6, Proposition 2.2.1).** Let `L/K` be a purely inseparable extension of degree `p` in characteristic `p`, let `V` be a valuation subring of `K`, and let `S ⊆ V` be a domain with fraction field `K`. Then `L = K(θ)` with `θ` in the unique extension `W` of `V`, `θ ∉ K`, `θ ^ p = b ∈ S` and minimal polynomial `X ^ p - b` over `K`. So the step is given by `z ^ p + g` with `g = -b ∈ S`. -/
theorem exists_X_pow_sub_C_model [FiniteDimensional K L] [IsPurelyInseparable K L] {S : Type*}
    [CommRing S] [IsDomain S] [Algebra S K] [IsFractionRing S K] (V : ValuationSubring K)
    (hSV : ∀ s : S, algebraMap S K s ∈ V) (hL : finrank K L = p) :
    ∃ (W : ValuationSubring L) (θ : L) (b : S), W.comap (algebraMap K L) = V ∧ θ ∈ W ∧
      θ ^ p = algebraMap K L (algebraMap S K b) ∧ θ ∉ Set.range (algebraMap K L) ∧ K⟮θ⟯ = ⊤ ∧
      minpoly K θ = X ^ p - C (algebraMap S K b) := by
  obtain ⟨W, θ, a, hW, hθW, hθ, hθK, htop, -⟩ := exists_adjoin_eq_top_of_finrank_eq_prime p V hL
  obtain ⟨s, b, hs, hb, hadj⟩ := exists_mul_pow_eq_algebraMap (S := S) hp.out.ne_zero hθ
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hθ'K : algebraMap K L (algebraMap S K s) * θ ∉ Set.range (algebraMap K L) := by
    rintro ⟨u, hu⟩
    apply hθK
    refine ⟨(algebraMap S K s)⁻¹ * u, ?_⟩
    rw [map_mul, hu, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
  have hsW : algebraMap K L (algebraMap S K s) ∈ W := by
    refine ValuationSubring.mem_comap.mp ?_
    rw [hW]
    exact hSV s
  refine ⟨W, algebraMap K L (algebraMap S K s) * θ, b, hW, mul_mem hsW hθW, hb, hθ'K, ?_,
    minpoly_eq_X_pow_sub_C hp.out hb hθ'K⟩
  rw [hadj, htop]

end Model

section Monic

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}

/-- **Each monic equation of degree `p` is `X ^ p - a`.** Let `c ∉ K` with `c ^ p = a ∈ K` in characteristic `p`. If `h` is monic of degree `p` over `K` and `h(c) = 0`, then `h = X ^ p - a`. So the terms `f_1, ..., f_{p-1}` of Volume 6, Theorem 1.2.6, are zero. -/
theorem eq_X_pow_sub_C_of_monic (hp : p.Prime) [CharP L p] {c : L} {a : K}
    (hc : c ^ p = algebraMap K L a) (hcK : c ∉ Set.range (algebraMap K L)) {h : K[X]}
    (hm : h.Monic) (hdeg : h.natDegree = p) (hroot : aeval c h = 0) : h = X ^ p - C a := by
  rw [← minpoly_eq_X_pow_sub_C hp hc hcK]
  refine minpoly.unique K c hm hroot fun q hq hqroot => ?_
  have hmin := minpoly.min K c hq hqroot
  rw [minpoly_eq_X_pow_sub_C hp hc hcK, degree_X_pow_sub_C hp.pos] at hmin
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact hmin

/-- **The equation `z ^ p + g` over a subring.** Let `S → K` be injective, and let `c ∉ K` with `c ^ p = a ∈ K` in characteristic `p`. If `h ∈ S[X]` is monic of degree `p` and `h(c) = 0`, then `h = X ^ p + g` with `g = h(0) ∈ S` and `g = -a` in `K`. -/
theorem eq_X_pow_add_C_of_aeval_eq_zero {S : Type*} [CommRing S] [Algebra S K] [Algebra S L]
    [IsScalarTower S K L] (hinj : Function.Injective (algebraMap S K)) (hp : p.Prime) [CharP L p]
    {c : L} {a : K} (hc : c ^ p = algebraMap K L a) (hcK : c ∉ Set.range (algebraMap K L))
    {h : S[X]} (hm : h.Monic) (hdeg : h.natDegree = p) (hroot : aeval c h = 0) :
    h = X ^ p + C (h.coeff 0) ∧ algebraMap S K (h.coeff 0) = -a := by
  have key : h.map (algebraMap S K) = X ^ p - C a :=
    eq_X_pow_sub_C_of_monic hp hc hcK (hm.map _) (by rw [hm.natDegree_map, hdeg])
      (by rw [aeval_map_algebraMap, hroot])
  have h0 : algebraMap S K (h.coeff 0) = -a := by
    have h1 : (h.map (algebraMap S K)).coeff 0 = (X ^ p - C a : K[X]).coeff 0 := by rw [key]
    rw [coeff_map, coeff_sub, coeff_X_pow, if_neg hp.ne_zero.symm, coeff_C_zero, zero_sub] at h1
    exact h1
  refine ⟨Polynomial.map_injective (algebraMap S K) hinj ?_, h0⟩
  rw [key, Polynomial.map_add, Polynomial.map_pow, map_X, map_C, h0, C_neg, sub_eq_add_neg]

end Monic

section OtherGenerator

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- If `θ ^ p = f ∈ K`, each `y ∈ K[θ]` has `y ^ p = ∑_{i < p} a_i ^ p f ^ i` with `a_i ∈ K`. -/
theorem exists_pow_eq_sum_pow_mul_of_mem_adjoin {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f)
    {y : L} (hy : y ∈ Algebra.adjoin K {θ}) :
    ∃ a : ℕ → K, y ^ p = algebraMap K L (∑ i ∈ range p, a i ^ p * f ^ i) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a, rfl⟩ := exists_sum_sub_algebraMap_pow_eq_of_mem_adjoin hθ 0 hy
  refine ⟨a, ?_⟩
  rw [sum_pow_char, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zero, sub_zero, mul_pow, ← pow_mul, mul_comm i p, pow_mul, hθ, map_mul, map_pow, map_pow]

/-- **The constant term for another generator.** Let `θ ^ p = f ∈ K`, and let `y ∈ K(θ)` with `y ^ p = g ∈ K`. Then `g = ∑_{i < p} a_i ^ p f ^ i` with `a_i ∈ K`, so `g ∈ K ^ p [f]`. -/
theorem eq_sum_pow_mul_of_pow_eq {f : K} {θ : L} (hθ : θ ^ p = algebraMap K L f) {y : L}
    (hy : y ∈ K⟮θ⟯) {g : K} (hg : y ^ p = algebraMap K L g) :
    ∃ a : ℕ → K, g = ∑ i ∈ range p, a i ^ p * f ^ i := by
  have hint : IsIntegral K θ :=
    ⟨X ^ p - C f, monic_X_pow_sub_C f (Fact.out : p.Prime).ne_zero, by simp [hθ]⟩
  have hy' : y ∈ Algebra.adjoin K {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hy
  obtain ⟨a, ha⟩ := exists_pow_eq_sum_pow_mul_of_mem_adjoin hθ hy'
  exact ⟨a, (algebraMap K L).injective (hg.symm.trans ha)⟩

end OtherGenerator

end Singularity
