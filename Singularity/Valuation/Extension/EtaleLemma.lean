/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Normal.Closure
import Singularity.Valuation.Extension.EtaleGeneratorExistence
import Singularity.Valuation.Extension.EtaleGeneratorInertia
import Singularity.Valuation.Extension.HenselizationImmediate
import Singularity.Valuation.T1EtaleLift

/-!
# The étale lemma from the henselization

Volume 5, Lemma 1.3.3 of the handbook ([CP19, Lemma 4.3]) gives an étale generator of a finite extension `K/F` of valued fields when `e = 1`, `d = 1` and the residue extension is separable. The library has the lemma in its Galois form (`Singularity.exists_etaleGenerator_of_le_inertiaField`): `K` is a subfield of the inertia field of an extension `W` of the valuation to a finite Galois extension `L` of `F`. This file proves the passage from the hypotheses of the handbook to the Galois form, with the henselization `H = Singularity.henselizationOver W` of `Singularity.HenselizationImmediate`.

Let `Ω` be a separably closed field that contains `F`, let `W` be a valuation subring of `Ω`, and let `K ⊆ Ω` be a finite extension of `F`. Let `κ_F` and `κ_K` be the residue fields of `W ∩ F` and `W ∩ K`, and let `f = [κ_K : κ_F]`. The hypothesis of the file is that `κ_K/κ_F` is separable and that `[H(K) : H] ≤ f`. The handbook defines the defect by `[K^h : F^h] = e f d`, and the henselization `K^h` of `K` is the compositum `H(K)`. So `e = d = 1` means `[H(K) : H] = f`. The file does not prove the equality `K^h = H(K)`, and it does not use it: it uses only the inequality `[H(K) : H] ≤ f`.

## The proof

1. Let `t` be a primitive element of `κ_K/κ_F`, with minimal polynomial `μ` of degree `f`. Choose `θ ∈ K ∩ W` with residue `t`, and a monic lift `g ∈ F[X]` of `μ` with coefficients in `W`. Then `w(g(θ)) < 1` and `w(g'(θ)) = 1`, because `μ` is separable. A polynomial `p ∈ F[X]` of degree `< f` with coefficients in `W`, one of them a unit, has `w(p(θ)) = 1` (`Singularity.exists_valuation_aeval_eq_of_natDegree_lt`).
2. The henselization `H` has the residue field of `F`: each element of `H ∩ W` is congruent to an element of `F ∩ W`. So the statement of step 1 holds for polynomials over `H` (`Singularity.valuation_aeval_eq_one_of_forall_approx`). In particular a nonzero polynomial over `H` of degree `< f` does not vanish at `θ`.
3. Let `P` be the minimal polynomial of `θ` over `H`. Then `deg P ≥ f` by step 2 and `deg P ≤ [H(K) : H] ≤ f`. So `deg P = f` and `H(θ) = H(K)`. The polynomial `P - g` has degree `< f` and `w((P - g)(θ)) < 1`, so its coefficients are in the maximal ideal of `W` by step 2. Thus `P` has coefficients in `W` and `w(P'(θ)) = 1`. In particular `θ` is separable over `H`, and `K/F` is separable.
4. Let `L ⊆ Ω` be a finite Galois extension of `F` that contains `K`, and let `σ` be in the inertia group of `W ∩ L`. Then `σ` is the restriction of an element `τ` of the decomposition group of `W` in the separable closure of `F`, so `τ` fixes `H` (`Singularity.exists_mem_decompositionSubgroup_algebraMap_eq`). So `τ θ` is a root of `P` with `w(τ θ - θ) < 1`. If `τ θ ≠ θ`, then `P'(θ)` is the product of the `θ - a` over the other roots `a` of `P`, and it is in the maximal ideal. This contradicts step 3. So `τ` fixes `H(θ) ⊇ K`, and `σ` fixes `K`. Thus `K` is in the inertia field of `W ∩ L`.
5. The normal closure of `K/F` in `Ω` is a finite Galois extension of `F`. So the Galois form of the lemma applies.

## Main results

* `Singularity.valuation_aeval_eq_one_of_forall_approx` and `Singularity.exists_valuation_aeval_eq_of_forall_approx`: step 2 for an intermediate field with the residue field of `F`.
* `Singularity.minpoly_natDegree_eq_and_valuation_derivative_eq_one`: step 3 for such a field.
* `Singularity.exists_residue_generator`: step 1.
* `Singularity.exists_generator_of_finrank_adjoin_henselizationOver_le`: the element `θ` of step 3 for the henselization.
* `Singularity.isSeparable_of_finrank_adjoin_henselizationOver_le`: `K/F` is separable.
* `Singularity.restrict_le_inertiaField_of_finrank_adjoin_henselizationOver_le`: `K` is in the inertia field of `W ∩ L` for each finite Galois extension `L ⊇ K` in `Ω` (step 4).
* `Singularity.isGalois_normalClosure_of_isSepClosed`: step 5.
* `Singularity.exists_etaleGenerator_of_finrank_adjoin_henselizationOver_le`: the étale generator of `K/F` (Volume 5, Lemma 1.3.3, second part).
* `Singularity.hasLocalUniformization_of_finrank_adjoin_henselizationOver_le`: local uniformization goes up from `W ∩ F` to `W ∩ K`.

## What is not proved

* The file does not prove that the henselization of `K` is the compositum `H(K)`, and it does not define the defect `d`. The hypothesis `[H(K) : H] ≤ f` is the form of `e = d = 1` that the proof uses. With `K^h = H(K)` and the definition `[K^h : F^h] = e f d`, the hypothesis is equivalent to `e = d = 1`.
* The degree formula `[L : F^Z] = e f d` (step B4 of the milestone) is not proved. The proof does not need it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), Lemma 4.3.
* [EP05] A. J. Engler and A. Prestel, *Valued Fields*, Springer (2005), Sections 5.2 and 5.3.
* [ZS2] O. Zariski and P. Samuel, *Commutative Algebra*, Volume II, Chapter VI, Section 12.
-/

open IntermediateField IsLocalRing Polynomial

namespace Singularity

section Approximation

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (W : ValuationSubring Ω)

/-- A polynomial with coefficients in the maximal ideal of `W` takes values in the maximal ideal on `W`. -/
theorem valuation_aeval_lt_one_of_forall_coeff {E : IntermediateField F Ω} {p : E[X]}
    (hp : ∀ j, W.valuation (algebraMap E Ω (p.coeff j)) < 1) {x : Ω} (hx : x ∈ W) :
    W.valuation (aeval x p) < 1 := by
  have hx1 : W.valuation x ≤ 1 := (W.valuation_le_one_iff x).2 hx
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  calc _ ≤ W.valuation (algebraMap E Ω (p.coeff j)) * 1 :=
        mul_le_mul' le_rfl (pow_le_one₀ zero_le hx1)
    _ < 1 := by
        rw [mul_one]
        exact hp j

variable {E : IntermediateField F Ω}
  (hE : ∀ x : E, algebraMap E Ω x ∈ W →
    ∃ c : F, algebraMap F Ω c ∈ W ∧ W.valuation (algebraMap E Ω x - algebraMap F Ω c) < 1)
  {θ : Ω} (hθW : θ ∈ W) {n : ℕ}
  (hθ : ∀ p : F[X], (∀ j, algebraMap F Ω (p.coeff j) ∈ W) →
    (∃ i, W.valuation (algebraMap F Ω (p.coeff i)) = 1) → p.natDegree < n →
      W.valuation (aeval θ p) = 1)

include hE hθW hθ

/-- **Polynomials over a field with the residue field of `F`.** Let `E` be an intermediate field of `Ω/F` such that each element of `E ∩ W` is congruent modulo the maximal ideal of `W` to an element of `F ∩ W`. Let `θ ∈ W`, and assume that each `p ∈ F[X]` of degree `< n` with coefficients in `W`, one of them a unit, has `w(p(θ)) = 1`. Then each `q ∈ E[X]` of degree `< n` with coefficients in `W`, one of them a unit, has `w(q(θ)) = 1`. -/
theorem valuation_aeval_eq_one_of_forall_approx {q : E[X]}
    (hq : ∀ j, algebraMap E Ω (q.coeff j) ∈ W)
    (hqi : ∃ i, W.valuation (algebraMap E Ω (q.coeff i)) = 1) (hqn : q.natDegree < n) :
    W.valuation (aeval θ q) = 1 := by
  classical
  choose a haW ha using fun j => hE (q.coeff j) (hq j)
  obtain ⟨i, hi⟩ := hqi
  set N := q.natDegree + 1 with hN
  set r : F[X] := ∑ j ∈ Finset.range N, C (a j) * X ^ j with hr
  have hrc : ∀ j, r.coeff j = if j < N then a j else 0 := by
    intro j
    simp only [hr, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have hθ1 : W.valuation θ ≤ 1 := (W.valuation_le_one_iff θ).2 hθW
  have hdiff : W.valuation (aeval θ q - aeval θ r) < 1 := by
    have hrθ : aeval θ r = ∑ j ∈ Finset.range N, algebraMap F Ω (a j) * θ ^ j := by
      simp only [hr, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rw [hrθ, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [Algebra.smul_def, ← sub_mul, map_mul, map_pow]
    calc _ ≤ W.valuation (algebraMap E Ω (q.coeff j) - algebraMap F Ω (a j)) * 1 :=
          mul_le_mul' le_rfl (pow_le_one₀ zero_le hθ1)
      _ < 1 := by
          rw [mul_one]
          exact ha j
  have hiN : i < N := by
    have hqi0 : q.coeff i ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at hi
      exact zero_ne_one hi
    exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero hqi0)
  have hai : W.valuation (algebraMap F Ω (a i)) = 1 := by
    have h1 : algebraMap F Ω (a i) = algebraMap E Ω (q.coeff i) -
        (algebraMap E Ω (q.coeff i) - algebraMap F Ω (a i)) := by ring
    rw [h1, Valuation.map_sub_eq_of_lt_left, hi]
    rw [hi]
    exact ha i
  have hr1 : W.valuation (aeval θ r) = 1 := by
    refine hθ r (fun j => ?_) ⟨i, ?_⟩ ?_
    · rw [hrc]
      split_ifs
      · exact haW j
      · rw [map_zero]
        exact zero_mem W
    · rw [hrc]
      split_ifs
      exact hai
    · refine lt_of_le_of_lt ?_ hqn
      rw [hr]
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have h2 : aeval θ q = aeval θ r + (aeval θ q - aeval θ r) := by ring
  rw [h2, Valuation.map_add_eq_of_lt_left, hr1]
  rw [hr1]
  exact hdiff

/-- **The value of a polynomial at `θ`.** Under the hypotheses of `Singularity.valuation_aeval_eq_one_of_forall_approx`, let `q ∈ E[X]` be nonzero of degree `< n`. Then `w(q(θ))` is the largest value of a coefficient of `q`. -/
theorem exists_valuation_aeval_eq_of_forall_approx {q : E[X]} (hq0 : q ≠ 0)
    (hqn : q.natDegree < n) :
    ∃ i, q.coeff i ≠ 0 ∧
      (∀ j, W.valuation (algebraMap E Ω (q.coeff j)) ≤ W.valuation (algebraMap E Ω (q.coeff i))) ∧
      W.valuation (aeval θ q) = W.valuation (algebraMap E Ω (q.coeff i)) := by
  classical
  have hne : q.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hq0)
  obtain ⟨i, hi, hmax⟩ :=
    q.support.exists_max_image (fun j => W.valuation (algebraMap E Ω (q.coeff j))) hne
  have hc : q.coeff i ≠ 0 := mem_support_iff.mp hi
  have hmax' : ∀ j, W.valuation (algebraMap E Ω (q.coeff j)) ≤
      W.valuation (algebraMap E Ω (q.coeff i)) := by
    intro j
    by_cases hj : j ∈ q.support
    · exact hmax j hj
    · rw [notMem_support_iff.mp hj, map_zero, map_zero]
      exact zero_le
  have hvc : W.valuation (algebraMap E Ω (q.coeff i)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero]
    exact hc
  have hq'c : ∀ j, (C (q.coeff i)⁻¹ * q).coeff j = (q.coeff i)⁻¹ * q.coeff j :=
    fun j => coeff_C_mul _
  have h1 : W.valuation (aeval θ (C (q.coeff i)⁻¹ * q)) = 1 := by
    refine valuation_aeval_eq_one_of_forall_approx W hE hθW hθ (fun j => ?_) ⟨i, ?_⟩ ?_
    · rw [hq'c, ← W.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀,
        inv_mul_le_one₀ (zero_lt_iff.mpr hvc)]
      exact hmax' j
    · rw [hq'c, inv_mul_cancel₀ hc, map_one, map_one]
    · rwa [natDegree_C_mul (inv_ne_zero hc)]
  refine ⟨i, hc, hmax', ?_⟩
  have h2 : aeval θ q = algebraMap E Ω (q.coeff i) * aeval θ (C (q.coeff i)⁻¹ * q) := by
    rw [map_mul, aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  rw [h2, map_mul, h1, mul_one]

/-- **The minimal polynomial over a field with the residue field of `F`.** Under the hypotheses of `Singularity.valuation_aeval_eq_one_of_forall_approx`, let `g ∈ F[X]` be monic of degree `n` with coefficients in `W`, such that `w(g(θ)) < 1` and `w(g'(θ)) = 1`. Let `θ` be integral over `E` of degree at most `n`. Then the minimal polynomial `P` of `θ` over `E` has degree `n` and coefficients in `W`, and `w(P'(θ)) = 1`. -/
theorem minpoly_natDegree_eq_and_valuation_derivative_eq_one {g : F[X]} (hgm : g.Monic)
    (hgn : g.natDegree = n) (hgc : ∀ j, algebraMap F Ω (g.coeff j) ∈ W)
    (hg : W.valuation (aeval θ g) < 1) (hg' : W.valuation (aeval θ (derivative g)) = 1)
    (hint : IsIntegral E θ) (hdeg : (minpoly E θ).natDegree ≤ n) :
    (minpoly E θ).natDegree = n ∧ (∀ j, algebraMap E Ω ((minpoly E θ).coeff j) ∈ W) ∧
      W.valuation (aeval θ (derivative (minpoly E θ))) = 1 := by
  have hPm : (minpoly E θ).Monic := minpoly.monic hint
  have hgEm : (g.map (algebraMap F E)).Monic := hgm.map _
  have hgEn : (g.map (algebraMap F E)).natDegree = n := by rw [hgm.natDegree_map, hgn]
  have hgEθ : aeval θ (g.map (algebraMap F E)) = aeval θ g := aeval_map_algebraMap E θ g
  have hgEc : ∀ j, algebraMap E Ω ((g.map (algebraMap F E)).coeff j) =
      algebraMap F Ω (g.coeff j) := by
    intro j
    rw [coeff_map, ← IsScalarTower.algebraMap_apply]
  have hPn : (minpoly E θ).natDegree = n := by
    refine le_antisymm hdeg (not_lt.1 fun hlt => ?_)
    obtain ⟨i, hi, -, he⟩ :=
      exists_valuation_aeval_eq_of_forall_approx W hE hθW hθ hPm.ne_zero hlt
    rw [minpoly.aeval, map_zero, eq_comm, Valuation.zero_iff, map_eq_zero] at he
    exact hi he
  set q := minpoly E θ - g.map (algebraMap F E) with hq_def
  have hqθ : W.valuation (aeval θ q) < 1 := by
    rw [hq_def, map_sub, minpoly.aeval, zero_sub, Valuation.map_neg, hgEθ]
    exact hg
  have hq : ∀ j, W.valuation (algebraMap E Ω (q.coeff j)) < 1 := by
    by_cases hq0 : q = 0
    · intro j
      rw [hq0, coeff_zero, map_zero, map_zero]
      exact zero_lt_one
    have hqn : q.natDegree < n := by
      have hlt := degree_sub_lt_left (p := minpoly E θ) (q := g.map (algebraMap F E))
        (by rw [degree_eq_natDegree hPm.ne_zero, degree_eq_natDegree hgEm.ne_zero, hPn, hgEn])
        hPm.ne_zero (by rw [hPm.leadingCoeff, hgEm.leadingCoeff])
      rw [← hq_def, degree_eq_natDegree hPm.ne_zero, hPn] at hlt
      exact (natDegree_lt_iff_degree_lt hq0).2 hlt
    obtain ⟨i, -, hmax, he⟩ := exists_valuation_aeval_eq_of_forall_approx W hE hθW hθ hq0 hqn
    intro j
    exact (hmax j).trans_lt (he ▸ hqθ)
  have hPq : minpoly E θ = q + g.map (algebraMap F E) := by
    rw [hq_def, sub_add_cancel]
  refine ⟨hPn, fun j => ?_, ?_⟩
  · rw [hPq, coeff_add, map_add, hgEc]
    exact add_mem ((W.valuation_le_one_iff _).1 (hq j).le) (hgc j)
  · have hgd : aeval θ (derivative (g.map (algebraMap F E))) = aeval θ (derivative g) := by
      rw [derivative_map, aeval_map_algebraMap]
    have hqd : W.valuation (aeval θ (derivative q)) < 1 := by
      refine valuation_aeval_lt_one_of_forall_coeff W (fun j => ?_) hθW
      rw [coeff_derivative, map_mul]
      have hjW : algebraMap E Ω ((j : E) + 1) ∈ W := by
        rw [map_add, map_one, map_natCast]
        exact add_mem (natCast_mem W j) (one_mem W)
      calc _ ≤ W.valuation (algebraMap E Ω (q.coeff (j + 1))) * 1 :=
            mul_le_mul' le_rfl ((W.valuation_le_one_iff _).2 hjW)
        _ < 1 := by
            rw [mul_one]
            exact hq (j + 1)
    rw [hPq, derivative_add, map_add, hgd, add_comm, Valuation.map_add_eq_of_lt_left, hg']
    rw [hg']
    exact hqd

end Approximation

section Residue

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (W : ValuationSubring Ω)

/-- **A lift of a primitive element of the residue extension** (step 1). Let `K ⊆ Ω` be a finite extension of `F` such that the residue extension `κ_K/κ_F` of `W ∩ K` over `W ∩ F` is separable. Then there are `θ ∈ K ∩ W` and a monic `g ∈ F[X]` of degree `f = [κ_K : κ_F]` with coefficients in `W`, such that `w(g(θ)) < 1`, `w(g'(θ)) = 1`, and `w(p(θ)) = 1` for each `p ∈ F[X]` of degree `< f` with coefficients in `W`, one of them a unit. -/
theorem exists_residue_generator (K : IntermediateField F Ω) [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)] :
    ∃ θ ∈ K, θ ∈ W ∧ ∃ g : F[X], g.Monic ∧
      g.natDegree = Module.finrank
        (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring) ∧
      (∀ j, algebraMap F Ω (g.coeff j) ∈ W) ∧ W.valuation (aeval θ g) < 1 ∧
      W.valuation (aeval θ (derivative g)) = 1 ∧
      ∀ p : F[X], (∀ j, algebraMap F Ω (p.coeff j) ∈ W) →
        (∃ i, W.valuation (algebraMap F Ω (p.coeff i)) = 1) → p.natDegree < g.natDegree →
          W.valuation (aeval θ p) = 1 := by
  classical
  set vF := W.valuation.comap (algebraMap F Ω) with hvF
  set vK := W.valuation.comap (algebraMap K Ω) with hvK
  have : FiniteDimensional (ResidueField vF.valuationSubring) (ResidueField vK.valuationSubring) :=
    (finiteDimensional_residueField_and_finrank_le vF vK).1
  obtain ⟨t, ht⟩ :=
    Field.exists_primitive_element (ResidueField vF.valuationSubring)
      (ResidueField vK.valuationSubring)
  have hμdeg : (minpoly (ResidueField vF.valuationSubring) t).natDegree =
      Module.finrank (ResidueField vF.valuationSubring) (ResidueField vK.valuationSubring) :=
    (Field.primitive_element_iff_minpoly_natDegree_eq _ t).mp ht
  have hμm : (minpoly (ResidueField vF.valuationSubring) t).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral t)
  have hsep : IsSeparable (ResidueField vF.valuationSubring) t :=
    Algebra.IsSeparable.isSeparable _ t
  obtain ⟨z, rfl⟩ := residue_surjective t
  have hlifts : minpoly (ResidueField vF.valuationSubring) (residue vK.valuationSubring z) ∈
      lifts (residue vF.valuationSubring) :=
    (mem_lifts _).2 (map_surjective _ residue_surjective _)
  obtain ⟨g₀, hg₀, hg₀n, hg₀m⟩ := lifts_and_natDegree_eq_and_monic hlifts hμm
  -- The value of an element of `K` is its value in `Ω`.
  have hv : ∀ x : K, vK x = W.valuation (x : Ω) := fun x => rfl
  have hval : ∀ p : vF.valuationSubring[X],
      W.valuation (aeval ((z : K) : Ω) (p.map (algebraMap vF.valuationSubring F))) =
        vK ((aeval z p : vK.valuationSubring) : K) := by
    intro p
    rw [coe_aeval_valuationSubring vF vK, hv]
    exact congrArg _ (aeval_algHom_apply K.val (z : K) _)
  refine ⟨((z : K) : Ω), (z : K).2, (W.valuation_le_one_iff _).1 z.2,
    g₀.map (algebraMap vF.valuationSubring F), hg₀m.map _, ?_, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hg₀m.natDegree_map, hg₀n, hμdeg]
  · rw [coeff_map, ← W.valuation_le_one_iff]
    exact (g₀.coeff j).2
  · rw [hval, ← mem_maximalIdeal_valuationSubring_iff, ← residue_eq_zero_iff,
      residue_aeval_eq_aeval_map_residue vF vK, hg₀]
    exact minpoly.aeval _ _
  · rw [derivative_map, hval]
    refine valuation_eq_one_of_residue_ne_zero vK ?_
    rw [residue_aeval_eq_aeval_map_residue vF vK, ← derivative_map, hg₀]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro p hpc ⟨i₀, hi₀⟩ hpn
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [coeff_zero, map_zero, map_zero] at hi₀
      exact zero_ne_one hi₀
    have hpn' : p.natDegree < (minpoly (ResidueField vF.valuationSubring)
        (residue vK.valuationSubring z)).natDegree := by
      rwa [hg₀m.natDegree_map, hg₀n] at hpn
    obtain ⟨i, -, hmax, he⟩ := exists_valuation_aeval_eq_of_natDegree_lt vF vK z hp0 hpn'
    have hvi : W.valuation (algebraMap F Ω (p.coeff i)) = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (hpc i)) ?_
      rw [← hi₀]
      exact hmax i₀
    have h1 : ((aeval (z : K) p : K) : Ω) = aeval ((z : K) : Ω) p :=
      (aeval_algHom_apply K.val (z : K) p).symm
    have h2 : ((algebraMap F K (p.coeff i) : K) : Ω) = algebraMap F Ω (p.coeff i) := rfl
    rw [hv, hv, h1, h2] at he
    rw [← hvi]
    exact he

end Residue

section Henselization

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosed Ω] (W : ValuationSubring Ω)

/-- **A generator over the henselization** (step 3). Let `Ω` be separably closed, let `W` be a valuation subring of `Ω`, let `H = Singularity.henselizationOver W`, and let `K ⊆ Ω` be a finite extension of `F`. Assume that the residue extension `κ_K/κ_F` is separable of degree `f`, and that `[H(K) : H] ≤ f`. Then there is `θ ∈ K ∩ W` such that the minimal polynomial `P` of `θ` over `H` has coefficients in `W`, `w(P'(θ)) = 1`, `θ` is separable over `H`, and `K ⊆ H(θ)`. -/
theorem exists_generator_of_finrank_adjoin_henselizationOver_le (K : IntermediateField F Ω)
    [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (hd : Module.finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) ≤
      Module.finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)) :
    ∃ θ ∈ K, θ ∈ W ∧
      (∀ j, algebraMap (henselizationOver (F := F) W) Ω
        ((minpoly (henselizationOver (F := F) W) θ).coeff j) ∈ W) ∧
      W.valuation (aeval θ (derivative (minpoly (henselizationOver (F := F) W) θ))) = 1 ∧
      IsSeparable (henselizationOver (F := F) W) θ ∧
      ∀ x ∈ K, x ∈ adjoin (henselizationOver (F := F) W) {θ} := by
  set H := henselizationOver (F := F) W with hH
  obtain ⟨θ, hθK, hθW, g, hgm, hgn, hgc, hg, hg', hθ⟩ := exists_residue_generator W K
  have hE : ∀ x : H, algebraMap H Ω x ∈ W →
      ∃ c : F, algebraMap F Ω c ∈ W ∧ W.valuation (algebraMap H Ω x - algebraMap F Ω c) < 1 :=
    fun x hx => exists_valuation_sub_lt_one_of_mem_henselizationOver W x.2 hx
  have hintF : IsIntegral F θ :=
    (IntermediateField.isIntegral_iff (x := (⟨θ, hθK⟩ : K))).1 (Algebra.IsIntegral.isIntegral _)
  have hint : IsIntegral H θ := hintF.tower_top
  have : FiniteDimensional H (adjoin H (K : Set Ω)) := by
    have h1 := IntermediateField.adjoin_rank_le_of_isAlgebraic_right H K
    exact Module.rank_lt_aleph0_iff.1 (h1.trans_lt (Module.rank_lt_aleph0 F K))
  have hθadj : θ ∈ adjoin H (K : Set Ω) := subset_adjoin H _ hθK
  have hdeg : (minpoly H θ).natDegree ≤ g.natDegree := by
    rw [hgn]
    refine le_trans ?_ hd
    have : Module.Free H (adjoin H (K : Set Ω)) := Module.Free.of_divisionRing H _
    rw [← IntermediateField.minpoly_eq (⟨θ, hθadj⟩ : adjoin H (K : Set Ω))]
    exact minpoly.natDegree_le _
  obtain ⟨hPn, hPc, hPd⟩ :=
    minpoly_natDegree_eq_and_valuation_derivative_eq_one W hE hθW hθ hgm rfl hgc hg hg' hint hdeg
  have hsep : IsSeparable H θ := by
    refine (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 fun h0 => ?_
    rw [h0, map_zero, map_zero] at hPd
    exact zero_ne_one hPd
  have heq : adjoin H {θ} = adjoin H (K : Set Ω) := by
    refine eq_of_le_of_finrank_le (adjoin_simple_le_iff.2 hθadj) ?_
    rw [adjoin.finrank hint, hPn, hgn]
    exact hd
  refine ⟨θ, hθK, hθW, hPc, hPd, hsep, fun x hx => ?_⟩
  rw [heq]
  exact subset_adjoin H _ hx

/-- **The extension is separable** (Volume 5, Lemma 1.3.3 of the handbook). Under the hypotheses of `Singularity.exists_generator_of_finrank_adjoin_henselizationOver_le`, the extension `K/F` is separable. Each element of `K` is in `H(θ)` with `θ` separable over `H`, and `H/F` is separable. -/
theorem isSeparable_of_finrank_adjoin_henselizationOver_le (K : IntermediateField F Ω)
    [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (hd : Module.finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) ≤
      Module.finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)) :
    Algebra.IsSeparable F K := by
  set H := henselizationOver (F := F) W with hH
  obtain ⟨θ, -, -, -, -, hsep, hKθ⟩ := exists_generator_of_finrank_adjoin_henselizationOver_le W K hd
  have hHS : H ≤ separableClosure F Ω := henselizationOver_le_separableClosure W
  have : Algebra.IsSeparable F H :=
    ⟨fun h => IsSeparable.of_algHom (f := H.val) (h := mem_separableClosure_iff.1 (hHS h.2))⟩
  have : Algebra.IsSeparable H (adjoin H {θ}) := (isSeparable_adjoin_simple_iff_isSeparable H Ω).2 hsep
  refine ⟨fun x => ?_⟩
  have h1 : IsSeparable H (x : Ω) := isSeparable_of_mem_isSeparable (F := H) (E := Ω) (L := adjoin H {θ}) (hKθ (x : Ω) x.2)
  exact IsSeparable.of_algHom (f := K.val) (h := IsSeparable.of_algebra_isSeparable_of_isSeparable F h1)

/-- **A subfield of the inertia field** (Volume 5, Lemma 1.3.3 of the handbook, step 4). Under the hypotheses of `Singularity.exists_generator_of_finrank_adjoin_henselizationOver_le`, let `L ⊆ Ω` be a finite Galois extension of `F` that contains `K`. Then `K` is contained in the inertia field of `W ∩ L`.

An element `σ` of the inertia group of `W ∩ L` is the restriction of an element `τ` of the decomposition group of `W` in the separable closure `S` of `F`, and `τ` fixes the henselization `H`. If `τ θ ≠ θ`, then `τ θ` is a root of the minimal polynomial `P` of `θ` over `H` with `w(θ - τ θ) < 1`, and `P'(θ)` is in the maximal ideal of `W`. So `τ θ = θ`, and `τ` fixes `H(θ) ⊇ K`. -/
theorem restrict_le_inertiaField_of_finrank_adjoin_henselizationOver_le
    (K : IntermediateField F Ω) [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (hd : Module.finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) ≤
      Module.finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring))
    (L : IntermediateField F Ω) [IsGalois F L] (hKL : K ≤ L) :
    K.restrict hKL ≤ inertiaField F (W.comap (algebraMap L Ω)) := by
  classical
  set H := henselizationOver (F := F) W with hH
  obtain ⟨θ, hθK, hθW, hPc, hPd, hsep, hKθ⟩ :=
    exists_generator_of_finrank_adjoin_henselizationOver_le W K hd
  have hint : IsIntegral H θ := hsep.isIntegral
  set S := separableClosure F Ω with hS
  have hHS : H ≤ S := henselizationOver_le_separableClosure W
  have hLS : L ≤ S := le_separableClosure F Ω L
  let : Algebra L S := (inclusion hLS).toRingHom.toAlgebra
  have : IsScalarTower L S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F L S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra H S := (inclusion hHS).toRingHom.toAlgebra
  have : IsScalarTower H S Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomap : (W.comap (algebraMap S Ω)).comap (algebraMap L S) = W.comap (algebraMap L Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  intro y hy
  rw [mem_inertiaField_iff]
  intro σ hσ
  have hσD : σ ∈ (W.comap (algebraMap L Ω)).decompositionSubgroup F :=
    (mem_decompositionSubgroup_iff _ σ).2 hσ.1
  rw [← hcomap] at hσD
  obtain ⟨τ, hτD, hτ⟩ :=
    exists_mem_decompositionSubgroup_algebraMap_eq (W.comap (algebraMap S Ω)) hσD
  -- The automorphism `τ` fixes the henselization.
  have hτH : ∀ c : H, τ (algebraMap H S c) = algebraMap H S c := by
    intro c
    obtain ⟨c', hc', hcc⟩ := c.2
    have hc : algebraMap H S c = c' := Subtype.ext hcc.symm
    rw [hc]
    exact (mem_fixedField_iff _ _).1 hc' τ hτD
  let τH : S ≃ₐ[H] S := AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) hτH
  have hτHa : ∀ s, τH s = τ s := fun _ => rfl
  -- Values in `S` and in `Ω`.
  have hS_inj : Function.Injective (algebraMap S Ω) := (algebraMap S Ω).injective
  have haeval : ∀ (s : S) (p : H[X]), algebraMap S Ω (aeval s p) = aeval (s : Ω) p :=
    fun s p => (aeval_algebraMap_apply Ω s p).symm
  set θS : S := ⟨θ, hLS (hKL hθK)⟩ with hθS
  have hPθS : aeval θS (minpoly H θ) = 0 := by
    apply hS_inj
    rw [haeval, map_zero]
    exact minpoly.aeval H θ
  -- The automorphism `τ` fixes `θ`.
  have hτθ : τ θS = θS := by
    by_contra hne
    set a : Ω := ((τ θS : S) : Ω) with ha_def
    have ha0 : aeval a (minpoly H θ) = 0 := by
      rw [ha_def, ← haeval, ← hτHa, aeval_algHom_apply, hPθS, map_zero, map_zero]
    have haW : a ∈ W := T1EtaleLift.mem_of_monic_of_aeval_eq_zero (minpoly.monic hint) hPc ha0
    have hθL : (⟨θ, hKL hθK⟩ : L) ∈ W.comap (algebraMap L Ω) := hθW
    have hlt := hσ.2 _ hθL
    rw [valuation_comap_lt_one_iff, map_sub] at hlt
    have hσθ : algebraMap L Ω (σ ⟨θ, hKL hθK⟩) = a := by
      rw [ha_def, IsScalarTower.algebraMap_apply L S Ω, ← hτ]
      rfl
    rw [hσθ] at hlt
    have hne' : a ≠ θ := fun h => hne (Subtype.ext h)
    set Pω := (minpoly H θ).map (algebraMap H Ω) with hPω
    have hsplit : Pω.Splits := IsSepClosed.splits_codomain _ hsep
    have hmon : Pω.Monic := (minpoly.monic hint).map _
    have hθroot : θ ∈ Pω.roots := by
      rw [mem_roots hmon.ne_zero, IsRoot, hPω, eval_map_algebraMap]
      exact minpoly.aeval H θ
    have haroot : a ∈ Pω.roots.erase θ := by
      rw [Multiset.mem_erase_of_ne hne', mem_roots hmon.ne_zero, IsRoot, hPω,
        eval_map_algebraMap]
      exact ha0
    have hder := hsplit.eval_root_derivative hmon hθroot
    rw [hPω, derivative_map, eval_map_algebraMap,
      ← Multiset.prod_map_erase (f := fun b => θ - b) haroot] at hder
    have hrest : (((Pω.roots.erase θ).erase a).map fun b => θ - b).prod ∈ W := by
      refine multiset_prod_mem _ fun b hb => ?_
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      have hcr : c ∈ Pω.roots := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hc)
      rw [mem_roots hmon.ne_zero, IsRoot, hPω, eval_map_algebraMap] at hcr
      exact sub_mem hθW (T1EtaleLift.mem_of_monic_of_aeval_eq_zero (minpoly.monic hint) hPc hcr)
    have hlt' : W.valuation (aeval θ (derivative (minpoly H θ))) < 1 := by
      rw [hder, map_mul, Valuation.map_sub_swap]
      calc _ ≤ W.valuation (a - θ) * 1 :=
            mul_le_mul' le_rfl ((W.valuation_le_one_iff _).2 hrest)
        _ < 1 := by
            rw [mul_one]
            exact hlt
    rw [hPd] at hlt'
    exact lt_irrefl _ hlt'
  -- So `τ` fixes each element of `H(θ)` in `S`, and `σ` fixes `y`.
  have hyK : (y : Ω) ∈ K := (mem_restrict hKL y).1 hy
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff H (y : Ω)).1 (hKθ _ hyK)
  have hyS : algebraMap L S y = aeval θS r / aeval θS s := by
    apply hS_inj
    rw [map_div₀, haeval, haeval]
    exact hrs
  have hτy : τ (algebraMap L S y) = algebraMap L S y := by
    rw [hyS, ← hτHa, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hτHa, hτθ]
  rw [hτ] at hτy
  exact (algebraMap L S).injective hτy

/-- **The normal closure in a separably closed field.** Let `Ω` be separably closed and let `K ⊆ Ω` be a finite separable extension of `F`. Then the normal closure of `K/F` in `Ω` is a finite Galois extension of `F`. -/
theorem isGalois_normalClosure_of_isSepClosed (K : IntermediateField F Ω) [FiniteDimensional F K]
    [Algebra.IsSeparable F K] : IsGalois F (normalClosure F K Ω) := by
  have hsplit : ∀ x : K, ((minpoly F x).map (algebraMap F Ω)).Splits := fun x =>
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable F x)
  have : IsNormalClosure F K (normalClosure F K Ω) :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := F) (K := K) (L := Ω) hsplit
  have hnorm : Normal F (normalClosure F K Ω) :=
    IsNormalClosure.normal (F := F) (K := K) (L := normalClosure F K Ω)
  have hle : normalClosure F K Ω ≤ separableClosure F Ω := by
    rw [normalClosure_le_iff]
    rintro φ _ ⟨x, rfl⟩
    exact mem_separableClosure_iff.2
      ((Algebra.IsSeparable.isSeparable F x).map φ φ.toRingHom.injective)
  have hsep : Algebra.IsSeparable F (normalClosure F K Ω) :=
    ⟨fun x => IsSeparable.of_algHom (f := (normalClosure F K Ω).val)
      (h := mem_separableClosure_iff.1 (hle x.2))⟩
  exact isGalois_iff.2 ⟨hsep, hnorm⟩

/-- **An étale generator from the hypotheses of the handbook** (Volume 5, Lemma 1.3.3 of the handbook, second part). Let `Ω` be separably closed, let `W` be a valuation subring of `Ω`, let `H = Singularity.henselizationOver W`, and let `K ⊆ Ω` be a finite extension of `F`. Assume that the residue extension `κ_K/κ_F` of `W ∩ K` over `W ∩ F` is separable of degree `f`, and that `[H(K) : H] ≤ f`. Then there is an element `z ∈ K ∩ W` with `F(z) = K`, such that the coefficients of the minimal polynomial `P` of `z` over `F` lie in `W` and `P'(z)` is a unit of `W`.

The normal closure `L` of `K/F` in `Ω` is a finite Galois extension of `F`, and `K` is in the inertia field of `W ∩ L` by `Singularity.restrict_le_inertiaField_of_finrank_adjoin_henselizationOver_le`. So `Singularity.exists_etaleGenerator_of_le_inertiaField` applies. -/
theorem exists_etaleGenerator_of_finrank_adjoin_henselizationOver_le (K : IntermediateField F Ω)
    [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (hd : Module.finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) ≤
      Module.finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)) :
    ∃ z ∈ K, z ∈ W ∧ F⟮z⟯ = K ∧ (∀ i, algebraMap F Ω ((minpoly F z).coeff i) ∈ W) ∧
      W.valuation (aeval z (derivative (minpoly F z))) = 1 := by
  have : Algebra.IsSeparable F K := isSeparable_of_finrank_adjoin_henselizationOver_le W K hd
  have : IsGalois F (normalClosure F K Ω) := isGalois_normalClosure_of_isSepClosed K
  set L := normalClosure F K Ω with hL
  have hKL : K ≤ L := le_normalClosure K
  obtain ⟨z, hzK, hzW, hzF, hc, hder⟩ := exists_etaleGenerator_of_le_inertiaField
    (W.comap (algebraMap L Ω)) (K.restrict hKL)
    (restrict_le_inertiaField_of_finrank_adjoin_henselizationOver_le W K hd L hKL)
  have hmin : minpoly F z = minpoly F (z : Ω) := IntermediateField.minpoly_eq z
  refine ⟨(z : Ω), (mem_restrict hKL z).1 hzK, hzW, ?_, fun i => ?_, ?_⟩
  · rw [← lift_adjoin_simple F L z, hzF, lift_restrict]
  · have h := hc i
    rw [hmin, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
    exact h
  · have h := (valuation_comap_eq_one_iff W (algebraMap L Ω) _).1 hder
    rw [hmin, ← aeval_algebraMap_apply] at h
    exact h

end Henselization

section Uniformization

attribute [local instance] isScalarTower_intermediateField

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] [IsSepClosed Ω]

/-- **Local uniformization goes up along the étale lemma** (Volume 5, Lemma 1.3.3 of the handbook). Under the hypotheses of `Singularity.exists_etaleGenerator_of_finrank_adjoin_henselizationOver_le`, if `W ∩ F` has local uniformization over `k`, then `W ∩ K` has local uniformization over `k`. -/
theorem hasLocalUniformization_of_finrank_adjoin_henselizationOver_le (W : ValuationSubring Ω)
    (K : IntermediateField F Ω) [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (hd : Module.finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) ≤
      Module.finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring))
    (h : HasLocalUniformization k (W.comap (algebraMap F Ω))) :
    HasLocalUniformization k (W.comap (algebraMap K Ω)) := by
  obtain ⟨z, -, hz, hzF, hc, hder⟩ := exists_etaleGenerator_of_finrank_adjoin_henselizationOver_le W K hd
  exact hasLocalUniformization_of_etaleGenerator_of_intermediateField hz hzF hc hder h

end Uniformization

end Singularity
