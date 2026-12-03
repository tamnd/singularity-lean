/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCaseResidueAlgebraic
import Singularity.Valuation.MonomialEndCases
import Singularity.Valuation.MonomialNormalForm
import Singularity.Algebra.MonomialParameter
import Singularity.Invariant.ToricStepCores

/-!
# The monomial step from its toric case, and the toric case from Steps 5 to 8

The main reduction `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` has the hypothesis `MonomialInseparableStepResidueAlgebraic p 4 k` (the monomial step of degree `p`, Volume 5, Theorem 4.3.14 of the handbook). This file proves the monomial step from its toric case (Lemma 4.3.12), and it proves that the toric case follows from the monomial step. Then it proves Steps 1 to 4 and Step 9 of the toric step. So the monomial step follows from one statement: Steps 5 to 8 of Lemma 4.3.12, the regularity of the local ring of the toric chart. This statement is the hypothesis `Singularity.ToricChartRegularResidueAlgebraic`.

The handbook proof of Theorem 4.3.14 has three cases. Let `R = T_A` be the regular local ring at the centre of `W ∩ E`, let `θ ∉ E` and let `θ ^ p = f ∈ R` with `f` monomial modulo `p`-th powers.

1. The residual type: `f = h ^ p + g ^ p * u` with `u` a unit whose class in the residue field is not a `p`-th power. This case is `Singularity.hasRegularCenter_of_eq_add_unit`.
2. The ramified type: `f = h ^ p + g ^ p * ∏ x ∈ s, x ^ a x` with `s` a regular system of parameters and `p ∤ a x₀` for some `x₀ ∈ s`. Lemma 4.3.7, part 2, gives `z ∉ E` with `z ^ p = x₀ * ∏ x ∈ s \ {x₀}, x ^ r x` and `0 ≤ r x < p`. This file proves this reduction (`Singularity.exists_pow_eq_mul_prod_of_eq_add`).
3. If `r x = 0` for each `x ∈ s \ {x₀}`, then `z ^ p = x₀` and `x₀ ∈ 𝔪 \ 𝔪 ^ 2`. Proposition 4.3.11, case 2, applies (`Singularity.hasRegularCenter_insert_of_mem_maximalIdeal`). Otherwise the toric step (Lemma 4.3.12) is necessary.

The toric step has nine steps. Steps 1 to 3 (the lattice, the order and the basis) are `Singularity.exists_toric_chart` of `Singularity/Invariant/ToricStepCores.lean`, with an abstract additive map `ℓ`. This file puts `ℓ = w ∘ χ` (`Singularity.toricValuationHom`), so that the monomials `U_l` of the chart are in `W` (Step 4, `Singularity.exists_toric_chart_valuationSubring`). Step 9, the passage to an affine model, is `Singularity.hasRegularCenter_of_centerSubring_closure`. Steps 5 to 8 show that the local ring of `T = R[U_1, ..., U_d]` at the centre of `W` is regular. They are not proved here. They are the predicate `Singularity.ToricChartRegularAt`. In this file "Step 4" means the claim `U_l ∈ W` of the handbook Step 4. The rings and binomials of the rest of the handbook Step 4 are part of the open Steps 5 to 8.

## Main definitions

* `Singularity.ToricInseparableStep` and `Singularity.ToricInseparableStepResidueAlgebraic`: the toric case of the monomial step of degree `p`. They are equivalent to the monomial step.
* `Singularity.toricValuationHom`: the map `ℓ = w ∘ χ` of Step 1 of the toric step.
* `Singularity.ToricChartRegularAt`: the conclusion of Steps 5 to 8 for one valuation and one model.
* `Singularity.ToricChartRegular` and `Singularity.ToricChartRegularResidueAlgebraic`: Steps 5 to 8 of the toric step. `Singularity/Valuation/ToricChartRegularProof.lean` proves them for each prime `p`.

## Main results

* `Singularity.IsRegularSystemOfParameters.notMem_sq`: a member of a regular system of parameters is not in `𝔪 ^ 2`.
* `Singularity.exists_pow_eq_mul_prod_of_eq_add`: Lemma 4.3.7, part 2, the reduction of the exponents.
* `Singularity.exists_toric_chart_valuationSubring` and `Singularity.exists_toric_chart_mem`: Steps 1 to 4 of the toric step with the valuation.
* `Singularity.hasRegularCenter_of_eq_add_prod`: the monomial step for a form of the ramified type, from the toric case.
* `Singularity.monomialInseparableStep_of_toricInseparableStep` and `Singularity.monomialInseparableStepResidueAlgebraic_of_toric`: the monomial step from the toric case.
* `Singularity.toricInseparableStep_of_monomialInseparableStep`, `Singularity.toricInseparableStepResidueAlgebraic_of_monomial` and `Singularity.monomialInseparableStepResidueAlgebraic_iff_toric`: the converse, so the two hypotheses are equivalent.
* `Singularity.hasRegularCenter_of_centerSubring_closure`: Step 9 of the toric step.
* `Singularity.hasRegularCenter_of_toricChartRegularAt`, `Singularity.toricInseparableStep_of_toricChartRegular` and `Singularity.toricInseparableStepResidueAlgebraic_of_toricChartRegular`: the toric case from Steps 5 to 8.
* `Singularity.monomialInseparableStepResidueAlgebraic_of_toricChartRegular`: the monomial step from Steps 5 to 8.
* `Singularity.resolutionDimFourCharP_of_problemW_toric` and `Singularity.resolutionDimFourCharP_of_problemW_toricChart`: the main reduction with `hmono` replaced by the toric case, and by Steps 5 to 8.

## What is not proved

This file does not prove Steps 5 to 8 of the toric step: that the local ring of `T = R[U_1, ..., U_d]` at the centre of `W` is regular. The file `Singularity/Valuation/ToricChartRegularProof.lean` proves them for each prime `p` (`Singularity.toricChartRegular_of_prime`), and with them `MonomialInseparableStep p n k` (`Singularity.monomialInseparableStep_of_prime`). This file does not prove resolution in dimension 4.

## References

* Volume 5, Lemma 4.3.7, Proposition 4.3.11, Lemma 4.3.12 and Theorem 4.3.14 of the handbook.
-/

open IntermediateField Module IsLocalRing

open scoped Matrix

universe u v

namespace Singularity

section Parameters

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **A member of a regular system of parameters is not in `𝔪 ^ 2`.** Let `R` be a Noetherian local ring and let `s` be a regular system of parameters. Then `s` is a minimal set of generators of `𝔪`, so no member of `s` is in `𝔪 ^ 2` (Nakayama's lemma). -/
theorem IsRegularSystemOfParameters.notMem_sq {s : Finset R} (hs : IsRegularSystemOfParameters s)
    {x : R} (hx : x ∈ s) : x ∉ maximalIdeal R ^ 2 := by
  have h1 : (maximalIdeal R).spanFinrank ≤ s.card := by
    rw [← hs.1]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans_eq
      (Set.ncard_coe_finset s)
  have h2 : ((s.card : ℕ) : WithBot ℕ∞) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    hs.2 ▸ ringKrullDim_le_spanFinrank_maximalIdeal R
  have h3 : s.card ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast h2
  set t : Fin s.card → R := fun i => (s.equivFin.symm i : R) with ht
  have hrange : Set.range t = (s : Set R) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hy
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [ht]⟩
  have hx' : x = t (s.equivFin ⟨x, hx⟩) := by simp [ht]
  rw [hx']
  exact Singularity.Algebra.notMem_maximalIdeal_sq_of_span_eq t (by rw [hrange]; exact hs.1)
    (le_antisymm h1 h3) _

omit [IsNoetherianRing R] in
/-- A member of a regular system of parameters is in the maximal ideal. -/
theorem IsRegularSystemOfParameters.mem_maximalIdeal {s : Finset R}
    (hs : IsRegularSystemOfParameters s) {x : R} (hx : x ∈ s) : x ∈ maximalIdeal R :=
  hs.1 ▸ Ideal.subset_span hx

end Parameters

section Exponents

variable {E E' : Type*} [Field E] [Field E'] [Algebra E E']

open scoped Classical in
/-- **The reduction of the exponents** (Volume 5, Lemma 4.3.7, part 2 of the handbook). Let `R` be a subring of `E` that is a Noetherian local ring, let `E'` have characteristic `p`, and let `θ ∈ E'` with `θ ∉ E` and `θ ^ p = f ∈ R`. Let `f = h ^ p + g ^ p * ∏ x ∈ s, x ^ a x` with `g ≠ 0`, `s` a regular system of parameters, `x₀ ∈ s` and `p ∤ a x₀`. Then there are exponents `r x < p` and `z ∈ E'` with `z ∉ E` and `z ^ p = x₀ * ∏ x ∈ s \ {x₀}, x ^ r x`.

Put `z₁ = (θ - h) / g`, so that `z₁ ^ p = M = ∏ x ∈ s, x ^ a x`. Take `b` with `a x₀ * b ≡ 1` modulo `p`, and write `a x * b = p * q x + r x` with `r x < p`. Then `r x₀ = 1` and `M ^ b = G ^ p * (x₀ * ∏ x ∈ s \ {x₀}, x ^ r x)` with `G = ∏ x ∈ s, x ^ q x`. The element `z₁ ^ b` is not in `E`, because `z₁ = (z₁ ^ b) ^ (a x₀) / (z₁ ^ p) ^ m` with `a x₀ * b = p * m + 1`. Put `z = z₁ ^ b / G`. -/
theorem exists_pow_eq_mul_prod_of_eq_add {p : ℕ} (hp : p.Prime) [ExpChar E' p] {R : Subring E}
    [IsLocalRing R] [IsNoetherianRing R] {θ : E'} (hθ : θ ∉ Set.range (algebraMap E E'))
    {f h g : R} {s : Finset R} {a : R → ℕ} (hs : IsRegularSystemOfParameters s) (hg : g ≠ 0)
    (hf : algebraMap E E' (f : E) = θ ^ p) (hfs : f = h ^ p + g ^ p * ∏ x ∈ s, x ^ a x)
    {x₀ : R} (hx₀ : x₀ ∈ s) (ha : ¬ p ∣ a x₀) :
    ∃ (r : R → ℕ) (z : E'), (∀ x, r x < p) ∧ z ∉ Set.range (algebraMap E E') ∧
      algebraMap E E' ((x₀ * ∏ x ∈ s.erase x₀, x ^ r x : R) : E) = z ^ p := by
  obtain ⟨z₁, hz₁, hy₁⟩ := exists_pow_eq_of_eq_add hθ hg hf hfs
  have hcop : Nat.Coprime (a x₀) p := Nat.Coprime.symm (hp.coprime_iff_not_dvd.2 ha)
  obtain ⟨b, -, hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  set M : R := ∏ x ∈ s, x ^ a x with hM
  set q : R → ℕ := fun x => a x * b / p with hq
  set r : R → ℕ := fun x => a x * b % p with hr
  set G : R := ∏ x ∈ s, x ^ q x with hG
  have hG0 : G ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ (hs.ne_zero_of_mem hx)
  have hMb : M ^ b = 0 ^ p + G ^ p * (x₀ * ∏ x ∈ s.erase x₀, x ^ r x) := by
    have hr₀ : r x₀ = 1 := hb
    have hx : ∀ x, x ^ (a x * b) = (x ^ q x) ^ p * x ^ r x := fun x => by
      rw [← pow_mul, ← pow_add, mul_comm (q x) p]
      exact congrArg _ (Nat.div_add_mod (a x * b) p).symm
    rw [zero_pow hp.ne_zero, zero_add, hM, ← Finset.prod_pow]
    simp_rw [← pow_mul, hx]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Finset.mul_prod_erase s (fun x => x ^ r x) hx₀,
      hr₀, pow_one]
  have hf' : algebraMap E E' ((M ^ b : R) : E) = (z₁ ^ b) ^ p := by
    rw [SubmonoidClass.coe_pow, map_pow, hy₁, ← pow_mul, ← pow_mul, mul_comm]
  have hθ' : z₁ ^ b ∉ Set.range (algebraMap E E') := by
    rintro ⟨e, he⟩
    apply hz₁
    have hz0 : z₁ ≠ 0 := by
      rintro rfl
      exact hz₁ ⟨0, map_zero _⟩
    obtain ⟨m, hdiv⟩ : ∃ m, a x₀ * b = p * m + 1 := by
      refine ⟨a x₀ * b / p, ?_⟩
      have := (Nat.div_add_mod (a x₀ * b) p).symm
      rwa [hb] at this
    have hpow : (z₁ ^ b) ^ a x₀ = (z₁ ^ p) ^ m * z₁ := by
      rw [← pow_mul, mul_comm b, hdiv, pow_add, pow_one, pow_mul]
    have hzp0 : (z₁ ^ p) ^ m ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hz0)
    refine ⟨e ^ a x₀ / (M : E) ^ m, ?_⟩
    rw [map_div₀, map_pow, map_pow, he, hy₁, hpow, mul_div_cancel_left₀ _ hzp0]
  obtain ⟨z, hz, hzy⟩ := exists_pow_eq_of_eq_add hθ' hG0 hf' hMb
  exact ⟨r, z, fun x => Nat.mod_lt _ hp.pos, hz, hzy⟩

end Exponents

section Chart

variable {K : Type*} [Field K] {n : ℕ}

/-- **The map `ℓ = w ∘ χ` of the toric step** (Volume 5, Lemma 4.3.12, Step 1 of the handbook). Let `W` be a valuation subring of a field `K`, and let `y : Fin n → Kˣ`. The map sends `a ∈ ℤ ^ n` to the inverse of the value of the Laurent monomial `y ^ a`, in the additive group of the units of the value group. With the inverse, `ℓ(a) ≥ 0` means `y ^ a ∈ W`, and `ℓ(a) > 0` means that `y ^ a` is in the maximal ideal of `W`. -/
noncomputable def toricValuationHom (W : ValuationSubring K) (y : Fin n → Kˣ) :
    (Fin n → ℤ) →+ Additive W.ValueGroupˣ :=
  (MonoidHom.toAdditive (invMonoidHom.comp
    (Units.map W.valuation.toMonoidWithZeroHom.toMonoidHom))).comp (toricChar y)

theorem toricValuationHom_apply (W : ValuationSubring K) (y : Fin n → Kˣ) (a : Fin n → ℤ) :
    toricValuationHom W y a = Additive.ofMul
      (Units.map W.valuation.toMonoidWithZeroHom.toMonoidHom (toricMonomial y a))⁻¹ :=
  rfl

/-- `ℓ(a) ≥ 0` if and only if the Laurent monomial `y ^ a` is in `W`. -/
theorem toricValuationHom_nonneg_iff (W : ValuationSubring K) (y : Fin n → Kˣ) (a : Fin n → ℤ) :
    0 ≤ toricValuationHom W y a ↔ ((toricMonomial y a : Kˣ) : K) ∈ W := by
  rw [toricValuationHom_apply, ← ofMul_one, Additive.ofMul_le, one_le_inv', ← Units.val_le_val,
    Units.coe_map, Units.val_one]
  exact W.valuation_le_one_iff _

/-- `ℓ(a) > 0` if and only if the Laurent monomial `y ^ a` has value less than `1`. -/
theorem toricValuationHom_pos_iff (W : ValuationSubring K) (y : Fin n → Kˣ) (a : Fin n → ℤ) :
    0 < toricValuationHom W y a ↔ W.valuation ((toricMonomial y a : Kˣ) : K) < 1 := by
  rw [toricValuationHom_apply, ← ofMul_one, Additive.ofMul_lt, one_lt_inv', ← Units.val_lt_val,
    Units.coe_map, Units.val_one]
  rfl

/-- **Steps 1 to 4 of the toric step, with the valuation** (Volume 5, Lemma 4.3.12 of the handbook). Let `W` be a valuation subring of a field `K`, let `x : Fin n → Kˣ` and `z ∈ Kˣ` with `z ^ p = x z₀ * ∏ j ≠ z₀, x j ^ r j`, and assume that each `x i` has value less than `1`. Put `y = (z at z₀, x j at j ≠ z₀)`. Then there are a basis of `ℤ ^ n`, the rows `u_l` of `B`, with the inverse matrix `C`, such that each Laurent monomial `U_l = y ^ (u_l)` is in `W`, and `z` and each `x i` are monomials in the `U_l` with exponents in `ℕ`.

This is `Singularity.exists_toric_chart` with `ℓ = w ∘ χ` (`Singularity.toricValuationHom`). The hypothesis `ℓ(e_i) > 0` of that theorem is `w(x_i) < 1`, by `Singularity.toricMonomial_toricParamVec`. The conclusion `ℓ(u_l) ≥ 0` gives `U_l ∈ W`. -/
theorem exists_toric_chart_valuationSubring (W : ValuationSubring K) {p : ℕ} (r : Fin n → ℕ)
    (z₀ : Fin n) {x : Fin n → Kˣ} {z : Kˣ}
    (hz : z ^ p = x z₀ * ∏ j ∈ Finset.univ.erase z₀, x j ^ r j)
    (hx : ∀ i, W.valuation ((x i : Kˣ) : K) < 1) :
    ∃ B C : Matrix (Fin n) (Fin n) ℤ, B * C = 1 ∧ C * B = 1 ∧
      (∀ l, ((toricMonomial (Function.update x z₀ z) (B l) : Kˣ) : K) ∈ W) ∧
      (∀ l, 0 ≤ (Pi.single z₀ 1 ᵥ* C) l) ∧ (∀ i l, 0 ≤ (toricParamVec p r z₀ i ᵥ* C) l) ∧
      z = ∏ l, toricMonomial (Function.update x z₀ z) (B l) ^
        ((Pi.single z₀ 1 ᵥ* C) l).toNat ∧
      ∀ i, x i = ∏ l, toricMonomial (Function.update x z₀ z) (B l) ^
        ((toricParamVec p r z₀ i ᵥ* C) l).toNat := by
  obtain ⟨B, C, hBC, hCB, hB, hz', hx', hzU, hxU⟩ :=
    exists_toric_chart r z₀ hz (toricValuationHom W (Function.update x z₀ z)) fun i => by
      rw [toricValuationHom_pos_iff, toricMonomial_toricParamVec hz]
      exact hx i
  exact ⟨B, C, hBC, hCB, fun l => (toricValuationHom_nonneg_iff W _ _).1 (hB l), hz', hx', hzU,
    hxU⟩

/-- **The chart in the field.** The form of `Singularity.exists_toric_chart_valuationSubring` with elements of `K` in place of units. Let `x : Fin n → K` and `z ∈ K` be nonzero, with `z ^ p = x z₀ * ∏ j ≠ z₀, x j ^ r j` and `w(x i) < 1` for each `i`. Then there are nonzero `U_l ∈ W` and exponents in `ℕ` with `z = ∏ U_l ^ (c_z l)` and `x i = ∏ U_l ^ (c i l)`. The proof takes the Laurent monomials `U_l` of `Singularity.exists_toric_chart_valuationSubring`, but the statement does not record this. -/
theorem exists_toric_chart_mem (W : ValuationSubring K) {p : ℕ} (r : Fin n → ℕ) (z₀ : Fin n)
    {x : Fin n → K} {z : K} (hx0 : ∀ i, x i ≠ 0) (hz0 : z ≠ 0)
    (hz : z ^ p = x z₀ * ∏ j ∈ Finset.univ.erase z₀, x j ^ r j)
    (hx : ∀ i, W.valuation (x i) < 1) :
    ∃ (U : Fin n → K) (cz : Fin n → ℕ) (c : Fin n → Fin n → ℕ), (∀ l, U l ∈ W) ∧
      (∀ l, U l ≠ 0) ∧ z = ∏ l, U l ^ cz l ∧ ∀ i, x i = ∏ l, U l ^ c i l := by
  set xu : Fin n → Kˣ := fun i => Units.mk0 (x i) (hx0 i)
  set zu : Kˣ := Units.mk0 z hz0
  have hzu : zu ^ p = xu z₀ * ∏ j ∈ Finset.univ.erase z₀, xu j ^ r j := by
    ext
    simp only [zu, xu, Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_prod, Units.val_mk0]
    exact hz
  obtain ⟨B, C, -, -, hB, -, -, hzU, hxU⟩ :=
    exists_toric_chart_valuationSubring W r z₀ hzu fun i => hx i
  refine ⟨fun l => ((toricMonomial (Function.update xu z₀ zu) (B l) : Kˣ) : K),
    fun l => ((Pi.single z₀ 1 ᵥ* C) l).toNat,
    fun i l => ((toricParamVec p r z₀ i ᵥ* C) l).toNat, hB, fun l => Units.ne_zero _, ?_,
    fun i => ?_⟩
  · have := congrArg Units.val hzU
    simpa only [zu, Units.val_mk0, Units.coe_prod, Units.val_pow_eq_pow_val] using this
  · have := congrArg Units.val (hxU i)
    simpa only [xu, Units.val_mk0, Units.coe_prod, Units.val_pow_eq_pow_val] using this

end Chart

section ChartRegular

variable {k E E' : Type*} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra E E']

open scoped Classical in
/-- **The conclusion of Steps 5 to 8 of the toric step, for one valuation and one model.** Let `W` be a valuation subring of `E'`, let `A` be a subalgebra of `E`, and let `R = T_A` be the centre subring of `W ∩ E` on `A`. Assume that `R` is a regular local ring. The predicate says the following.

Let `x : Fin d → R` be injective, and let its image be a regular system of parameters. Let `z₀` be an index, and let `r j < p` for `j ≠ z₀`. Let `z ∈ E'` with `z ∉ E` and `z ^ p = x z₀ * ∏ j ≠ z₀, x j ^ r j`. Put `y = (z at z₀, x j at j ≠ z₀)`. Let `B` and `C` be integer matrices with `B * C = 1` and `C * B = 1`. Assume that each Laurent monomial `U_l = ∏ i, y i ^ (B l i)` is in `W`. Assume that the vector `e_z` (the exponent vector of `z` in `y`) and each vector `toricParamVec p r z₀ i` (the exponent vector of `x i` in `y`) have coordinates `≥ 0` in the basis of the rows of `B`. Then the ring `T = R[U_1, ..., U_d]` has a regular local ring at the centre of `W`.

This is a predicate, not a theorem. The hypotheses `Singularity.ToricChartRegular` and `Singularity.ToricChartRegularResidueAlgebraic` assert it. -/
def ToricChartRegularAt (p : ℕ) (W : ValuationSubring E') (A : Subalgebra k E)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)] : Prop :=
  ∀ (d : ℕ) (x : Fin d → centerSubring (W.comap (algebraMap E E')) A.toSubring),
    Function.Injective x → IsRegularSystemOfParameters (Finset.univ.image x) →
      ∀ (z₀ : Fin d) (r : Fin d → ℕ), (∀ j, j ≠ z₀ → r j < p) →
        ∀ z : E', z ∉ Set.range (algebraMap E E') →
          algebraMap E E' ((x z₀ * ∏ j ∈ Finset.univ.erase z₀, x j ^ r j :
            centerSubring (W.comap (algebraMap E E')) A.toSubring) : E) = z ^ p →
            ∀ B C : Matrix (Fin d) (Fin d) ℤ, B * C = 1 → C * B = 1 →
              (∀ l, (∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ B l i) ∈
                W) →
              (∀ l, 0 ≤ (Pi.single z₀ 1 ᵥ* C) l) →
              (∀ i l, 0 ≤ (toricParamVec p r z₀ i ᵥ* C) l) →
                IsRegularLocalRing (centerSubring W (Subring.closure
                  (algebraMap E E' '' (centerSubring (W.comap (algebraMap E E')) A.toSubring : Set E) ∪
                    Set.range fun l =>
                      ∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ B l i)))

end ChartRegular

section Hypothesis

variable (p n : ℕ) (k : Type v) [Field k]

open scoped Classical in
/-- **The toric case of the monomial step of degree `p`**, for extensions of transcendence degree `n` over `k` (Volume 5, Lemma 4.3.12 of the handbook). Let `E'/E` be a purely inseparable extension of degree `p`, where `E` is an extension of `k` with `trdeg_k E = n`. Let `W` be a valuation subring of `E'`, and let `A ⊆ W ∩ E` be an affine model of `E/k` such that the local ring `T_A` at the centre of `W ∩ E` is regular. Let `s` be a regular system of parameters of `T_A`, let `x₀ ∈ s`, and let `r x < p` for `x ∈ s \ {x₀}`, with `r x ≠ 0` for at least one `x ∈ s \ {x₀}`. Let `z ∈ E'` with `z ∉ E` and `z ^ p = x₀ * ∏ x ∈ s \ {x₀}, x ^ r x`. Then `W` has a regular centre on an affine model of `E'/k` that contains the image of `A`.

The handbook proves it by a toric chart in `E'`. For a prime `p`, the library proves it as `Singularity.toricInseparableStep_of_toricChartRegular hp (Singularity.toricChartRegular_of_prime hp)` (`Singularity/Valuation/ToricChartRegularProof.lean`). -/
def ToricInseparableStep : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E') (A : Subalgebra k E),
        (∀ a ∈ A, a ∈ W.comap (algebraMap E E')) → IsAffineModel A →
          ∀ _ : IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring),
            ∀ s : Finset (centerSubring (W.comap (algebraMap E E')) A.toSubring),
              IsRegularSystemOfParameters s → ∀ x₀ ∈ s,
                ∀ r : centerSubring (W.comap (algebraMap E E')) A.toSubring → ℕ,
                  (∀ x ∈ s.erase x₀, r x < p) → (∃ x ∈ s.erase x₀, r x ≠ 0) →
                    ∀ z : E', z ∉ Set.range (algebraMap E E') →
                      algebraMap E E' ((x₀ * ∏ x ∈ s.erase x₀, x ^ r x :
                        centerSubring (W.comap (algebraMap E E')) A.toSubring) : E) = z ^ p →
                        HasRegularCenter k W (algebraMap E E' '' (A : Set E))

open scoped Classical in
/-- **The toric case of the monomial step for an algebraic residue field.** This is `ToricInseparableStep p n k` for the valuations `W` with a residue field that is algebraic over `k` only.

For a prime `p`, the library proves it from `Singularity.toricChartRegularResidueAlgebraic_of_prime` (`Singularity/Valuation/ToricChartRegularProof.lean`). -/
def ToricInseparableStepResidueAlgebraic : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → ∀ (A : Subalgebra k E),
        (∀ a ∈ A, a ∈ W.comap (algebraMap E E')) → IsAffineModel A →
          ∀ _ : IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring),
            ∀ s : Finset (centerSubring (W.comap (algebraMap E E')) A.toSubring),
              IsRegularSystemOfParameters s → ∀ x₀ ∈ s,
                ∀ r : centerSubring (W.comap (algebraMap E E')) A.toSubring → ℕ,
                  (∀ x ∈ s.erase x₀, r x < p) → (∃ x ∈ s.erase x₀, r x ≠ 0) →
                    ∀ z : E', z ∉ Set.range (algebraMap E E') →
                      algebraMap E E' ((x₀ * ∏ x ∈ s.erase x₀, x ^ r x :
                        centerSubring (W.comap (algebraMap E E')) A.toSubring) : E) = z ^ p →
                        HasRegularCenter k W (algebraMap E E' '' (A : Set E))

open scoped Classical in
/-- **Steps 5 to 8 of the toric step** (Volume 5, Lemma 4.3.12 of the handbook): the local ring of the toric chart is regular. Take the setting of `Singularity.ToricInseparableStep`: `trdeg_k E = n`, `E'/E` is purely inseparable of degree `p`, `A ⊆ W ∩ E` is an affine model of `E/k`, and `T_A` is a regular local ring. Then `ToricChartRegularAt p W A` holds. In words: for each regular system of parameters `x` of `T_A`, each relation `z ^ p = x z₀ * ∏ j ≠ z₀, x j ^ r j` with `z ∉ E` and `r j < p`, and each basis `B` of `ℤ ^ d` with the properties that Steps 1 to 3 give (`Singularity.exists_toric_chart_valuationSubring`), the ring `T = T_A[U_1, ..., U_d]` has a regular local ring at the centre of `W`.

The handbook proves it in Steps 4 to 8 of Lemma 4.3.12. There the local ring of `T` is the quotient of a regular local ring of `T_A[Y_1, ..., Y_d]` by the binomials `x_i - Y ^ (c_i)`, and these binomials are part of a regular system of parameters. The library proves it for each prime `p` in `Singularity.toricChartRegular_of_prime` (`Singularity/Valuation/ToricChartRegularProof.lean`). The Lean proof shows that the quotient is regular by a count of generators and a bound on the dimension. -/
def ToricChartRegular : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E') (A : Subalgebra k E),
        (∀ a ∈ A, a ∈ W.comap (algebraMap E E')) → IsAffineModel A →
          ∀ _ : IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring),
            ToricChartRegularAt p W A

open scoped Classical in
/-- **Steps 5 to 8 of the toric step for an algebraic residue field.** This is `ToricChartRegular p n k` for the valuations `W` with a residue field that is algebraic over `k` only.

The library proves it for each prime `p` in `Singularity.toricChartRegularResidueAlgebraic_of_prime` (`Singularity/Valuation/ToricChartRegularProof.lean`). -/
def ToricChartRegularResidueAlgebraic : Prop :=
  ∀ (E E' : Type u) [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'], Algebra.trdeg k E = n → finrank E E' = p → IsPurelyInseparable E E' →
      ∀ (W : ValuationSubring E'), IsResidueAlgebraic k W → ∀ (A : Subalgebra k E),
        (∀ a ∈ A, a ∈ W.comap (algebraMap E E')) → IsAffineModel A →
          ∀ _ : IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring),
            ToricChartRegularAt p W A

variable {p n k}

/-- The toric case for all valuations gives the toric case for the valuations with an algebraic residue field. -/
theorem toricInseparableStepResidueAlgebraic_of_toricInseparableStep
    (h : ToricInseparableStep.{u} p n k) : ToricInseparableStepResidueAlgebraic.{u} p n k :=
  fun E E' _ _ _ _ _ _ htr hfin hpi W _ => h E E' htr hfin hpi W

end Hypothesis

section RamifiedType

variable {k E E' : Type*} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E']
  [Algebra E E'] [IsScalarTower k E E']

open scoped Classical in
/-- **The monomial step for a form of the ramified type, from the toric case.** Take the setting of `Singularity.MonomialInseparableStep`: `E'/E` has prime degree `p` and characteristic `p`, `A ⊆ W ∩ E` is an affine model of `E/k` with `T_A` regular, `θ ∉ E` and `θ ^ p = f ∈ T_A`. Let `f = h ^ p + g ^ p * ∏ x ∈ s, x ^ a x` with `g ≠ 0`, `s` a regular system of parameters, `x₀ ∈ s` and `p ∤ a x₀`. Assume the toric case `htoric` for `s` and `x₀`. Then `W` has a regular centre on an affine model of `E'/k` that contains the image of `A`.

The reduction of the exponents gives `z ∉ E` with `z ^ p = x₀ * ∏ x ∈ s \ {x₀}, x ^ r x` and `r x < p`. If some `r x` with `x ≠ x₀` is not `0`, then `htoric` applies. Otherwise `z ^ p = x₀`, and `x₀ ∈ 𝔪 \ 𝔪 ^ 2`, so Proposition 4.3.11, case 2, applies (`Singularity.hasRegularCenter_insert_of_mem_maximalIdeal`). -/
theorem hasRegularCenter_of_eq_add_prod {W : ValuationSubring E'} {A : Subalgebra k E}
    (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E')) (hA : IsAffineModel A) {p : ℕ}
    (hp : p.Prime) [ExpChar E' p]
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    (hfin : finrank E E' = p) {θ : E'} (hθ : θ ∉ Set.range (algebraMap E E'))
    {f h g : centerSubring (W.comap (algebraMap E E')) A.toSubring}
    {s : Finset (centerSubring (W.comap (algebraMap E E')) A.toSubring)}
    {a : centerSubring (W.comap (algebraMap E E')) A.toSubring → ℕ}
    (hs : IsRegularSystemOfParameters s) (hg : g ≠ 0) (hf : algebraMap E E' (f : E) = θ ^ p)
    (hfs : f = h ^ p + g ^ p * ∏ x ∈ s, x ^ a x) {x₀ : centerSubring (W.comap (algebraMap E E'))
      A.toSubring} (hx₀ : x₀ ∈ s) (ha : ¬ p ∣ a x₀)
    (htoric : ∀ r : centerSubring (W.comap (algebraMap E E')) A.toSubring → ℕ,
      (∀ x ∈ s.erase x₀, r x < p) → (∃ x ∈ s.erase x₀, r x ≠ 0) →
        ∀ z : E', z ∉ Set.range (algebraMap E E') →
          algebraMap E E' ((x₀ * ∏ x ∈ s.erase x₀, x ^ r x :
            centerSubring (W.comap (algebraMap E E')) A.toSubring) : E) = z ^ p →
            HasRegularCenter k W (algebraMap E E' '' (A : Set E))) :
    HasRegularCenter k W (algebraMap E E' '' (A : Set E)) := by
  obtain ⟨r, z, hr, hz, hzy⟩ := exists_pow_eq_mul_prod_of_eq_add hp hθ hs hg hf hfs hx₀ ha
  by_cases h0 : ∃ x ∈ s.erase x₀, r x ≠ 0
  · exact htoric r (fun x _ => hr x) h0 z hz hzy
  · push Not at h0
    have h1 : ∏ x ∈ s.erase x₀, x ^ r x = 1 :=
      Finset.prod_eq_one fun x hx => by rw [h0 x hx, pow_zero]
    rw [h1, mul_one] at hzy
    exact (hasRegularCenter_insert_of_mem_maximalIdeal hAV hA hp hfin hz hzy
      (hs.mem_maximalIdeal hx₀) (hs.notMem_sq hx₀)).mono (Set.subset_insert _ _)

/-- **The toric case is a case of the monomial step.** Let `s` be a regular system of parameters of a local ring `R`, let `x₀ ∈ s`, and let `p` be a prime. Then `x₀ * ∏ x ∈ s \ {x₀}, x ^ r x` is monomial modulo `p`-th powers, with `h = 0`, `g = 1`, and the exponent `1` at `x₀`. -/
theorem isMonomialModPow_mul_prod {R : Type*} [CommRing R] [IsLocalRing R] [DecidableEq R]
    {p : ℕ} (hp : p.Prime)
    {s : Finset R} (hs : IsRegularSystemOfParameters s) {x₀ : R} (hx₀ : x₀ ∈ s) (r : R → ℕ) :
    IsMonomialModPow p (x₀ * ∏ x ∈ s.erase x₀, x ^ r x) := by
  refine isMonomialModPow_of_eq_add_prod (h := 0) (g := 1)
    (a := fun x => if x = x₀ then 1 else r x) hs one_ne_zero ?_
    ⟨x₀, hx₀, by simpa using hp.not_dvd_one⟩
  rw [zero_pow hp.ne_zero, one_pow, zero_add, one_mul,
    ← Finset.mul_prod_erase s (fun x => x ^ if x = x₀ then 1 else r x) hx₀]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]

end RamifiedType

section Model

variable {k E E' : Type*} [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E']
  [Algebra E E'] [IsScalarTower k E E']

/-- **Step 9 of the toric step: the model** (Volume 5, Lemma 4.3.12 of the handbook). Let `E'/E` have prime degree `p`, let `A ⊆ W ∩ E` be an affine model of `E/k`, and let `R = T_A`. Let `U_l ∈ W` for `l` in a finite type, let `T = R[U_l]` be the subring of `E'` generated by the image of `R` and the `U_l`, and let `z ∉ E` be a monomial in the `U_l` with exponents in `ℕ`. If the local ring of `T` at the centre of `W` is regular, then `W` has a regular centre on an affine model of `E'/k` that contains the image of `A`.

The model is `A'' = k[g, U_l]`, where `g` generates `A`. Its fraction field contains `E` and `z`, so it is `E(z) = E'`. The local rings of `A''` and of `T` at the centre of `W` are equal, because `A'' ⊆ T` and `T ⊆ T_{A''}`. -/
theorem hasRegularCenter_of_centerSubring_closure {W : ValuationSubring E'} {A : Subalgebra k E}
    (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E')) (hA : IsAffineModel A) {p : ℕ}
    (hp : p.Prime) (hfin : finrank E E' = p) {ι : Type*} [Fintype ι] {U : ι → E'}
    (hUW : ∀ l, U l ∈ W) {z : E'} (hz : z ∉ Set.range (algebraMap E E'))
    (hzU : ∃ c : ι → ℕ, z = ∏ l, U l ^ c l)
    (hreg : IsRegularLocalRing (centerSubring W (Subring.closure (algebraMap E E' ''
      (centerSubring (W.comap (algebraMap E E')) A.toSubring : Set E) ∪ Set.range U)))) :
    HasRegularCenter k W (algebraMap E E' '' (A : Set E)) := by
  classical
  set R := centerSubring (W.comap (algebraMap E E')) A.toSubring with hR
  set T : Subring E' := Subring.closure (algebraMap E E' '' (R : Set E) ∪ Set.range U) with hT
  have hUT : ∀ l, U l ∈ T := fun l => Subring.subset_closure (Or.inr ⟨l, rfl⟩)
  have hzT : z ∈ T := by
    obtain ⟨c, hc⟩ := hzU
    rw [hc]
    exact prod_mem fun l _ => pow_mem (hUT l) _
  obtain ⟨⟨s, hs⟩, hfrac⟩ := hA
  set S : Finset E' := s.image (algebraMap E E') ∪ Finset.univ.image U with hS
  set B : Subalgebra k E' := Algebra.adjoin k (S : Set E') with hB
  have hAB : ∀ a ∈ A, algebraMap E E' a ∈ B := by
    have hle : A ≤ B.comap (IsScalarTower.toAlgHom k E E') := by
      rw [← hs]
      refine Algebra.adjoin_le fun a ha => ?_
      exact Algebra.subset_adjoin
        (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
    exact fun a ha => hle ha
  have hUB : ∀ l, U l ∈ B := fun l => Algebra.subset_adjoin
    (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))))
  have hRW : ∀ a ∈ R, algebraMap E E' a ∈ W := fun a ha =>
    ValuationSubring.mem_comap.1 (mem_of_mem_centerSubring' (fun b hb => hAV b hb) ha)
  have hTW : ∀ t ∈ T, t ∈ W := by
    intro t ht
    have hle : T ≤ W.toSubring := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨a, ha, rfl⟩ | ⟨l, rfl⟩)
      · exact hRW a ha
      · exact hUW l
    exact hle ht
  -- `T` as a `k`-subalgebra of `E'`.
  let N : Subalgebra k E' :=
    { T with
      algebraMap_mem' := fun c => by
        rw [IsScalarTower.algebraMap_apply k E E']
        exact Subring.subset_closure (Or.inl ⟨_, le_centerSubring _ (A.algebraMap_mem c), rfl⟩) }
  have hBT : B.toSubring ≤ T := by
    have hBN : B ≤ N := by
      refine Algebra.adjoin_le fun w hw => ?_
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hw) with hw | hw
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
        have haA : a ∈ A := hs ▸ Algebra.subset_adjoin ha
        exact Subring.subset_closure (Or.inl ⟨a, le_centerSubring _ haA, rfl⟩)
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hw
        exact Subring.subset_closure (Or.inr ⟨l, rfl⟩)
    exact fun w hw => hBN hw
  have hTB : T ≤ centerSubring W B.toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨l, rfl⟩)
    · exact map_mem_centerSubring (fun b hb => hAB b hb) ha
    · exact le_centerSubring _ (hUB l)
  have heq : centerSubring W B.toSubring = centerSubring W T :=
    le_antisymm (centerSubring_mono hBT) (centerSubring_le hTB)
  -- The fraction field of `B` is `E'`.
  have hFtop : ∀ w : E', w ∈ IntermediateField.adjoin k (S : Set E') := by
    set F := IntermediateField.adjoin k (S : Set E')
    have hEF : ∀ e : E, algebraMap E E' e ∈ F := by
      intro e
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) e
      rw [map_div₀]
      exact F.div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ (hAB a a.2))
        (IntermediateField.algebra_adjoin_le_adjoin k _ (hAB b b.2))
    let F' : IntermediateField E E' := F.toSubfield.toIntermediateField hEF
    have hTF : T ≤ F.toSubfield.toSubring := by
      refine Subring.closure_le.2 ?_
      rintro _ (⟨a, -, rfl⟩ | ⟨l, rfl⟩)
      · exact hEF a
      · exact IntermediateField.algebra_adjoin_le_adjoin k _ (hUB l)
    have hzF' : z ∈ F' := hTF hzT
    intro w
    exact (adjoin_simple_le_iff.2 hzF')
      (adjoin_simple_eq_top_of_finrank_eq_prime hp hfin hz ▸ IntermediateField.mem_top)
  have hfracB : IsFractionRing B E' := by
    refine IsFractionRing.of_field B E' fun w => ?_
    obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 (hFtop w)
    exact ⟨⟨r, hr⟩, ⟨q, hq⟩, rfl⟩
  have hregB : IsRegularLocalRing (centerSubring W B.toSubring) :=
    IsRegularLocalRing.of_ringEquiv (RingEquiv.subringCongr heq.symm)
  refine (hasRegularCenter_iff_centerSubring W _).2
    ⟨B, fun b hb => hTW b (hBT hb), ⟨⟨S, rfl⟩, hfracB⟩, ?_, hregB⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hAB a ha

open scoped Classical in
/-- **The toric case from Steps 5 to 8** (Volume 5, Lemma 4.3.12 of the handbook). Take the setting of `Singularity.ToricInseparableStep` for one valuation `W` and one model `A`: `s` is a regular system of parameters of `R = T_A`, `x₀ ∈ s`, `r x < p` for `x ∈ s \ {x₀}`, and `z ∉ E` with `z ^ p = x₀ * ∏ x ∈ s \ {x₀}, x ^ r x`. If the chart of Steps 1 to 3 has a regular local ring (`Singularity.ToricChartRegularAt`), then `W` has a regular centre on an affine model of `E'/k` that contains the image of `A`.

The proof numbers `s` by `Fin d`, takes the chart of `Singularity.exists_toric_chart_valuationSubring` (Steps 1 to 4), applies `hchart` to it, and ends with Step 9 (`Singularity.hasRegularCenter_of_centerSubring_closure`). The condition `r x ≠ 0` for some `x` is not used. -/
theorem hasRegularCenter_of_toricChartRegularAt {W : ValuationSubring E'} {A : Subalgebra k E}
    (hAV : ∀ a ∈ A, a ∈ W.comap (algebraMap E E')) (hA : IsAffineModel A) {p : ℕ}
    (hp : p.Prime) (hfin : finrank E E' = p)
    [IsRegularLocalRing (centerSubring (W.comap (algebraMap E E')) A.toSubring)]
    (hchart : ToricChartRegularAt p W A)
    {s : Finset (centerSubring (W.comap (algebraMap E E')) A.toSubring)}
    (hs : IsRegularSystemOfParameters s) {x₀ : centerSubring (W.comap (algebraMap E E'))
      A.toSubring} (hx₀ : x₀ ∈ s) {r : centerSubring (W.comap (algebraMap E E')) A.toSubring → ℕ}
    (hr : ∀ x ∈ s.erase x₀, r x < p) {z : E'} (hz : z ∉ Set.range (algebraMap E E'))
    (hzp : algebraMap E E' ((x₀ * ∏ x ∈ s.erase x₀, x ^ r x :
      centerSubring (W.comap (algebraMap E E')) A.toSubring) : E) = z ^ p) :
    HasRegularCenter k W (algebraMap E E' '' (A : Set E)) := by
  set φ : centerSubring (W.comap (algebraMap E E')) A.toSubring →+* E' :=
    (algebraMap E E').comp (centerSubring (W.comap (algebraMap E E')) A.toSubring).subtype with hφ
  set d := s.card
  set e := s.equivFin
  set x : Fin d → centerSubring (W.comap (algebraMap E E')) A.toSubring :=
    fun i => (e.symm i : centerSubring (W.comap (algebraMap E E')) A.toSubring) with hx
  set z₀ : Fin d := e ⟨x₀, hx₀⟩ with hz₀
  set r' : Fin d → ℕ := fun i => r (x i) with hr'
  have hxz₀ : x z₀ = x₀ := by simp [hx, hz₀]
  have hinj : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  have himage : Finset.univ.image x = s := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [hx]⟩
  have hne : ∀ j, j ≠ z₀ → x j ≠ x₀ := fun j hj h => hj (hinj (h.trans hxz₀.symm))
  have hprod : ∏ j ∈ Finset.univ.erase z₀, x j ^ r' j = ∏ y ∈ s.erase x₀, y ^ r y := by
    refine Finset.prod_bij (fun j _ => x j) (fun j hj => Finset.mem_erase.2
        ⟨hne j (Finset.ne_of_mem_erase hj), (e.symm j).2⟩)
      (fun i _ j _ h => hinj h) (fun y hy => ⟨e ⟨y, Finset.mem_of_mem_erase hy⟩, ?_, ?_⟩)
      (fun j _ => rfl)
    · refine Finset.mem_erase.2 ⟨fun h => Finset.ne_of_mem_erase hy ?_, Finset.mem_univ _⟩
      have := congrArg (fun i => (e.symm i : centerSubring (W.comap (algebraMap E E')) A.toSubring)) h
      simpa [hz₀] using this
    · simp [hx]
  have hrel : algebraMap E E' ((x z₀ * ∏ j ∈ Finset.univ.erase z₀, x j ^ r' j :
      centerSubring (W.comap (algebraMap E E')) A.toSubring) : E) = z ^ p := by
    rw [hprod, hxz₀]
    exact hzp
  have hrlt : ∀ j, j ≠ z₀ → r' j < p := fun j hj =>
    hr _ (Finset.mem_erase.2 ⟨hne j hj, (e.symm j).2⟩)
  have hz0 : z ≠ 0 := fun h => hz ⟨0, by rw [h, map_zero]⟩
  have hxs : ∀ i, x i ∈ s := fun i => (e.symm i).2
  have hx0 : ∀ i, φ (x i) ≠ 0 := fun i => by
    simp only [hφ, RingHom.comp_apply, Subring.coe_subtype, ne_eq, map_eq_zero]
    exact fun h => hs.ne_zero_of_mem (hxs i) (Subtype.ext h)
  have hxlt : ∀ i, W.valuation (φ (x i)) < 1 := by
    intro i
    have hW : φ (x i) ∈ W := ValuationSubring.mem_comap.1
      (mem_of_mem_centerSubring' (fun b hb => hAV b hb) (x i).2)
    have hne1 : W.valuation (φ (x i)) ≠ 1 := fun h1 =>
      valuation_ne_one_of_mem_maximalIdeal (hs.mem_maximalIdeal (hxs i))
        ((valuation_comap_eq_one_iff W (algebraMap E E') _).2 h1)
    exact lt_of_le_of_ne ((W.valuation_le_one_iff _).2 hW) hne1
  set xu : Fin d → E'ˣ := fun i => Units.mk0 (φ (x i)) (hx0 i) with hxu
  set zu : E'ˣ := Units.mk0 z hz0 with hzu
  have hzu' : zu ^ p = xu z₀ * ∏ j ∈ Finset.univ.erase z₀, xu j ^ r' j := by
    ext
    simp only [hzu, hxu, Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_prod, Units.val_mk0]
    rw [← hrel]
    change φ (x z₀ * ∏ j ∈ Finset.univ.erase z₀, x j ^ r' j) = _
    rw [map_mul, map_prod]
    simp only [map_pow]
  obtain ⟨B, C, hBC, hCB, hBW, hz', hx', hzU, -⟩ :=
    exists_toric_chart_valuationSubring W r' z₀ hzu' hxlt
  have hupd : ∀ i, ((Function.update xu z₀ zu i : E'ˣ) : E') =
      Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i := by
    intro i
    by_cases hi : i = z₀
    · subst hi
      simp [hzu]
    · simp [Function.update_of_ne hi, hxu, hφ]
  have hU : ∀ a : Fin d → ℤ, ((toricMonomial (Function.update xu z₀ zu) a : E'ˣ) : E') =
      ∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ a i := by
    intro a
    simp only [toricMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, hupd]
  have hUW : ∀ l, (∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ B l i) ∈
      W := fun l => by
    rw [← hU (B l)]
    exact hBW l
  have hreg := hchart d x hinj (himage ▸ hs) z₀ r' hrlt z hz hrel B C hBC hCB hUW hz' hx'
  have hz2 := congrArg Units.val hzU
  rw [Units.coe_prod] at hz2
  simp only [Units.val_pow_eq_pow_val, hU] at hz2
  rw [hzu, Units.val_mk0] at hz2
  exact hasRegularCenter_of_centerSubring_closure hAV hA hp hfin
    (U := fun l => ∏ i, Function.update (fun j => algebraMap E E' (x j : E)) z₀ z i ^ B l i)
    hUW hz ⟨_, hz2⟩ hreg

end Model

section Equivalence

variable {p n : ℕ} {k : Type v} [Field k]

/-- **The monomial step from the toric case.** Let `p` be a prime and let `k` have characteristic `p`. Then the toric case `ToricInseparableStep p n k` gives the monomial step `MonomialInseparableStep p n k` (Volume 5, Theorem 4.3.14 of the handbook, from Lemma 4.3.12). The residual type is `Singularity.hasRegularCenter_of_eq_add_unit`, and the ramified type is `Singularity.hasRegularCenter_of_eq_add_prod`. -/
theorem monomialInseparableStep_of_toricInseparableStep [hp : Fact p.Prime] [CharP k p]
    (htoric : ToricInseparableStep.{u} p n k) : MonomialInseparableStep.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W A hAV hA hreg θ hθ f hf hmono
  have : CharP E' p := charP_of_injective_algebraMap (algebraMap k E').injective p
  have : ExpChar E' p := ExpChar.prime hp.out
  rcases hmono.exists_eq_add_prod_or hp.out with
    ⟨h, g, s, a, hs, hg, hfs, x₀, hx₀, ha⟩ | ⟨h, g, u, -, hg, hfu, hres⟩
  · exact hasRegularCenter_of_eq_add_prod hAV hA hp.out hfin hθ hs hg hf hfs hx₀ ha
      (htoric E E' htr hfin hpi W A hAV hA hreg s hs x₀ hx₀)
  · exact hasRegularCenter_of_eq_add_unit hAV hA hp.out hfin hθ hf hg hfu hres

/-- **The monomial step from the toric case, for an algebraic residue field.** Let `p` be a prime and let `k` have characteristic `p`. Then `ToricInseparableStepResidueAlgebraic p n k` gives `MonomialInseparableStepResidueAlgebraic p n k`. -/
theorem monomialInseparableStepResidueAlgebraic_of_toric [hp : Fact p.Prime] [CharP k p]
    (htoric : ToricInseparableStepResidueAlgebraic.{u} p n k) :
    MonomialInseparableStepResidueAlgebraic.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW A hAV hA hreg θ hθ f hf hmono
  have : CharP E' p := charP_of_injective_algebraMap (algebraMap k E').injective p
  have : ExpChar E' p := ExpChar.prime hp.out
  rcases hmono.exists_eq_add_prod_or hp.out with
    ⟨h, g, s, a, hs, hg, hfs, x₀, hx₀, ha⟩ | ⟨h, g, u, -, hg, hfu, hres⟩
  · exact hasRegularCenter_of_eq_add_prod hAV hA hp.out hfin hθ hs hg hf hfs hx₀ ha
      (htoric E E' htr hfin hpi W hW A hAV hA hreg s hs x₀ hx₀)
  · exact hasRegularCenter_of_eq_add_unit hAV hA hp.out hfin hθ hf hg hfu hres

open scoped Classical in
/-- **The toric case from the monomial step.** For a prime `p`, the monomial step `MonomialInseparableStep p n k` gives the toric case `ToricInseparableStep p n k`. Put `θ = z` and `f = x₀ * ∏ x ∈ s \ {x₀}, x ^ r x`, which is monomial modulo `p`-th powers by `Singularity.isMonomialModPow_mul_prod`. So the two hypotheses are equivalent. -/
theorem toricInseparableStep_of_monomialInseparableStep (hp : p.Prime)
    (hmono : MonomialInseparableStep.{u} p n k) : ToricInseparableStep.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W A hAV hA hreg s hs x₀ hx₀ r _ _ z hz hzp
  exact hmono E E' htr hfin hpi W A hAV hA hreg z hz _ hzp (isMonomialModPow_mul_prod hp hs hx₀ r)

open scoped Classical in
/-- **The toric case from the monomial step, for an algebraic residue field.** For a prime `p`, `MonomialInseparableStepResidueAlgebraic p n k` gives `ToricInseparableStepResidueAlgebraic p n k`. So the two hypotheses are equivalent. -/
theorem toricInseparableStepResidueAlgebraic_of_monomial (hp : p.Prime)
    (hmono : MonomialInseparableStepResidueAlgebraic.{u} p n k) :
    ToricInseparableStepResidueAlgebraic.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW A hAV hA hreg s hs x₀ hx₀ r _ _ z hz hzp
  exact hmono E E' htr hfin hpi W hW A hAV hA hreg z hz _ hzp
    (isMonomialModPow_mul_prod hp hs hx₀ r)

/-- **The two hypotheses are equivalent.** For a prime `p` and a field `k` of characteristic `p`, `MonomialInseparableStepResidueAlgebraic p n k` holds if and only if `ToricInseparableStepResidueAlgebraic p n k` holds. -/
theorem monomialInseparableStepResidueAlgebraic_iff_toric [Fact p.Prime] [CharP k p] :
    MonomialInseparableStepResidueAlgebraic.{u} p n k ↔
      ToricInseparableStepResidueAlgebraic.{u} p n k :=
  ⟨toricInseparableStepResidueAlgebraic_of_monomial Fact.out,
    monomialInseparableStepResidueAlgebraic_of_toric⟩

/-- **The toric case from Steps 5 to 8.** The hypothesis `ToricChartRegular p n k` gives `ToricInseparableStep p n k`, for a prime `p`. Steps 1 to 4 and Step 9 of Lemma 4.3.12 are proved (`Singularity.hasRegularCenter_of_toricChartRegularAt`). -/
theorem toricInseparableStep_of_toricChartRegular (hp : p.Prime)
    (hchart : ToricChartRegular.{u} p n k) : ToricInseparableStep.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W A hAV hA hreg s hs x₀ hx₀ r hr _ z hz hzp
  exact hasRegularCenter_of_toricChartRegularAt hAV hA hp hfin
    (hchart E E' htr hfin hpi W A hAV hA hreg) hs hx₀ hr hz hzp

/-- **The toric case from Steps 5 to 8, for an algebraic residue field.** The hypothesis `ToricChartRegularResidueAlgebraic p n k` gives `ToricInseparableStepResidueAlgebraic p n k`, for a prime `p`. -/
theorem toricInseparableStepResidueAlgebraic_of_toricChartRegular (hp : p.Prime)
    (hchart : ToricChartRegularResidueAlgebraic.{u} p n k) :
    ToricInseparableStepResidueAlgebraic.{u} p n k := by
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW A hAV hA hreg s hs x₀ hx₀ r hr _ z hz hzp
  exact hasRegularCenter_of_toricChartRegularAt hAV hA hp hfin
    (hchart E E' htr hfin hpi W hW A hAV hA hreg) hs hx₀ hr hz hzp

/-- **The monomial step from Steps 5 to 8 of the toric step.** Let `p` be a prime and let `k` have characteristic `p`. Then `ToricChartRegularResidueAlgebraic p n k` gives `MonomialInseparableStepResidueAlgebraic p n k`. The other steps of the handbook proof of Theorem 4.3.14 are proved in Lean: the two types of Lemma 4.3.7, part 1, in `Singularity/Valuation/MonomialNormalForm.lean`, the residual type and Proposition 4.3.11, case 2, in `Singularity/Valuation/MonomialEndCases.lean`, and the rest in this file. -/
theorem monomialInseparableStepResidueAlgebraic_of_toricChartRegular [hp : Fact p.Prime]
    [CharP k p] (hchart : ToricChartRegularResidueAlgebraic.{u} p n k) :
    MonomialInseparableStepResidueAlgebraic.{u} p n k :=
  monomialInseparableStepResidueAlgebraic_of_toric
    (toricInseparableStepResidueAlgebraic_of_toricChartRegular hp.out hchart)

end Equivalence

section Reduction

/-- **Resolution in dimension 4 from Problem W and the toric case.** This is `resolutionDimFourCharP_of_problemW_residueAlgebraic` with the hypothesis `MonomialInseparableStepResidueAlgebraic p 4 k` replaced by the toric case `ToricInseparableStepResidueAlgebraic p 4 k`. The two hypotheses are equivalent (`Singularity.monomialInseparableStepResidueAlgebraic_iff_toric`). The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_toric
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (htoric : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ToricInseparableStepResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_residueAlgebraic hW hout htem
    (fun p hp k _ _ _ =>
      haveI : Fact p.Prime := ⟨hp⟩
      monomialInseparableStepResidueAlgebraic_of_toric (htoric p hp k))
    hperf htwo hthree hpatch

/-- **Resolution in dimension 4 from Problem W and Steps 5 to 8 of the toric step.** This is `resolutionDimFourCharP_of_problemW_residueAlgebraic` with the hypothesis `MonomialInseparableStepResidueAlgebraic p 4 k` replaced by `ToricChartRegularResidueAlgebraic p 4 k`: the local ring of the toric chart of Lemma 4.3.12 is regular. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_toricChart
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hchart : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ToricChartRegularResidueAlgebraic.{u} p 4 k)
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_toric hW hout htem
    (fun p hp k _ _ _ => toricInseparableStepResidueAlgebraic_of_toricChartRegular hp (hchart p hp k))
    hperf htwo hthree hpatch

end Reduction

end Singularity
