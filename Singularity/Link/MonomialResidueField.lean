/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Module
import Singularity.Link.MonomialValueGroup
import Singularity.Link.RankOne
import Singularity.Link.ValuationRing

/-!
# The residue field of a monomial valuation

This file proves part (4) of Theorem 7.2.3 of Volume 10. Let `R` be a regular local ring
containing a field, with a regular system of parameters `z_1, ..., z_d`, let `α ∈ ℝ^d` with
`α ≥ 0`, let `P = {i : α_i > 0}`, `𝔭_α = (z_i : i ∈ P)` and `S = R_{𝔭_α}`, and let `v_α` be the
monomial valuation on the fraction field `L` of `S` of Theorem 7.2.3(2)
(`Singularity.monomialAbsoluteValue`), with valuation ring `O_v`. Part (4) says that the residue
field `κ_v` of `v_α` is purely transcendental over `κ(𝔭_α)`: if `γ_1, ..., γ_n` is a basis of the
lattice `Λ = {γ ∈ ℤ^P : ⟨α, γ⟩ = 0}`, then `κ_v = κ(𝔭_α)(Z^{γ_1}, ..., Z^{γ_n})` with the residues
`Z^{γ_j}` of the Laurent monomials `z^{γ_j}` algebraically independent. Moreover
`n + dim_ℚ ∑ ℚ α_i = #P`.

The proof is Step 6 of the book.

* Generation. Every `w ∈ O_v` is a quotient `a / b` with `a, b ∈ S`. If `z^β` is a monomial of
  least weight `m` of `b`, then `a` and `b` lie in the ideal `I_m` of Definition 7.2.1, and for
  every monomial `z^β'` of weight at least `m` the quotient `z^β' / z^β` is a unit of `S` times a
  Laurent monomial `z^γ` with `γ ∈ ℤ^P` of weight `⟨α, γ⟩ ≥ 0`. Its residue is `Z^γ` if the
  weight is `0`, that is `γ ∈ Λ`, and `0` otherwise
  (`Singularity.adjoin_range_weightLatticeResidue_eq_top`).
* Independence. A relation `∑_γ c̄_γ Z^γ = 0` over `κ(𝔭_α)` with distinct `γ ∈ Λ` and units
  `c_γ ∈ S` becomes, after clearing denominators and multiplying by a monomial, an element
  `∑_γ r_γ z^{η_γ}` of `R` with `r_γ ∉ 𝔭_α` and distinct exponents `η_γ` supported on `P`, all of
  the same weight `m`. The expansion of each `r_γ` in `R̂ = K[[z]]` has a monomial of weight `0`,
  which involves no variable of `P`, so the sum has a monomial of weight `m` and its value is
  `e^{-m}` (`Singularity.isMinWeight_sum_mul_prod_pow`). Hence `|∑_γ c_γ z^γ|_α = 1` and the
  relation is trivial (`Singularity.linearIndependent_weightLatticeResidue`).
* Rank. The map `ℚ^P → ℝ`, `q ↦ ∑ q_i α_i`, has image `∑ ℚ α_i` and kernel `ℚ ⊗ Λ`
  (`Singularity.finrank_weightLattice_add_finrank_span`).

## Main results

* `Singularity.weightLattice`: the lattice `Λ = {γ ∈ ℤ^P : ⟨α, γ⟩ = 0}`.
* `Singularity.weightLatticeResidue`: the residue `Z^γ ∈ κ_v` of the Laurent monomial `z^γ`.
* `Singularity.isTranscendenceBasis_weightLatticeResidue`,
  `Singularity.adjoin_weightLatticeResidue_basis_eq_top`: Theorem 7.2.3(4), the residues of a
  basis of `Λ` form a transcendence basis of `κ_v` over `κ(𝔭_α)` that generates `κ_v`, so `κ_v` is
  purely transcendental over `κ(𝔭_α)`.
* `Singularity.trdeg_residueField_monomialValuationSubring`: `trdeg κ_v = rank Λ`.
* `Singularity.trdeg_add_finrank_span_value_group`: Theorem 7.2.3(4), the transcendence degree
  of `κ_v` plus the rational rank of the value group is `#P`.

The book writes `e = dim S`, which is `#P` since `z_i` for `i ∈ P` is a regular system of
parameters of `S`. That identification is not formalized here, so the count is stated with `#P`.
-/

open IsLocalRing MvPowerSeries

namespace Singularity

section Lattice

variable {ι : Type*} [Fintype ι] (α : ι → ℝ)

/-- The weight `⟨α, γ⟩ = ∑_{i ∈ P} γ_i α_i` of an integer vector `γ ∈ ℤ^P`, where
`P = {i : α_i > 0}`. -/
noncomputable def latticeWeight : ({i // 0 < α i} → ℤ) →ₗ[ℤ] ℝ :=
  Fintype.linearCombination ℤ fun i => α i

theorem latticeWeight_apply (γ : {i // 0 < α i} → ℤ) :
    latticeWeight α γ = ∑ i, (γ i : ℝ) * α i := by
  simp only [latticeWeight, Fintype.linearCombination_apply, zsmul_eq_mul]

/-- The lattice `Λ = {γ ∈ ℤ^P : ⟨α, γ⟩ = 0}` of Step 6 of the proof of Theorem 7.2.3 of
Volume 10. -/
noncomputable def weightLattice : Submodule ℤ ({i // 0 < α i} → ℤ) :=
  LinearMap.ker (latticeWeight α)

theorem mem_weightLattice {γ : {i // 0 < α i} → ℤ} :
    γ ∈ weightLattice α ↔ ∑ i, (γ i : ℝ) * α i = 0 := by
  rw [weightLattice, LinearMap.mem_ker, latticeWeight_apply]

/-- Step 6 of the proof of Theorem 7.2.3 of Volume 10: `rank Λ + dim_ℚ ∑ ℚ α_i = #P`. The map
`ℚ^P → ℝ`, `q ↦ ∑ q_i α_i`, has image `∑ ℚ α_i`, and a basis of `Λ` is a basis of its kernel. -/
theorem finrank_weightLattice_add_finrank_span (hα : 0 ≤ α) :
    Module.finrank ℤ (weightLattice α) + Module.finrank ℚ (Submodule.span ℚ (Set.range α)) =
      Fintype.card {i // 0 < α i} := by
  set ψ := Fintype.linearCombination ℚ fun i : {i // 0 < α i} => α i
  have hψ (q : {i // 0 < α i} → ℚ) : ψ q = ∑ i, (q i : ℝ) * α i := by
    simp only [ψ, Fintype.linearCombination_apply, Rat.smul_def]
  have hr : LinearMap.range ψ = Submodule.span ℚ (Set.range α) := by
    rw [Fintype.range_linearCombination]
    refine le_antisymm (Submodule.span_mono (Set.range_subset_iff.2 fun i => ⟨i, rfl⟩))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_))
    by_cases hi : 0 < α i
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [SetLike.mem_coe, le_antisymm (not_lt.1 hi) (hα i)]
      exact zero_mem _
  let b := Module.Free.chooseBasis ℤ (weightLattice α)
  let c : weightLattice α →ₗ[ℤ] {i // 0 < α i} → ℚ :=
    ((Algebra.linearMap ℤ ℚ).compLeft _).comp (weightLattice α).subtype
  have hc (γ : weightLattice α) (i : {i // 0 < α i}) :
      c γ i = ((γ : {i // 0 < α i} → ℤ) i : ℚ) := by
    simp [c]
  have hli : LinearIndependent ℚ (c ∘ b) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' c ?_)
    refine LinearMap.ker_eq_bot.2 fun γ γ' h => Subtype.ext (funext fun i => ?_)
    have := congrFun h i
    rw [hc, hc] at this
    exact_mod_cast this
  have hk : LinearMap.ker ψ = Submodule.span ℚ (Set.range (c ∘ b)) := by
    refine le_antisymm (fun q hq => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    · rw [LinearMap.mem_ker, hψ] at hq
      obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
      choose γ hγ using fun i => RingHom.mem_rangeS.1 (hN i)
      have hγ' (i : {i // 0 < α i}) : (γ i : ℝ) = ((N : ℤ) : ℝ) * (q i : ℝ) := by
        have h := congrArg (fun x : ℚ => (x : ℝ)) (hγ i)
        simpa [zsmul_eq_mul] using h
      have hγΛ : γ ∈ weightLattice α := by
        rw [mem_weightLattice]
        simp_rw [hγ', mul_assoc, ← Finset.mul_sum, hq, mul_zero]
      have hmem : c ⟨γ, hγΛ⟩ ∈ Submodule.span ℚ (Set.range (c ∘ b)) := by
        have h := Submodule.apply_mem_span_image_of_mem_span c (b.mem_span ⟨γ, hγΛ⟩)
        rw [← Set.range_comp] at h
        exact Submodule.span_le_restrictScalars ℤ ℚ _ h
      have hN0 : ((N : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero N.2)
      have hq' : q = ((N : ℤ) : ℚ)⁻¹ • c ⟨γ, hγΛ⟩ := by
        funext i
        rw [Pi.smul_apply, hc, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hN0]
        have h := hγ i
        simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
        exact h.symm
      rw [hq']
      exact Submodule.smul_mem _ _ hmem
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hψ]
      have h := (mem_weightLattice α).1 (b j).2
      simpa [hc] using h
  have hk' : Module.finrank ℤ (weightLattice α) = Module.finrank ℚ (LinearMap.ker ψ) := by
    rw [hk, finrank_span_eq_card hli, Module.finrank_eq_card_chooseBasisIndex]
  rw [hk', ← hr, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

end Lattice

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A monomial of weight `0` involves only the variables `z_i` with `α_i = 0`. -/
theorem eq_zero_of_exponentWeight_eq_zero [Fintype ι] {α : ι → ℝ} (hα : 0 ≤ α) {β : ι → ℕ}
    (h : exponentWeight α β = 0) {i : ι} (hi : 0 < α i) : β i = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hα j)
    (Nat.cast_nonneg (β j))).1 h i (Finset.mem_univ i)
  exact_mod_cast (mul_eq_zero.1 h1).resolve_left hi.ne'

/-- The weight of a monomial only involves the variables `z_i` with `α_i > 0`. -/
theorem sum_subtype_eq_exponentWeight {α : ι → ℝ} (hα : 0 ≤ α) (β : ι → ℕ) :
    ∑ i : {i // 0 < α i}, (β i : ℝ) * α i = exponentWeight α β := by
  have h0 : ∑ i : {i // ¬0 < α i}, α i * β i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [le_antisymm (not_lt.1 i.2) (hα i), zero_mul]
  rw [exponentWeight, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < α i), h0, add_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

section Completion

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {z : ι → R} {α : ι → ℝ}

/-- Step 6 of the proof of Theorem 7.2.3 of Volume 10: let the exponents `η_t` be distinct,
supported on `P = {i : α_i > 0}` and all of weight `m`, and let `r_t ∉ 𝔭_α`. Then `m` is the
least weight of a monomial of the expansion of `∑_t r_t z^{η_t}` in `R̂ = K[[z]]`. The expansion of
`r_{t₀}` has a monomial `X^ε` of weight `0`, so `ε` vanishes on `P`, and `X^{ε + η_{t₀}}` occurs
only in the term `t₀`. -/
theorem isMinWeight_sum_mul_prod_pow {K : Type*} [Field K] (hα : 0 ≤ α)
    (φ : MvPowerSeries ι K ≃+* AdicCompletion (maximalIdeal R) R)
    (hφ : ∀ i, φ (X i) = algebraMap R _ (z i)) {κ : Type*} {T : Finset κ} (hT : T.Nonempty)
    {η : κ → ι →₀ ℕ} (hη : Set.InjOn η T) (hP : ∀ t ∈ T, ∀ i, ¬0 < α i → η t i = 0) {m : ℝ}
    (hm : ∀ t ∈ T, exponentWeight α (η t) = m) {r : κ → R}
    (hr : ∀ t ∈ T, r t ∉ weightPrime z α) :
    IsMinWeight α (φ.symm (algebraMap R _ (∑ t ∈ T, r t * ∏ i, z i ^ η t i))) m := by
  classical
  set F := fun t => φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) (r t))
  have hsum : φ.symm (algebraMap R _ (∑ t ∈ T, r t * ∏ i, z i ^ η t i)) =
      ∑ t ∈ T, F t * monomial (η t) 1 := by
    simp only [map_sum, map_mul, map_prod, map_pow, ← hφ, RingEquiv.symm_apply_apply,
      prod_X_pow_eq_monomial, F]
  have hcoeff (μ : ι →₀ ℕ) : coeff μ (∑ t ∈ T, F t * monomial (η t) 1) =
      ∑ t ∈ T, if η t ≤ μ then coeff (μ - η t) (F t) else 0 := by
    simp only [map_sum, coeff_mul_monomial, mul_one]
  rw [hsum]
  refine ⟨?_, fun μ hμ => ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hT
    have h := hr t₀ ht₀
    rw [mem_weightPrime_iff_coeff hα φ hφ] at h
    push Not at h
    obtain ⟨ε, hε, hεw⟩ := h
    have hε0 : exponentWeight α ε = 0 := le_antisymm hεw (exponentWeight_nonneg hα ε)
    refine ⟨ε + η t₀, ?_, by rw [exponentWeight_finsupp_add, hε0, hm t₀ ht₀, zero_add]⟩
    rw [hcoeff, Finset.sum_eq_single t₀ (fun t ht hne => ?_) (fun h => absurd ht₀ h),
      ite_eq_left le_add_self, add_tsub_cancel_right]
    · exact hε
    rw [ite_eq_right]
    intro hle
    have hle' : η t ≤ η t₀ := Finsupp.le_def.2 fun i => by
      by_cases hi : 0 < α i
      · have h1 := Finsupp.le_def.1 hle i
        rwa [Finsupp.add_apply, eq_zero_of_exponentWeight_eq_zero hα hε0 hi, zero_add] at h1
      · rw [hP t ht i hi]
        exact Nat.zero_le _
    have hw : exponentWeight α ⇑(η t₀ - η t) = 0 := by
      have h1 := exponentWeight_finsupp_add α (η t₀ - η t) (η t)
      rw [tsub_add_cancel_of_le hle', hm t ht, hm t₀ ht₀] at h1
      linarith
    refine hne (hη ht ht₀ (le_antisymm hle' (Finsupp.le_def.2 fun i => ?_)))
    by_cases hi : 0 < α i
    · have h1 := eq_zero_of_exponentWeight_eq_zero hα hw hi
      rw [Finsupp.tsub_apply] at h1
      omega
    · rw [hP t₀ ht₀ i hi]
      exact Nat.zero_le _
  · rw [hcoeff] at hμ
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    split_ifs at hne with hle
    · rw [← hm t ht, ← tsub_add_cancel_of_le hle, exponentWeight_finsupp_add]
      exact le_add_of_nonneg_left (exponentWeight_nonneg hα _)
    · exact absurd rfl hne

variable [(weightPrime z α).IsPrime] {L : Type*} [Field L]
  [Algebra (Localization.AtPrime (weightPrime z α)) L]
  [IsFractionRing (Localization.AtPrime (weightPrime z α)) L]

/-- An element `f` of `S` with `|f|_α ≤ e^{-t}` lies in the ideal `I_t` of Definition 7.2.1. -/
theorem mem_monomialIdeal_of_monomialSeminorm_le (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {f : Localization.AtPrime (weightPrime z α)} {t : ℝ}
    (h : monomialSeminorm z α hα hexp f ≤ Real.exp (-t)) :
    f ∈ monomialIdeal (algebraMap R (Localization.AtPrime (weightPrime z α)) ∘ z) α t := by
  obtain ⟨φ, hφ⟩ := id hexp
  rcases eq_or_ne f 0 with rfl | hf
  · exact zero_mem _
  obtain ⟨-, -, m, -, -, -, hmem, -, hn⟩ := exists_monomialOrder_eq hα φ hφ hf
  rw [monomialSeminorm_apply, hn, Real.exp_le_exp, neg_le_neg_iff] at h
  exact (hmem t).2 h

theorem algebraMap_algebraMap_ne_zero (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) (i : ι) :
    algebraMap _ L (algebraMap R (Localization.AtPrime (weightPrime z α)) (z i)) ≠ 0 := by
  intro h
  have h1 := monomialAbsoluteValue_algebraMap_apply_eq_exp (L := L) hα hexp i
  rw [h, map_zero] at h1
  exact (Real.exp_pos _).ne h1

variable (z α L) in
/-- The Laurent monomial `z^γ = ∏_{i ∈ P} z_i^{γ_i}` in the fraction field `L`, for
`γ ∈ ℤ^P`. -/
noncomputable def weightMonomial (γ : {i // 0 < α i} → ℤ) : L :=
  ∏ i : {i // 0 < α i},
    algebraMap _ L (algebraMap R (Localization.AtPrime (weightPrime z α)) (z i)) ^ γ i

omit [IsLocalRing R] [IsNoetherianRing R]
  [IsFractionRing (Localization.AtPrime (weightPrime z α)) L] in
theorem weightMonomial_zero : weightMonomial z α L 0 = 1 := by
  simp [weightMonomial]

theorem weightMonomial_add (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (γ γ' : {i // 0 < α i} → ℤ) :
    weightMonomial z α L (γ + γ') = weightMonomial z α L γ * weightMonomial z α L γ' := by
  simp only [weightMonomial, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (algebraMap_algebraMap_ne_zero hα hexp i) _ _

theorem weightMonomial_sub (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (γ γ' : {i // 0 < α i} → ℤ) :
    weightMonomial z α L (γ - γ') = weightMonomial z α L γ / weightMonomial z α L γ' := by
  simp only [weightMonomial, Pi.sub_apply, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (algebraMap_algebraMap_ne_zero hα hexp i) _ _

/-- `|z^γ|_α = e^{-⟨α, γ⟩}`. -/
theorem monomialAbsoluteValue_weightMonomial (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (γ : {i // 0 < α i} → ℤ) :
    monomialAbsoluteValue z α L hα hexp (weightMonomial z α L γ) =
      Real.exp (-∑ i, (γ i : ℝ) * α i) := by
  simp only [weightMonomial, map_prod, map_zpow₀,
    monomialAbsoluteValue_algebraMap_apply_eq_exp hα hexp, ← Real.rpow_intCast, ← Real.exp_mul,
    ← Real.exp_sum, ← Finset.sum_neg_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)

variable (z α L) in
/-- The valuation ring `O_v ⊆ L` of the monomial valuation `v_α`. -/
noncomputable def monomialValuationSubring (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    ValuationSubring L :=
  (absValuation (monomialAbsoluteValue z α L hα hexp)
    (isNonarchimedean_monomialAbsoluteValue hα hexp)).valuationSubring

theorem mem_monomialValuationSubring {hα : 0 ≤ α} {hexp : HasPowerSeriesExpansion z} {w : L} :
    w ∈ monomialValuationSubring z α L hα hexp ↔ monomialAbsoluteValue z α L hα hexp w ≤ 1 :=
  mem_valuationSubring_absValuation _ _

theorem mem_maximalIdeal_monomialValuationSubring {hα : 0 ≤ α}
    {hexp : HasPowerSeriesExpansion z} (y : monomialValuationSubring z α L hα hexp) :
    y ∈ maximalIdeal (monomialValuationSubring z α L hα hexp) ↔
      monomialAbsoluteValue z α L hα hexp y < 1 := by
  have h := valuation_lt_one_iff_mem_maximalIdeal (absValuation
    (monomialAbsoluteValue z α L hα hexp) (isNonarchimedean_monomialAbsoluteValue hα hexp)) y
  rw [← NNReal.coe_lt_coe, coe_absValuation, NNReal.coe_one] at h
  exact h.symm

theorem weightMonomial_mem (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {γ : {i // 0 < α i} → ℤ} (hγ : 0 ≤ ∑ i, (γ i : ℝ) * α i) :
    weightMonomial z α L γ ∈ monomialValuationSubring z α L hα hexp := by
  rw [mem_monomialValuationSubring, monomialAbsoluteValue_weightMonomial, Real.exp_le_one_iff,
    neg_nonpos]
  exact hγ

variable (z α L) in
/-- The inclusion `S → O_v`: the valuation `v_α` is at most `1` on `S`. -/
noncomputable def toMonomialValuationSubring (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    Localization.AtPrime (weightPrime z α) →+* monomialValuationSubring z α L hα hexp :=
  (algebraMap _ L).codRestrict (monomialValuationSubring z α L hα hexp) fun x =>
    mem_monomialValuationSubring.2 (monomialAbsoluteValue_dominates hα hexp x).1

theorem coe_toMonomialValuationSubring {hα : 0 ≤ α} {hexp : HasPowerSeriesExpansion z}
    (x : Localization.AtPrime (weightPrime z α)) :
    (toMonomialValuationSubring z α L hα hexp x : L) = algebraMap _ L x :=
  rfl

/-- `O_v` dominates `S`: the maximal ideal of `S` lies in that of `O_v`. -/
instance {hα : 0 ≤ α} {hexp : HasPowerSeriesExpansion z} :
    IsLocalHom (toMonomialValuationSubring z α L hα hexp) where
  map_nonunit x hx := by
    by_contra h
    have h1 : toMonomialValuationSubring z α L hα hexp x ∈ maximalIdeal _ :=
      (mem_maximalIdeal_monomialValuationSubring _).2
        ((monomialAbsoluteValue_dominates hα hexp x).2.2 ((mem_maximalIdeal _).2 h))
    exact (mem_maximalIdeal _).1 h1 hx

/-- The residue field `κ_v` of `v_α` is an extension of `κ(𝔭_α)`. -/
noncomputable instance {hα : 0 ≤ α} {hexp : HasPowerSeriesExpansion z} :
    Algebra (ResidueField (Localization.AtPrime (weightPrime z α)))
      (ResidueField (monomialValuationSubring z α L hα hexp)) :=
  (ResidueField.map (toMonomialValuationSubring z α L hα hexp)).toAlgebra

theorem algebraMap_residue_monomialValuationSubring {hα : 0 ≤ α}
    {hexp : HasPowerSeriesExpansion z} (x : Localization.AtPrime (weightPrime z α)) :
    algebraMap (ResidueField (Localization.AtPrime (weightPrime z α)))
        (ResidueField (monomialValuationSubring z α L hα hexp)) (residue _ x) =
      residue _ (toMonomialValuationSubring z α L hα hexp x) :=
  rfl

variable (z α L) in
/-- The residue `Z^γ ∈ κ_v` of the Laurent monomial `z^γ` for `γ ∈ Λ`, which has value `1`. -/
noncomputable def weightLatticeResidue (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (γ : weightLattice α) : ResidueField (monomialValuationSubring z α L hα hexp) :=
  residue _ ⟨weightMonomial z α L γ,
    weightMonomial_mem hα hexp ((mem_weightLattice α).1 γ.2).ge⟩

theorem weightLatticeResidue_zero (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    weightLatticeResidue z α L hα hexp 0 = 1 := by
  rw [weightLatticeResidue, ← map_one (residue _)]
  exact congrArg _ (Subtype.ext weightMonomial_zero)

theorem weightLatticeResidue_add (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (γ γ' : weightLattice α) :
    weightLatticeResidue z α L hα hexp (γ + γ') =
      weightLatticeResidue z α L hα hexp γ * weightLatticeResidue z α L hα hexp γ' := by
  rw [weightLatticeResidue, weightLatticeResidue, weightLatticeResidue, ← map_mul]
  exact congrArg _ (Subtype.ext (weightMonomial_add hα hexp _ _))

theorem weightLatticeResidue_neg (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (γ : weightLattice α) :
    weightLatticeResidue z α L hα hexp (-γ) = (weightLatticeResidue z α L hα hexp γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← weightLatticeResidue_add, neg_add_cancel, weightLatticeResidue_zero])

/-- Step 6 of the proof of Theorem 7.2.3 of Volume 10: for `γ ∈ ℤ^P` of weight `⟨α, γ⟩ ≥ 0`, the
residue of `z^γ` is `Z^γ` if the weight is `0` and `0` otherwise. -/
theorem residue_weightMonomial_mem_adjoin (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {γ : {i // 0 < α i} → ℤ} (hγ : 0 ≤ ∑ i, (γ i : ℝ) * α i) :
    residue _ (⟨weightMonomial z α L γ, weightMonomial_mem hα hexp hγ⟩ :
        monomialValuationSubring z α L hα hexp) ∈
      IntermediateField.adjoin (ResidueField (Localization.AtPrime (weightPrime z α)))
        (Set.range (weightLatticeResidue z α L hα hexp)) := by
  rcases hγ.eq_or_lt with h | h
  · exact IntermediateField.subset_adjoin _ _
      (Set.mem_range_self (⟨γ, (mem_weightLattice α).2 h.symm⟩ : weightLattice α))
  · rw [(residue_eq_zero_iff _).2]
    · exact zero_mem _
    rw [mem_maximalIdeal_monomialValuationSubring]
    change monomialAbsoluteValue z α L hα hexp (weightMonomial z α L γ) < 1
    rw [monomialAbsoluteValue_weightMonomial, Real.exp_lt_one_iff, neg_lt_zero]
    exact h

/-- Step 6 of the proof of Theorem 7.2.3 of Volume 10: for `f ∈ I_t` with `t = ⟨α, δ⟩`, the
quotient `f / z^δ` lies in `O_v` and its residue lies in `κ(𝔭_α)(Z^γ : γ ∈ Λ)`. For a monomial
`f = z^β`, the quotient is a unit of `S` times `z^{β|_P - δ}`, of weight `⟨α, β⟩ - t ≥ 0`. -/
theorem exists_residue_mem_adjoin (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (δ : {i // 0 < α i} → ℤ) {f : Localization.AtPrime (weightPrime z α)}
    (hf : f ∈ monomialIdeal (algebraMap R (Localization.AtPrime (weightPrime z α)) ∘ z) α
      (∑ i, (δ i : ℝ) * α i)) :
    ∃ y : monomialValuationSubring z α L hα hexp,
      (y : L) = algebraMap _ L f * (weightMonomial z α L δ)⁻¹ ∧
      residue _ y ∈ IntermediateField.adjoin (ResidueField (Localization.AtPrime (weightPrime z α)))
        (Set.range (weightLatticeResidue z α L hα hexp)) := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    set γ : {i // 0 < α i} → ℤ := fun i => (β i : ℤ) - δ i
    have hγ : 0 ≤ ∑ i, (γ i : ℝ) * α i := by
      have h := sum_subtype_eq_exponentWeight hα β
      simp only [γ, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
      linarith
    refine ⟨toMonomialValuationSubring z α L hα hexp
      (∏ i : {i // ¬0 < α i}, algebraMap R (Localization.AtPrime (weightPrime z α)) (z i) ^ β i) *
        ⟨weightMonomial z α L γ, weightMonomial_mem hα hexp hγ⟩, ?_, ?_⟩
    · have hγe : weightMonomial z α L γ = (∏ i : {i // 0 < α i}, algebraMap _ L
          (algebraMap R (Localization.AtPrime (weightPrime z α)) (z i)) ^ β i) *
            (weightMonomial z α L δ)⁻¹ := by
        rw [show γ = (fun i : {i // 0 < α i} => (β i : ℤ)) - δ from rfl, weightMonomial_sub hα hexp,
          div_eq_mul_inv]
        simp only [weightMonomial, zpow_natCast]
      rw [MulMemClass.coe_mul, coe_toMonomialValuationSubring, Subtype.coe_mk, hγe, map_prod,
        map_prod,
        ← Fintype.prod_subtype_mul_prod_subtype (fun i => 0 < α i)]
      simp only [Function.comp_apply, map_pow]
      ring
    · rw [map_mul, ← algebraMap_residue_monomialValuationSubring]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (residue_weightMonomial_mem_adjoin hα hexp hγ)
  | zero => exact ⟨0, by rw [map_zero, zero_mul, ZeroMemClass.coe_zero], by
      rw [map_zero]
      exact zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨y, hy, hy'⟩ := hf
    obtain ⟨y', hy2, hy2'⟩ := hg
    exact ⟨y + y', by rw [AddMemClass.coe_add, hy, hy2, map_add, add_mul], by
      rw [map_add]
      exact add_mem hy' hy2'⟩
  | smul a f _ hf =>
    obtain ⟨y, hy, hy'⟩ := hf
    refine ⟨toMonomialValuationSubring z α L hα hexp a * y, ?_, ?_⟩
    · rw [MulMemClass.coe_mul, coe_toMonomialValuationSubring, hy, smul_eq_mul, map_mul,
        mul_assoc]
    · rw [map_mul, ← algebraMap_residue_monomialValuationSubring]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) hy'

/-- **Theorem 7.2.3(4)** of Volume 10, generation: the residue field `κ_v` of `v_α` is generated
over `κ(𝔭_α)` by the residues `Z^γ` of the Laurent monomials `z^γ` with `γ ∈ Λ`. Write `w ∈ O_v` as
`a / b` with `a, b ∈ S`, and let `z^β` be a monomial of least weight `m` of `b`. Both `a` and `b`
lie in `I_m`, so `w = (a / z^β) / (b / z^β)` with `b / z^β` of value `1`. -/
theorem adjoin_range_weightLatticeResidue_eq_top (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    IntermediateField.adjoin (ResidueField (Localization.AtPrime (weightPrime z α)))
      (Set.range (weightLatticeResidue z α L hα hexp)) = ⊤ := by
  obtain ⟨φ, hφ⟩ := id hexp
  refine eq_top_iff.2 fun w _ => ?_
  obtain ⟨y, rfl⟩ := residue_surjective w
  obtain ⟨a, b, hb, h⟩ := exists_mul_algebraMap_eq_of_isFractionRing (z := z) (α := α) (y : L)
  have hb0 : b ≠ 0 := fun h0 => hb (by rw [h0, map_zero])
  obtain ⟨-, -, m, -, ⟨⟨β, -, hβ⟩, -⟩, -, hmem, -, hn⟩ := exists_monomialOrder_eq hα φ hφ hb0
  set δ : {i // 0 < α i} → ℤ := fun i => (β i : ℤ)
  have hδ : ∑ i, (δ i : ℝ) * α i = m := by
    rw [← hβ, ← sum_subtype_eq_exponentWeight hα]
    simp only [δ, Int.cast_natCast]
  have hvb : monomialAbsoluteValue z α L hα hexp (algebraMap _ L b) = Real.exp (-m) := by
    rw [monomialAbsoluteValue_algebraMap, monomialSeminorm_apply, hn]
  have ha : a ∈ monomialIdeal (algebraMap R (Localization.AtPrime (weightPrime z α)) ∘ z) α
      (∑ i, (δ i : ℝ) * α i) := by
    refine mem_monomialIdeal_of_monomialSeminorm_le hα hexp ?_
    rw [hδ, ← monomialAbsoluteValue_algebraMap (L := L), ← h, map_mul, hvb]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (mem_monomialValuationSubring.1 y.2)
  obtain ⟨ya, hya, hya'⟩ := exists_residue_mem_adjoin (L := L) hα hexp δ ha
  obtain ⟨yb, hyb, hyb'⟩ := exists_residue_mem_adjoin (L := L) hα hexp δ
    (by rw [hδ]; exact (hmem m).2 le_rfl)
  have hyb1 : residue _ yb ≠ 0 := by
    rw [Ne, residue_eq_zero_iff, mem_maximalIdeal_monomialValuationSubring, hyb, map_mul,
      map_inv₀, hvb, monomialAbsoluteValue_weightMonomial, hδ,
      mul_inv_cancel₀ (Real.exp_pos _).ne']
    exact lt_irrefl 1
  have hy : y * yb = ya := Subtype.ext (by rw [MulMemClass.coe_mul, hyb, hya, ← h, mul_assoc])
  rw [eq_div_of_mul_eq hyb1 (show residue _ y * residue _ yb = residue _ ya by
    rw [← map_mul, hy])]
  exact div_mem hya' hyb'

/-- **Theorem 7.2.3(4)** of Volume 10, generation: the residues of a basis of `Λ` generate `κ_v`
over `κ(𝔭_α)`. -/
theorem adjoin_weightLatticeResidue_basis_eq_top (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {J : Type*} (b : Module.Basis J ℤ (weightLattice α)) :
    IntermediateField.adjoin (ResidueField (Localization.AtPrime (weightPrime z α)))
      (Set.range fun j => weightLatticeResidue z α L hα hexp (b j)) = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_weightLatticeResidue_eq_top hα hexp,
    IntermediateField.adjoin_le_iff]
  rintro _ ⟨γ, rfl⟩
  have hγ : γ ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup := b.mem_span γ
  rw [Submodule.span_int_eq_addSubgroupClosure] at hγ
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  | zero =>
    rw [weightLatticeResidue_zero]
    exact one_mem _
  | add x y _ _ hx hy =>
    rw [weightLatticeResidue_add]
    exact mul_mem hx hy
  | neg x _ hx =>
    rw [weightLatticeResidue_neg]
    exact inv_mem hx

/-- Step 6 of the proof of Theorem 7.2.3 of Volume 10: for distinct `γ ∈ Λ` and units `c_γ` of
`S`, `|∑_γ c_γ z^γ|_α = 1`. Clearing denominators and multiplying by a monomial `z^δ` gives an
element `∑_γ r_γ z^{γ + δ}` of `R` with `r_γ ∉ 𝔭_α`, whose value is `e^{-⟨α, δ⟩}` by
`isMinWeight_sum_mul_prod_pow`. -/
theorem monomialAbsoluteValue_sum_weightMonomial (hα : 0 ≤ α)
    (hexp : HasPowerSeriesExpansion z) {s : Finset (weightLattice α)} (hs : s.Nonempty)
    {c : weightLattice α → Localization.AtPrime (weightPrime z α)}
    (hc : ∀ γ ∈ s, c γ ∉ maximalIdeal (Localization.AtPrime (weightPrime z α))) :
    monomialAbsoluteValue z α L hα hexp
      (∑ γ ∈ s, algebraMap _ L (c γ) * weightMonomial z α L γ) = 1 := by
  classical
  obtain ⟨φ, hφ⟩ := id hexp
  set δ : {i // 0 < α i} → ℕ := fun i => ∑ γ ∈ s, ((γ : {i // 0 < α i} → ℤ) i).natAbs
  have hδ (γ) (hγ : γ ∈ s) (i : {i // 0 < α i}) : 0 ≤ (γ : {i // 0 < α i} → ℤ) i + δ i := by
    have h := Finset.single_le_sum (f := fun γ : weightLattice α =>
      ((γ : {i // 0 < α i} → ℤ) i).natAbs) (fun _ _ => Nat.zero_le _) hγ
    simp only [δ] at h ⊢
    omega
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples (weightPrime z α).primeCompl s c
  choose! r hr using fun γ hγ => RingHom.mem_rangeS.1 (hN γ hγ)
  have hr' (γ) (hγ : γ ∈ s) : r γ ∉ weightPrime z α := fun h => by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (weightPrime z α))
      (weightPrime z α), hr γ hγ, Algebra.smul_def] at h
    rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem h with h | h
    · exact N.2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).1 h)
    · exact hc γ hγ h
  let η : weightLattice α → ι →₀ ℕ := fun γ => Finsupp.equivFunOnFinite.symm fun i =>
    if h : 0 < α i then ((γ : {i // 0 < α i} → ℤ) ⟨i, h⟩ + δ ⟨i, h⟩).toNat else 0
  have hηP (γ : weightLattice α) (i : {i // 0 < α i}) :
      η γ i = ((γ : {i // 0 < α i} → ℤ) i + δ i).toNat := by
    simp [η, i.2]
  have hηN (γ : weightLattice α) (i : ι) (hi : ¬0 < α i) : η γ i = 0 := by
    simp [η, hi]
  have hinj : Set.InjOn η s := fun γ hγ γ' hγ' h => Subtype.ext (funext fun i => by
    have h1 := DFunLike.congr_fun h (i : ι)
    rw [hηP, hηP] at h1
    have h2 := hδ γ hγ i
    have h3 := hδ γ' hγ' i
    omega)
  set m := ∑ i, (δ i : ℝ) * α i
  have hηw (γ) (hγ : γ ∈ s) : exponentWeight α (η γ) = m := by
    rw [← sum_subtype_eq_exponentWeight hα]
    have h1 (i : {i // 0 < α i}) : ((η γ i : ℕ) : ℝ) * α i =
        ((γ : {i // 0 < α i} → ℤ) i : ℝ) * α i + (δ i : ℝ) * α i := by
      have h2 := Int.toNat_of_nonneg (hδ γ hγ i)
      rw [hηP, ← add_mul]
      congr 1
      exact_mod_cast h2
    simp_rw [h1, Finset.sum_add_distrib, (mem_weightLattice α).1 γ.2, zero_add, m]
  have hkey := isMinWeight_sum_mul_prod_pow hα φ hφ hs hinj (fun γ _ i hi => hηN γ i hi) hηw hr'
  set D : L := ∏ i : {i // 0 < α i},
    algebraMap _ L (algebraMap R (Localization.AtPrime (weightPrime z α)) (z i)) ^ δ i with hDdef
  have hmon (γ) (hγ : γ ∈ s) : algebraMap _ L (algebraMap R (Localization.AtPrime
      (weightPrime z α)) (∏ i, z i ^ η γ i)) = D * weightMonomial z α L γ := by
    simp only [map_prod, map_pow]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => 0 < α i),
      Finset.prod_eq_one (s := (Finset.univ : Finset {i // ¬0 < α i}))
        (fun i _ => by rw [hηN γ i i.2, pow_zero]), mul_one,
      weightMonomial, hDdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hηP, ← zpow_natCast, Int.toNat_of_nonneg (hδ γ hγ i), ← zpow_natCast,
      ← zpow_add₀ (algebraMap_algebraMap_ne_zero hα hexp i), add_comm]
  have hy : algebraMap _ L (algebraMap R (Localization.AtPrime (weightPrime z α))
      (∑ γ ∈ s, r γ * ∏ i, z i ^ η γ i)) =
      (algebraMap _ L (algebraMap R (Localization.AtPrime (weightPrime z α)) N) * D) *
        ∑ γ ∈ s, algebraMap _ L (c γ) * weightMonomial z α L γ := by
    rw [Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [map_mul, map_mul, hmon γ hγ, hr γ hγ, Algebra.smul_def, map_mul]
    ring
  have hvy := congrArg (monomialAbsoluteValue z α L hα hexp) hy
  rw [monomialAbsoluteValue_algebraMap, monomialSeminorm_apply, monomialNorm_algebraMap hα φ hφ,
    monomialNorm_eq_exp (hkey.nonneg hα) (mem_monomialIdeal_iff_le hα φ hφ hkey), map_mul,
    map_mul, monomialAbsoluteValue_algebraMap,
    monomialSeminorm_eq_one_of_isUnit hα hexp (IsLocalization.map_units _ N), one_mul] at hvy
  have hD : monomialAbsoluteValue z α L hα hexp D = Real.exp (-m) := by
    simp only [D, m, map_prod, map_pow, monomialAbsoluteValue_algebraMap_apply_eq_exp hα hexp,
      ← Real.exp_nat_mul, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)
  rw [hD] at hvy
  exact (mul_eq_left₀ (Real.exp_pos _).ne').1 hvy.symm

/-- **Theorem 7.2.3(4)** of Volume 10, independence: the residues `Z^γ` for `γ ∈ Λ` are linearly
independent over `κ(𝔭_α)`. A relation `∑_γ c̄_γ Z^γ = 0` with `c̄_γ ≠ 0` would make
`|∑_γ c_γ z^γ|_α < 1`, against `monomialAbsoluteValue_sum_weightMonomial`. -/
theorem linearIndependent_weightLatticeResidue (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    LinearIndependent (ResidueField (Localization.AtPrime (weightPrime z α)))
      (weightLatticeResidue z α L hα hexp) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg γ hγ
  by_contra hne
  set s' := s.filter fun γ => g γ ≠ 0
  have hs' : s'.Nonempty := ⟨γ, Finset.mem_filter.2 ⟨hγ, hne⟩⟩
  choose c hc using fun γ' => residue_surjective (g γ')
  let Y : monomialValuationSubring z α L hα hexp := ∑ γ' ∈ s',
    toMonomialValuationSubring z α L hα hexp (c γ') *
      ⟨weightMonomial z α L γ', weightMonomial_mem hα hexp ((mem_weightLattice α).1 γ'.2).ge⟩
  have hY : residue _ Y = 0 := by
    rw [← hg, ← Finset.sum_filter_of_ne (p := fun γ => g γ ≠ 0)
      (fun x _ h h0 => h (by rw [h0, zero_smul])), map_sum]
    refine Finset.sum_congr rfl fun γ' _ => ?_
    rw [map_mul, ← algebraMap_residue_monomialValuationSubring, hc, Algebra.smul_def]
    rfl
  have hv : monomialAbsoluteValue z α L hα hexp Y = 1 := by
    have h := monomialAbsoluteValue_sum_weightMonomial (L := L) hα hexp hs' (c := c)
      fun γ' hγ' h => (Finset.mem_filter.1 hγ').2 (by rw [← hc, (residue_eq_zero_iff _).2 h])
    simpa [Y, coe_toMonomialValuationSubring] using h
  rw [residue_eq_zero_iff, mem_maximalIdeal_monomialValuationSubring, hv] at hY
  exact lt_irrefl 1 hY

/-- **Theorem 7.2.3(4)** of Volume 10, independence: the residues of a basis of `Λ` are
algebraically independent over `κ(𝔭_α)`. A monomial in them is the residue `Z^γ` of a Laurent
monomial, and distinct monomials give distinct `γ ∈ Λ`. -/
theorem algebraicIndependent_weightLatticeResidue (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {J : Type*} (b : Module.Basis J ℤ (weightLattice α)) :
    AlgebraicIndependent (ResidueField (Localization.AtPrime (weightPrime z α)))
      fun j => weightLatticeResidue z α L hα hexp (b j) := by
  classical
  have hsum (t : Finset J) (f : J → weightLattice α) :
      weightLatticeResidue z α L hα hexp (∑ j ∈ t, f j) =
        ∏ j ∈ t, weightLatticeResidue z α L hα hexp (f j) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, weightLatticeResidue_zero]
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, weightLatticeResidue_add, ih]
  have hpow (n : ℕ) (γ : weightLattice α) :
      weightLatticeResidue z α L hα hexp (n • γ) = weightLatticeResidue z α L hα hexp γ ^ n := by
    induction n with
    | zero => rw [zero_smul, pow_zero, weightLatticeResidue_zero]
    | succ n ih => rw [succ_nsmul, pow_succ, weightLatticeResidue_add, ih]
  let e : (J →₀ ℕ) → weightLattice α := fun d =>
    Finsupp.linearCombination ℤ b (Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero d)
  have he : Function.Injective e := fun d d' h => Finsupp.ext fun j => by
    have h1 := DFunLike.congr_fun (congrArg b.repr h) j
    simp only [e, Module.Basis.repr_linearCombination, Finsupp.mapRange_apply] at h1
    exact_mod_cast h1
  have hev (d : J →₀ ℕ) : weightLatticeResidue z α L hα hexp (e d) =
      ∏ j ∈ d.support, weightLatticeResidue z α L hα hexp (b j) ^ d j := by
    simp only [e, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index (h := fun j (a : ℤ) => a • b j) (fun j => zero_smul ℤ (b j)),
      Finsupp.sum, hsum]
    exact Finset.prod_congr rfl fun j _ => by rw [natCast_zsmul, hpow]
  rw [algebraicIndependent_iff]
  intro p hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at hp
  simp_rw [← hev, ← Algebra.smul_def] at hp
  have h0 := linearIndependent_iff'.1
    ((linearIndependent_weightLatticeResidue (L := L) hα hexp).comp e he) p.support
    (fun d => p.coeff d) hp
  ext d
  by_cases hd : d ∈ p.support
  · simp [h0 d hd]
  · simpa using hd

/-- **Theorem 7.2.3(4)** of Volume 10: the residues `Z^{γ_j}` of a basis `γ_j` of
`Λ = {γ ∈ ℤ^P : ⟨α, γ⟩ = 0}` form a transcendence basis of the residue field `κ_v` of `v_α` over
`κ(𝔭_α)`. With `adjoin_weightLatticeResidue_basis_eq_top`, `κ_v` is purely transcendental over
`κ(𝔭_α)`. -/
theorem isTranscendenceBasis_weightLatticeResidue (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {J : Type*} (b : Module.Basis J ℤ (weightLattice α)) :
    IsTranscendenceBasis (ResidueField (Localization.AtPrime (weightPrime z α)))
      fun j => weightLatticeResidue z α L hα hexp (b j) := by
  refine (algebraicIndependent_weightLatticeResidue hα hexp b).isTranscendenceBasis_iff_isAlgebraic.2
    ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top, adjoin_weightLatticeResidue_basis_eq_top]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField _ _))⟩

/-- **Theorem 7.2.3(4)** of Volume 10: the transcendence degree of `κ_v` over `κ(𝔭_α)` is the rank
of `Λ`. -/
theorem trdeg_residueField_monomialValuationSubring (hα : 0 ≤ α)
    (hexp : HasPowerSeriesExpansion z) :
    Algebra.trdeg (ResidueField (Localization.AtPrime (weightPrime z α)))
      (ResidueField (monomialValuationSubring z α L hα hexp)) =
        Module.finrank ℤ (weightLattice α) := by
  have h := (isTranscendenceBasis_weightLatticeResidue (L := L) hα hexp
    (Module.Free.chooseBasis ℤ (weightLattice α))).lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, ← Module.finrank_eq_card_chooseBasisIndex] at h
  exact Cardinal.lift_eq_nat_iff.1 h.symm

/-- **Theorem 7.2.3(4)** of Volume 10: the transcendence degree of `κ_v` over `κ(𝔭_α)` plus the
rational rank of the value group of `v_α` is `#P`, the number of `i` with `α_i > 0`. -/
theorem trdeg_add_finrank_span_value_group (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    Algebra.trdeg (ResidueField (Localization.AtPrime (weightPrime z α)))
        (ResidueField (monomialValuationSubring z α L hα hexp)) +
      Module.finrank ℚ (Submodule.span ℚ
        {x : ℝ | ∃ w : L, w ≠ 0 ∧ -Real.log (monomialAbsoluteValue z α L hα hexp w) = x}) =
      Fintype.card {i // 0 < α i} := by
  rw [trdeg_residueField_monomialValuationSubring, span_rat_setOf_neg_log_monomialAbsoluteValue,
    ← Nat.cast_add, finrank_weightLattice_add_finrank_span α hα]

end Completion

end Singularity
