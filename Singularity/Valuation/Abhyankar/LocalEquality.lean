/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.AbhyankarLocal
import Singularity.Valuation.Abhyankar.ResidueField

/-!
# The case of equality of Abhyankar's inequality, the local form

Theorem 4.3.2 of Volume 10 of the handbook, the case of equality [Abh56]. Let `(R, 𝔪)` be a Noetherian local domain and let `v` be a valuation of its fraction field that dominates `R`. If `rk Γ_v + trdeg_{R/𝔪} κ_v = dim R`, then `Γ_v` is finitely generated and `κ_v` is finitely generated over `R/𝔪`.

This file proves Case B of the proof, where each nonzero `z ∈ R` has `v(𝔪^N) > v(z)` for some `N`. Take `γ_1, ..., γ_r` independent in `Γ_v` and `β_1, ..., β_s` a transcendence basis of `κ_v`, with `r + s = dim R`. The count of `Singularity.Monomialization.exists_forall_card_mul_pow_le_length` gives `ℓ(R / 𝔪^(c (n + 1))) ≥ M m (n + 2)^(r + s)` for large `n`, for `M` values in distinct cosets of the subgroup of the `γ_i` and `m` residues linearly independent over `R/𝔪(β)`. The Hilbert-Samuel function of `𝔪^c` is eventually a polynomial of degree at most `dim R = r + s`, so `M m` is bounded. So the subgroup of the `γ_i` has finite index, and `κ_v` is finite over `R/𝔪(β)`.

## Main results

* `Singularity.Monomialization.eval_le_sum_abs_coeff_mul_pow`: a bound on the values of a polynomial of degree at most `d` at `x ≥ 1`.
* `Singularity.Monomialization.exists_forall_le_of_ringKrullDim_le`: if `dim R ≤ d` and `ℓ(R / 𝔪^(c (n + 1))) ≥ M (n + 2)^d` for large `n`, then `M` is bounded independently of `M`.
* `Singularity.Monomialization.finite_valueGroup_and_fg_residueField_of_forall_exists`: the case of equality in Case B.

## References

* [Abh56] S. Abhyankar, *On the valuations centered in a local domain*, Theorem 1.
-/

open IsLocalRing Filter Polynomial Cardinal

namespace Singularity.Monomialization

section Bound

/-- Let `P` be a rational polynomial of degree less than `d + 1`, and let `x ≥ 1`. Then `P(x) ≤ (∑_{i ≤ d} |a_i|) x^d`, where the `a_i` are the coefficients of `P`. -/
theorem eval_le_sum_abs_coeff_mul_pow {P : ℚ[X]} {d : ℕ} (hP : P.degree < ((d + 1 : ℕ) : WithBot ℕ))
    {x : ℚ} (hx : 1 ≤ x) :
    P.eval x ≤ (∑ i ∈ Finset.range (d + 1), |P.coeff i|) * x ^ d := by
  have hn : P.natDegree < d + 1 := by
    rcases eq_or_ne P 0 with rfl | h0
    · simp
    · exact (natDegree_lt_iff_degree_lt h0).mpr hP
  rw [eval_eq_sum_range' hn, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  calc P.coeff i * x ^ i ≤ |P.coeff i| * x ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hx0 i)
    _ ≤ |P.coeff i| * x ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi') (abs_nonneg _)

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

open Singularity.Algebra in
/-- **A bound from the Hilbert-Samuel polynomial.** Let `(R, 𝔪)` be a Noetherian local ring with `dim R ≤ d`, and let `c ≥ 1`. Then there is `B` such that `M ≤ B` whenever `ℓ(R / 𝔪^(c (n + 1))) ≥ M (n + 2)^d` for all large `n`. The Hilbert-Samuel function of `𝔪^c` is eventually a polynomial `P` of degree at most `d`, and `P(n + 1) ≤ B (n + 2)^d`. -/
theorem exists_forall_le_of_ringKrullDim_le {c d : ℕ} (hc : 1 ≤ c) (hd : ringKrullDim R ≤ d) :
    ∃ B : ℕ, ∀ M : ℕ, (∀ᶠ n in atTop, ((M * (n + 2) ^ d : ℕ) : ℕ∞) ≤
      Module.length R (R ⧸ maximalIdeal R ^ (c * (n + 1)))) → M ≤ B := by
  obtain ⟨P, hP, hPe⟩ := (isEventuallyPolynomial_hilbertSamuel_iff_ringKrullDim_le
    (I := maximalIdeal R ^ c) (k := c) le_rfl (Ideal.pow_le_self (by omega)) d).mpr hd
  set S : ℚ := ∑ i ∈ Finset.range (d + 1), |P.coeff i|
  refine ⟨⌈S⌉₊, fun M hM => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := (hM.and ((tendsto_add_atTop_nat 1).eventually hPe)).exists
  have hne := length_quotient_sup_pow_ne_top (maximalIdeal R) ⊥ (c * (n + 1))
  rw [bot_sup_eq] at hne
  rw [← ENat.natCast_toNat hne, Nat.cast_le, pow_mul, ← hilbertSamuel_self_eq] at hn1
  have hx : (1 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos n
  have key : (M : ℚ) * ((n + 2 : ℕ) : ℚ) ^ d ≤ (⌈S⌉₊ : ℚ) * ((n + 2 : ℕ) : ℚ) ^ d := by
    calc (M : ℚ) * ((n + 2 : ℕ) : ℚ) ^ d = ((M * (n + 2) ^ d : ℕ) : ℚ) := by push_cast; ring
      _ ≤ (((hilbertSamuel (maximalIdeal R ^ c) R (n + 1)).toNat : ℤ) : ℚ) := by
        exact_mod_cast hn1
      _ = P.eval ((n + 1 : ℕ) : ℚ) := hn2
      _ ≤ S * ((n + 1 : ℕ) : ℚ) ^ d := eval_le_sum_abs_coeff_mul_pow hP hx
      _ ≤ (⌈S⌉₊ : ℚ) * ((n + 2 : ℕ) : ℚ) ^ d :=
        mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.le_succ _) _) (by positivity) (by positivity)
  exact_mod_cast le_of_mul_le_mul_right key (by positivity)

end Bound

section CaseB

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (V : ValuationSubring K)
  [Algebra R V] [IsScalarTower R V K] [IsLocalHom (algebraMap R V)]

/-- **The case of equality in Case B.** Let `(R, 𝔪)` be a Noetherian local ring with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. Assume that each nonzero `z ∈ R` has `v(𝔪^N) > v(z)` for some `N`, that `dim R ≤ d`, and that `rk Γ_v + trdeg_{R/𝔪} κ_v = d`, with the rank over `ℤ`. Then `Γ_v` is finitely generated, and `κ_v` is finitely generated over `R/𝔪` as a field. -/
theorem finite_valueGroup_and_fg_residueField_of_forall_exists
    (hB : ∀ z : R, z ≠ 0 → ∃ N : ℕ, ∀ w ∈ maximalIdeal R ^ N,
      V.valuation (algebraMap R K w) < V.valuation (algebraMap R K z))
    {d : ℕ} (hd : ringKrullDim R ≤ d)
    (heq : Module.rank ℤ (Additive V.ValueGroupˣ) +
      Algebra.trdeg (ResidueField R) (ResidueField V) = d) :
    Module.Finite ℤ (Additive V.ValueGroupˣ) ∧
      (⊤ : IntermediateField (ResidueField R) (ResidueField V)).FG := by
  classical
  -- Independent values `γ_i` and a transcendence basis `β` of `κ_v`, with `r + s = d`.
  have hr : Module.rank ℤ (Additive V.ValueGroupˣ) < ℵ₀ :=
    (le_self_add.trans heq.le).trans_lt (natCast_lt_aleph0)
  have ht : Algebra.trdeg (ResidueField R) (ResidueField V) < ℵ₀ :=
    (le_add_self.trans heq.le).trans_lt natCast_lt_aleph0
  obtain ⟨γ', hγ⟩ := exists_linearIndependent_of_le_rank (R := ℤ) (cast_toNat_of_lt_aleph0 hr).le
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis (ResidueField R) (ResidueField V)
  have hTfin : T.Finite := lt_aleph0_iff_set_finite.mp (hT.cardinalMk_eq_trdeg.trans_lt ht)
  have := hTfin.fintype
  have hcard : (Module.rank ℤ (Additive V.ValueGroupˣ)).toNat + Fintype.card T = d := by
    have h1 : (Fintype.card T : Cardinal) = Algebra.trdeg (ResidueField R) (ResidueField V) := by
      rw [← mk_fintype]
      exact hT.cardinalMk_eq_trdeg
    have : (((Module.rank ℤ (Additive V.ValueGroupˣ)).toNat + Fintype.card T : ℕ) : Cardinal) =
        d := by
      push_cast
      rw [cast_toNat_of_lt_aleph0 hr, h1, heq]
    exact_mod_cast this
  set γ : Fin _ → V.ValueGroupˣ := fun i => Additive.toMul (γ' i)
  set β : T → ResidueField V := fun j => (j : ResidueField V)
  obtain ⟨c, hc, hcount⟩ := exists_forall_card_mul_pow_le_length V hB γ hγ β hT.1
  simp only [Fintype.card_fin, hcard] at hcount
  obtain ⟨B, hBd⟩ := exists_forall_le_of_ringKrullDim_le (R := R) hc hd
  have hβp : ∀ p : MvPolynomial T (ResidueField R), MvPolynomial.aeval β p = 0 → p = 0 :=
    fun p hp => (injective_iff_map_eq_zero _).mp hT.1 p hp
  -- The subgroup `H` of the `γ_i` has finite index.
  set H := Subgroup.closure (Set.range γ)
  have hfinQ : Finite (V.ValueGroupˣ ⧸ H) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let emb := Infinite.natEmbedding (V.ValueGroupˣ ⧸ H)
    have hle := hBd (B + 1) (by
      filter_upwards [hcount (B + 1) 1 (fun j => (emb j).out) (fun a b hab => by
        have hab' : emb a = emb b := by simpa only [QuotientGroup.out_eq'] using hab
        exact Fin.ext (emb.injective hab')) (fun _ => 1) (fun p hp l => by
          rw [Subsingleton.elim l 0]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            mul_one] at hp
          exact hβp _ hp)] with n hn
      simpa only [mul_one] using hn)
    omega
  have : Fintype (V.ValueGroupˣ ⧸ H) := Fintype.ofFinite _
  have hfg : Group.FG V.ValueGroupˣ := by
    rw [Group.fg_iff]
    refine ⟨Set.range γ ∪ Set.range fun q : V.ValueGroupˣ ⧸ H => q.out, ?_,
      (Set.finite_range _).union (Set.finite_range _)⟩
    rw [eq_top_iff]
    intro x _
    have hHS : H ≤ Subgroup.closure
        (Set.range γ ∪ Set.range fun q : V.ValueGroupˣ ⧸ H => q.out) :=
      Subgroup.closure_mono Set.subset_union_left
    set q : V.ValueGroupˣ ⧸ H := QuotientGroup.mk x
    have hq : q.out ∈ Subgroup.closure
        (Set.range γ ∪ Set.range fun q : V.ValueGroupˣ ⧸ H => q.out) :=
      Subgroup.subset_closure (Set.mem_union_right _ ⟨q, rfl⟩)
    have hmem : q.out⁻¹ * x ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    rw [show x = q.out * (q.out⁻¹ * x) by group]
    exact Subgroup.mul_mem _ hq (hHS hmem)
  refine ⟨Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr hfg), ?_⟩
  -- The residue field `κ_v` is finite over `F = (R/𝔪)(β)`.
  set F := IntermediateField.adjoin (ResidueField R) (Set.range β)
  have hfin : FiniteDimensional F (ResidueField V) := by
    by_contra hinf
    have hrank : ℵ₀ ≤ Module.rank F (ResidueField V) :=
      not_lt.mp fun h => hinf (Module.rank_lt_aleph0_iff.mp h)
    obtain ⟨θ, hθ⟩ := exists_linearIndependent_of_le_rank (R := F) (M := ResidueField V)
      (n := B + 1) ((natCast_lt_aleph0).le.trans hrank)
    have hle := hBd (1 * (B + 1)) (by
      filter_upwards [hcount 1 (B + 1) (fun _ => 1) (fun a b _ => Subsingleton.elim a b) θ
        (fun p hp l => by
          have hmem : ∀ l, MvPolynomial.aeval β (p l) ∈ F := fun l => aeval_mem_adjoin_range β _
          have h0 := Fintype.linearIndependent_iff.mp hθ (fun l => ⟨_, hmem l⟩) (by
            simpa only [IntermediateField.smul_def, smul_eq_mul] using hp) l
          exact hβp _ (congrArg Subtype.val h0))] with n hn
      exact hn)
    omega
  let b := Module.finBasis F (ResidueField V)
  rw [IntermediateField.fg_def]
  refine ⟨Set.range β ∪ Set.range b, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  rw [eq_top_iff]
  rintro y -
  rw [← b.sum_repr y]
  refine sum_mem fun i _ => ?_
  rw [IntermediateField.smul_def, smul_eq_mul]
  refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩))
  have hle : F ≤ IntermediateField.adjoin (ResidueField R) (Set.range β ∪ Set.range b) :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _))
  exact hle (b.repr y i).2

end CaseB

end Singularity.Monomialization
