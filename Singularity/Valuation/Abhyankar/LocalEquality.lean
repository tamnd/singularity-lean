/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.AbhyankarLocal
import Singularity.Valuation.Abhyankar.RationalRank
import Singularity.Valuation.Abhyankar.ResidueField

/-!
# The case of equality of Abhyankar's inequality, the local form

Theorem 4.3.2 of Volume 10 of the handbook, the case of equality [Abh56]. Let `(R, 𝔪)` be a Noetherian local domain and let `v` be a valuation of its fraction field that dominates `R`. If `rk Γ_v + trdeg_{R/𝔪} κ_v = dim R`, then `Γ_v` is finitely generated and `κ_v` is finitely generated over `R/𝔪`.

This proves the named input `Singularity.Monomialization.AbhyankarLocalEquality`, by induction on the dimension as in the proof of the inequality.

Case B is the case where each nonzero `z ∈ R` has `v(𝔪^N) > v(z)` for some `N`. Take `γ_1, ..., γ_r` independent in `Γ_v` and `β_1, ..., β_s` a transcendence basis of `κ_v`, with `r + s = dim R`. The count of `Singularity.Monomialization.exists_forall_card_mul_pow_le_length` gives `ℓ(R / 𝔪^(c (n + 1))) ≥ M m (n + 2)^(r + s)` for large `n`, for `M` values in distinct cosets of the subgroup of the `γ_i` and `m` residues linearly independent over `R/𝔪(β)`. The Hilbert-Samuel function of `𝔪^c` is eventually a polynomial of degree at most `dim R = r + s`, so `M m` is bounded. So the subgroup of the `γ_i` has finite index, and `κ_v` is finite over `R/𝔪(β)`.

In Case A, the proof of the inequality (`Singularity.Monomialization.rank_add_trdeg_le_and_finite_of_exists`) splits `v` into a coarsening `w` that dominates `R_𝔮` and a valuation `v̄` of `κ_w`, which restricts to a valuation `u` of `κ(𝔮)` that dominates `R / 𝔮`. In the case of equality each inequality of the proof is an equality. Induction gives the case of equality for `w` and `u`, and Theorem 2.2.2 of Volume 3 for the extension `κ(𝔮) ⊆ κ_w` gives it for `v̄` (`Singularity.Monomialization.abhyankarExtensionStep`). So `Γ_v`, an extension of `Γ_w` by `Γ_{v̄}`, is finitely generated, and `κ_v ≅ κ_{v̄}` is finitely generated over `R/𝔪`.

## Main results

* `Singularity.Monomialization.eval_le_sum_abs_coeff_mul_pow`: a bound on the values of a polynomial of degree at most `d` at `x ≥ 1`.
* `Singularity.Monomialization.exists_forall_le_of_ringKrullDim_le`: if `dim R ≤ d` and `ℓ(R / 𝔪^(c (n + 1))) ≥ M (n + 2)^d` for large `n`, then `M` is bounded independently of `M`.
* `Singularity.Monomialization.finite_valueGroup_and_fg_residueField_of_forall_exists`: the case of equality in Case B.
* `Singularity.Monomialization.abhyankarExtensionStep`: the step of Theorem 2.2.2 of Volume 3 that Case A uses.
* `Singularity.Monomialization.finite_valueGroup_and_fg_residueField_of_ringKrullDim_le`: the case of equality, by induction on the dimension.
* `Singularity.Monomialization.abhyankarLocalEquality`: Theorem 4.3.2, the case of equality of the local form, the proof of the named input `AbhyankarLocalEquality`.

## References

* [Abh56] S. Abhyankar, *On the valuations centered in a local domain*, Theorem 1.
-/

open IsLocalRing Filter Polynomial Cardinal

universe u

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

section Extension

/-- **The step of Theorem 2.2.2 of Volume 3 in the case of equality.** Let `L → E` be a field extension with `E` finitely generated over `L`, let `O` be a valuation ring of `E`, and let `u` be the valuation ring of the restriction of `v_O` to `L`. If `Γ_u` is finitely generated and `rk Γ_O + trdeg_{κ_u} κ_O = rk Γ_u + trdeg_L E`, then `Γ_O` is finitely generated and `κ_O` is finitely generated over `κ_u`. Since `rk Γ_O ≤ rk Γ_u + rk (Γ_O / Γ_u)`, this gives `trdeg_L E ≤ rk (Γ_O / Γ_u) + trdeg_{κ_u} κ_O`, and Theorem 2.2.2 of Volume 3 (`Singularity.valueGroup_fg_and_residueField_fg_of_trdeg_le_rank_add`) applies. -/
theorem abhyankarExtensionStep : AbhyankarExtensionStep.{u} := by
  intro L E _ _ _ O _ hfg hu heq
  set vK := O.valuation.comap (algebraMap L E)
  set Hc := (vK : L →*₀ O.ValueGroup).valueGroup
  obtain ⟨e⟩ := nonempty_mulEquiv_valueGroup_valuationSubring vK
  have hvL : (O.valuation : E →*₀ O.ValueGroup).valueGroup = ⊤ :=
    eq_top_iff.mpr fun b _ => MonoidWithZeroHom.mem_valueGroup _ (O.valuation_surjective b.1)
  have hM : (O.valuation : E →*₀ O.ValueGroup).valueGroup.map (QuotientGroup.mk' Hc) = ⊤ := by
    rw [hvL, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  have hrM := rank_eq_of_mulEquiv ((MulEquiv.subgroupCongr hM).trans Subgroup.topEquiv)
  -- `trdeg_L E ≤ rk (Γ_O / Γ_u) + trdeg_{κ_u} κ_O`.
  have : Algebra.EssFiniteType L E := IntermediateField.fg_top_iff.mp hfg
  have hfin := trdeg_lt_aleph0 L E
  have hru : Module.rank ℤ (Additive vK.valuationSubring.ValueGroupˣ) < ℵ₀ := Module.rank_lt_aleph0 _ _
  have h1 := rank_le_rank_add_rank_quotient Hc
  rw [← rank_eq_of_mulEquiv e] at h1
  have key : Algebra.trdeg L E ≤ Module.rank ℤ (Additive (O.ValueGroupˣ ⧸ Hc)) +
      Algebra.trdeg (ResidueField vK.valuationSubring) (ResidueField O.valuation.valuationSubring) := by
    rcases lt_or_ge (Module.rank ℤ (Additive (O.ValueGroupˣ ⧸ Hc))) ℵ₀ with hq | hq
    · have hsum : Module.rank ℤ (Additive O.ValueGroupˣ) + Algebra.trdeg (ResidueField vK.valuationSubring)
          (ResidueField O.valuation.valuationSubring) < ℵ₀ := by
        rw [heq]
        exact add_lt_aleph0 hru hfin
      obtain ⟨hO, ht⟩ := add_lt_aleph0_iff.mp hsum
      obtain ⟨x1, hx1⟩ := lt_aleph0.mp hru
      obtain ⟨x2, hx2⟩ := lt_aleph0.mp hfin
      obtain ⟨x3, hx3⟩ := lt_aleph0.mp hq
      obtain ⟨x4, hx4⟩ := lt_aleph0.mp hO
      obtain ⟨x5, hx5⟩ := lt_aleph0.mp ht
      rw [hx1, hx2, hx4, hx5] at heq
      rw [hx1, hx3, hx4] at h1
      rw [hx2, hx3, hx5]
      norm_cast at heq h1 ⊢
      omega
    · exact (hfin.le.trans hq).trans le_self_add
  obtain ⟨⟨S, hS⟩, hκ⟩ := valueGroup_fg_and_residueField_fg_of_trdeg_le_rank_add vK O.valuation hfg
    (by simp only [Cardinal.lift_id]; rw [hrM]; exact key)
  -- `Γ_O` is generated by `Γ_u` and `S`.
  have : Module.Finite ℤ (Additive Hc) := Module.Finite.equiv (MulEquiv.toAdditive e).toIntLinearEquiv
  have hHc : Group.FG Hc := AddGroup.fg_iff_mul_fg.mp
    (Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ (Additive Hc)))
  have hfg' : Group.FG O.ValueGroupˣ := by
    rw [Group.fg_def, ← hvL, hS]
    exact ((Group.fg_iff_subgroup_fg Hc).mp hHc).sup
      ((Group.fg_iff_subgroup_fg _).mp (Group.closure_finset_fg S))
  exact ⟨Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr hfg'), hκ⟩

end Extension

section Induction

/-- **The case of equality, the induction on the dimension.** Let `(R, 𝔪)` be a Noetherian local domain with `dim R ≤ n`, with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. If `rk Γ_v + trdeg_{R/𝔪} κ_v = n`, with the rank over `ℤ`, then `Γ_v` is finitely generated and `κ_v` is finitely generated over `R/𝔪`. The proof is by strong induction on `n`. Case B is `Singularity.Monomialization.finite_valueGroup_and_fg_residueField_of_forall_exists`, and Case A is the second part of `Singularity.Monomialization.rank_add_trdeg_le_and_finite_of_exists`, with `Singularity.Monomialization.abhyankarExtensionStep`. -/
theorem finite_valueGroup_and_fg_residueField_of_ringKrullDim_le {R : Type u} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] {K : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K] (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] {n : ℕ} (hn : ringKrullDim R ≤ n)
    (heq : Module.rank ℤ (Additive V.ValueGroupˣ) +
      Algebra.trdeg (ResidueField R) (ResidueField V) = n) :
    Module.Finite ℤ (Additive V.ValueGroupˣ) ∧
      (⊤ : IntermediateField (ResidueField R) (ResidueField V)).FG := by
  induction n using Nat.strong_induction_on generalizing R K with
  | _ n IH =>
  by_cases hB : ∀ z : R, z ≠ 0 → ∃ N : ℕ, ∀ w ∈ maximalIdeal R ^ N,
      V.valuation (algebraMap R K w) < V.valuation (algebraMap R K z)
  · exact finite_valueGroup_and_fg_residueField_of_forall_exists V hB hn heq
  · push Not at hB
    obtain ⟨z, hz, hA⟩ := hB
    exact (rank_add_trdeg_le_and_finite_of_exists
      (fun m _ R _ _ _ _ K _ _ _ V _ _ _ h => rank_add_trdeg_le_of_ringKrullDim_le V h) V hn hz
      hA).2 abhyankarExtensionStep (fun m hm R _ _ _ _ K _ _ _ V _ _ _ h h' => IH m hm V h h') heq

/-- **Theorem 4.3.2, the case of equality of the local form** [Abh56, Theorem 1]. This proves the named input `Singularity.Monomialization.AbhyankarLocalEquality`. Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. If `rr(v) = r`, `trdeg_{R/𝔪} κ_v = s` and `r + s = dim R`, then `Γ_v` is free with a basis of `r` elements, and `κ_v` is finitely generated over `R/𝔪`. The value group is finitely generated by `Singularity.Monomialization.finite_valueGroup_and_fg_residueField_of_ringKrullDim_le`, and it is torsion free, so it is free of rank `rr(v)`. -/
theorem abhyankarLocalEquality : AbhyankarLocalEquality.{u} := by
  intro R _ _ _ _ K _ _ _ V _ _ _ r s hr hs hrs
  have hrk : Module.rank ℤ (Additive V.ValueGroupˣ) = r := by
    rw [← hr, valuationRationalRank, (TensorProduct.isBaseChange ℤ (Additive V.ValueGroupˣ) ℚ).rank_eq]
  obtain ⟨hfin, hfg⟩ := finite_valueGroup_and_fg_residueField_of_ringKrullDim_le V hrs.ge
    (by rw [hrk, hs, Nat.cast_add])
  have hfr : Module.finrank ℤ (Additive V.ValueGroupˣ) = r := Module.finrank_eq_of_rank_eq hrk
  exact ⟨⟨Module.finBasisOfFinrankEq ℤ _ hfr⟩, hfg⟩

end Induction

end Singularity.Monomialization
