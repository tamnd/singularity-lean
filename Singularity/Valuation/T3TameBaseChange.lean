/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SplitCoordinate
import Singularity.Valuation.T3Krasner
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Ring.Aut

/-!
# The tame base change

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K2. It proves the parts of Lemma 7.4.39 of Volume 9 of the handbook (the tame base change) that Theorem 7.4.41 (the tame descent of a topological generator) uses.

## The setting

Let `κ ≤ M ≤ 𝕄_l` and `κ ≤ l ≤ 𝕄_l` be subfields of `Ω`, and let `G` be a finite group of order `n` that acts on `𝕄_l` by ring automorphisms. The structure `TameBaseChange κ M l 𝕄_l G` records the facts of Lemma 7.4.39, parts 1 and 3, and of the setting that the proofs use:

* `M` is closed, and `κ` is algebraically closed in `M`. Each element of `l` is algebraic over `κ`.
* `G` fixes `M`, and an element of `𝕄_l` that `G` fixes lies in `M` (part 1, the fixed field of `G` is `M`).
* `G` maps `l` into `l`, and each `σ ≠ 1` moves an element of `l` (part 1, restriction to `l` is injective).
* `G` keeps the valuation on `𝕄_l` (part 3, first claim).
* Each root of unity of order dividing `n` lies in `κ` (part 4, second claim). The theorem `roots_mem_of_isClosed` proves this from the hypotheses of the lemma, when `Ω` is complete: `κ` is closed, the valuation is not trivial on `κ`, the residue field of `κ` is algebraically closed, and `p` does not divide `n`.

## Main definitions

* `Singularity.T3TameBaseChange.TameBaseChange`: the setting above.
* `Singularity.T3TameBaseChange.TameBaseChange.chi`: the value `χ(σ)` of a character `χ` of `G`, as an element of `𝕄_l`.
* `Singularity.T3TameBaseChange.TameBaseChange.comp`: the component `z_χ = n⁻¹ Σ_σ χ(σ)⁻¹ σ(z)` of Lemma 7.4.39, part 5.
* `Singularity.T3TameBaseChange.TameBaseChange.avg`: the average `n⁻¹ Σ_σ σ(z)`.

## Main results

* `Singularity.T3TameBaseChange.algEquiv_mul_comm_of_kummer`: Lemma 7.4.39, part 4, the first claim, in the Kummer case of the application. If `L` is generated over `K` by elements with an `N`-th power in `K`, and each `N`-th root of unity of `L` lies in `K`, then any two automorphisms of `L` over `K` commute.
* `Singularity.T3TameBaseChange.roots_mem_of_isClosed`: Lemma 7.4.39, part 4, the second claim: a closed field with an algebraically closed residue field contains the roots of unity of each order prime to `p`.
* `Singularity.T3TameBaseChange.valuation_natCast_eq_one`: `v n = 1` when `p` does not divide `n`.
* `Singularity.T3TameBaseChange.sum_inv_apply`, `Singularity.T3TameBaseChange.sum_average` and `Singularity.T3TameBaseChange.exists_apply_ne_one`: Lemma 7.4.39, part 4, the characters of `G`. The sum of the `χ(σ)⁻¹` over the characters is `n` for `σ = 1` and `0` for `σ ≠ 1`.
* `Singularity.T3TameBaseChange.TameBaseChange.exists_varpi`: Lemma 7.4.39, part 4, the element `ϖ_χ ∈ l` with `σ(ϖ_χ) = χ(σ) ϖ_χ`.
* `Singularity.T3TameBaseChange.TameBaseChange.act_comp`, `Singularity.T3TameBaseChange.TameBaseChange.sum_comp` and `Singularity.T3TameBaseChange.TameBaseChange.inv_mul_comp_mem`: Lemma 7.4.39, part 5.
* `Singularity.T3TameBaseChange.TameBaseChange.subset_closure_act` and `Singularity.T3TameBaseChange.TameBaseChange.isSplitAt_act`: Lemma 7.4.39, part 3: `σ` maps a coordinate of `𝕄_l` over `l` to a coordinate, and a split coordinate to a split coordinate at the same distance.

## The scope

* Lemma 7.4.39, parts 1 and 2, and the first claim of part 3 are not proved here. They are facts of Galois theory and the uniqueness of the extension of the valuation to a finite extension of a complete field (F1). The structure `TameBaseChange` takes the claims of parts 1 and 3 that the proofs use, and Theorem 7.4.41 takes the claims of part 2 as the hypotheses `IsOneDimTypeFour` and `IsSplitOver` for `l ≤ 𝕄_l`. In the Kummer case `T3TameKummer.TameBaseChange.ofKummer` proves parts 1 and 3, and `T3TameKummer.algClosed_of_tameBaseChange` and `T3TameKummer.isOneDimTypeFour_of_le` prove part 2.
* The first claim of part 4 (the group `G` is abelian) is quoted in the handbook. Here `G` is a commutative group. `algEquiv_mul_comm_of_kummer` proves the claim in the Kummer case, which is the case of the application.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.39.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField Finset

namespace Singularity

namespace T3TameBaseChange

open T3SplitCoordinate T3QuotedInputs

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

section Values

/-- A root of unity has the value `1`. -/
theorem valuation_eq_one_of_pow_eq_one {x : Ω} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) :
    Valued.v x = 1 := by
  have h1 : Valued.v x ^ n = 1 := by rw [← map_pow, h, map_one]
  rcases lt_trichotomy (Valued.v x) 1 with hlt | heq | hgt
  · exact absurd h1 (pow_lt_one₀ zero_le hlt hn).ne
  · exact heq
  · exact absurd h1 (one_lt_pow₀ hgt hn).ne'

/-- **An integer prime to `p` has the value `1`** (Lemma 7.4.39, part 4, and Step 2 of the proof of Theorem 7.4.41). -/
theorem valuation_natCast_eq_one (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] {n : ℕ}
    (hn : ¬ p ∣ n) : Valued.v (n : Ω) = 1 := by
  have hc : Nat.Coprime n p :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hn)
  refine valuation_eq_one_of_pow_eq_one (n := Nat.totient p) ?_ ?_
  · rw [Nat.totient_prime hp.out]
    exact (Nat.sub_pos_of_lt hp.out.one_lt).ne'
  · rw [← Nat.cast_pow, ← Nat.cast_one]
    exact CharP.natCast_eq_natCast' Ω p (Nat.ModEq.pow_totient hc)

theorem natCast_ne_zero (p : ℕ) [Fact p.Prime] [CharP Ω p] {n : ℕ} (hn : ¬ p ∣ n) :
    (n : Ω) ≠ 0 := fun h => by
  have := valuation_natCast_eq_one (Ω := Ω) p hn
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- **A root of unity of order prime to `p` other than `1` is far from `1`.** If `η ^ n = 1`, `η ≠ 1` and `v n = 1`, then `v (η - 1) = 1`. -/
theorem valuation_sub_one_eq_one {η : Ω} {n : ℕ} (hn : Valued.v (n : Ω) = 1) (hη : η ^ n = 1)
    (hη1 : η ≠ 1) : Valued.v (η - 1) = 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, map_zero] at hn
    exact zero_ne_one hn
  have hv : Valued.v η = 1 := valuation_eq_one_of_pow_eq_one hn0 hη
  have hle : Valued.v (η - 1) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le hv.le (map_one _).le)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  -- Each `η ^ i - 1` has a value less than `1`.
  have hi : ∀ i : ℕ, Valued.v (η ^ i - 1) < 1 := fun i => by
    rw [← geom_sum_mul, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le ?_) hlt
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_pow, hv, one_pow]
  have hgeom : ∑ i ∈ range n, η ^ i = 0 := by
    have := geom_sum_mul η n
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hη1)
  have hsum : ∑ i ∈ range n, (η ^ i - 1) = -(n : Ω) := by
    rw [sum_sub_distrib, hgeom, sum_const, card_range, nsmul_eq_mul, mul_one, zero_sub]
  have := Valuation.map_sum_lt _ one_ne_zero fun i (_ : i ∈ range n) => hi i
  rw [hsum, Valuation.map_neg, hn] at this
  exact lt_irrefl _ this

end Values

section Roots

variable [IsAlgClosed Ω] [CompleteSpace Ω]

/-- **The roots of unity of order prime to `p`** (Lemma 7.4.39, part 4, the second claim). Let `κ` be a closed subfield of `Ω` with a valuation that is not trivial on `κ` and with an algebraically closed residue field, and let `v n = 1`. Then each `ζ ∈ Ω` with `ζ ^ n = 1` lies in `κ`. The proof is Krasner's lemma over a closed subfield: the residue of `ζ` is the residue of some `c ∈ κ`, and the other roots of `X ^ n - 1` are at the distance `1` from `ζ`. -/
theorem roots_mem_of_isClosed {κ : Subfield Ω} (hκc : IsClosed (κ : Set Ω))
    (hκv : ∃ x ∈ κ, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hres : ResidueAlgClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring κ) {n : ℕ}
    (hn : Valued.v (n : Ω) = 1) {ζ : Ω} (hζ : ζ ^ n = 1) : ζ ∈ κ := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, map_zero] at hn
    exact zero_ne_one hn
  have hnκ : (n : κ) ≠ 0 := fun h => by
    have h2 := map_natCast κ.subtype n
    rw [h, map_zero] at h2
    rw [← h2, map_zero] at hn
    exact zero_ne_one hn
  have hsep : (X ^ n - C (1 : κ)).Separable := separable_X_pow_sub_C 1 hnκ one_ne_zero
  have haev : ∀ y : Ω, y ^ n = 1 → aeval y (X ^ n - C (1 : κ)) = 0 := fun y hy => by
    simp [hy]
  have hmon : (X ^ n - C (1 : κ)).Monic := monic_X_pow_sub_C 1 hn0
  have hint : IsIntegral κ ζ := ⟨_, hmon, by have := haev ζ hζ; rwa [aeval_def] at this⟩
  have hdvd : minpoly κ ζ ∣ X ^ n - C (1 : κ) := minpoly.dvd κ ζ (haev ζ hζ)
  have hζsep : IsSeparable κ ζ := hsep.of_dvd hdvd
  have hv : Valued.v ζ = 1 := valuation_eq_one_of_pow_eq_one hn0 hζ
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  have hle1 : (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation ζ ≤ 1 := by
    have := he.le_iff_le.1 (show Valued.v ζ ≤ Valued.v (1 : Ω) by rw [hv, map_one])
    rwa [map_one] at this
  obtain ⟨c, hc, hcζ⟩ := hres ζ hint.isAlgebraic hle1
  have hcζ' : Valued.v (ζ - c) < 1 := by
    have h1 : (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (ζ - c) <
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (1 : Ω) := by
      rwa [map_one]
    have := he.lt_iff_lt.2 h1
    rwa [map_one] at this
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial :=
    ⟨let ⟨x, _, hx⟩ := hκv; ⟨x, hx⟩⟩
  have hcint : IsIntegral κ c := isIntegral_algebraMap (x := (⟨c, hc⟩ : κ))
  have hmem : ζ ∈ κ⟮c⟯ := T3Krasner.mem_adjoin_of_isClosed hκc hκv hζsep hcint
    fun α' hconj hne => by
      have hα' : α' ^ n = 1 := by
        obtain ⟨q, hq⟩ := hdvd
        have h0 : aeval α' (X ^ n - C (1 : κ)) = 0 := by
          rw [hq, map_mul, show minpoly κ ζ = minpoly κ α' from hconj, minpoly.aeval, zero_mul]
        simpa [sub_eq_zero] using h0
      set η := α' * ζ⁻¹ with hηdef
      have hη : η ^ n = 1 := by rw [hηdef, mul_pow, inv_pow, hα', hζ, inv_one, mul_one]
      have hη1 : η ≠ 1 := fun h => by
        apply hne
        rw [hηdef, mul_inv_eq_one₀ hζ0] at h
        exact h.symm
      have e : ζ - α' = -(ζ * (η - 1)) := by
        rw [hηdef, mul_sub, mul_one, mul_comm α', ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
        ring
      rw [e, Valuation.map_neg, map_mul, hv, one_mul, valuation_sub_one_eq_one hn hη hη1]
      exact hcζ'
  have hbot : κ⟮c⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨⟨c, hc⟩, rfl⟩)
  rw [hbot, mem_bot] at hmem
  obtain ⟨y, hy⟩ := hmem
  rw [← hy]
  exact y.2

end Roots

section Kummer

/-- **The Kummer case of the abelian claim** (Lemma 7.4.39, part 4, the first claim, in the case of the application). Let `L` be generated over `K` by a set `S` of elements with an `N`-th power in `K`, and let each `N`-th root of unity of `L` lie in `K`. Then any two automorphisms of `L` over `K` commute. Each automorphism `σ` maps `s ∈ S` to `ζ_σ s` with `ζ_σ ∈ K`, so `σ τ (s) = ζ_σ ζ_τ s = τ σ (s)`. -/
theorem algEquiv_mul_comm_of_kummer {K L : Type*} [Field K] [Field L] [Algebra K L] {N : ℕ}
    {S : Set L} (hS : IntermediateField.adjoin K S = ⊤)
    (hpow : ∀ s ∈ S, s ^ N ∈ Set.range (algebraMap K L))
    (hμ : ∀ ζ : L, ζ ^ N = 1 → ζ ∈ Set.range (algebraMap K L)) (σ τ : L ≃ₐ[K] L) :
    σ * τ = τ * σ := by
  have key : ∀ ρ : L ≃ₐ[K] L, ∀ s ∈ S, ∃ c : K, ρ s = algebraMap K L c * s := by
    intro ρ s hs
    by_cases h0 : s = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨a, ha⟩ := hpow s hs
    have h1 : (ρ s / s) ^ N = 1 := by
      rw [div_pow, ← map_pow, ← ha, AlgEquiv.commutes, ha, div_self (pow_ne_zero _ h0)]
    obtain ⟨c, hc⟩ := hμ _ h1
    exact ⟨c, by rw [hc, div_mul_cancel₀ _ h0]⟩
  have htop : (⊤ : IntermediateField K L) = IntermediateField.adjoin K S := hS.symm
  have hext : ((σ * τ : L ≃ₐ[K] L) : L →ₐ[K] L).comp (IntermediateField.topEquiv (F := K)
      (E := L)).toAlgHom = ((τ * σ : L ≃ₐ[K] L) : L →ₐ[K] L).comp
      (IntermediateField.topEquiv (F := K) (E := L)).toAlgHom := by
    refine IntermediateField.algHom_ext_of_eq_adjoin K htop fun x hx => ?_
    obtain ⟨cσ, hσ⟩ := key σ x hx
    obtain ⟨cτ, hτ⟩ := key τ x hx
    change (σ * τ) x = (τ * σ) x
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ, hσ, map_mul, map_mul, AlgEquiv.commutes,
      AlgEquiv.commutes, hσ, hτ]
    ring
  refine AlgEquiv.ext fun x => ?_
  have := DFunLike.congr_fun hext ⟨x, IntermediateField.mem_top⟩
  exact this

end Kummer

section Characters

variable {G : Type*} [CommGroup G] [Fintype G]

omit [Valued Ω ℝ≥0] in
/-- The values of a character are `n`-th roots of unity, with `n` the order of `G`. -/
theorem MulChar.pow_card_eq_one (χ : MulChar G Ω) (σ : G) : χ σ ^ Fintype.card G = 1 := by
  rw [← map_pow, _root_.pow_card_eq_one, map_one]

omit [Valued Ω ℝ≥0] in
theorem MulChar.apply_ne_zero (χ : MulChar G Ω) (σ : G) : χ σ ≠ 0 := fun h => by
  have := MulChar.pow_card_eq_one χ σ
  rw [h, zero_pow Fintype.card_ne_zero] at this
  exact zero_ne_one this

omit [Valued Ω ℝ≥0] [Fintype G] in
theorem MulChar.inv_apply' (χ : MulChar G Ω) (σ : G) : (χ σ)⁻¹ = χ σ⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, inv_mul_cancel, map_one]

/-- A character has values of value `1`. -/
theorem MulChar.valuation_apply (χ : MulChar G Ω) (σ : G) : Valued.v (χ σ) = 1 :=
  valuation_eq_one_of_pow_eq_one Fintype.card_ne_zero (MulChar.pow_card_eq_one χ σ)

/-- If `p` does not divide the order of `G`, then `Ω` has enough roots of unity for the characters of `G`. -/
theorem hasEnoughRootsOfUnity [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hp : ¬ p ∣ Fintype.card G) : HasEnoughRootsOfUnity Ω (Monoid.exponent Gˣ) := by
  have hdvd : Monoid.exponent Gˣ ∣ Fintype.card G :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun u => Units.ext (by
      rw [Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one])
  have : NeZero ((Monoid.exponent Gˣ : ℕ) : Ω) :=
    ⟨natCast_ne_zero p fun h => hp (h.trans hdvd)⟩
  infer_instance

variable [HasEnoughRootsOfUnity Ω (Monoid.exponent Gˣ)] [Fintype (MulChar G Ω)]

omit [Valued Ω ℝ≥0] [Fintype (MulChar G Ω)] in
/-- For `σ ≠ 1` some character has `χ(σ) ≠ 1`. -/
theorem exists_apply_ne_one {σ : G} (hσ : σ ≠ 1) : ∃ χ : MulChar G Ω, χ σ ≠ 1 :=
  MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity G Ω hσ

omit [Valued Ω ℝ≥0] in
/-- **The orthogonality of the characters** (Lemma 7.4.39, part 4). The sum of `χ(σ)⁻¹` over the characters `χ` of `G` is `n` for `σ = 1` and `0` for `σ ≠ 1`. -/
theorem sum_inv_apply [DecidableEq G] (σ : G) :
    ∑ χ : MulChar G Ω, (χ σ)⁻¹ = if σ = 1 then (Fintype.card G : Ω) else 0 := by
  simp_rw [MulChar.inv_apply']
  split_ifs with h
  · subst h
    simp only [inv_one, map_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h1 := MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity G Ω
    rw [Nat.card_eq_fintype_card, Nat.card_congr (toUnits (G := G)).toEquiv.symm,
      Nat.card_eq_fintype_card] at h1
    rw [h1]
  · obtain ⟨χ, hχ⟩ := exists_apply_ne_one (Ω := Ω) (inv_ne_one.2 h)
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

omit [Valued Ω ℝ≥0] in
/-- **The averages over the characters** (Step 2 of the proof of Theorem 7.4.41). For each family `a : G → Ω`, the sum over the characters `χ` of `n⁻¹ Σ_σ χ(σ)⁻¹ a_σ` is `a_1`. -/
theorem sum_average (hn : (Fintype.card G : Ω) ≠ 0) (a : G → Ω) :
    ∑ χ : MulChar G Ω, (Fintype.card G : Ω)⁻¹ * ∑ σ : G, (χ σ)⁻¹ * a σ = a 1 := by
  classical
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_inv_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact inv_mul_cancel_left₀ hn _

end Characters

section Setting

/-- **The setting of the tame base change** (Lemma 7.4.39 of the handbook). The finite group `G` acts on the field `Ml` by ring automorphisms. The fields record Lemma 7.4.39, parts 1 and 3, and the setting:

* `κ ≤ M ≤ Ml` and `κ ≤ l ≤ Ml`, `M` is closed, `κ` is algebraically closed in `M`, and `l` is algebraic over `κ`;
* `G` fixes `M`, and each element of `Ml` that `G` fixes lies in `M` (part 1);
* `G` maps `l` into `l`, and each `σ ≠ 1` moves an element of `l` (part 1);
* `G` keeps the valuation (part 3);
* each `ζ ∈ Ω` with `ζ ^ n = 1` lies in `κ`, with `n` the order of `G` (part 4; see `roots_mem_of_isClosed`). -/
structure TameBaseChange (κ M l Ml : Subfield Ω) (G : Type*) [Group G] [Fintype G] where
  /-- The action of `G` on `Ml`. -/
  act : G →* RingAut Ml
  κ_le_M : κ ≤ M
  κ_le_l : κ ≤ l
  l_le : l ≤ Ml
  M_le : M ≤ Ml
  isClosed_M : IsClosed (M : Set Ω)
  /-- The field `κ` is algebraically closed in `M`. -/
  algClosed : ∀ x ∈ M, IsAlgebraic κ x → x ∈ κ
  /-- The field `l` is algebraic over `κ`. -/
  isAlgebraic : ∀ x ∈ l, IsAlgebraic κ x
  map_mem : ∀ (σ : G) (x : Ml), (x : Ω) ∈ l → (act σ x : Ω) ∈ l
  fix : ∀ (σ : G) (x : Ml), (x : Ω) ∈ M → act σ x = x
  mem_of_fix : ∀ x : Ml, (∀ σ : G, act σ x = x) → (x : Ω) ∈ M
  faithful : ∀ σ : G, σ ≠ 1 → ∃ x : Ml, (x : Ω) ∈ l ∧ act σ x ≠ x
  valuation : ∀ (σ : G) (x : Ml), Valued.v (act σ x : Ω) = Valued.v (x : Ω)
  roots : ∀ ζ : Ω, ζ ^ Fintype.card G = 1 → ζ ∈ κ

namespace TameBaseChange

variable {κ M l Ml : Subfield Ω} {G : Type*} [CommGroup G] [Fintype G]
  (B : TameBaseChange κ M l Ml G)

theorem act_one (x : Ml) : B.act 1 x = x := by rw [map_one]; rfl

theorem act_mul (σ τ : G) (x : Ml) : B.act (σ * τ) x = B.act σ (B.act τ x) := by
  rw [map_mul]; rfl

theorem act_act_inv (σ : G) (x : Ml) : B.act σ (B.act σ⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem valuation_act_sub (σ : G) (x y : Ml) :
    Valued.v ((B.act σ x : Ω) - B.act σ y) = Valued.v ((x : Ω) - y) := by
  have h := B.valuation σ (x - y)
  rw [map_sub] at h
  exact h

include B in
/-- An element of `l` and of `M` lies in `κ`. -/
theorem mem_of_mem_l_of_mem_M {x : Ω} (hl : x ∈ l) (hM : x ∈ M) : x ∈ κ :=
  B.algClosed x hM (B.isAlgebraic x hl)

include B in
/-- The value `χ(σ)` lies in `κ`. -/
theorem chi_mem_κ (χ : MulChar G Ω) (σ : G) : χ σ ∈ κ :=
  B.roots _ (MulChar.pow_card_eq_one χ σ)

/-- The value `χ(σ)` of a character as an element of `Ml`. -/
def chi (χ : MulChar G Ω) (σ : G) : Ml :=
  ⟨χ σ, B.M_le (B.κ_le_M (B.chi_mem_κ χ σ))⟩

theorem coe_chi (χ : MulChar G Ω) (σ : G) : (B.chi χ σ : Ω) = χ σ := rfl

theorem chi_ne_zero (χ : MulChar G Ω) (σ : G) : B.chi χ σ ≠ 0 := fun h =>
  MulChar.apply_ne_zero χ σ (congrArg Subtype.val h)

theorem chi_mul (χ : MulChar G Ω) (σ τ : G) : B.chi χ (σ * τ) = B.chi χ σ * B.chi χ τ :=
  Subtype.ext (map_mul χ σ τ)

theorem act_chi (χ : MulChar G Ω) (σ τ : G) : B.act τ (B.chi χ σ) = B.chi χ σ :=
  B.fix τ _ (B.κ_le_M (B.chi_mem_κ χ σ))

/-- **The component of `z` for a character `χ`** (Lemma 7.4.39, part 5): `z_χ = n⁻¹ Σ_σ χ(σ)⁻¹ σ(z)`. -/
noncomputable def comp (χ : MulChar G Ω) (z : Ml) : Ml :=
  (Fintype.card G : Ml)⁻¹ * ∑ σ : G, (B.chi χ σ)⁻¹ * B.act σ z

theorem coe_comp (χ : MulChar G Ω) (z : Ml) :
    (B.comp χ z : Ω) = (Fintype.card G : Ω)⁻¹ * ∑ σ : G, (χ σ)⁻¹ * (B.act σ z : Ω) := by
  change Ml.subtype (B.comp χ z) = _
  simp only [comp, map_mul, map_inv₀, map_natCast, map_sum]
  rfl

/-- **The component is an eigenvector** (Lemma 7.4.39, part 5): `τ(z_χ) = χ(τ) z_χ`. -/
theorem act_comp (χ : MulChar G Ω) (z : Ml) (τ : G) :
    B.act τ (B.comp χ z) = B.chi χ τ * B.comp χ z := by
  have hsum : ∑ σ : G, (B.chi χ σ)⁻¹ * B.act σ z =
      ∑ σ : G, (B.chi χ τ)⁻¹ * ((B.chi χ σ)⁻¹ * B.act τ (B.act σ z)) := by
    refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_).symm
    simp only [Equiv.coe_mulLeft]
    rw [act_mul, chi_mul, mul_inv, mul_assoc]
  simp only [comp, map_mul, map_inv₀, map_natCast, map_sum, act_chi]
  rw [hsum, ← Finset.mul_sum, mul_left_comm, mul_inv_cancel_left₀ (B.chi_ne_zero χ τ)]

/-- **The components sum to `z`** (Lemma 7.4.39, part 5). -/
theorem sum_comp [HasEnoughRootsOfUnity Ω (Monoid.exponent Gˣ)]
    [Fintype (MulChar G Ω)] (hn : (Fintype.card G : Ω) ≠ 0) (z : Ml) :
    ∑ χ : MulChar G Ω, (B.comp χ z : Ω) = z := by
  simp_rw [coe_comp]
  rw [sum_average hn fun σ => (B.act σ z : Ω), act_one]

/-- **The element `ϖ_χ`** (Lemma 7.4.39, part 4). For each character `χ` there is `ϖ ∈ l`, `ϖ ≠ 0`, with `σ(ϖ) = χ(σ) ϖ` for each `σ ∈ G`. The maps `σ` restricted to `l` are distinct, so they are linearly independent by the theorem of Dedekind and Artin, and `Σ_σ χ(σ)⁻¹ σ` is not zero on `l`. -/
theorem exists_varpi (hn : (Fintype.card G : Ω) ≠ 0) (χ : MulChar G Ω) :
    ∃ w : Ml, w ≠ 0 ∧ (w : Ω) ∈ l ∧ ∀ τ : G, B.act τ w = B.chi χ τ * w := by
  classical
  let incl : l →+* Ml := Subfield.inclusion B.l_le
  let f : G → (l →* Ω) := fun σ =>
    (Ml.subtype.comp ((B.act σ : Ml ≃+* Ml).toRingHom.comp incl)).toMonoidHom
  have hf : ∀ σ x, f σ x = (B.act σ (incl x) : Ω) := fun _ _ => rfl
  have hinj : Function.Injective f := by
    intro σ τ hστ
    by_contra hne
    obtain ⟨x, hxl, hx⟩ := B.faithful (τ⁻¹ * σ) (by rwa [ne_eq, inv_mul_eq_one, eq_comm])
    have h1 : f σ ⟨x, hxl⟩ = f τ ⟨x, hxl⟩ := by rw [hστ]
    rw [hf, hf] at h1
    have h2 : incl ⟨x, hxl⟩ = x := Subtype.ext rfl
    rw [h2] at h1
    apply hx
    rw [act_mul, Subtype.ext h1, ← act_mul, inv_mul_cancel, act_one]
  have hli := (linearIndependent_monoidHom l Ω).comp f hinj
  have hex : ∃ x : l, ∑ σ : G, (χ σ)⁻¹ * f σ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := Fintype.linearIndependent_iff.1 hli (fun σ => (χ σ)⁻¹) (by
      funext x
      simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      exact hall x) 1
    rw [map_one, inv_one] at h0
    exact one_ne_zero h0
  obtain ⟨x, hx⟩ := hex
  refine ⟨B.comp χ (incl x), fun h => ?_, ?_, B.act_comp χ (incl x)⟩
  · have h1 := congrArg Subtype.val h
    rw [coe_comp] at h1
    exact hx ((mul_eq_zero.1 h1).resolve_left (inv_ne_zero hn))
  · rw [coe_comp]
    refine mul_mem (inv_mem (natCast_mem l _)) (sum_mem fun σ _ => mul_mem
      (inv_mem (B.κ_le_l (B.chi_mem_κ χ σ))) (B.map_mem σ _ x.2))

/-- **The descended component** (Lemma 7.4.39, part 5): `ϖ_χ⁻¹ z_χ ∈ M`. -/
theorem inv_mul_comp_mem (χ : MulChar G Ω) {w : Ml}
    (hw : ∀ τ : G, B.act τ w = B.chi χ τ * w) (z : Ml) : (w : Ω)⁻¹ * B.comp χ z ∈ M := by
  refine B.mem_of_fix (w⁻¹ * B.comp χ z) fun τ => ?_
  rw [map_mul, map_inv₀, act_comp, hw, mul_inv, mul_mul_mul_comm,
    inv_mul_cancel₀ (B.chi_ne_zero χ τ), one_mul]

/-- **The average** `n⁻¹ Σ_σ σ(z)`. -/
noncomputable def avg (z : Ml) : Ml :=
  (Fintype.card G : Ml)⁻¹ * ∑ σ : G, B.act σ z

theorem avg_sub (x y : Ml) : B.avg (x - y) = B.avg x - B.avg y := by
  simp only [avg, map_sub, Finset.sum_sub_distrib, mul_sub]

theorem avg_sum {ι : Type*} (s : Finset ι) (x : ι → Ml) :
    B.avg (∑ i ∈ s, x i) = ∑ i ∈ s, B.avg (x i) := by
  simp only [avg, map_sum]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem avg_mul_of_fix (x t : Ml) (ht : ∀ σ : G, B.act σ t = t) :
    B.avg (x * t) = B.avg x * t := by
  simp only [avg, map_mul, ht, ← Finset.sum_mul, mul_assoc]

theorem avg_of_mem (hn : (Fintype.card G : Ω) ≠ 0) {x : Ml} (hx : (x : Ω) ∈ M) :
    B.avg x = x := by
  have hn' : (Fintype.card G : Ml) ≠ 0 := fun h => hn (by
    have := congrArg Subtype.val h
    rwa [show ((Fintype.card G : Ml) : Ω) = (Fintype.card G : Ω) from
      map_natCast Ml.subtype _] at this)
  simp only [avg, B.fix _ x hx, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn' x

theorem act_avg (z : Ml) (τ : G) : B.act τ (B.avg z) = B.avg z := by
  simp only [avg, map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by
    simp only [Equiv.coe_mulLeft]
    rw [act_mul]

theorem coe_avg (z : Ml) :
    (B.avg z : Ω) = (Fintype.card G : Ω)⁻¹ * ∑ σ : G, (B.act σ z : Ω) := by
  change Ml.subtype (B.avg z) = _
  simp only [avg, map_mul, map_inv₀, map_natCast, map_sum]
  rfl

/-- The average of an element of `l` lies in `κ`. -/
theorem avg_mem_κ {x : Ml} (hx : (x : Ω) ∈ l) : (B.avg x : Ω) ∈ κ := by
  refine B.mem_of_mem_l_of_mem_M ?_ (B.mem_of_fix _ (B.act_avg x))
  rw [coe_avg]
  exact mul_mem (inv_mem (natCast_mem l _)) (sum_mem fun σ _ => B.map_mem σ x hx)

/-- The average does not increase the value, when `v n = 1`. -/
theorem valuation_avg_le (hn : Valued.v (Fintype.card G : Ω) = 1) (z : Ml) :
    Valued.v (B.avg z : Ω) ≤ Valued.v (z : Ω) := by
  rw [coe_avg, map_mul, map_inv₀, hn, inv_one, one_mul]
  exact Valuation.map_sum_le _ fun σ _ => (B.valuation σ z).le

/-- **`σ` maps `l(Y)` into `l(σ(Y))`.** -/
theorem act_mem_adjoin (σ : G) (Y z : Ml) (hz : (z : Ω) ∈ l⟮(Y : Ω)⟯) :
    (B.act σ z : Ω) ∈ l⟮(B.act σ Y : Ω)⟯ := by
  set S : Subfield Ω := ((l⟮(B.act σ Y : Ω)⟯.toSubfield).comap
    (Ml.subtype.comp (B.act σ : Ml ≃+* Ml).toRingHom)).map Ml.subtype with hS
  have hlS : ∀ x : l, algebraMap l Ω x ∈ S := fun x =>
    ⟨⟨x, B.l_le x.2⟩, l⟮(B.act σ Y : Ω)⟯.algebraMap_mem ⟨_, B.map_mem σ ⟨x, B.l_le x.2⟩ x.2⟩,
      rfl⟩
  have hYS : (Y : Ω) ∈ S.toIntermediateField hlS := ⟨Y, mem_adjoin_simple_self l _, rfl⟩
  obtain ⟨u, hu, hu'⟩ := adjoin_simple_le_iff.2 hYS hz
  have : u = z := Subtype.ext hu'
  subst this
  exact hu

/-- **`σ` maps a coordinate to a coordinate** (Lemma 7.4.39, part 3). If `Ml` lies in the closure of `l(Y)`, then it lies in the closure of `l(σ(Y))`. -/
theorem subset_closure_act [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] (σ : G) (Y : Ml)
    (hY : (Ml : Set Ω) ⊆ closure (l⟮(Y : Ω)⟯ : Set Ω)) :
    (Ml : Set Ω) ⊆ closure (l⟮(B.act σ Y : Ω)⟯ : Set Ω) := by
  intro x hx
  rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
  intro ε hε
  set u := B.act σ⁻¹ ⟨x, hx⟩ with hu
  obtain ⟨y, hy, hyu⟩ := T3PDegreeAtMostM.mem_closure_iff_valuation.1 (hY u.2) ε hε
  have hlMl : ∀ c : l, algebraMap l Ω c ∈ Ml := fun c => B.l_le c.2
  have hyMl : y ∈ Ml := (adjoin_simple_le_iff (K := Ml.toIntermediateField hlMl)).2 Y.2 hy
  refine ⟨B.act σ ⟨y, hyMl⟩, B.act_mem_adjoin σ Y ⟨y, hyMl⟩ hy, ?_⟩
  have hx' : x = (B.act σ u : Ω) := by rw [hu, act_act_inv]
  rw [hx', valuation_act_sub]
  exact hyu

/-- **`σ` keeps the values over `l`.** Each value `v (σ(Y) - c)` with `c ∈ l` is a value `v (Y - c')` with `c' ∈ l`. -/
theorem exists_valuation_act_sub (σ : G) (Y : Ml) {c : Ω} (hc : c ∈ l) :
    ∃ c' ∈ l, Valued.v ((B.act σ Y : Ω) - c) = Valued.v ((Y : Ω) - c') := by
  refine ⟨B.act σ⁻¹ ⟨c, B.l_le hc⟩, B.map_mem _ _ hc, ?_⟩
  conv_lhs => rw [show c = (B.act σ (B.act σ⁻¹ ⟨c, B.l_le hc⟩) : Ω) by rw [act_act_inv]]
  rw [valuation_act_sub]

/-- **`σ` maps a split coordinate to a split coordinate at the same distance** (Lemma 7.4.39, part 3). -/
theorem isSplitAt_act (σ : G) (Y : Ml) {D D' : ℝ≥0} (hY : IsSplitAt l Y D)
    (hY' : IsSplitAt l (B.act σ Y) D') : D = D' :=
  hY.eq_of_forall hY' (fun _ hc => B.exists_valuation_act_sub σ Y hc) fun c hc =>
    ⟨B.act σ ⟨c, B.l_le hc⟩, B.map_mem σ _ hc, (B.valuation_act_sub σ Y ⟨c, B.l_le hc⟩).symm⟩

end TameBaseChange

end Setting

end T3TameBaseChange

end Singularity
