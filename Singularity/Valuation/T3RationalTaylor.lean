/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalComplete
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# The Taylor map along a `p`-basis and the bound for the Hasse derivatives

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves Lemma 7.4.3 of Volume 9 of the handbook (Lemma 6.11.3), the Taylor map along a finite `p`-basis, and Lemma 7.4.4, part 2 (Lemma 6.11.4, part 2), the linear bound for the Hasse derivatives.

Let `K` be a field of characteristic `p` with a finite `p`-basis `ζ`, indexed by a finite type `ι`. The Taylor map `T : K → K[[Z]]` is the ring homomorphism with `T (ζ i) = ζ i + Z i` whose constant coefficient is the identity. The Hasse derivative `∂^[α] g` is the coefficient of `Z ^ α` in `T g`.

## Main definitions

* `Singularity.T3RationalTaylor.shift ζ`: the family `ζ i + Z i` in `MvPowerSeries ι K`.
* `Singularity.T3RationalTaylor.binom β μ`: the product of the binomial coefficients `choose (β i) (μ i)` in `K`.
* `Singularity.T3RationalTaylor.hasse hζ α g`: the Hasse derivative `∂^[α] g` along the `p`-basis `ζ`. It is defined by the recursion `∂^[α] g = ∑ β, binom β α' * (∂^[α''] c_β) ^ p * ζ ^ (β - α')` of the proof of Lemma 7.4.4, where `g = ∑ β, c_β ^ p * ζ ^ β` and `α = α' + p * α''` with `α' < p`.
* `Singularity.T3RationalTaylor.taylor hζ`: the Taylor map `T`, as a ring homomorphism `K →+* MvPowerSeries ι K`.

## Main results

* `Singularity.T3RationalTaylor.coeff_taylor`, `taylor_zeta`, `constantCoeff_taylor`, `taylor_pow`: Lemma 7.4.3, parts 3 to 5. The coefficient of `Z ^ α` in `T g` is `∂^[α] g`, `T (ζ i) = ζ i + Z i`, `∂^[0] g = g`, and `T (a ^ p) = T a ^ p`.
* `Singularity.T3RationalTaylor.hasse_add`, `hasse_mul`, `taylor_algebraMap`, `hasse_algebraMap_mul`: Lemma 7.4.3, part 4. Each `∂^[α]` is additive, the product formula `∂^[α] (g * h) = ∑ β + γ = α, ∂^[β] g * ∂^[γ] h` holds, and each `∂^[α]` is linear over a perfect subfield `k`.
* `Singularity.T3RationalTaylor.eq_taylor`: the ring homomorphism `T` is unique. Each ring homomorphism `K → K[[Z]]` whose constant coefficient is the identity and that maps `ζ i` to `ζ i + Z i` is `T`. This replaces part 2 of Lemma 7.4.3.
* `Singularity.T3RationalTaylor.hasse_eq`: the formula for `∂^[α]` of an expansion in the proof of Lemma 7.4.4, part 2.
* `Singularity.T3RationalTaylor.valuation_hasse_le`: Lemma 7.4.4, part 2 (Lemma 6.11.4, part 2). If `Kc ≥ 1` is a constant of part 1, then `v (∂^[α] g) * v (ζ ^ α) ≤ (Kc ^ (p / (p - 1))) ^ |α| * v g`. In additive notation, `ν(∂^[α] g) ≥ ν(g) - C · α` with `C_i = ν(ζ_i) + κ p / (p - 1)` and `κ = log_ρ Kc`.
* `Singularity.T3RationalTaylor.exists_valuation_hasse_le`: Lemma 7.4.4, parts 1 and 2 together, for a complete valued field of rank one.

## The proof

The handbook builds `T` from the truncated maps `T_r : K → K[Z]/(Z_i ^ (p ^ r))` and glues them. This file defines the Hasse derivatives directly by the recursion of the proof of Lemma 7.4.4. The coefficient of `Z ^ α` in `F ^ p * (ζ + Z) ^ β`, for `β < p`, is `binom β α' * (coeff α'' F) ^ p * ζ ^ (β - α')` (`coeff_pow_mul_pmon`), since `F ^ p` has only exponents divisible by `p` and `(ζ + Z) ^ β` has only exponents at most `β`. So the recursion says that `T g = ∑ β, T (c_β) ^ p * (ζ + Z) ^ β` (`taylor_eq`). This is the fixed point equation of `Singularity/Valuation/T3RationalComplete.lean`, in `K[[Z]]` in place of `K`.

The products come from the same two defects as in `Singularity/Valuation/T3RationalComplete.lean`: `T (c * ζ ^ γ) - T c * (ζ + Z) ^ γ` and `T (x * y) - T x * T y`. Each is a sum of `p`-th powers of defects of the same kind, times power series. Their constant coefficients are `0`. If all the defects have order at least `n + 1`, then their `p`-th powers have order at least `p * (n + 1) ≥ n + 2`. So the defects have every order, and they are `0`. The uniqueness of `T` uses the same argument for the difference of two such maps.

The bound of Lemma 7.4.4, part 2, follows the handbook. By induction on `r`, `v (∂^[α] g) * v (ζ ^ α) ≤ Kc ^ S(r) * v g` for `α < p ^ r`, with `S(0) = 0` and `S(r + 1) = p * S(r) + 1` (`valuation_hasse_mul_le`). Then `S(r) * (p - 1) = p ^ r - 1`, and `p ^ (r - 1) ≤ |α|` for the least such `r`.

## The scope

* Lemma 7.4.3, part 1 (the monomials `ζ ^ β` with `β < p ^ r` are a basis of `K` over `K ^ (p ^ r)`), and part 2 (the truncated maps `T_r`) are not proved here. The map `T` is built with no truncation, and `eq_taylor` gives its uniqueness. The linearity of `∂^[α]` over `K ^ (p ^ r)` for `α < p ^ r` is not proved here.
* The file does not prove that the automorphism of Theorem 7.4.5 in `Singularity/Valuation/T3RationalComplete.lean` is the sum of the Taylor series `∑ α, ∂^[α] g * δ ^ α`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.3 (Lemma 6.11.3) and Lemma 7.4.4, part 2 (Lemma 6.11.4, part 2).
* The handbook, Volume 9, Section 6.11: Lemma 6.11.3 and Lemma 6.11.4.
-/

open scoped NNReal

open MvPowerSeries Finset

namespace Singularity

namespace T3RationalTaylor

open T3RationalComplete

section Order

variable {ι R : Type*} [CommRing R]

/-- **A sum of two power series of large order.** -/
theorem le_order_add {n : ℕ∞} {f g : MvPowerSeries ι R} (hf : n ≤ f.order) (hg : n ≤ g.order) :
    n ≤ (f + g).order :=
  (le_min hf hg).trans min_order_le_add

/-- **A difference of two power series of large order.** -/
theorem le_order_sub {n : ℕ∞} {f g : MvPowerSeries ι R} (hf : n ≤ f.order) (hg : n ≤ g.order) :
    n ≤ (f - g).order := by
  rw [sub_eq_add_neg]
  exact le_order_add hf (by rwa [order_neg])

/-- **A finite sum of power series of large order.** -/
theorem le_order_sum {J : Type*} (s : Finset J) {n : ℕ∞} {f : J → MvPowerSeries ι R}
    (h : ∀ j ∈ s, n ≤ (f j).order) : n ≤ (∑ j ∈ s, f j).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_order_add (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **A multiple of a power series of large order.** -/
theorem le_order_mul_left {n : ℕ∞} {f : MvPowerSeries ι R} (g : MvPowerSeries ι R)
    (hf : n ≤ f.order) : n ≤ (f * g).order :=
  (hf.trans le_self_add).trans le_order_mul

/-- **A power of a power series of large order.** -/
theorem le_order_pow_of_le {n m : ℕ} {f : MvPowerSeries ι R} (hf : (n : ℕ∞) ≤ f.order) :
    ((m * n : ℕ) : ℕ∞) ≤ (f ^ m).order := by
  refine le_trans ?_ (le_order_pow m)
  rw [Nat.cast_mul, ← nsmul_eq_mul]
  exact nsmul_le_nsmul_right hf m

/-- **A power series of every order is `0`.** -/
theorem eq_zero_of_forall_le_order {f : MvPowerSeries ι R}
    (h : ∀ n : ℕ, (n : ℕ∞) ≤ f.order) : f = 0 := by
  rw [← order_eq_top_iff]
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have h1 := h (m + 1)
  rw [← hm, Nat.cast_le] at h1
  omega

/-- **The induction on the order.** Let `D x` be power series with constant coefficient `0`. If the order at least `n + 1` for all `D x` gives the order at least `p * (n + 1)` for all `D x`, with `p ≥ 2`, then each `D x` is `0`. -/
theorem eq_zero_of_order_step {X : Type*} {p : ℕ} (hp : 2 ≤ p) {D : X → MvPowerSeries ι R}
    (h0 : ∀ x, constantCoeff (D x) = 0)
    (hstep : ∀ n : ℕ, (∀ x, ((n + 1 : ℕ) : ℕ∞) ≤ (D x).order) →
      ∀ x, ((p * (n + 1) : ℕ) : ℕ∞) ≤ (D x).order) (x : X) : D x = 0 := by
  have key : ∀ n : ℕ, ∀ x, ((n + 1 : ℕ) : ℕ∞) ≤ (D x).order := by
    intro n
    induction n with
    | zero => intro x; simpa using (one_le_order_iff_constCoeff_eq_zero.mpr (h0 x))
    | succ n ih =>
      intro x
      refine le_trans ?_ (hstep n ih x)
      exact Nat.cast_le.mpr (by nlinarith)
  exact eq_zero_of_forall_le_order fun n => le_trans (Nat.cast_le.mpr (Nat.le_succ n)) (key n x)

end Order

section Exponent

variable {ι : Type*} [Fintype ι]

variable (p : ℕ) in
/-- **The quotients by `p` of a finitely supported exponent.** -/
noncomputable def fdiv (α : ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (divP p ⇑α)

/-- **The remainders modulo `p` of a finitely supported exponent.** -/
noncomputable def fmod {p : ℕ} [Fact p.Prime] (α : ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (pexp (modP (p := p) ⇑α))

theorem coe_fdiv (p : ℕ) (α : ι →₀ ℕ) : ⇑(fdiv p α) = divP p ⇑α := by
  simp [fdiv]

theorem coe_fmod {p : ℕ} [Fact p.Prime] (α : ι →₀ ℕ) : ⇑(fmod (p := p) α) = pexp (modP (p := p) ⇑α) := by
  simp [fmod]

/-- **Division with remainder of an exponent.** `α = p * (α / p) + α % p` in each entry. -/
theorem eq_smul_fdiv_add_fmod {p : ℕ} [Fact p.Prime] (α : ι →₀ ℕ) :
    α = p • fdiv p α + fmod (p := p) α := by
  ext i
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coe_fdiv, coe_fmod, divP, pexp, modP]
  exact (Nat.div_add_mod (α i) p).symm

theorem fmod_le {p : ℕ} [Fact p.Prime] (α : ι →₀ ℕ) : fmod (p := p) α ≤ α := by
  intro i
  rw [coe_fmod]
  exact Nat.mod_le _ _

/-- **The quotient has a smaller degree.** -/
theorem degree_fdiv_lt {p : ℕ} [hp : Fact p.Prime] {α : ι →₀ ℕ} (h : α ≠ 0) :
    (fdiv p α).degree < α.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h'
    push Not at h'
    exact h (Finsupp.ext h')
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [coe_fdiv]
    exact Nat.div_le_self _ _
  · rw [coe_fdiv]
    exact Nat.div_lt_self (Nat.pos_of_ne_zero hi) hp.out.one_lt

end Exponent

section Binom

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]

/-- **The binomial coefficient of two exponents.** The product of the binomial coefficients `choose (β i) (μ i)`, in the ring `K`. -/
def binom (β μ : ι → ℕ) : K :=
  ∏ i, ((β i).choose (μ i) : K)

theorem binom_zero (β : ι → ℕ) : binom (K := K) β 0 = 1 := by
  simp [binom]

theorem binom_eq_zero {β μ : ι → ℕ} (h : ¬ μ ≤ β) : binom (K := K) β μ = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, β i < μ i := by
    by_contra h'
    push Not at h'
    exact h h'
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])

/-- **The family `ζ + Z`.** The power series `ζ i + Z i` in `MvPowerSeries ι K`. -/
noncomputable def shift (ζ : ι → K) (i : ι) : MvPowerSeries ι K :=
  C (ζ i) + X i

theorem constantCoeff_mon_shift (ζ : ι → K) (γ : ι → ℕ) :
    constantCoeff (mon (shift ζ) γ) = mon ζ γ := by
  simp [mon, shift, map_prod, map_pow]

/-- **The binomial expansion of `(ζ + Z) ^ γ`.** -/
theorem mon_shift_eq [DecidableEq ι] (ζ : ι → K) (γ : ι → ℕ) :
    mon (shift ζ) γ = ∑ μ ∈ Fintype.piFinset fun i => Finset.range (γ i + 1),
      monomial (Finsupp.equivFunOnFinite.symm μ) (binom γ μ * mon ζ (γ - μ)) := by
  have h1 : ∀ i, shift ζ i ^ γ i = ∑ m ∈ Finset.range (γ i + 1),
      monomial (Finsupp.single i m) (ζ i ^ (γ i - m) * ((γ i).choose m : K)) := by
    intro i
    rw [shift, add_comm, add_pow]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [X_pow_eq, ← map_pow, ← map_natCast (C (σ := ι) (R := K)), mul_assoc, ← map_mul,
      ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
  rw [mon]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [prod_monomial, Finsupp.equivFunOnFinite_symm_eq_sum]
  congr 1
  rw [binom, mon, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

end Binom

section Coeff

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem algebraMap_mvPowerSeries_injective :
    Function.Injective (algebraMap K (MvPowerSeries ι K)) := by
  intro a b h
  rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h
  exact C_injective h

omit hp in
variable (ι p) in
/-- **The ring `K[[Z]]` has the characteristic `p`.** -/
theorem charP_mvPowerSeries : CharP (MvPowerSeries ι K) p :=
  charP_of_injective_algebraMap algebraMap_mvPowerSeries_injective p

attribute [local instance] charP_mvPowerSeries

omit [Fintype ι] in
/-- **The coefficients of a `p`-th power.** The coefficient of `Z ^ d` in `F ^ p` is `0` unless `p` divides each entry of `d`, and the coefficient of `Z ^ (p * e)` is the `p`-th power of the coefficient of `Z ^ e` in `F`. -/
theorem coeff_pow_char (F : MvPowerSeries ι K) (d : ι →₀ ℕ) :
    coeff d (F ^ p) = coeff d (F.expand p hp.out.ne_zero) ^ p := by
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, frobenius_def]

omit [Fintype ι] in
theorem coeff_pow_char_smul (F : MvPowerSeries ι K) (e : ι →₀ ℕ) :
    coeff (p • e) (F ^ p) = coeff e F ^ p := by
  rw [coeff_pow_char, coeff_expand_smul]

omit [Fintype ι] in
theorem coeff_pow_char_of_not_dvd (F : MvPowerSeries ι K) {d : ι →₀ ℕ} {i : ι}
    (h : ¬ p ∣ d i) : coeff d (F ^ p) = 0 := by
  rw [coeff_pow_char, coeff_expand_of_not_dvd p hp.out.ne_zero F h, zero_pow hp.out.ne_zero]

/-- **The coefficients of `F ^ p * (ζ + Z) ^ β`.** For `β < p`, the coefficient of `Z ^ α` in `F ^ p * (ζ + Z) ^ β` is `binom β α' * (coeff α'' F) ^ p * ζ ^ (β - α')`, where `α = α' + p * α''` with `α' < p`. -/
theorem coeff_pow_mul_pmon (ζ : ι → K) (F : MvPowerSeries ι K) (β : ι → Fin p)
    (α : ι →₀ ℕ) :
    coeff α (F ^ p * pmon p (shift ζ) β) =
      binom (pexp β) (pexp (modP (p := p) ⇑α)) * coeff (fdiv p α) F ^ p *
        mon ζ (pexp β - pexp (modP (p := p) ⇑α)) := by
  classical
  rw [pmon, mon_shift_eq, Finset.mul_sum, map_sum]
  simp_rw [coeff_mul_monomial]
  by_cases hmem : pexp (modP (p := p) ⇑α) ∈ Fintype.piFinset fun i => Finset.range (pexp β i + 1)
  · refine (Finset.sum_eq_single_of_mem _ hmem fun μ hμ hne => ?_).trans ?_
    swap
    · have hle : Finsupp.equivFunOnFinite.symm (pexp (modP (p := p) ⇑α)) ≤ α := fmod_le α
      rw [if_pos hle]
      have hsub : α - Finsupp.equivFunOnFinite.symm (pexp (modP (p := p) ⇑α)) = p • fdiv p α := by
        ext i
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          coe_fdiv, divP, Finsupp.coe_equivFunOnFinite_symm, pexp, modP]
        have := Nat.div_add_mod (α i) p
        omega
      rw [hsub, coeff_pow_char_smul]
      ring
    · split_ifs with hle
      · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ pexp (modP (p := p) ⇑α) i := by
          by_contra h'
          push Not at h'
          exact hne (funext h')
        have hμi : μ i < p := by
          have h1 := Fintype.mem_piFinset.mp hμ i
          rw [Finset.mem_range] at h1
          have h2 : pexp β i < p := (β i).2
          omega
        have hle' : μ i ≤ α i := by simpa using hle i
        refine mul_eq_zero_of_left (coeff_pow_char_of_not_dvd F (i := i) ?_) _
        rintro ⟨q, hq⟩
        apply hi
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm] at hq
        simp only [pexp, modP]
        have h3 : α i = p * q + μ i := by omega
        rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hμi]
      · rfl
  · rw [binom_eq_zero, zero_mul, zero_mul]
    · refine Finset.sum_eq_zero fun μ hμ => ?_
      split_ifs with hle
      · have hμ' := Fintype.mem_piFinset.mp hμ
        by_cases heq : μ = pexp (modP (p := p) ⇑α)
        · exact absurd (heq ▸ hμ) hmem
        · obtain ⟨i, hi⟩ : ∃ i, μ i ≠ pexp (modP (p := p) ⇑α) i := by
            by_contra h'
            push Not at h'
            exact heq (funext h')
          have hμi : μ i < p := by
            have h1 := hμ' i
            rw [Finset.mem_range] at h1
            have h2 : pexp β i < p := (β i).2
            omega
          have hle' : μ i ≤ α i := by simpa using hle i
          refine mul_eq_zero_of_left (coeff_pow_char_of_not_dvd F (i := i) ?_) _
          rintro ⟨q, hq⟩
          apply hi
          simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_equivFunOnFinite_symm] at hq
          simp only [pexp, modP]
          have h3 : α i = p * q + μ i := by omega
          rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hμi]
      · rfl
    · intro hle
      apply hmem
      refine Fintype.mem_piFinset.mpr fun i => ?_
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hle i)

end Coeff

section Taylor

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

attribute [local instance] charP_mvPowerSeries

/-- **The Hasse derivatives along a `p`-basis.** Volume 9, Lemma 7.4.3, part 3, of the handbook (Lemma 6.11.3, part 3). The Hasse derivative `∂^[α] g` of `g` along the `p`-basis `ζ`. For `α = 0` it is `g`. For `α ≠ 0`, write `g = ∑ β, c_β ^ p * ζ ^ β` and `α = α' + p * α''` with `α' < p`. Then `∂^[α] g = ∑ β, binom β α' * (∂^[α''] c_β) ^ p * ζ ^ (β - α')`, as in the proof of Lemma 7.4.4, part 2. `coeff_taylor` shows that it is the coefficient of `Z ^ α` in the Taylor map. -/
noncomputable def hasse (α : ι →₀ ℕ) (g : K) : K :=
  if h : α = 0 then g else
    ∑ β, binom (pexp β) (pexp (modP (p := p) ⇑α)) * hasse (fdiv p α) (hζ.coeff g β) ^ p *
      mon ζ (pexp β - pexp (modP (p := p) ⇑α))
termination_by α.degree
decreasing_by exact degree_fdiv_lt h

/-- **The Hasse derivative of order `0`.** Volume 9, Lemma 7.4.3, part 4, of the handbook: `∂^[0] g = g`. -/
theorem hasse_zero (g : K) : hasse hζ 0 g = g := by
  rw [hasse, dif_pos rfl]

/-- **The Hasse derivative of an expansion.** The formula of the proof of Volume 9, Lemma 7.4.4, part 2, of the handbook (Lemma 6.11.4, part 2). For `g = ∑ β, c_β ^ p * ζ ^ β` and `α = α' + p * α''` with `α' < p`, `∂^[α] g = ∑ β, binom β α' * (∂^[α''] c_β) ^ p * ζ ^ (β - α')`. -/
theorem hasse_eq (α : ι →₀ ℕ) (g : K) :
    hasse hζ α g = ∑ β, binom (pexp β) (pexp (modP (p := p) ⇑α)) *
      hasse hζ (fdiv p α) (hζ.coeff g β) ^ p * mon ζ (pexp β - pexp (modP (p := p) ⇑α)) := by
  by_cases h : α = 0
  · subst h
    have h0 : modP (p := p) ⇑(0 : ι →₀ ℕ) = modP (p := p) (0 : ι → ℕ) := rfl
    have h1 : pexp (modP (p := p) (0 : ι → ℕ)) = 0 := by
      funext i
      simp [pexp, modP]
    have h2 : fdiv p (0 : ι →₀ ℕ) = 0 := by
      ext i
      simp [coe_fdiv, divP]
    rw [h0, h1, h2, hasse_zero]
    conv_lhs => rw [hζ.coeff_spec g]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h3 : pexp β - (0 : ι → ℕ) = pexp β := by
      funext i
      simp
    rw [binom_zero, one_mul, hasse_zero, h3, pmon_def]
  · rw [hasse, dif_neg h]

theorem hasse_add_aux (n : ℕ) : ∀ α : ι →₀ ℕ, α.degree = n → ∀ g h : K,
    hasse hζ α (g + h) = hasse hζ α g + hasse hζ α h := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α hn g h
    by_cases h0 : α = 0
    · subst h0
      simp only [hasse_zero]
    · have hlt : (fdiv p α).degree < n := hn ▸ degree_fdiv_lt h0
      rw [hasse_eq hζ α (g + h), hasse_eq hζ α g, hasse_eq hζ α h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hζ.coeff_add, Pi.add_apply, ih _ hlt _ rfl, add_pow_char]
      ring

/-- **The Hasse derivatives are additive.** Volume 9, Lemma 7.4.3, part 4, of the handbook. -/
theorem hasse_add (α : ι →₀ ℕ) (g h : K) :
    hasse hζ α (g + h) = hasse hζ α g + hasse hζ α h :=
  hasse_add_aux hζ _ α rfl g h

/-- **The Taylor map as an additive map.** -/
noncomputable def taylorAdd : K →+ MvPowerSeries ι K where
  toFun g := fun α => hasse hζ α g
  map_zero' := by
    funext α
    have h := hasse_add hζ α 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  map_add' g h := by
    funext α
    exact hasse_add hζ α g h

theorem coeff_taylorAdd (α : ι →₀ ℕ) (g : K) : coeff α (taylorAdd hζ g) = hasse hζ α g :=
  rfl

theorem constantCoeff_taylorAdd (g : K) : constantCoeff (taylorAdd hζ g) = g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorAdd, hasse_zero]

/-- **The fixed point equation.** `T g = ∑ β, T (c_β) ^ p * (ζ + Z) ^ β` for `g = ∑ β, c_β ^ p * ζ ^ β`. -/
theorem taylorAdd_eq (g : K) :
    taylorAdd hζ g = ∑ β, taylorAdd hζ (hζ.coeff g β) ^ p * pmon p (shift ζ) β := by
  ext α
  rw [coeff_taylorAdd, map_sum, hasse_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coeff_pow_mul_pmon]
  rfl

/-- **Collecting the terms of a sum of `p`-monomials in a ring.** -/
theorem sum_pow_mul_fiber {R : Type*} [CommRing R] [CharP R p] {J : Type*} (s : Finset J)
    (f : J → R) (b : J → ι → Fin p) (w : (ι → Fin p) → R) :
    ∑ j ∈ s, f j ^ p * w (b j) = ∑ β, (∑ j ∈ s with b j = β, f j) ^ p * w β := by
  rw [← Finset.sum_fiberwise s b (fun j => f j ^ p * w (b j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

theorem taylorAdd_sum {J : Type*} (s : Finset J) (f : J → K) (b : J → ι → Fin p) :
    taylorAdd hζ (∑ j ∈ s, f j ^ p * pmon p ζ (b j)) =
      ∑ j ∈ s, taylorAdd hζ (f j) ^ p * pmon p (shift ζ) (b j) := by
  rw [taylorAdd_eq, hζ.coeff_sum]
  simp only [map_sum]
  exact (sum_pow_mul_fiber s (fun j => taylorAdd hζ (f j)) b (pmon p (shift ζ))).symm

theorem taylorAdd_pow (a : K) : taylorAdd hζ (a ^ p) = taylorAdd hζ a ^ p := by
  have h := taylorAdd_sum hζ (Finset.univ : Finset Unit) (fun _ => a)
    (fun _ => modP (0 : ι → ℕ))
  simp only [Finset.univ_unique, Finset.sum_singleton, pmon_modP_zero, mul_one] at h
  exact h

/-- **The Taylor map fixes a set of iterated `p`-th powers.** If each element of `S` is the `p`-th power of an element of `S`, then `T s = s` for `s ∈ S`. -/
theorem taylorAdd_fix {S : Set K} (hS : ∀ s ∈ S, ∃ t ∈ S, t ^ p = s) {s : K} (hs : s ∈ S) :
    taylorAdd hζ s = C s := by
  have h := eq_zero_of_order_step (hp.out.two_le) (X := S)
    (D := fun s => taylorAdd hζ s - C (s : K))
    (fun s => by simp [constantCoeff_taylorAdd])
    (fun n ih s => by
      obtain ⟨t, ht, hts⟩ := hS s s.2
      have e : taylorAdd hζ (s : K) - C (s : K) = (taylorAdd hζ t - C t) ^ p := by
        rw [← hts, taylorAdd_pow, sub_pow_char, map_pow]
      rw [e]
      exact le_order_pow_of_le (ih ⟨t, ht⟩))
    ⟨s, hs⟩
  exact sub_eq_zero.mp h

theorem taylorAdd_one : taylorAdd hζ 1 = 1 := by
  rw [taylorAdd_fix hζ (S := {1})
    (fun s hs => ⟨1, Set.mem_singleton 1, by rw [Set.mem_singleton_iff.mp hs, one_pow]⟩)
    (Set.mem_singleton 1), map_one]

/-- **The first defect vanishes.** `T (c * ζ ^ γ) = T c * (ζ + Z) ^ γ`. -/
theorem taylorAdd_mul_mon (c : K) (γ : ι → ℕ) :
    taylorAdd hζ (c * mon ζ γ) = taylorAdd hζ c * mon (shift ζ) γ := by
  have h := eq_zero_of_order_step (hp.out.two_le) (X := K × (ι → ℕ))
    (D := fun x => taylorAdd hζ (x.1 * mon ζ x.2) - taylorAdd hζ x.1 * mon (shift ζ) x.2)
    (fun x => by simp [constantCoeff_taylorAdd, constantCoeff_mon_shift])
    (fun n ih x => by
      obtain ⟨c, γ⟩ := x
      have key : taylorAdd hζ (c * mon ζ γ) - taylorAdd hζ c * mon (shift ζ) γ =
          ∑ α, (taylorAdd hζ (hζ.coeff c α * mon ζ (divP p (pexp α + γ))) -
            taylorAdd hζ (hζ.coeff c α) * mon (shift ζ) (divP p (pexp α + γ))) ^ p *
              pmon p (shift ζ) (modP (pexp α + γ)) := by
        have h1 : c * mon ζ γ = ∑ α, (hζ.coeff c α * mon ζ (divP p (pexp α + γ))) ^ p *
            pmon p ζ (modP (pexp α + γ)) := by
          calc c * mon ζ γ = (∑ α, hζ.coeff c α ^ p * pmon p ζ α) * mon ζ γ := by
                rw [← hζ.coeff_spec c]
            _ = _ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [mul_assoc, pmon_mul_mon, mul_pow, mul_assoc]
        rw [h1, taylorAdd_sum, taylorAdd_eq hζ c, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [mul_assoc (taylorAdd hζ (hζ.coeff c α) ^ p), pmon_mul_mon, sub_pow_char, mul_pow]
        ring
      show _ ≤ (taylorAdd hζ (c * mon ζ γ) - taylorAdd hζ c * mon (shift ζ) γ).order
      rw [key]
      exact le_order_sum _ fun α _ =>
        le_order_mul_left _ (le_order_pow_of_le (ih (hζ.coeff c α, divP p (pexp α + γ)))))
    (c, γ)
  exact sub_eq_zero.mp h

/-- **The Taylor map of an element of the `p`-basis.** Volume 9, Lemma 7.4.3, part 4, of the handbook: `T (ζ i) = ζ i + Z i`. -/
theorem taylorAdd_zeta (i : ι) : taylorAdd hζ (ζ i) = shift ζ i := by
  have h := taylorAdd_mul_mon hζ 1 (Pi.single i 1)
  simp only [one_mul, mon_single, taylorAdd_one] at h
  exact h

/-- **The second defect vanishes.** `T (x * y) = T x * T y`. -/
theorem taylorAdd_mul (x y : K) : taylorAdd hζ (x * y) = taylorAdd hζ x * taylorAdd hζ y := by
  have h := eq_zero_of_order_step (hp.out.two_le) (X := K × K)
    (D := fun x => taylorAdd hζ (x.1 * x.2) - taylorAdd hζ x.1 * taylorAdd hζ x.2)
    (fun x => by simp [constantCoeff_taylorAdd])
    (fun n ih xy => by
      obtain ⟨x, y⟩ := xy
      have hxy : x * y = ∑ α, ∑ β, (hζ.coeff x α * hζ.coeff y β) ^ p *
          mon ζ (pexp α + pexp β) := by
        calc x * y = (∑ α, hζ.coeff x α ^ p * pmon p ζ α) *
              ∑ β, hζ.coeff y β ^ p * pmon p ζ β := by
              rw [← hζ.coeff_spec x, ← hζ.coeff_spec y]
          _ = _ := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
              rw [mon_add, mul_pow]
              simp only [pmon]
              ring
      have key : taylorAdd hζ (x * y) - taylorAdd hζ x * taylorAdd hζ y = ∑ α, ∑ β,
          (taylorAdd hζ (hζ.coeff x α * hζ.coeff y β) -
            taylorAdd hζ (hζ.coeff x α) * taylorAdd hζ (hζ.coeff y β)) ^ p *
              (pmon p (shift ζ) α * pmon p (shift ζ) β) := by
        rw [hxy, map_sum, taylorAdd_eq hζ x, taylorAdd_eq hζ y, Finset.sum_mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [taylorAdd_mul_mon, taylorAdd_pow, mon_add, sub_pow_char, mul_pow]
        simp only [pmon]
        ring
      show _ ≤ (taylorAdd hζ (x * y) - taylorAdd hζ x * taylorAdd hζ y).order
      rw [key]
      exact le_order_sum _ fun α _ => le_order_sum _ fun β _ =>
        le_order_mul_left _ (le_order_pow_of_le (ih (hζ.coeff x α, hζ.coeff y β))))
    (x, y)
  exact sub_eq_zero.mp h

/-- **The Taylor map.** Volume 9, Lemma 7.4.3, part 3, of the handbook (Lemma 6.11.3, part 3). The ring homomorphism `T : K → K[[Z]]` along the `p`-basis `ζ`, with `T g = ∑ α, ∂^[α] g * Z ^ α`. -/
noncomputable def taylor : K →+* MvPowerSeries ι K where
  toFun := taylorAdd hζ
  map_one' := taylorAdd_one hζ
  map_mul' := taylorAdd_mul hζ
  map_zero' := map_zero _
  map_add' := map_add _

/-- **The coefficients of the Taylor map are the Hasse derivatives.** Volume 9, Lemma 7.4.3, part 3, of the handbook. -/
theorem coeff_taylor (α : ι →₀ ℕ) (g : K) : coeff α (taylor hζ g) = hasse hζ α g :=
  rfl

/-- **The constant coefficient of the Taylor map.** Volume 9, Lemma 7.4.3, part 4, of the handbook: `∂^[0] g = g`. -/
theorem constantCoeff_taylor (g : K) : constantCoeff (taylor hζ g) = g :=
  constantCoeff_taylorAdd hζ g

/-- **The Taylor map of an element of the `p`-basis.** Volume 9, Lemma 7.4.3, part 4, of the handbook: `T (ζ i) = ζ i + Z i`. -/
theorem taylor_zeta (i : ι) : taylor hζ (ζ i) = C (ζ i) + X i :=
  taylorAdd_zeta hζ i

/-- **The Taylor map of a `p`-th power.** Volume 9, Lemma 7.4.3, part 5, of the handbook: `T (a ^ p) = T a ^ p`, so the coefficient of `Z ^ (p * γ)` in `T (a ^ p)` is `(∂^[γ] a) ^ p` and the other coefficients are `0`. -/
theorem taylor_pow (a : K) : taylor hζ (a ^ p) = taylor hζ a ^ p :=
  map_pow _ a p

/-- **The Hasse derivatives of a `p`-th power.** Volume 9, Lemma 7.4.3, part 5, of the handbook. `∂^[p * γ] (a ^ p) = (∂^[γ] a) ^ p`. -/
theorem hasse_pow_smul (a : K) (γ : ι →₀ ℕ) : hasse hζ (p • γ) (a ^ p) = hasse hζ γ a ^ p := by
  rw [← coeff_taylor, taylor_pow, coeff_pow_char_smul, coeff_taylor]

/-- **The Taylor map is a fixed point.** `T g = ∑ β, T (c_β) ^ p * (ζ + Z) ^ β`. -/
theorem taylor_eq (g : K) :
    taylor hζ g = ∑ β, taylor hζ (hζ.coeff g β) ^ p * pmon p (shift ζ) β :=
  taylorAdd_eq hζ g

/-- **The product formula.** Volume 9, Lemma 7.4.3, part 4, of the handbook (Lemma 6.11.3, part 4). `∂^[α] (g * h) = ∑ β + γ = α, ∂^[β] g * ∂^[γ] h`. -/
theorem hasse_mul (α : ι →₀ ℕ) (g h : K) :
    hasse hζ α (g * h) = ∑ x ∈ Finset.antidiagonal α, hasse hζ x.1 g * hasse hζ x.2 h := by
  rw [← coeff_taylor, map_mul, coeff_mul]
  rfl

/-- **The Taylor map on a perfect subfield.** Volume 9, Lemma 7.4.3, part 4, of the handbook. If `k` is a perfect field with an algebra map into `K`, then `T λ = λ` for `λ ∈ k`. -/
theorem taylor_algebraMap (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p] [Algebra k K]
    (c : k) : taylor hζ (algebraMap k K c) = C (algebraMap k K c) :=
  taylorAdd_fix hζ (S := Set.range (algebraMap k K))
    (by
      rintro _ ⟨c, rfl⟩
      exact ⟨algebraMap k K ((frobeniusEquiv k p).symm c), ⟨_, rfl⟩,
        by rw [← map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]⟩)
    ⟨c, rfl⟩

/-- **The Hasse derivatives are linear over a perfect subfield.** Volume 9, Lemma 7.4.3, part 4, of the handbook. `∂^[α] (λ * g) = λ * ∂^[α] g` for `λ ∈ k`. -/
theorem hasse_algebraMap_mul (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p]
    [Algebra k K] (c : k) (α : ι →₀ ℕ) (g : K) :
    hasse hζ α (algebraMap k K c * g) = algebraMap k K c * hasse hζ α g := by
  rw [← coeff_taylor, map_mul, taylor_algebraMap, coeff_C_mul, coeff_taylor]

/-- **The Hasse derivatives vanish on a perfect subfield.** Volume 9, Lemma 7.4.3, part 4, of the handbook. `∂^[α] λ = 0` for `λ ∈ k` and `α ≠ 0`. -/
theorem hasse_algebraMap (k : Type*) [Field k] [ExpChar k p] [PerfectRing k p] [Algebra k K]
    (c : k) {α : ι →₀ ℕ} (hα : α ≠ 0) : hasse hζ α (algebraMap k K c) = 0 := by
  classical
  rw [← coeff_taylor, taylor_algebraMap, coeff_C, if_neg hα]

/-- **The Taylor map is unique.** Volume 9, Lemma 7.4.3, parts 2 and 3, of the handbook (Lemma 6.11.3). Let `τ : K → K[[Z]]` be a ring homomorphism whose constant coefficient is the identity and with `τ (ζ i) = ζ i + Z i` for each `i`. Then `τ = T`. -/
theorem eq_taylor (τ : K →+* MvPowerSeries ι K) (h0 : ∀ g, constantCoeff (τ g) = g)
    (hζτ : ∀ i, τ (ζ i) = C (ζ i) + X i) : τ = taylor hζ := by
  have hmon : ∀ β : ι → Fin p, τ (pmon p ζ β) = pmon p (shift ζ) β := by
    intro β
    simp only [pmon, mon, map_prod, map_pow, hζτ, shift]
  have hτ : ∀ g, τ g = ∑ β, τ (hζ.coeff g β) ^ p * pmon p (shift ζ) β := by
    intro g
    conv_lhs => rw [hζ.coeff_spec g]
    simp only [map_sum, map_mul, map_pow, hmon]
  ext1 g
  have h := eq_zero_of_order_step (hp.out.two_le) (X := K) (D := fun g => τ g - taylor hζ g)
    (fun g => by simp [h0, constantCoeff_taylor])
    (fun n ih g => by
      have key : τ g - taylor hζ g =
          ∑ β, (τ (hζ.coeff g β) - taylor hζ (hζ.coeff g β)) ^ p * pmon p (shift ζ) β := by
        rw [hτ g, taylor_eq hζ g, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [sub_pow_char, sub_mul]
      show _ ≤ (τ g - taylor hζ g).order
      rw [key]
      exact le_order_sum _ fun β _ => le_order_mul_left _ (le_order_pow_of_le (ih _)))
    g
  exact sub_eq_zero.mp h

end Taylor

section Bound

variable {K : Type*} [Field K] [Valued K ℝ≥0] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : ι → K} (hζ : IsPBasisFamily p ζ)

/-- **A natural number has value at most `1`.** -/
theorem valuation_natCast_le_one (n : ℕ) : Valued.v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

omit [DecidableEq ι] in
theorem valuation_binom_le_one (β μ : ι → ℕ) : Valued.v (binom (K := K) β μ) ≤ 1 := by
  rw [binom, map_prod]
  exact Finset.prod_le_one fun i _ => valuation_natCast_le_one _

variable (p) in
/-- **The exponent of the bound.** `S 0 = 0` and `S (r + 1) = p * S r + 1`, so that `S r = (p ^ r - 1) / (p - 1)`. -/
def bexp : ℕ → ℕ
  | 0 => 0
  | r + 1 => p * bexp r + 1

theorem bexp_mul_add_one (r : ℕ) : bexp p r * (p - 1) + 1 = p ^ r := by
  induction r with
  | zero => simp [bexp]
  | succ r ih =>
    have hp1 : 1 ≤ p := hp.out.one_lt.le
    rw [bexp, pow_succ, ← ih]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

omit [Valued K ℝ≥0] hp [CharP K p] [DecidableEq ι] in
theorem mon_smul (γ : ι → ℕ) : mon ζ (p • γ) = mon ζ γ ^ p := by
  simp only [mon, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow, ← pow_mul]
  refine Finset.prod_congr rfl fun i _ => by rw [mul_comm]

/-- **The bound by the number of digits.** Volume 9, the induction in the proof of Lemma 7.4.4, part 2, of the handbook (Lemma 6.11.4, part 2). Let `Kc` be a constant of part 1. For each `r`, each `g` and each `α` with `α i < p ^ r` for all `i`, `v (∂^[α] g) * v (ζ ^ α) ≤ Kc ^ S(r) * v g`, where `S(r) = (p ^ r - 1) / (p - 1)`. In additive notation, `ν(∂^[α] g) ≥ ν(g) - ν(ζ) · α - κ (p ^ r - 1) / (p - 1)`. -/
theorem valuation_hasse_mul_le {Kc : ℝ≥0}
    (hKc : ∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g) (r : ℕ) :
    ∀ (g : K) (α : ι →₀ ℕ), (∀ i, α i < p ^ r) →
      Valued.v (hasse hζ α g) * Valued.v (mon ζ ⇑α) ≤ Kc ^ bexp p r * Valued.v g := by
  induction r with
  | zero =>
    intro g α hα
    have h0 : α = 0 := by
      ext i
      have := hα i
      simp only [pow_zero, Nat.lt_one_iff] at this
      simpa using this
    subst h0
    simp [hasse_zero, mon, bexp]
  | succ r ih =>
    intro g α hα
    have hdiv : ∀ i, fdiv p α i < p ^ r := by
      intro i
      rw [coe_fdiv, divP]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hα i)
    rw [hasse_eq hζ α g, ← map_mul, Finset.sum_mul]
    refine (Valued.v : Valuation K ℝ≥0).map_sum_le fun β _ => ?_
    by_cases hle : pexp (modP (p := p) ⇑α) ≤ pexp β
    · have hm : mon ζ (pexp β - pexp (modP (p := p) ⇑α)) * mon ζ ⇑α =
          mon ζ (⇑(fdiv p α)) ^ p * pmon p ζ β := by
        rw [← mon_smul, pmon_def, ← mon_add, ← mon_add]
        congr 1
        funext i
        have h1 := congrArg (fun f : ι →₀ ℕ => f i) (eq_smul_fdiv_add_fmod (p := p) α)
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, coe_fmod] at h1
        have h2 : pexp (modP (p := p) ⇑α) i ≤ pexp β i := hle i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        omega
      have e : binom (pexp β) (pexp (modP (p := p) ⇑α)) *
            hasse hζ (fdiv p α) (hζ.coeff g β) ^ p *
            mon ζ (pexp β - pexp (modP (p := p) ⇑α)) * mon ζ ⇑α =
          binom (pexp β) (pexp (modP (p := p) ⇑α)) *
            ((hasse hζ (fdiv p α) (hζ.coeff g β) * mon ζ ⇑(fdiv p α)) ^ p * pmon p ζ β) := by
        rw [mul_assoc, hm]
        ring
      rw [e, map_mul, map_mul, map_pow, map_mul]
      have hc := ih (hζ.coeff g β) (fdiv p α) hdiv
      calc Valued.v (binom (K := K) (pexp β) (pexp (modP (p := p) ⇑α))) *
            ((Valued.v (hasse hζ (fdiv p α) (hζ.coeff g β)) *
              Valued.v (mon ζ ⇑(fdiv p α))) ^ p * Valued.v (pmon p ζ β))
          ≤ 1 * ((Kc ^ bexp p r * Valued.v (hζ.coeff g β)) ^ p * Valued.v (pmon p ζ β)) :=
            mul_le_mul' (valuation_binom_le_one _ _)
              (mul_le_mul_left (pow_le_pow_left₀ zero_le hc p) _)
        _ = Kc ^ (p * bexp p r) * Valued.v (hζ.coeff g β ^ p * pmon p ζ β) := by
            rw [map_mul, map_pow, pow_mul]
            ring
        _ ≤ Kc ^ (p * bexp p r) * (Kc * Valued.v g) := mul_le_mul' le_rfl (hKc g β)
        _ = Kc ^ bexp p (r + 1) * Valued.v g := by
            rw [bexp, pow_succ]
            ring
    · rw [binom_eq_zero hle, zero_mul, zero_mul, zero_mul, map_zero]
      exact zero_le

/-- **The linear bound for the Hasse derivatives.** Volume 9, Lemma 7.4.4, part 2, of the handbook (Lemma 6.11.4, part 2). Let `Kc ≥ 1` be a constant of part 1 for the `p`-basis `ζ`. Then `v (∂^[α] g) * v (ζ ^ α) ≤ (Kc ^ (p / (p - 1))) ^ |α| * v g` for each `g` and each `α`, where `|α| = ∑ i, α i`. In additive notation, with `κ = log_ρ Kc` and `C_i = ν(ζ_i) + κ p / (p - 1)`, this is `ν(∂^[α] g) ≥ ν(g) - C · α`. No condition on the values `v (ζ i)` is needed. -/
theorem valuation_hasse_le {Kc : ℝ≥0} (h1 : 1 ≤ Kc)
    (hKc : ∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g) (g : K)
    (α : ι →₀ ℕ) :
    Valued.v (hasse hζ α g) * Valued.v (mon ζ ⇑α) ≤
      (Kc ^ ((p : ℝ) / (p - 1))) ^ α.degree * Valued.v g := by
  by_cases h0 : α = 0
  · subst h0
    simp [hasse_zero, mon]
  have hex : ∃ r, ∀ i, α i < p ^ r := by
    refine ⟨α.degree + 1, fun i => ?_⟩
    have h1 : α i ≤ α.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.lt_pow_self hp.out.one_lt).le)
  classical
  let r := Nat.find hex
  have hr : ∀ i, α i < p ^ r := Nat.find_spec hex
  have hr0 : r ≠ 0 := by
    intro h
    apply h0
    ext i
    have := hr i
    rw [h, pow_zero, Nat.lt_one_iff] at this
    simpa using this
  obtain ⟨i, hi⟩ : ∃ i, p ^ (r - 1) ≤ α i := by
    have := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos)
    push Not at this
    exact this
  have hdeg : α i ≤ α.degree := by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  refine (valuation_hasse_mul_le hζ hKc r g α hr).trans (mul_le_mul_left ?_ _)
  -- The exponent bound `S(r) ≤ p / (p - 1) * |α|`.
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hS : (bexp p r : ℝ) ≤ (p : ℝ) / (p - 1) * α.degree := by
    have e := bexp_mul_add_one (p := p) r
    have hpr : p ^ r = p * p ^ (r - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : (p : ℝ) ^ r ≤ p * α.degree := by
      have : p ^ r ≤ p * α.degree := by
        rw [hpr]
        exact Nat.mul_le_mul_left _ (hi.trans hdeg)
      exact_mod_cast this
    have e' : (bexp p r : ℝ) * (p - 1) + 1 = (p : ℝ) ^ r := by
      have : ((bexp p r * (p - 1) + 1 : ℕ) : ℝ) = ((p ^ r : ℕ) : ℝ) := by rw [e]
      push_cast [Nat.cast_sub hp.out.one_lt.le] at this
      exact this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]
  exact NNReal.rpow_le_rpow_of_exponent_le h1 hS

include hζ in
/-- **The linear bound, parts 1 and 2.** Volume 9, Lemma 7.4.4 of the handbook (Lemma 6.11.4). Let `K` be a complete valued field of rank one and characteristic `p` with a finite `p`-basis `ζ`. There is `Kc ≥ 1` with `v (c_β ^ p * ζ ^ β) ≤ Kc * v g` for each `g = ∑ β, c_β ^ p * ζ ^ β` and each `β` (part 1), and `v (∂^[α] g) * v (ζ ^ α) ≤ (Kc ^ (p / (p - 1))) ^ |α| * v g` for each `g` and each `α` (part 2). -/
theorem exists_valuation_hasse_le [CompleteSpace K] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] :
    ∃ Kc : ℝ≥0, 1 ≤ Kc ∧
      (∀ g β, Valued.v (hζ.coeff g β ^ p * pmon p ζ β) ≤ Kc * Valued.v g) ∧
      ∀ (g : K) (α : ι →₀ ℕ), Valued.v (hasse hζ α g) * Valued.v (mon ζ ⇑α) ≤
        (Kc ^ ((p : ℝ) / (p - 1))) ^ α.degree * Valued.v g := by
  obtain ⟨Kc, h1, hKc⟩ := exists_coeff_bound hζ
  exact ⟨Kc, h1, hKc, valuation_hasse_le hζ h1 hKc⟩

end Bound

end T3RationalTaylor

end Singularity
