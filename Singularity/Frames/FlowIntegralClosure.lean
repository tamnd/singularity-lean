/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.SetTheory.Cardinal.Order
import Singularity.Frames.Hartogs.Defs
import Singularity.Frames.NormalizedChartStableCentre

/-!
# A flow keeps a Noetherian normal local ring of a normalized blowup

This file is part of item PC.7 of Statement P on issue #1432 (step B0c of the glue of the push, the closure lemma). Let `k ⊆ K` be fields and `τ : K → K[[σ]]` a `k`-algebra map whose constant term is the identity.

## Main results

* `Singularity.Hartogs.coeff_mem_of_mul_pow`: let `R` be a Noetherian subring of `K`, integrally closed in `K`, and `D` a series with nonzero constant term. If `D G^n` is a series over `R` for every `n`, so is `G`.
* `Singularity.Hartogs.preservesSubring_of_boundedDenom`: `τ` preserves `R` if every element of `R` is `b / t` with `1 / t ∈ R`, where `b` and `t` have bounded denominators under `τ`.
* `Singularity.Hartogs.preservesSubring_of_isLocalRingOfNormalizedBlowup`: `τ` preserves a Noetherian normal local ring `R′` of the normalized blowup of `R0` along `F` in the chart of `j` if it maps `R0[F/j]` into series over `R′`.

The core is the least bad coefficient. Order `σ` by a well order, so the exponents are well ordered lexicographically (`MvPowerSeries.lexOrder`). Let `e` be the least exponent with `c = coeff e G ∉ R`. Cut `G` below `e` to a series `h` over `R` and put `g = G - h`. Then `D g^m` is a series over `R` with coefficient `D₀ c^m` at `m e`, so `R[c]` lies in the finite `R`-module `R D₀⁻¹`. Since `R` is Noetherian, `c` is integral over `R`, so `c ∈ R`.
-/

open MvPowerSeries

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- An element `c` with `δ c^m ∈ R` for every `m`, for some `δ ≠ 0`, is integral over the
Noetherian subring `R`. -/
theorem isIntegral_of_mul_pow_mem {R : Subring K} [IsNoetherianRing R] {δ c : K} (hδ : δ ≠ 0)
    (h : ∀ m : ℕ, δ * c ^ m ∈ R) : IsIntegral R c := by
  have : IsNoetherian R (Submodule.span R {δ⁻¹}) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton _)
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin R {c})
    (isNoetherian_of_le (t := Submodule.span R {δ⁻¹}) ?_) c
    (Algebra.self_mem_adjoin_singleton R c)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  rintro _ hx
  obtain ⟨m, rfl⟩ := Submonoid.mem_closure_singleton.1 hx
  refine Submodule.mem_span_singleton.2 ⟨⟨_, h m⟩, ?_⟩
  rw [Subring.smul_def, smul_eq_mul, mul_comm, inv_mul_cancel_left₀ hδ]

/-- **The least bad coefficient.** Let `R` be a Noetherian subring of `K`, integrally closed in
`K`, and `D` a series with nonzero constant term. If every `D G^n` is a series over `R`, so is
`G`. -/
theorem coeff_mem_of_mul_pow {R : Subring K} [IsNoetherianRing R]
    (hRn : ∀ x : K, IsIntegral R x → x ∈ R) {D G : MvPowerSeries σ K}
    (hD : constantCoeff D ≠ 0) (hDG : ∀ n : ℕ, ∀ d, coeff d (D * G ^ n) ∈ R) (d : σ →₀ ℕ) :
    coeff d G ∈ R := by
  classical
  obtain ⟨_, _⟩ := exists_wellFoundedGT σ
  have hA := mem_range_map_subtype_iff (σ := σ) R
  have hD0 : lexOrder D = ↑(toLex (0 : σ →₀ ℕ)) := by
    have hD' : coeff 0 D ≠ 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
    obtain ⟨p, hp⟩ := exists_finsupp_eq_lexOrder_of_ne_zero (φ := D) (by
      rintro rfl
      exact hD' (map_zero _))
    have hp0 := lexOrder_le_of_coeff_ne_zero hD'
    rw [hp] at hp0
    rw [hp, le_antisymm (WithTop.coe_le_coe.1 hp0) (Finsupp.toLex_monotone (zero_le : 0 ≤ p))]
  suffices H : ∀ e : Lex (σ →₀ ℕ), coeff (ofLex e) G ∈ R from H (toLex d)
  refine fun e => WellFoundedLT.induction (motive := fun e => coeff (ofLex e) G ∈ R) e
    fun e ih => ?_
  by_contra hc
  let h : MvPowerSeries σ K := fun d => if toLex d < e then coeff d G else 0
  have hhd : ∀ d, coeff d h = if toLex d < e then coeff d G else 0 := fun _ => rfl
  have hh : h ∈ (MvPowerSeries.map R.subtype).range := (hA h).2 fun d => by
    rw [hhd]
    split_ifs with hd
    exacts [ih _ hd, R.zero_mem]
  have hg : lexOrder (G - h) = toLex (ofLex e) := by
    refine le_antisymm (lexOrder_le_of_coeff_ne_zero ?_) (le_lexOrder_iff.2 fun d hd => ?_)
    · rw [map_sub, hhd, toLex_ofLex, if_neg (lt_irrefl _), sub_zero]
      exact fun h0 => hc (h0 ▸ R.zero_mem)
    · rw [map_sub, hhd, if_pos (by simpa using hd), sub_self]
  -- The leading term of `D g^m` is `D₀ c^m` at `m e`.
  have hgm : ∀ m : ℕ, lexOrder (D * (G - h) ^ m) = toLex (m • ofLex e) ∧
      coeff (m • ofLex e) (D * (G - h) ^ m) = constantCoeff D * coeff (ofLex e) G ^ m := by
    intro m
    induction m with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hD0
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, succ_nsmul, pow_succ, ← mul_assoc]
      refine ⟨by rw [lexOrder_mul, ih.1, hg, ← WithTop.coe_add, ← toLex_add], ?_⟩
      rw [coeff_mul_of_add_lexOrder ih.1 hg, ih.2, map_sub, hhd, toLex_ofLex,
        if_neg (lt_irrefl _), sub_zero]
  -- `D g^m = Σ_i (m choose i) (D G^i) (-h)^(m-i)` is a series over `R`.
  have hmem : ∀ m : ℕ, D * (G - h) ^ m ∈ (MvPowerSeries.map R.subtype).range := fun m => by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [show D * (G ^ i * (-h) ^ (m - i) * (m.choose i : MvPowerSeries σ K)) =
      D * G ^ i * (-h) ^ (m - i) * (m.choose i : MvPowerSeries σ K) by ring]
    exact Subring.mul_mem _ (Subring.mul_mem _ ((hA _).2 (hDG i))
      (Subring.pow_mem _ (Subring.neg_mem _ hh) _)) (natCast_mem _ _)
  refine hc (hRn _ (isIntegral_of_mul_pow_mem hD fun m => ?_))
  rw [← (hgm m).2]
  exact (hA _).1 (hmem m) _

/-- **Bounded denominators.** Let `R` be a Noetherian subring of `K`, integrally closed in `K`, and
`T` a set of elements `y` with a `δ ≠ 0` such that every `τ (δ y^n)` is a series over `R`. If every
element of `R` is `b / t` with `b, t ∈ T` and `1 / t ∈ R`, then `τ` preserves `R`. -/
theorem preservesSubring_of_boundedDenom {R : Subring K} [IsNoetherianRing R]
    (hRn : ∀ x : K, IsIntegral R x → x ∈ R)
    (τ : K →ₐ[k] MvPowerSeries σ K) (hτ0 : ∀ f, constantCoeff (τ f) = f)
    (T : Set K) (hT : ∀ y ∈ T, ∃ δ : K, δ ≠ 0 ∧ ∀ n : ℕ, ∀ d, coeff d (τ (δ * y ^ n)) ∈ R)
    (hR : ∀ y ∈ R, ∃ b ∈ T, ∃ t ∈ T, t⁻¹ ∈ R ∧ y = b * t⁻¹) :
    PreservesSubring τ R := by
  have hTR : ∀ y ∈ T, τ y ∈ (MvPowerSeries.map R.subtype).range := fun y hy => by
    obtain ⟨δ, hδ, h⟩ := hT y hy
    refine (mem_range_map_subtype_iff R _).2 (coeff_mem_of_mul_pow hRn (D := τ δ)
      (by rwa [hτ0]) fun n d => ?_)
    rw [← map_pow, ← map_mul]
    exact h n d
  intro y hy
  obtain ⟨b, hb, t, ht, htR, rfl⟩ := hR y hy
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  obtain ⟨H, hH, htH⟩ := exists_mul_eq_one_of_mem_range (hTR t ht) (by rwa [hτ0])
    (by rwa [hτ0])
  have hH' : τ t⁻¹ = H :=
    left_inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel₀ ht0, map_one]) htH
  rw [map_mul, hH']
  exact (mem_range_map_subtype_iff R _).1 (Subring.mul_mem _ (hTR b hb) hH)

/-- **Step B0c.** Let `R′` be a local ring of the normalized blowup of `R0` along `F`, in the chart
of `j`, with `R′` Noetherian and integrally closed and `K` the fraction field of `R0`. If every
coefficient of `τ x`, `x ∈ R0[F/j]`, lies in `R′`, then `τ` preserves `R′`. -/
theorem preservesSubring_of_isLocalRingOfNormalizedBlowup {R0 R' : LocalSubring K}
    {F : Finset R0.toSubring} {j : R0.toSubring} (hR' : IsLocalRingOfNormalizedBlowup R0 F j R')
    (hN : IsNoetherianRing R'.toSubring) (hI : IsIntegrallyClosed R'.toSubring)
    (hfrac : ∀ x : K, ∃ a ∈ R0.toSubring, ∃ b ∈ R0.toSubring, b ≠ 0 ∧ x = a / b)
    (τ : K →ₐ[k] MvPowerSeries σ K) (hτ0 : ∀ f, constantCoeff (τ f) = f)
    (hB : ∀ x ∈ blowupChartRing R0.toSubring F j, ∀ d, coeff d (τ x) ∈ R'.toSubring) :
    PreservesSubring τ R'.toSubring := by
  obtain ⟨-, -, hle, P, hP, hRP⟩ := hR'
  have hfrac' : ∀ x : K, ∃ a ∈ R0.toSubring, ∃ b ∈ R0.toSubring, b ≠ 0 ∧ x * b = a := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, ha, b, hb, hb0, div_mul_cancel₀ a hb0⟩
  have hRB : R0.toSubring ≤ blowupChartRing R0.toSubring F j :=
    fun x hx => Subring.subset_closure (Or.inl hx)
  have : IsFractionRing R'.toSubring K := isFractionRing_of_range Subtype.val_injective _
    (fun a ha => ⟨⟨a, hle.1 ha⟩, rfl⟩) hfrac'
  have : IsFractionRing (blowupChartRing R0.toSubring F j) K :=
    isFractionRing_of_range Subtype.val_injective _ (fun a ha => ⟨⟨a, hRB ha⟩, rfl⟩) hfrac'
  refine preservesSubring_of_boundedDenom (Subring.isIntegrallyClosed_iff.1 hI) τ hτ0
    (normalizedBlowupChartRing R0.toSubring F j) (fun y hy => ?_) fun y hy => ?_
  · -- A common denominator of the finite module `R0[F/j][y]`.
    obtain ⟨a, ha, h⟩ := FractionalIdeal.isFractional_of_fg
      (S := nonZeroDivisors (blowupChartRing R0.toSubring F j)) (IsIntegral.fg_adjoin_singleton hy)
    refine ⟨a, fun h0 => nonZeroDivisors.ne_zero ha (Subtype.ext h0), fun n => hB _ ?_⟩
    obtain ⟨r, hr⟩ := h _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ y) n)
    rw [← smul_eq_mul, ← Subring.smul_def, ← hr]
    exact r.2
  · -- `y u = n` with `n, u` in the normalized chart ring and `u` a unit of `R′`.
    obtain ⟨n, hn, u, hun, hu⟩ := exists_mul_mem_of_eq_ofPrime hRP ⟨y, hy⟩
    have hu1 : ((u : R'.toSubring) : K) * ((u⁻¹ : R'.toSubringˣ) : R'.toSubring) = 1 :=
      congrArg Subtype.val u.mul_inv
    refine ⟨n, hn, _, hu, ?_, ?_⟩
    · rw [← eq_inv_of_mul_eq_one_right hu1]
      exact (u⁻¹ : R'.toSubringˣ).1.2
    · rw [← hun, mul_inv_cancel_right₀ (left_ne_zero_of_mul_eq_one hu1)]

end Singularity.Hartogs
