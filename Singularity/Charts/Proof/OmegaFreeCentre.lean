/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Singularity.Charts.Proof.SwapKrasner

/-!
# The omega-free centre

Artin-Schreier estimates for the two-witness case of the tight block of Lemma AB (Volume 10,
Section 21.3, issue #1435). In characteristic `p`, write `℘(b) = b^p - b`. Two witnesses
`b_i` of one old axis `x` solve `℘(b_i) = 1/(x - a_i)`, and `z_i` are the corresponding tight
axes. The function `G(z_1) = 1/(a_1 - a_2 + 1/℘(z_1))` does not involve the key polynomial
value `ω_1`, and an Artin-Schreier root `c_G` of `G(z_1)` is a centre for `z_2` as soon as the
error of `z_1` is small against that of `z_2`. These are lemmas about Artin-Schreier roots in
`Ω`; the two-witness case itself stays open (see `Charts.HenselFrameResidual`).

## Main results

* `Charts.exists_artinSchreier_root_absVal_sub_le`: S2a, if `℘(b) = f` and `|f - g| ≤ σ^p`,
  some root `c` of `℘(c) = g` has `|b - c| ≤ σ`.
* `Charts.absVal_inv_add_inv_sub_inv_add_inv`: S2b, the Moebius Lipschitz identity.
* `Charts.exists_omegaFree_centre`: S2c, the omega-free centre `c_G`.
* `Charts.omegaFree_centre_or`: S2d, one of the two swap orders has an omega-free centre.
* `Charts.eq_of_artinSchreier_root_of_absVal_sub_lt_one`: S2e, two roots of `℘(c) = g` closer
  than `1` are equal.
* `Charts.artinSchreier_root_mem_henselization`: S2f, if `δ ∈ F` and `|δ| < 1`, every root of
  `℘(d) = δ` lies in `F^h`.

## The proofs

S2a is `Charts.exists_root_absVal_sub_pow_le` for `X^p - X - g` at `b`. S2b is a field
identity. For S2c put `P = ℘(b_1) = 1/(x - a_1)` and `P' = ℘(z_1)`, so `P' - P = ℘(z_1 - b_1)`
has size at most `m_1 = max(σ_1^p, σ_1)`. The smallness hypothesis gives `|P'| = |P| = 1/r_1`
and `|Δ + 1/P'| = |Δ + 1/P| = r_2` for `Δ = a_1 - a_2`, so S2b bounds `|G(z_1) - ℘(b_2)|` by
`m_1 r_1^2 / r_2^2 ≤ σ_2^p`, and S2a gives `c_G`. S2d compares `σ_1^p r_1^2` with
`σ_2^p r_2^2`. S2e and S2f rest on one fact: a nonzero `d` with `d^p = d` has `|d| = 1`. In S2f
the other roots of `X^p - X - δ` are `d + i` with `i ∈ 𝔽_p`, at distance `1` from `d`, and
`∏_{i ∈ 𝔽_p} (d - i) = δ` puts some `i ∈ F` within distance less than `1` of `d`, so the
Krasner swap `Charts.mem_henselization_of_simple_root` applies.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section OmegaFree

variable (p : ℕ) [hp : Fact p.Prime] [CharP (HahnSeries ℝ κ) p]

omit [CharP (HahnSeries ℝ κ) p] in
/-- A nonzero `d` with `d^p = d` has absolute value `1`. -/
theorem absVal_eq_one_of_pow_eq_self {d : HahnSeries ℝ κ} (hd : d ^ p = d) (h0 : d ≠ 0) :
    absVal d = 1 := by
  have h1 : d ^ (p - 1) = 1 := by
    apply mul_left_cancel₀ h0
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, hd]
  have h2 : absVal d ^ (p - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by have := hp.out.two_le; omega)).1 h2

/-- `℘` is additive: `℘(x - y) = ℘(x) - ℘(y)`. -/
theorem artinSchreier_sub (x y : HahnSeries ℝ κ) :
    (x - y) ^ p - (x - y) = (x ^ p - x) - (y ^ p - y) := by
  rw [sub_pow_char]
  ring

omit hp [CharP (HahnSeries ℝ κ) p] in
/-- `|℘(w)| ≤ max(|w|^p, |w|)`. -/
theorem absVal_artinSchreier_le (w : HahnSeries ℝ κ) :
    absVal (w ^ p - w) ≤ max (absVal w ^ p) (absVal w) := by
  rw [← map_pow]
  exact Valuation.map_sub _ _ _

/-- S2e. **A letter fixes `c_G`.** Two roots of `X^p - X = g` closer than `1` are equal. Applied
to `c' = W_t c_G`: `W_t` fixes `z_1` and `E`, so it fixes `G(z_1)`, and an isometric letter
moves `c_G` by less than `1`. -/
theorem eq_of_artinSchreier_root_of_absVal_sub_lt_one {c c' g : HahnSeries ℝ κ}
    (hc : c ^ p - c = g) (hc' : c' ^ p - c' = g) (h : absVal (c' - c) < 1) : c' = c := by
  by_contra hne
  have hd : (c' - c) ^ p = c' - c := by
    rw [← sub_eq_zero, artinSchreier_sub, hc, hc', sub_self]
  exact h.ne (absVal_eq_one_of_pow_eq_self p hd (sub_ne_zero.2 hne))

/-- `∏_{i ∈ 𝔽_p} (d - i) = d^p - d`. -/
theorem prod_sub_zmod_eq (d : HahnSeries ℝ κ) :
    ∏ i : ZMod p, (d - ZMod.castHom dvd_rfl (HahnSeries ℝ κ) i) = d ^ p - d := by
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [hq] at this
  have hcard : Multiset.card (X ^ p - X : (ZMod p)[X]).roots =
      (X ^ p - X : (ZMod p)[X]).natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt, Finset.card_val,
      Finset.card_univ, hq]
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots, ← Finset.prod_eq_multiset_prod] at hprod
  have := congrArg (eval₂ (ZMod.castHom dvd_rfl (HahnSeries ℝ κ)) d) hprod
  simpa [eval₂_finsetProd] using this

/-- S2f. **Small AS arguments split in `F^h`.** If `δ ∈ F` and `|δ| < 1`, every root of
`X^p - X = δ` lies in `F^h`. Applied to the cross-shift: `h_1 c_G - c_G` is a root for
`δ = G(h_1 z_1) - G(z_1)`, of size about `m_1^p r_1^2 / r_2^2` by S2b. -/
theorem artinSchreier_root_mem_henselization [IsAlgClosed κ]
    {F : IntermediateField k (HahnSeries ℝ κ)} {δ d : HahnSeries ℝ κ} (hδ : δ ∈ F)
    (hδ1 : absVal δ < 1) (hd : d ^ p - d = δ) : d ∈ henselization F := by
  classical
  have hdist : distance F d < 1 := by
    by_contra hge
    push Not at hge
    have hle : 1 ≤ ∏ i : ZMod p, absVal (d - ZMod.castHom dvd_rfl (HahnSeries ℝ κ) i) :=
      Finset.one_le_prod fun i _ => hge.trans (distance_le (by
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
        rw [map_intCast]
        exact intCast_mem F m))
    rw [← map_prod, prod_sub_zmod_eq, hd] at hle
    exact absurd hδ1 (not_lt.2 hle)
  refine mem_henselization_of_simple_root (E := F) le_rfl
    (Q := X ^ p - X - C (⟨δ, hδ⟩ : F)) ?_ ?_ fun y hy hyd => ?_
  · simp [hd]
  · simp [derivative_X_pow, CharP.cast_eq_zero]
  · have hy' : y ^ p - y = δ := by simpa [sub_eq_zero] using hy
    have hpow : (d - y) ^ p = d - y := by
      rw [← sub_eq_zero, artinSchreier_sub, hd, hy', sub_self]
    rwa [absVal_eq_one_of_pow_eq_self p hpow (sub_ne_zero.2 hyd.symm)]

omit [CharP (HahnSeries ℝ κ) p] in
/-- S2a. **AS centre.** If `b^p - b = f` and `|f - g| ≤ σ^p`, then some root `c` of
`X^p - X = g` has `|b - c| ≤ σ`. -/
theorem exists_artinSchreier_root_absVal_sub_le [IsAlgClosed κ] {b f g : HahnSeries ℝ κ}
    {σ : ℝ≥0} (hb : b ^ p - b = f) (hfg : absVal (f - g) ≤ σ ^ p) :
    ∃ c, c ^ p - c = g ∧ absVal (b - c) ≤ σ := by
  have hdeg : degree (X + C g) < p := by
    rw [degree_X_add_C]; exact_mod_cast hp.out.one_lt
  have hmon : (X ^ p - (X + C g)).Monic := monic_X_pow_sub hdeg
  have hnat : (X ^ p - (X + C g)).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_add_C, natDegree_X_pow]; exact hp.out.one_lt
  obtain ⟨c, hc, hle⟩ := exists_root_absVal_sub_pow_le hmon (by rw [hnat]; exact hp.out.ne_zero) b
  have hc' : c ^ p - (c + g) = 0 := by simpa using hc
  refine ⟨c, by linear_combination hc', ?_⟩
  rw [hnat] at hle
  have heval : (X ^ p - (X + C g)).eval b = f - g := by
    rw [← hb]
    simp only [eval_sub, eval_pow, eval_X, eval_add, eval_C]
    ring
  rw [heval] at hle
  exact (pow_le_pow_iff_left₀ zero_le zero_le hp.out.ne_zero).1 (hle.trans hfg)

/-- S2b. **Moebius Lipschitz identity.** `|1/(Δ + 1/P') - 1/(Δ + 1/P)|
= |P - P'| / (|P| |P'| |Δ + 1/P| |Δ + 1/P'|)`. -/
theorem absVal_inv_add_inv_sub_inv_add_inv {Δ P P' : HahnSeries ℝ κ} (hP : P ≠ 0) (hP' : P' ≠ 0)
    (h : Δ + P⁻¹ ≠ 0) (h' : Δ + P'⁻¹ ≠ 0) :
    absVal ((Δ + P'⁻¹)⁻¹ - (Δ + P⁻¹)⁻¹) =
      absVal (P - P') / (absVal P * absVal P' * absVal (Δ + P⁻¹) * absVal (Δ + P'⁻¹)) := by
  rw [inv_sub_inv h' h, add_sub_add_left_eq_sub, inv_sub_inv hP hP', map_div₀, map_div₀,
    map_mul, map_mul, Valuation.map_sub_swap, div_div]
  congr 1
  ring

/-- S2c. **The omega-free centre.** Witnesses `b_i^p - b_i = 1/(x - a_i)`, `r_i = |x - a_i|`,
`σ_i = |z_i - b_i|`, `m_1 = max(σ_1^p, σ_1)`. If `m_1 r_1^2 < min(r_1, r_2)` and
`m_1 r_1^2 ≤ σ_2^p r_2^2`, then an AS root `c_G` of `G(z_1) = 1/(a_1 - a_2 + 1/℘(z_1))`, which
is free of `ω_1`, is a centre for `z_2`: `|z_2 - c_G| ≤ σ_2`. For `σ_1 ≥ 1` the condition is
`σ_1^p r_1^2 ≤ σ_2^p r_2^2`, that is `σ_1 (r_1/r_2)^{2/p} ≤ σ_2`. -/
theorem exists_omegaFree_centre [IsAlgClosed κ] {x a₁ a₂ b₁ b₂ z₁ z₂ : HahnSeries ℝ κ}
    (hb₁ : b₁ ^ p - b₁ = (x - a₁)⁻¹) (hb₂ : b₂ ^ p - b₂ = (x - a₂)⁻¹)
    (hx₁ : x ≠ a₁) (hx₂ : x ≠ a₂)
    (hsmall : max (absVal (z₁ - b₁) ^ p) (absVal (z₁ - b₁)) * absVal (x - a₁) ^ 2 <
      min (absVal (x - a₁)) (absVal (x - a₂)))
    (hcond : max (absVal (z₁ - b₁) ^ p) (absVal (z₁ - b₁)) * absVal (x - a₁) ^ 2 ≤
      absVal (z₂ - b₂) ^ p * absVal (x - a₂) ^ 2) :
    ∃ c, c ^ p - c = (a₁ - a₂ + (z₁ ^ p - z₁)⁻¹)⁻¹ ∧ absVal (z₂ - c) ≤ absVal (z₂ - b₂) := by
  have hu₁ : x - a₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hr₁ : absVal (x - a₁) ≠ 0 := (Valuation.ne_zero_iff _).2 hu₁
  have hr₂ : absVal (x - a₂) ≠ 0 := (Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hx₂)
  -- `P = ℘(b_1)`, `P' = ℘(z_1)`, and `|P' - P| ≤ m_1`
  have hPP : absVal ((x - a₁)⁻¹ - (z₁ ^ p - z₁)) ≤
      max (absVal (z₁ - b₁) ^ p) (absVal (z₁ - b₁)) := by
    rw [Valuation.map_sub_swap, ← hb₁, ← artinSchreier_sub]
    exact absVal_artinSchreier_le p _
  have hm₁ : max (absVal (z₁ - b₁) ^ p) (absVal (z₁ - b₁)) * absVal (x - a₁) < 1 := by
    have h := (hsmall.trans_le (min_le_left _ _))
    rw [pow_two, ← mul_assoc] at h
    exact (mul_lt_iff_lt_one_left (pos_iff_ne_zero.2 hr₁)).1 (by simpa [one_mul] using h)
  have hlt : absVal ((z₁ ^ p - z₁) - (x - a₁)⁻¹) < absVal ((x - a₁)⁻¹) := by
    rw [Valuation.map_sub_swap, map_inv₀, NNReal.lt_inv_iff_mul_lt hr₁]
    exact (mul_le_mul_left hPP _).trans_lt hm₁
  have hP' : absVal (z₁ ^ p - z₁) = (absVal (x - a₁))⁻¹ := by
    rw [Valuation.map_eq_of_sub_lt _ hlt, map_inv₀]
  have hP'0 : z₁ ^ p - z₁ ≠ 0 := (Valuation.ne_zero_iff _).1 (by
    rw [hP']; exact inv_ne_zero hr₁)
  -- `Δ + 1/P = x - a_2` and `|Δ + 1/P'| = r_2`
  have hD : ∀ X : ℝ≥0, X / ((absVal (x - a₁))⁻¹ * (absVal (x - a₁))⁻¹) =
      X * absVal (x - a₁) ^ 2 := fun X => by
    rw [div_eq_mul_inv, mul_inv, inv_inv, pow_two]
  have hΔ : a₁ - a₂ + (x - a₁)⁻¹⁻¹ = x - a₂ := by rw [inv_inv]; ring
  have hlt' : absVal ((a₁ - a₂ + (z₁ ^ p - z₁)⁻¹) - (a₁ - a₂ + (x - a₁)⁻¹⁻¹)) <
      absVal (a₁ - a₂ + (x - a₁)⁻¹⁻¹) := by
    rw [add_sub_add_left_eq_sub, inv_sub_inv hP'0 (inv_ne_zero hu₁), map_div₀, map_mul, hP',
      map_inv₀, hD, hΔ]
    exact ((mul_le_mul_left hPP _).trans_lt hsmall).trans_le (min_le_right _ _)
  have hG : absVal (a₁ - a₂ + (z₁ ^ p - z₁)⁻¹) = absVal (x - a₂) := by
    rw [Valuation.map_eq_of_sub_lt _ hlt', hΔ]
  have hG0 : a₁ - a₂ + (z₁ ^ p - z₁)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hG]; exact hr₂)
  -- S2b bounds `|℘(b_2) - G(z_1)|` by `m_1 r_1^2 / r_2^2 ≤ σ_2^p`
  have hb := absVal_inv_add_inv_sub_inv_add_inv (inv_ne_zero hu₁) hP'0
    (by rw [hΔ]; exact sub_ne_zero.2 hx₂) hG0
  rw [hΔ, map_inv₀, hP', hG] at hb
  have hinv : absVal (x - a₁) ^ 2 * ((absVal (x - a₁))⁻¹ * (absVal (x - a₁))⁻¹) = 1 := by
    rw [pow_two, mul_mul_mul_comm, mul_inv_cancel₀ hr₁, one_mul]
  have hfg : absVal ((x - a₂)⁻¹ - (a₁ - a₂ + (z₁ ^ p - z₁)⁻¹)⁻¹) ≤ absVal (z₂ - b₂) ^ p := by
    rw [Valuation.map_sub_swap, hb, div_le_iff₀ (by positivity)]
    calc absVal ((x - a₁)⁻¹ - (z₁ ^ p - z₁))
        = absVal ((x - a₁)⁻¹ - (z₁ ^ p - z₁)) * absVal (x - a₁) ^ 2 *
            ((absVal (x - a₁))⁻¹ * (absVal (x - a₁))⁻¹) := by rw [mul_assoc, hinv, mul_one]
      _ ≤ absVal (z₂ - b₂) ^ p * absVal (x - a₂) ^ 2 *
            ((absVal (x - a₁))⁻¹ * (absVal (x - a₁))⁻¹) :=
          mul_le_mul_left ((mul_le_mul_left hPP _).trans hcond) _
      _ = absVal (z₂ - b₂) ^ p * ((absVal (x - a₁))⁻¹ * (absVal (x - a₁))⁻¹ *
            absVal (x - a₂) * absVal (x - a₂)) := by ring
  obtain ⟨c, hc, hbc⟩ := exists_artinSchreier_root_absVal_sub_le p hb₂ hfg
  refine ⟨c, hc, ?_⟩
  rw [← sub_add_sub_cancel z₂ b₂ c]
  exact (Valuation.map_add _ _ _).trans (max_le le_rfl hbc)

/-- S2d. **Order selection.** In the gap band (`σ_1, σ_2 ≥ 1`, both `hsmall`), one of the two
swap orders has an omega-free centre: `c_G` for `z_2` over `B(z_1)`, or `c_G'` for `z_1` over
`B(z_2)`. The two conditions are complementary, and both hold at equality. -/
theorem omegaFree_centre_or [IsAlgClosed κ] {x a₁ a₂ b₁ b₂ z₁ z₂ : HahnSeries ℝ κ}
    (hb₁ : b₁ ^ p - b₁ = (x - a₁)⁻¹) (hb₂ : b₂ ^ p - b₂ = (x - a₂)⁻¹)
    (hx₁ : x ≠ a₁) (hx₂ : x ≠ a₂) (h₁ : 1 ≤ absVal (z₁ - b₁)) (h₂ : 1 ≤ absVal (z₂ - b₂))
    (hsmall₁ : absVal (z₁ - b₁) ^ p * absVal (x - a₁) ^ 2 <
      min (absVal (x - a₁)) (absVal (x - a₂)))
    (hsmall₂ : absVal (z₂ - b₂) ^ p * absVal (x - a₂) ^ 2 <
      min (absVal (x - a₁)) (absVal (x - a₂))) :
    (∃ c, c ^ p - c = (a₁ - a₂ + (z₁ ^ p - z₁)⁻¹)⁻¹ ∧ absVal (z₂ - c) ≤ absVal (z₂ - b₂)) ∨
      ∃ c, c ^ p - c = (a₂ - a₁ + (z₂ ^ p - z₂)⁻¹)⁻¹ ∧ absVal (z₁ - c) ≤ absVal (z₁ - b₁) := by
  have hm : ∀ {σ : ℝ≥0}, 1 ≤ σ → max (σ ^ p) σ = σ ^ p := fun h =>
    max_eq_left (le_self_pow₀ h hp.out.ne_zero)
  rcases le_total (absVal (z₁ - b₁) ^ p * absVal (x - a₁) ^ 2)
      (absVal (z₂ - b₂) ^ p * absVal (x - a₂) ^ 2) with h | h
  · exact Or.inl (exists_omegaFree_centre p hb₁ hb₂ hx₁ hx₂ (by rwa [hm h₁]) (by rwa [hm h₁]))
  · exact Or.inr (exists_omegaFree_centre p hb₂ hb₁ hx₂ hx₁ (by rwa [hm h₂, min_comm])
      (by rwa [hm h₂]))

end OmegaFree

end Singularity.Charts
