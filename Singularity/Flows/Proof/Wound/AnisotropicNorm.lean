/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Singularity.Flows.Proof.Wound.Defs

/-!
# Anisotropic principal parts keep the size

This file is part of item F32b-B of the plan for the proof of Statement F (issue #1434). It proves the input `Singularity.Wound.AnisotropicNormPreserving` of the bound on wound transporters: if `u` is a `p`-basis of `κ` whose image under a ring map `φ : κ → E` of absolute value `1` on nonzero elements extends to an orthonormal `p`-basis of `E`, and `∑ l, a l * y l ^ p ^ d l` is anisotropic over `κ`, then its value at `y` over `E` is at least `|y l| ^ p ^ d l` for every `l`.

The proof is an induction for systems. A system is a finite family of rows `∑ l, C i l * y l ^ p ^ e l` with coefficients in `κ`, and it is anisotropic when the rows vanish together at `y` over `κ` only for `y = 0`. The claim is that each `|y l| ^ p ^ e l` is at most the largest value of a row at `y`.

* If some exponent `e l₀` is `0`, a row `i₀` with `C i₀ l₀ ≠ 0` solves for `y l₀`. Subtracting multiples of row `i₀` from the other rows removes the variable `y l₀`, and the remaining system is anisotropic in the other variables.
* If every exponent is positive, write each coefficient as `C i l = ∑ β, c i l β ^ p * u ^ β`. Then row `i` is `∑ β, (∑ l, c i l β * y l ^ p ^ (e l - 1)) ^ p * u ^ β`, and orthonormality bounds the value of each inner row by the `p`-th root of the value of row `i`. The inner rows form an anisotropic system with smaller exponents.

## Main results

* `Singularity.Wound.valuation_pow_le_of_system`: the bound for anisotropic systems.
* `Singularity.IsOrthonormalPBasis.valuation_pow_le_sum_inl`: the monomials in the first part of an orthonormal `p`-basis indexed by a sum are orthonormal.
* `Singularity.Wound.anisotropicNormPreserving`: the input `AnisotropicNormPreserving p` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity

namespace Wound

section System

variable {p : ℕ}

/-- Write each coefficient `a l = ∑ β, c l β ^ p * u ^ β`. Then `∑ l, a l * y l ^ p ^ e l` is the sum
over `β` of `(∑ l, c l β * y l ^ p ^ (e l - 1)) ^ p * u ^ β`, when every `e l` is positive. -/
theorem sum_mul_pow_eq_sum_pow_mul_monomial {K : Type*} [CommRing K] [Fact p.Prime] [CharP K p]
    {r j : ℕ} (a : Fin r → K) (c : Fin r → (Fin j → Fin p) → K) (u : Fin j → K)
    (ha : ∀ l, a l = ∑ β, c l β ^ p * ∏ s, u s ^ (β s : ℕ)) (e : Fin r → ℕ) (he : ∀ l, 1 ≤ e l)
    (y : Fin r → K) :
    ∑ l, a l * y l ^ p ^ e l =
      ∑ β : Fin j → Fin p, (∑ l, c l β * y l ^ p ^ (e l - 1)) ^ p * ∏ s, u s ^ (β s : ℕ) := by
  simp_rw [ha, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpe : p ^ e l = p ^ (e l - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (he l)]
  rw [hpe, pow_mul, mul_pow]
  ring

/-- Split off a variable that enters linearly. -/
theorem sum_mul_pow_eq_mul_add_sum_succAbove {K : Type*} [CommRing K] {r : ℕ}
    (a : Fin (r + 1) → K) (e : Fin (r + 1) → ℕ) (l₀ : Fin (r + 1)) (hl₀ : e l₀ = 0)
    (z : Fin (r + 1) → K) :
    ∑ l, a l * z l ^ p ^ e l =
      a l₀ * z l₀ + ∑ l, a (l₀.succAbove l) * z (l₀.succAbove l) ^ p ^ e (l₀.succAbove l) := by
  rw [Fin.sum_univ_succAbove _ l₀, hl₀, pow_zero, pow_one]

/-- Subtracting a multiple of the row `b` from the row `a` removes a variable that enters
linearly. -/
theorem sum_sub_div_mul_mul_pow_eq {K : Type*} [Field K] {r : ℕ} (a b : Fin (r + 1) → K)
    (e : Fin (r + 1) → ℕ) (l₀ : Fin (r + 1)) (hl₀ : e l₀ = 0) (hb : b l₀ ≠ 0)
    (z : Fin (r + 1) → K) :
    ∑ l, (a (l₀.succAbove l) - a l₀ / b l₀ * b (l₀.succAbove l)) *
        z (l₀.succAbove l) ^ p ^ e (l₀.succAbove l) =
      ∑ l, a l * z l ^ p ^ e l - a l₀ / b l₀ * ∑ l, b l * z l ^ p ^ e l := by
  rw [sum_mul_pow_eq_mul_add_sum_succAbove a e l₀ hl₀ z,
    sum_mul_pow_eq_mul_add_sum_succAbove b e l₀ hl₀ z, mul_add, Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  have : a l₀ / b l₀ * (b l₀ * z l₀) = a l₀ * z l₀ := by
    rw [← mul_assoc, div_mul_cancel₀ _ hb]
  rw [this]
  simp only [mul_assoc]
  ring

variable {κ E : Type*} [Field κ] [Field E] {v : Valuation E ℝ≥0} {φ : κ →+* E} {j : ℕ}
  {u : Fin j → κ}

/-- **Anisotropic systems keep the size.** Let `φ : κ → E` have absolute value `1` on nonzero
elements, let every element of `κ` be a combination `∑ β, c β ^ p * u ^ β`, and let the images
`φ (u s)` be orthonormal in the sense that the value of `∑ β, z β ^ p * φ (u) ^ β` is at least each
`|z β| ^ p`. If the rows `∑ l, C i l * y l ^ p ^ e l` of a system over `κ` vanish together only at
`y = 0`, then each `|y l| ^ p ^ e l` is at most any bound for the values of the rows at `y` over
`E`. -/
theorem valuation_pow_le_of_system [Fact p.Prime] [CharP κ p] [CharP E p]
    (hφ : ∀ x, x ≠ 0 → v (φ x) = 1)
    (hspan : ∀ a : κ, ∃ c : (Fin j → Fin p) → κ, a = ∑ β, c β ^ p * ∏ s, u s ^ (β s : ℕ))
    (hON : ∀ (z : (Fin j → Fin p) → E) (β : Fin j → Fin p),
      v (z β) ^ p ≤ v (∑ β, z β ^ p * ∏ s, φ (u s) ^ (β s : ℕ))) :
    ∀ (N r : ℕ) (ι : Type) [Fintype ι] (e : Fin r → ℕ) (C : ι → Fin r → κ),
      r + ∑ l, e l ≤ N → (∀ y : Fin r → κ, (∀ i, ∑ l, C i l * y l ^ p ^ e l = 0) → y = 0) →
      ∀ (y : Fin r → E) (A : ℝ≥0), (∀ i, v (∑ l, φ (C i l) * y l ^ p ^ e l) ≤ A) →
      ∀ l, v (y l) ^ p ^ e l ≤ A := by
  have hp : p.Prime := Fact.out
  have hle : ∀ x, v (φ x) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero, map_zero]; exact zero_le_one
    · exact (hφ x hx).le
  intro N
  induction N with
  | zero =>
    intro r ι _ e C hN _ y A _ l
    have hr : r = 0 := by omega
    subst hr
    exact l.elim0
  | succ N ih =>
  intro r ι _ e C hN hC y A hA
  rcases r with _ | r
  · exact fun l => l.elim0
  by_cases h0 : ∃ l₀, e l₀ = 0
  · -- Some variable `y l₀` enters linearly: eliminate it.
    obtain ⟨l₀, hl₀⟩ := h0
    have hcol : ∃ i₀, C i₀ l₀ ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have h1 := hC (Pi.single l₀ 1) fun i => by
        rw [Finset.sum_eq_single l₀ (fun l _ hl => by
          rw [Pi.single_eq_of_ne hl, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero])
          (fun h => absurd (Finset.mem_univ l₀) h)]
        rw [hcon i, zero_mul]
      have h2 := congrFun h1 l₀
      rw [Pi.single_eq_same, Pi.zero_apply] at h2
      exact one_ne_zero h2
    obtain ⟨i₀, hi₀⟩ := hcol
    have hmeas : r + ∑ l, e (l₀.succAbove l) ≤ N := by
      have := Fin.sum_univ_succAbove e l₀
      rw [hl₀, zero_add] at this
      omega
    have hC'an : ∀ y' : Fin r → κ, (∀ i, ∑ l, (C i (l₀.succAbove l) -
        C i l₀ / C i₀ l₀ * C i₀ (l₀.succAbove l)) * y' l ^ p ^ e (l₀.succAbove l) = 0) →
        y' = 0 := by
      intro y' hy'
      set z : Fin (r + 1) → κ := l₀.insertNth
        (-((C i₀ l₀)⁻¹ * ∑ l, C i₀ (l₀.succAbove l) * y' l ^ p ^ e (l₀.succAbove l))) y' with hz
      have hzs : ∀ l, z (l₀.succAbove l) = y' l := fun l => by
        rw [hz, Fin.insertNth_apply_succAbove]
      have hz0 : z l₀ =
          -((C i₀ l₀)⁻¹ * ∑ l, C i₀ (l₀.succAbove l) * y' l ^ p ^ e (l₀.succAbove l)) := by
        rw [hz, Fin.insertNth_apply_same]
      have hrow0 : ∑ l, C i₀ l * z l ^ p ^ e l = 0 := by
        rw [sum_mul_pow_eq_mul_add_sum_succAbove (C i₀) e l₀ hl₀ z, hz0]
        simp only [hzs]
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul, neg_add_cancel]
      have hrow : ∀ i, ∑ l, C i l * z l ^ p ^ e l = 0 := by
        intro i
        have h1 := sum_sub_div_mul_mul_pow_eq (p := p) (C i) (C i₀) e l₀ hl₀ hi₀ z
        simp only [hzs] at h1
        rw [hy' i, hrow0, mul_zero, sub_zero] at h1
        exact h1.symm
      have hz0' := hC z hrow
      funext l
      rw [← hzs l, hz0', Pi.zero_apply, Pi.zero_apply]
    have hφ0 : φ (C i₀ l₀) ≠ 0 := (map_ne_zero φ).mpr hi₀
    have hbound : ∀ i, v (∑ l, φ (C i (l₀.succAbove l) - C i l₀ / C i₀ l₀ * C i₀ (l₀.succAbove l)) *
        (y (l₀.succAbove l)) ^ p ^ e (l₀.succAbove l)) ≤ A := by
      intro i
      have h1 := sum_sub_div_mul_mul_pow_eq (p := p) (fun l => φ (C i l)) (fun l => φ (C i₀ l)) e l₀ hl₀
        hφ0 y
      simp only [← map_div₀, ← map_mul, ← map_sub] at h1
      rw [h1]
      refine (Valuation.map_sub _ _ _).trans (max_le (hA i) ?_)
      rw [map_mul]
      exact (mul_le_of_le_one_left (by positivity) (hle _)).trans (hA i₀)
    have hrest := ih r ι (fun l => e (l₀.succAbove l))
      (fun i l => C i (l₀.succAbove l) - C i l₀ / C i₀ l₀ * C i₀ (l₀.succAbove l)) hmeas hC'an
      (fun l => y (l₀.succAbove l)) A hbound
    intro l
    refine Fin.succAboveCases l₀ ?_ (fun l => hrest l) l
    -- The eliminated variable.
    rw [hl₀, pow_zero, pow_one]
    have h1 := sum_mul_pow_eq_mul_add_sum_succAbove (p := p) (fun l => φ (C i₀ l)) e l₀ hl₀ y
    have h2 : φ (C i₀ l₀) * y l₀ = ∑ l, φ (C i₀ l) * y l ^ p ^ e l -
        ∑ l, φ (C i₀ (l₀.succAbove l)) * y (l₀.succAbove l) ^ p ^ e (l₀.succAbove l) := by
      rw [h1]; ring
    have h3 : v (y l₀) = v (φ (C i₀ l₀) * y l₀) := by rw [map_mul, hφ _ hi₀, one_mul]
    rw [h3, h2]
    refine (Valuation.map_sub _ _ _).trans (max_le (hA i₀) ?_)
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (hle _)).trans (hrest l)
  · -- Every exponent is positive: take `p`-th roots of the rows.
    simp only [not_exists] at h0
    have he : ∀ l, 1 ≤ e l := fun l => Nat.one_le_iff_ne_zero.mpr (h0 l)
    choose c hc using fun i l => hspan (C i l)
    have hmeas : r + 1 + ∑ l, (e l - 1) ≤ N := by
      have : ∑ l, (e l - 1) + (r + 1) = ∑ l, e l := by
        have h := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => Nat.sub_add_cancel (he l)
        rw [Finset.sum_add_distrib] at h
        simpa using h
      omega
    have hC'an : ∀ y' : Fin (r + 1) → κ,
        (∀ iβ : ι × (Fin j → Fin p), ∑ l, c iβ.1 l iβ.2 * y' l ^ p ^ (e l - 1) = 0) → y' = 0 := by
      intro y' hy'
      refine hC y' fun i => ?_
      rw [sum_mul_pow_eq_sum_pow_mul_monomial (C i) (c i) u (hc i) e he y']
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [show ∑ l, c i l β * y' l ^ p ^ (e l - 1) = 0 from hy' (i, β), zero_pow hp.ne_zero,
        zero_mul]
    set A' : ℝ≥0 := A ^ ((p : ℝ)⁻¹) with hA'
    have hA'p : A' ^ p = A := NNReal.rpow_inv_natCast_pow A hp.ne_zero
    have hbound : ∀ iβ : ι × (Fin j → Fin p),
        v (∑ l, φ (c iβ.1 l iβ.2) * y l ^ p ^ (e l - 1)) ≤ A' := by
      rintro ⟨i, β⟩
      have hrow : ∑ l, φ (C i l) * y l ^ p ^ e l = ∑ β : Fin j → Fin p,
          (∑ l, φ (c i l β) * y l ^ p ^ (e l - 1)) ^ p * ∏ s, φ (u s) ^ (β s : ℕ) := by
        refine sum_mul_pow_eq_sum_pow_mul_monomial (fun l => φ (C i l))
          (fun l β => φ (c i l β)) (fun s => φ (u s)) (fun l => ?_) e he y
        rw [hc i l, map_sum]
        simp only [map_mul, map_pow, map_prod]
      have h2 := hA i
      rw [hrow] at h2
      have h1 := (hON (fun β => ∑ l, φ (c i l β) * y l ^ p ^ (e l - 1)) β).trans h2
      rw [← hA'p] at h1
      exact le_of_pow_le_pow_left₀ hp.ne_zero (by positivity) h1
    have hrest := ih (r + 1) (ι × (Fin j → Fin p)) (fun l => e l - 1)
      (fun iβ l => c iβ.1 l iβ.2) hmeas hC'an y A' hbound
    intro l
    have h1 := pow_le_pow_left₀ (by positivity) (hrest l) p
    rw [hA'p, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (he l)] at h1
    exact h1

end System

section Orthonormal

variable {p : ℕ} {E : Type*} [Field E] {v : Valuation E ℝ≥0} {j e : ℕ}

/-- The monomials in the first part of an orthonormal `p`-basis indexed by a sum are
orthonormal. -/
theorem _root_.Singularity.IsOrthonormalPBasis.valuation_pow_le_sum_inl [Fact p.Prime] [CharP E p]
    {τ : Fin j → E} {b : Fin e → E} (h : IsOrthonormalPBasis p v (Sum.elim τ b))
    (z : (Fin j → Fin p) → E) (β : Fin j → Fin p) :
    v (z β) ^ p ≤ v (∑ β, z β ^ p * ∏ s, τ s ^ (β s : ℕ)) := by
  have hp : p.Prime := Fact.out
  classical
  obtain ⟨a, ha⟩ : ∃ a : (Fin j ⊕ Fin e → Fin p) → E, ∀ γ,
      a γ = if ∀ t, γ (Sum.inr t) = 0 then z (fun s => γ (Sum.inl s)) else 0 := ⟨_, fun _ => rfl⟩
  have hsum : ∑ γ, a γ ^ p * ∏ i, Sum.elim τ b i ^ (γ i : ℕ) =
      ∑ β, z β ^ p * ∏ s, τ s ^ (β s : ℕ) := by
    rw [← (Equiv.sumArrowEquivProdArrow _ _ (Fin p)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (0 : Fin e → Fin p)]
    · simp [ha, Fintype.prod_sum_type]
    · intro δ _ hδ
      have : a ((Equiv.sumArrowEquivProdArrow _ _ (Fin p)).symm (β, δ)) = 0 := by
        rw [ha]
        refine ite_eq_right_iff.mpr fun hall => absurd ?_ hδ
        funext t
        exact hall t
      rw [this, zero_pow hp.ne_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← hsum, h.valuation_sum a]
  have hβ : a (Sum.elim β 0) = z β := by
    simp [ha]
  rw [← hβ]
  exact Finset.le_sup (f := fun γ => v (a γ) ^ p) (Finset.mem_univ _)

end Orthonormal

/-- **The input `AnisotropicNormPreserving p` holds.** An anisotropic principal part keeps the
size of its arguments when a `p`-basis of `κ` stays orthonormal in `E`. -/
theorem anisotropicNormPreserving {p : ℕ} [Fact p.Prime] : AnisotropicNormPreserving.{u} p := by
  intro κ _ _ j r u d α hu hα E _ _ v φ e b hφ hON y l
  have hspan : ∀ a : κ, ∃ c : (Fin j → Fin p) → κ, a = ∑ β, c β ^ p * ∏ s, u s ^ (β s : ℕ) := by
    intro a
    have ha : a ∈ Submodule.span (frobenius κ p).fieldRange
        (Set.range fun β : Fin j → Fin p => ∏ s, u s ^ (β s : ℕ)) := by
      rw [hu.2]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ha
    choose x hx using fun β => RingHom.mem_fieldRange.mp (c β).2
    refine ⟨x, ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, ← hx β, frobenius_def]
  exact valuation_pow_le_of_system hφ hspan
    (fun z β => IsOrthonormalPBasis.valuation_pow_le_sum_inl hON z β) (r + ∑ l, d l) r Unit d
    (fun _ l => α l (d l)) le_rfl (fun y hy => hα y (hy ())) y _ (fun _ => le_rfl) l

end Wound

end Singularity
