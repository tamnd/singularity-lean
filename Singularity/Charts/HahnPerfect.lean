/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Perfect
import Singularity.Charts.HahnSubgroup

/-!
# The Frobenius on Hahn series, and perfectness of the Hahn field

Theorem 5.1.6(b) of Volume 10 of the handbook and the Frobenius formula after it. Let `R` be a commutative ring of exponential characteristic `p` and `Γ` a totally ordered cancellative monoid. Then `(Σ a_γ t^γ)^p = Σ a_γ^p t^{pγ}` in `R((t^Γ))`. If `κ` is a perfect field of characteristic `p` and every element of `Γ` is `p` times an element, then `κ((t^Γ))` is perfect, and the `p`-th root of `a = Σ a_γ t^γ` is `Σ a_γ^{1/p} t^{γ/p}`.

## Main results

* `Singularity.HahnField.support_pow_subset` and `Singularity.HahnField.isPWO_nsmul`: the support of `x^n` lies in `n • A` if that of `x` lies in `A`, and `n • A` is partially well ordered if `A` is.
* `Singularity.HahnField.pow_expChar_eq_embDomain`: the Frobenius formula, with `t^γ ↦ t^{pγ}` given by `HahnSeries.embDomain`.
* `Singularity.HahnField.coeff_pow_expChar_nsmul`: the coefficient of `f^p` at `p • γ` is `f_γ^p`.
* `Singularity.HahnField.pthRoot` and `Singularity.HahnField.pthRoot_pow`: the `p`-th root `Σ a_γ^{1/p} t^{γ/p}`.
* `Singularity.HahnField.perfectRing` and `Singularity.HahnField.perfectField`: Theorem 5.1.6(b).

## The proof

The book counts the `p`-tuples in the support with a given sum, up to rotation. Here the sum is cut to a finite one instead. Fix `δ` and let `F` be the finite set of `s` in the support of `f` with `s + t = δ` for some `t` in `(p - 1) • supp f`. Write `f = f_F + f'`, where `f_F = Σ_{s ∈ F} f_s t^s` is a finite sum. In characteristic `p` we have `f^p = f_F^p + f'^p` and `f_F^p = Σ_{s ∈ F} f_s^p t^{ps}`. The coefficient of `f'^p` at `δ` is zero: a term `s + t = δ` with `s` in the support of `f'` and `t` in `(p - 1) • supp f'` would put `s` in `F`, where `f'` vanishes. A point `γ` of the support of `f` with `p • γ = δ` lies in `F`, with `t = (p - 1) • γ`.
-/

open HahnSeries Pointwise

namespace Singularity

namespace HahnField

section Frobenius

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R]

/-- The support of `x^n` lies in `n • A` when the support of `x` lies in `A`. -/
theorem support_pow_subset {x : HahnSeries Γ R} {A : Set Γ} (h : x.support ⊆ A) :
    ∀ n : ℕ, (x ^ n).support ⊆ n • A
  | 0 => fun g hg => by
    rw [pow_zero, ← single_zero_one] at hg
    rw [zero_nsmul, Set.mem_zero]
    exact support_single_subset hg
  | n + 1 => by
    rw [pow_succ', succ_nsmul']
    exact support_mul_subset.trans (Set.add_subset_add h (support_pow_subset h n))

/-- The set `n • A` is partially well ordered when `A` is. -/
theorem isPWO_nsmul {A : Set Γ} (hA : A.IsPWO) : ∀ n : ℕ, (n • A).IsPWO
  | 0 => by
    rw [zero_nsmul, ← Set.singleton_zero]
    exact Set.isPWO_singleton 0
  | n + 1 => by
    rw [succ_nsmul']
    exact hA.add (isPWO_nsmul hA n)

/-- The order embedding `γ ↦ n • γ` of `Γ` for `n ≠ 0`. -/
def nsmulEmbedding {n : ℕ} (hn : n ≠ 0) : Γ ↪o Γ :=
  OrderEmbedding.ofStrictMono (n • ·) (nsmul_right_strictMono hn)

/-- The embedding `nsmulEmbedding hn` sends `γ` to `n • γ`. -/
@[simp]
theorem nsmulEmbedding_apply {n : ℕ} (hn : n ≠ 0) (γ : Γ) : nsmulEmbedding hn γ = n • γ :=
  rfl

variable (p : ℕ) [ExpChar R p]

/-- The Hahn series over a ring of exponential characteristic `p` have exponential characteristic `p`. -/
theorem expChar_hahnSeries : ExpChar (HahnSeries Γ R) p :=
  expChar_of_injective_ringHom (f := C) C_injective p

/-- **The Frobenius formula after Theorem 5.1.6.** In exponential characteristic `p`, `(Σ f_γ t^γ)^p = Σ f_γ^p t^{pγ}`: the series `f^p` is `f` with the Frobenius applied to the coefficients and `t^γ` sent to `t^{pγ}`. -/
theorem pow_expChar_eq_embDomain (f : HahnSeries Γ R) :
    f ^ p = embDomain (nsmulEmbedding (expChar_ne_zero R p)) (f.map (frobenius R p)) := by
  have := expChar_hahnSeries (Γ := Γ) (R := R) p
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (expChar_ne_zero R p)
  ext δ
  let F : Finset Γ := (Finset.antidiagonal f.isPWO_support
    (isPWO_nsmul f.isPWO_support n) δ).image Prod.fst
  let fF : HahnSeries Γ R := ∑ s ∈ F, single s (f.coeff s)
  have hcoeff : ∀ s, (f - fF).coeff s = if s ∈ F then 0 else f.coeff s := by
    intro s
    simp only [fF, coeff_sub, coeff_sum]
    split_ifs with hs
    · rw [Finset.sum_eq_single_of_mem s hs fun t _ hts => coeff_single_of_ne (Ne.symm hts),
        coeff_single_same, sub_self]
    · rw [Finset.sum_eq_zero fun t ht => coeff_single_of_ne fun h : s = t => hs (h ▸ ht),
        sub_zero]
  have hzero : ((f - fF) ^ p).coeff δ = 0 := by
    by_contra h
    have hsub : (f - fF).support ⊆ f.support := fun s hs => by
      rw [mem_support, hcoeff] at hs
      split_ifs at hs
      · exact absurd rfl hs
      · exact hs
    rw [hn, pow_succ'] at h
    obtain ⟨s, hs, t, ht, hst⟩ := support_mul_subset ((mem_support _ _).2 h)
    have hsF : s ∈ F := Finset.mem_image.2 ⟨(s, t), Finset.mem_antidiagonal.2
      ⟨hsub hs, support_pow_subset hsub n ht, hst⟩, rfl⟩
    exact (mem_support _ _).1 hs (by rw [hcoeff]; simp [hsF])
  have hpow : (f ^ p).coeff δ = ∑ s ∈ F, (single (p • s) (f.coeff s ^ p)).coeff δ := by
    have h1 : fF + (f - fF) = f := by abel
    conv_lhs => rw [← h1]
    rw [add_pow_expChar, coeff_add, hzero, add_zero]
    simp only [fF, sum_pow_char, coeff_sum, single_pow]
  rw [hpow]
  by_cases hδ : δ ∈ Set.range (nsmulEmbedding (expChar_ne_zero R p) : Γ → Γ)
  · obtain ⟨g, hg⟩ := hδ
    have hinj : ∀ a b : Γ, p • a = p • b ↔ a = b := fun _ _ =>
      (nsmul_right_strictMono (expChar_ne_zero R p)).injective.eq_iff
    rw [← hg, embDomain_coeff, map_coeff, nsmulEmbedding_apply, frobenius_def]
    simp only [coeff_single, hinj, Finset.sum_ite_eq]
    split_ifs with hgF
    · rfl
    · have hg0 : f.coeff g = 0 := by
        by_contra hg0
        refine hgF (Finset.mem_image.2 ⟨(g, n • g), Finset.mem_antidiagonal.2
          ⟨(mem_support _ _).2 hg0, Set.nsmul_mem_nsmul ((mem_support _ _).2 hg0), ?_⟩, rfl⟩)
        rw [← hg, nsmulEmbedding_apply, hn, succ_nsmul']
      rw [hg0, zero_pow (expChar_ne_zero R p)]
  · rw [embDomain_of_notMem_range hδ]
    exact Finset.sum_eq_zero fun s _ => coeff_single_of_ne fun h => hδ ⟨s, h.symm⟩

/-- In exponential characteristic `p` the coefficient of `f^p` at `p • γ` is `f_γ^p`. -/
theorem coeff_pow_expChar_nsmul (f : HahnSeries Γ R) (γ : Γ) :
    (f ^ p).coeff (p • γ) = f.coeff γ ^ p := by
  rw [pow_expChar_eq_embDomain p f, ← nsmulEmbedding_apply (expChar_ne_zero R p),
    embDomain_coeff]
  rfl

end Frobenius

section Perfect

variable {Γ κ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Field κ]
  (p : ℕ) [ExpChar κ p] [PerfectRing κ p]

/-- The candidate `p`-th root `Σ a_{pγ}^{1/p} t^γ` of a Hahn series `a` over a perfect field. If every element of `Γ` is `p` times an element, this is `Σ a_γ^{1/p} t^{γ/p}`. Its support is the preimage of the support of `a` under `γ ↦ p • γ`, so it is well ordered. -/
noncomputable def pthRoot (a : HahnSeries Γ κ) : HahnSeries Γ κ where
  coeff γ := (frobeniusEquiv κ p).symm (a.coeff (p • γ))
  isPWO_support' :=
    (isPWO_preimage (nsmul_right_strictMono (expChar_ne_zero κ p)) a.isPWO_support).mono
      fun γ hγ => (mem_support _ _).2 fun h => Function.mem_support.1 hγ (by
        simp only [h, map_zero])

/-- The coefficient of the `p`-th root at `γ` is the `p`-th root of the coefficient at `p • γ`. -/
theorem coeff_pthRoot (a : HahnSeries Γ κ) (γ : Γ) :
    (pthRoot p a).coeff γ = (frobeniusEquiv κ p).symm (a.coeff (p • γ)) :=
  rfl

/-- If every element of `Γ` is `p` times an element, then `pthRoot p a` is a `p`-th root of `a`. -/
theorem pthRoot_pow (hΓ : ∀ γ : Γ, ∃ δ, p • δ = γ) (a : HahnSeries Γ κ) :
    pthRoot p a ^ p = a := by
  ext γ
  obtain ⟨δ, rfl⟩ := hΓ γ
  rw [coeff_pow_expChar_nsmul, coeff_pthRoot, ← frobenius_def]
  exact frobenius_apply_frobeniusEquiv_symm κ p _

/-- **Theorem 5.1.6(b).** If `κ` is perfect of exponential characteristic `p` and every element of `Γ` is `p` times an element, then the Hahn series `κ((t^Γ))` form a perfect ring. -/
theorem perfectRing (hΓ : ∀ γ : Γ, ∃ δ, p • δ = γ) : PerfectRing (HahnSeries Γ κ) p := by
  have := expChar_hahnSeries (Γ := Γ) (R := κ) p
  exact PerfectRing.ofSurjective _ p fun a =>
    ⟨pthRoot p a, (frobenius_def p _).trans (pthRoot_pow p hΓ a)⟩

end Perfect

/-- **Theorem 5.1.6(b)** for the Hahn field. If `κ` is perfect of exponential characteristic `p` and the ordered abelian group `Γ` is `p`-divisible, then `κ((t^Γ))` is a perfect field. -/
theorem perfectField {Γ κ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [Field κ] (p : ℕ) [ExpChar κ p] [PerfectRing κ p] (hΓ : ∀ γ : Γ, ∃ δ, p • δ = γ) :
    PerfectField (HahnSeries Γ κ) := by
  have := expChar_hahnSeries (Γ := Γ) (R := κ) p
  have := perfectRing (Γ := Γ) (κ := κ) p hΓ
  exact PerfectRing.toPerfectField _ p

end HahnField

end Singularity
