/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.ResidualCount
import Singularity.Monomialization.Wild.ExchangedFieldOut

/-!
# The reduced polynomial of the outside case

The second claim after Statement 16.5.6 of Volume 10 of the handbook (item O3 of the plan for
Statement M). Let `l` be a function field in `Ω`, `U` transcendental over `l`, `c_0 ∈ l` with
`|U - c_0| ∉ |l^×|`, `u = U - c_0`, and `C = (R; x; y; W)` a monomial chart of `l` in which the
coefficients of `φ(Y) = ψ(Y + c_0)` are monomials. Let `(e, -g)` with `e = p^i`, `i ≥ 1`,
generate the exponents `(n, α)` with `|u^n x^α| = 1` (Lemma 16.5.2), with `A g_m + B e = 1`, so
that `ζ = u^e x^{-g}` is the unit monomial and `x' = u^A x_m^B` the new monomial coordinate
(Definition 16.5.3). Let `θ_1` be a residue section: every element of `R` is approximated to any
precision by `c(x)` with `c` a polynomial over the local ring `B` of `k[y, W, θ_1]` (the first
claim, `exists_residueSection`), and let `l' = k(θ_1, x', x_2, …, x_r, y, W)` be the exchanged
field (the third claim, `exchangedFieldOut`).

Then there are a non-zero `ψ' ∈ l'[Z]` and `L ≥ 0` such that

* the coefficients of `ψ'` have absolute value at most `1`, and the reduction of `ψ'` is
  `Z^L ψ̄'`, where `ψ̄'` is the residual polynomial;
* `ψ(U) ζ^L = φ_{n_0} u^{n_0} ψ'(ζ) (1 + E)` with `|E| < ε`, for a given `ε > 0`, so `ψ(U)` is
  the monomial `φ_{n_0} u^{n_0} ζ^{-L}` times `ψ'(ζ)` up to a unit as close to `1` as wanted;
* `e` times the number of zeros `τ` of `ψ'` with `|τ - ζ| < 1` is `pot(l, U, ψ)`, so
  `p pot(l', ζ, ψ') ≤ pot(l, U, ψ)`.

## Main definitions

* `exchangedExp g e m a β` and `exchangedMonomial C u g e m a β`: the exponent `t` and the
  monomial `M` in the exchanged coordinates with `u^a x^β = M ζ^t`.

## Main results

* `adjMonomial_eq_exchangedMonomial_mul`: `u^a x^β = M ζ^t`, with `M` a Laurent monomial in
  `x', x_2, …, x_r`.
* `exists_reducedPoly_of_comp`: the construction of `ψ'` from `φ` and `u`.
* `exists_reducedPoly_of_comp_exact`: the same construction with its exact identity
  `φ(u) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L ∑_n (f_n - c_n(x)) M_n)`.
* `pot_le_card_roots_filter`: when `|ζ| = 1`, `pot(L, ζ, ψ)` is at most the number of zeros `τ`
  of `ψ` with `|τ - ζ| < 1`.
* `exists_reducedPoly`: the second claim, for a given residue section `θ_1`.
* `exists_reducedPoly_exchangedFieldOut`: the second and third claims together, for the residue
  section of the first claim.

## Proof notes

Write `φ_n = ε_n x^{b_n}` with units `ε_n`, and `f_n = ε_n / ε_{n_0}`, a unit of `R`. Then
`φ_n u^n = φ_{n_0} u^{n_0} f_n M_n` with `M_n = u^{n - n_0} x^{b_n - b_{n_0}}`, and
`|M_n| ≤ 1`, with equality exactly at the dominant indices. Approximate each `f_n` by `c_n(x)`
with `c_n` a polynomial over `B`. Each term `c_{n,α} x^α M_n` is a monomial in `u` and `x`, so it
is `s ζ^t` with `s ∈ l'` (`adjMonomial_eq_exchangedMonomial_mul`). Collecting the terms gives a
Laurent polynomial in `ζ` over `l'`, and `ψ'` is it times `Z^L`. A term has absolute value `1`
only when `α = 0` and `n = n_0 + e j` is dominant; then `M_n = ζ^j`, `s = c_{n,0}`, and the
residue of `s` is that of `f_n = c_j`. So the reduction of `ψ'` is `Z^L ψ̄'`. The count of zeros
by reduction (`card_roots_filter_absVal_sub_lt_one`) and the residual count
(`pot_eq_mul_rootMultiplicity`) give `e #{τ : |τ - ζ| < 1} = pot(l, U, ψ)`. The disc of `ζ` over
`l'` lies in `{τ : |τ - ζ| < 1}` since `0 ∈ l'` and `|ζ| = 1`, and `p ≤ e`.

## Choices

The book asks for `ψ'` over the ring `S_0[x']` with an exact factorization of `ψ(U)`. The
expansion of the first claim is an approximation to any precision rather than an exact power
series, so here `ψ'` has coefficients in `l'` of absolute value at most `1`, and the
factorization is exact up to a factor `1 + E` with `|E|` as small as wanted, which is a unit of
absolute value `1` and residue `1`. The terms `c_{n,α} x^α M_n` can carry negative powers of `ζ`,
and the factor `Z^L` clears them, so the reduction is `Z^L ψ̄'` rather than `ψ̄'`; the extra
factor does not change the multiplicity at the non-zero `ζ̄`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Exchange

/-- The exponent `t = a B - A β_m` of `ζ` in `u^a x^β = M ζ^t`, with `A g_m + B e = 1`. -/
def exchangedExp {r : ℕ} (g : Fin r → ℤ) (e : ℕ) (m : Fin r) (a : ℤ) (β : Fin r → ℤ) : ℤ :=
  a * Int.gcdB (g m) e - Int.gcdA (g m) e * β m

/-- The monomial `M = x'^{a g_m + e β_m} ∏_{i ≠ m} x_i^{β_i + t g_i}` in the exchanged
coordinates, with `u^a x^β = M ζ^t` for `t = exchangedExp g e m a β`. -/
noncomputable def exchangedMonomial (C : Chart k κ) (u : HahnSeries ℝ κ) (g : Fin C.r → ℤ)
    (e : ℕ) (m : Fin C.r) (a : ℤ) (β : Fin C.r → ℤ) : HahnSeries ℝ κ :=
  newCoord C u g e m ^ (a * g m + e * β m) *
    zMonomial C (Function.update (β + exchangedExp g e m a β • g) m 0)

variable {C : Chart k κ} {u θ₁ : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {e : ℕ} {m : Fin C.r}

/-- A monomial in `u` and `x` is a monomial in the exchanged coordinates times a power of `ζ`:
`u^a x^β = M ζ^t`, with `M = exchangedMonomial C u g e m a β` and `t = exchangedExp g e m a β`. -/
theorem adjMonomial_eq_exchangedMonomial_mul (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (a : ℤ) (β : Fin C.r → ℤ) :
    adjMonomial C u (a, β) = exchangedMonomial C u g e m a β *
      adjMonomial C u ((e : ℤ), -g) ^ exchangedExp g e m a β := by
  classical
  have hx : newCoord C u g e m =
      adjMonomial C u (Int.gcdA (g m) e, Int.gcdB (g m) e • Pi.single m 1) := by
    rw [newCoord, adjMonomial, zMonomial_zsmul, zMonomial_single]
  have hw : zMonomial C (Function.update (β + exchangedExp g e m a β • g) m 0) =
      adjMonomial C u (0, Function.update (β + exchangedExp g e m a β • g) m 0) := by
    rw [adjMonomial, zpow_zero, one_mul]
  rw [exchangedMonomial, hx, hw, ← adjMonomial_zsmul, ← adjMonomial_zsmul,
    ← adjMonomial_add hu hz, ← adjMonomial_add hu hz]
  congr 1
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, exchangedExp]
    linear_combination (-a) * hAB
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = m
    · subst hi
      simp only [Function.update_self, Pi.single_eq_same, exchangedExp, Pi.neg_apply]
      linear_combination (-β i) * hAB
    · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.neg_apply]
      ring

/-- The monomials in the exchanged coordinates lie in the exchanged field `l'`. -/
theorem exchangedMonomial_mem (a : ℤ) (β : Fin C.r → ℤ) :
    exchangedMonomial C u g e m a β ∈ exchangedFieldOut C u g e m θ₁ := by
  classical
  refine mul_mem (zpow_mem ?_ _) (zMonomial_mem_of_forall_mem _ fun i hi => ?_)
  · have h := exchangedCoord_mem_exchangedFieldOut (C := C) (u := u) (g := g) (e := e) (m := m)
      (θ₁ := θ₁) (Sum.inl m)
    rwa [exchangedCoord, Sum.elim_inl, Function.update_self] at h
  · have hm : i ≠ m := fun h => hi (by rw [h, Function.update_self])
    have h := exchangedCoord_mem_exchangedFieldOut (C := C) (u := u) (g := g) (e := e) (m := m)
      (θ₁ := θ₁) (Sum.inl i)
    rwa [exchangedCoord, Sum.elim_inl, Function.update_of_ne hm] at h

/-- On the kernel `ℤ(e, -g)` the exponent of `ζ` is the multiple: `u^{je} x^{-jg} = ζ^j`. -/
theorem exchangedExp_smul (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (j : ℤ) :
    exchangedExp g e m (j * e) (j • -g) = j := by
  simp only [exchangedExp, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination j * hAB

/-- `exchangedExp_smul` for the exponent as a function of `b = (a, β)`. -/
theorem exchangedExp_zsmul (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (j : ℤ) :
    (fun b : ℤ × (Fin C.r → ℤ) => exchangedExp g e m b.1 b.2) (j • ((e : ℤ), -g)) = j := by
  show exchangedExp g e m (j • ((e : ℤ), -g)).1 (j • ((e : ℤ), -g)).2 = j
  rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact exchangedExp_smul hAB j

/-- `u^a x^β ζ^{-t}` lies in the exchanged field, for `t = exchangedExp g e m a β`. -/
theorem adjMonomial_mul_zpow_mem_exchangedFieldOut (hz : ∀ i, C.z i ≠ 0) (hu : u ≠ 0)
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (b : ℤ × (Fin C.r → ℤ)) :
    adjMonomial C u b * adjMonomial C u ((e : ℤ), -g) ^ (-exchangedExp g e m b.1 b.2) ∈
      exchangedFieldOut C u g e m θ₁ := by
  obtain ⟨a, β⟩ := b
  rw [adjMonomial_eq_exchangedMonomial_mul hz hu hAB, mul_assoc,
    ← zpow_add₀ (adjMonomial_ne_zero hu hz _), add_neg_cancel, zpow_zero, mul_one]
  exact exchangedMonomial_mem a β

/-- The section ring `k[y, W, θ_1]` localized lies in the exchanged field. -/
theorem mem_exchangedFieldOut_of_mem_sectionRing {x : HahnSeries ℝ κ}
    (hx : x ∈ sectionRing C θ₁) : x ∈ exchangedFieldOut C u g e m θ₁ := by
  have hadj : Algebra.adjoin k (insert θ₁ (Set.range (Sum.elim C.y C.w))) ≤
      (exchangedFieldOut C u g e m θ₁).toSubalgebra :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨self_mem_exchangedFieldOut, by
      rintro _ ⟨j, rfl⟩
      exact exchangedCoord_mem_exchangedFieldOut (Sum.inr j)⟩)
  obtain ⟨a, ha, s, hs, -, rfl⟩ := hx
  exact div_mem (hadj ha) (hadj hs)

end Exchange

section Laurent

variable {F τ : Type*}

/-- The coefficients of `∑_t s_t Z^{k_t + L}`. -/
theorem coeff_sum_monomial_toNat [Semiring F] (T : Finset τ) (s : τ → F) (k : τ → ℤ) (L J : ℕ) :
    (∑ t ∈ T, monomial (k t + L).toNat (s t)).coeff J =
      ∑ t ∈ T with (k t + L).toNat = J, s t := by
  rw [finsetSum_coeff, Finset.sum_filter]
  exact Finset.sum_congr rfl fun t _ => coeff_monomial

/-- The value of `∑_t s_t Z^{k_t + L}` at `ζ ≠ 0` is `ζ^L ∑_t s_t ζ^{k_t}` when every
`k_t + L ≥ 0`. -/
theorem eval_sum_monomial_toNat [Field F] (T : Finset τ) (s : τ → F) (k : τ → ℤ) (L : ℕ)
    (hL : ∀ t ∈ T, 0 ≤ k t + L) {ζ : F} (hζ : ζ ≠ 0) :
    (∑ t ∈ T, monomial (k t + L).toNat (s t)).eval ζ = ζ ^ L * ∑ t ∈ T, s t * ζ ^ k t := by
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [eval_monomial, ← zpow_natCast, Int.toNat_of_nonneg (hL t ht), zpow_add₀ hζ, zpow_natCast]
  ring

/-- `L = max_t (-k_t)⁺` makes every `k_t + L` non-negative. -/
theorem le_add_sup_toNat (T : Finset τ) (k : τ → ℤ) {t : τ} (ht : t ∈ T) :
    0 ≤ k t + (T.sup fun t => (-k t).toNat : ℕ) := by
  have h1 := Finset.le_sup (f := fun t => (-k t).toNat) ht
  have h2 := Int.self_le_toNat (-k t)
  omega

end Laurent

section Monomial

variable {l : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- A monomial `x^α` with `α ≥ 0` in a monomial chart has `|x^α| ≤ 1`. -/
theorem absVal_prod_z_pow_le_one (hC : IsMonomialChart l C) (α : Fin C.r →₀ ℕ) :
    absVal (∏ i, C.z i ^ α i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one fun i _ => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hC.absVal_z_lt_one i).le

/-- A monomial `x^α` with `α ≥ 0` and `α ≠ 0` in a monomial chart has `|x^α| < 1`. -/
theorem absVal_prod_z_pow_lt_one (hC : IsMonomialChart l C) {α : Fin C.r →₀ ℕ} (hα : α ≠ 0) :
    absVal (∏ i, C.z i ^ α i) < 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Finsupp.ext h)
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_pow]
  refine (mul_le_of_le_one_right zero_le (Finset.prod_le_one fun j _ => ?_)).trans_lt
    (pow_lt_one₀ zero_le (hC.absVal_z_lt_one i) hi)
  rw [map_pow]
  exact pow_le_one₀ zero_le (hC.absVal_z_lt_one j).le

/-- The monomial `x^α` with `α ≥ 0` as a Laurent monomial. -/
theorem prod_z_pow_eq_zMonomial (α : Fin C.r →₀ ℕ) :
    ∏ i, C.z i ^ α i = zMonomial C fun i => (α i : ℤ) := by
  simp only [zMonomial, zpow_natCast]

/-- The residue of `c(x)` is the residue of the constant coefficient of `c` when the coefficients
of `c` have absolute value at most `1`. -/
theorem residue_eval_eq (hC : IsMonomialChart l C) {c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ)}
    (hc : ∀ α, absVal (c.coeff α) ≤ 1) :
    residue (MvPolynomial.eval C.z c) = residue (c.coeff 0) := by
  classical
  rw [MvPolynomial.eval_eq', residue_sum]
  by_cases h0 : (0 : Fin C.r →₀ ℕ) ∈ c.support
  · rw [Finset.sum_eq_single_of_mem 0 h0 fun α _ hα => residue_eq_zero_of_absVal_lt_one (by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hc α)).trans_lt (absVal_prod_z_pow_lt_one hC hα))]
    simp
  · rw [MvPolynomial.notMem_support_iff.1 h0, Finset.sum_eq_zero fun α hα =>
      residue_eq_zero_of_absVal_lt_one (by
        rw [map_mul]
        refine (mul_le_of_le_one_left zero_le (hc α)).trans_lt (absVal_prod_z_pow_lt_one hC ?_)
        rintro rfl
        exact h0 hα)]
    simp [residue]

end Monomial

section Pot

variable {L : IntermediateField k (HahnSeries ℝ κ)} {ζ : HahnSeries ℝ κ}

/-- When `|ζ| = 1`, the disc of `ζ` over `L` lies in `{τ : |τ - ζ| < 1}`, since `0 ∈ L`. So
`pot(L, ζ, ψ)` is at most the number of zeros `τ` of `ψ` with `|τ - ζ| < 1`. -/
theorem pot_le_card_roots_filter (hζ : absVal ζ = 1) (ψ : Polynomial L) :
    pot L ζ ψ ≤ Multiset.card ((ψ.map (algebraMap L (HahnSeries ℝ κ))).roots.filter
      fun τ => absVal (τ - ζ) < 1) := by
  classical
  rw [pot]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ hτ => ?_)
  have h := (show ∀ c ∈ L, absVal (ζ - τ) < absVal (ζ - c) from hτ) 0 (zero_mem L)
  rwa [sub_zero, hζ, Valuation.map_sub_swap] at h

end Pot

section Reduced

variable [IsAlgClosed (HahnSeries ℝ κ)] {l : IntermediateField k (HahnSeries ℝ κ)}
  {C : Chart k κ} {u θ₁ : HahnSeries ℝ κ} {g : Fin C.r → ℤ} {e : ℕ} {m : Fin C.r}
  {φ : Polynomial l}

/-- The construction of `exists_reducedPoly_of_comp` with its exact identity, over any field `l'`
of an exchange. The exchange is given by an exponent `t(b)` of `ζ = u^e x^{-g}` for each monomial
`u^a x^β`, `b = (a, β)`, such that `u^a x^β ζ^{-t(b)}` lies in `l'`, with `t(j (e, -g)) = j`; the
field `l'` contains the section ring. The approximations `c_n(x)` of the units `f_n` may be asked
to satisfy any property `Q` that the expansion provides, and besides the conclusions of
`exists_reducedPoly_of_comp` the identity
`φ(u) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L ∑_n (f_n - c_n(x)) M_n)` holds exactly, with
`f_n ∈ R`, `Q f_n c_n`, and `M_n = u^{n - n_0} x^{β_n}` of absolute value at most `1`. -/
theorem exists_reducedPoly_of_comp_exact_of_exchange (hC : IsMonomialChart l C) (hu : u ≠ 0)
    (he : 0 < e) (hker : ∀ b, absVal (adjMonomial C u b) = 1 ↔ ∃ t : ℤ, b = t • ((e : ℤ), -g))
    {l' : IntermediateField k (HahnSeries ℝ κ)} (hSl : ∀ x ∈ sectionRing C θ₁, x ∈ l')
    (ex : ℤ × (Fin C.r → ℤ) → ℤ)
    (hexl : ∀ b, adjMonomial C u b * adjMonomial C u ((e : ℤ), -g) ^ (-ex b) ∈ l')
    (hex : ∀ j : ℤ, ex (j • ((e : ℤ), -g)) = j) (hφ0 : φ ≠ 0)
    (hφ : ∀ n ∈ φ.support, Charts.IsMonomial C (φ.coeff n : HahnSeries ℝ κ))
    (hφu : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u ≠ 0) (hθ₁ : absVal θ₁ ≤ 1)
    (Q : HahnSeries ℝ κ → MvPolynomial (Fin C.r) (HahnSeries ℝ κ) → Prop)
    (hexp : ∀ f ∈ C.ring, ∀ ε : ℝ≥0, 0 < ε →
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        absVal (f - MvPolynomial.eval C.z c) < ε ∧ Q f c)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ψ' : Polynomial l') (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ j, residue (ψ'.coeff j : HahnSeries ℝ κ) =
        (X ^ L * residualPoly C φ u g e).coeff j) ∧
      (∃ E : HahnSeries ℝ κ, absVal E < ε ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) *
              (1 + E)) ∧
      Multiset.card ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).roots.filter
          fun τ => absVal (τ - adjMonomial C u ((e : ℤ), -g)) < 1) =
        (residualPoly C φ u g e).rootMultiplicity (residue (adjMonomial C u ((e : ℤ), -g))) ∧
      ∃ (f : ℕ → HahnSeries ℝ κ) (c : ℕ → MvPolynomial (Fin C.r) (HahnSeries ℝ κ))
        (M : ℕ → HahnSeries ℝ κ), (∀ n, f n ∈ C.ring) ∧ (∀ n, Q (f n) (c n)) ∧
        (∀ n ∈ φ.support, absVal (M n) ≤ 1 ∧
          ∃ β : Fin C.r → ℤ, M n = adjMonomial C u ((n : ℤ) - leastDominant φ u, β)) ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) +
              adjMonomial C u ((e : ℤ), -g) ^ L *
                ∑ n ∈ φ.support, (f n - MvPolynomial.eval C.z (c n)) * M n) := by
  classical
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = adjMonomial C u ((e : ℤ), -g) := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = leastDominant φ u := ⟨_, rfl⟩
  rw [← hζ, ← hn₀]
  have hR := hC.toIsRegularLocalChart
  have hz := hC.z_ne_zero
  have hζ1 : absVal ζ = 1 := hζ ▸ (hker _).2 ⟨1, (one_smul _ _).symm⟩
  have hζ0 : ζ ≠ 0 := hζ ▸ adjMonomial_ne_zero hu hz _
  have h0 : n₀ ∈ dominantIndices φ u := hn₀ ▸ leastDominant_mem hφ0
  have h0s : n₀ ∈ φ.support := (Finset.mem_filter.1 h0).1
  have hφsum : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u =
      ∑ n ∈ φ.support, (φ.coeff n : HahnSeries ℝ κ) * u ^ n := by
    rw [eval_map, eval₂_eq_sum, Polynomial.sum_def]
    rfl
  -- the coefficients `φ_n = w_n x^{b_n}`
  have hmono : ∀ n, ∃ (w : HahnSeries ℝ κ) (b : Fin C.r → ℤ), Charts.IsUnitIn C.ring w ∧
      (n ∈ φ.support → (φ.coeff n : HahnSeries ℝ κ) = w * zMonomial C b) := fun n => by
    by_cases hn : n ∈ φ.support
    · obtain ⟨w, hw, b, hb⟩ := hφ n hn
      exact ⟨w, b, hw, fun _ => hb⟩
    · exact ⟨1, 0, isUnitIn_one, fun h => absurd h hn⟩
  choose w b hw hb using hmono
  have hw1 : ∀ n, absVal (w n) = 1 := fun n =>
    ((isUnitIn_localRing_iff hC.model.2.2.2).1 (hw n)).2
  have hw0 : ∀ n, w n ≠ 0 := fun n => (hw n).2.1
  obtain ⟨f, hf⟩ : ∃ f : ℕ → HahnSeries ℝ κ, ∀ n, f n = w n * (w n₀)⁻¹ := ⟨_, fun _ => rfl⟩
  have hfR : ∀ n, f n ∈ C.ring := fun n => by
    rw [hf]
    exact mul_mem (hw n).1 (hw n₀).2.2
  have hf1 : ∀ n, absVal (f n) = 1 := fun n => by
    rw [hf, map_mul, map_inv₀, hw1, hw1, inv_one, mul_one]
  obtain ⟨M, hM⟩ : ∃ M : ℕ → HahnSeries ℝ κ,
      ∀ n, M n = adjMonomial C u ((n : ℤ) - n₀, b n - b n₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : HahnSeries ℝ κ, P = (φ.coeff n₀ : HahnSeries ℝ κ) * u ^ n₀ :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 :=
    hP ▸ mul_ne_zero (coeff_ne_zero_of_mem_dominantIndices h0) (pow_ne_zero _ hu)
  have hP0' : 0 < absVal P := (Valuation.pos_iff _).2 hP0
  -- `φ_n u^n = φ_{n_0} u^{n_0} f_n M_n`
  have hφM : ∀ n ∈ φ.support, (φ.coeff n : HahnSeries ℝ κ) * u ^ n = P * (f n * M n) := by
    intro n hn
    have key : u ^ n * zMonomial C (b n) = u ^ n₀ * zMonomial C (b n₀) * M n := by
      have h := adjMonomial_add hu hz ((n₀ : ℤ), b n₀) ((n : ℤ) - n₀, b n - b n₀)
      rw [← hM, show ((n₀ : ℤ), b n₀) + ((n : ℤ) - n₀, b n - b n₀) = ((n : ℤ), b n) from
        Prod.ext (by simp) (by simp)] at h
      simpa only [adjMonomial, zpow_natCast] using h
    have hinv : w n₀ * (w n₀)⁻¹ = 1 := mul_inv_cancel₀ (hw0 n₀)
    rw [hP, hb n hn, hb n₀ h0s, hf]
    linear_combination (w n) * key - w n * u ^ n₀ * zMonomial C (b n₀) * M n * hinv
  have hPabs : absVal P = absVal (φ.coeff n₀ : HahnSeries ℝ κ) * absVal u ^ n₀ := by
    rw [hP, map_mul, map_pow]
  have habsM : ∀ n ∈ φ.support,
      absVal (φ.coeff n : HahnSeries ℝ κ) * absVal u ^ n = absVal P * absVal (M n) := by
    intro n hn
    rw [← map_pow, ← map_mul, hφM n hn, map_mul, map_mul, hf1, one_mul]
  have hM1 : ∀ n ∈ φ.support, absVal (M n) ≤ 1 := by
    intro n hn
    have h := (Finset.mem_filter.1 h0).2 n hn
    rw [habsM n hn, ← hPabs] at h
    exact (mul_le_iff_le_one_right hP0').1 h
  have hMdom : ∀ n ∈ φ.support, absVal (M n) = 1 → n ∈ dominantIndices φ u := by
    intro n hn h1
    refine Finset.mem_filter.2 ⟨hn, fun n' hn' => ?_⟩
    rw [habsM n hn, h1, mul_one, hPabs]
    exact (Finset.mem_filter.1 h0).2 n' hn'
  -- the dominant indices `n = n_0 + e j`: `M_n = ζ^j` and `f_n = c_j`
  have hdom : ∀ n ∈ dominantIndices φ u, ∀ j : ℕ, n = n₀ + e * j →
      M n = ζ ^ (j : ℤ) ∧ b n - b n₀ = (j : ℤ) • -g ∧ f n = residualCoeff C φ u g e j := by
    intro n hn j hnj
    have hns := (Finset.mem_filter.1 hn).1
    have hMn : absVal (M n) = 1 := by
      have h := absVal_eq_of_mem_dominantIndices hn h0
      rw [habsM n hns, ← hPabs] at h
      exact (mul_eq_left₀ hP0'.ne').1 h
    rw [hM] at hMn
    obtain ⟨t, ht⟩ := (hker _).1 hMn
    have ht1 := congrArg Prod.fst ht
    have ht2 := congrArg Prod.snd ht
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht1 ht2
    have hcast : (n : ℤ) = n₀ + e * j := by rw [hnj, Nat.cast_add, Nat.cast_mul]
    have htj : t = j := by
      have h2 : (e : ℤ) * (t - j) = 0 := by linear_combination -ht1 + hcast
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by exact_mod_cast he.ne'))
    subst htj
    refine ⟨by rw [hM, ht, adjMonomial_zsmul, hζ], ht2, ?_⟩
    have hbz : zMonomial C (b n) * zMonomial C g ^ j = zMonomial C (b n₀) := by
      rw [← zpow_natCast, ← zMonomial_zsmul, ← zMonomial_add hz]
      congr 1
      funext x
      have := congrFun ht2 x
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [residualCoeff, ← hn₀, ← hnj, ite_eq_left hn, hb n hns, hb n₀ h0s, hf, mul_assoc (w n), hbz,
      mul_div_mul_right _ _ (zMonomial_ne_zero hz (b n₀)), div_eq_mul_inv]
  -- the approximations `c_n(x)` of `f_n`
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ≥0,
      v₀ = absVal ((φ.map (algebraMap l (HahnSeries ℝ κ))).eval u) / absVal P := ⟨_, rfl⟩
  have hv₀0 : 0 < v₀ := hv₀ ▸ div_pos ((Valuation.pos_iff _).2 hφu) hP0'
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = min (min ε 1 * v₀) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min (mul_pos (lt_min hε one_pos) hv₀0) one_pos
  have hδ1 : δ ≤ 1 := hδ ▸ min_le_right _ _
  have hδv : δ ≤ min ε 1 * v₀ := hδ ▸ min_le_left _ _
  choose c hcS hcf hcQ using fun n => hexp (f n) (hfR n) δ hδ0
  have hcoord : ∀ j, absVal (C.coord j) ≤ 1 := fun j =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 (IsRegularLocalChart.coord_mem hR j)
  have hS1 : ∀ x ∈ sectionRing C θ₁, absVal x ≤ 1 := fun x hx =>
    absVal_le_one_of_mem_localRing (fun a ha => absVal_le_one_of_mem_adjoin (by
      rintro y (rfl | ⟨j, rfl⟩)
      · exact hθ₁
      · exact hcoord (Sum.inr j)) ha) hx
  have hc1 : ∀ n α, absVal ((c n).coeff α) ≤ 1 := fun n α => hS1 _ (hcS n α)
  -- the terms `s_t ζ^{k_t} = c_{n,α} x^α M_n`
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin C.r →₀ ℕ),
      A = insert 0 (φ.support.biUnion fun n => (c n).support) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × (Fin C.r →₀ ℕ)), T = φ.support ×ˢ A := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ × (Fin C.r →₀ ℕ) → Fin C.r → ℤ,
      ∀ n α, β (n, α) = b n - b n₀ + fun j => (α j : ℤ) :=
    ⟨fun t => b t.1 - b n₀ + fun j => (t.2 j : ℤ), fun _ _ => rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : ℕ × (Fin C.r →₀ ℕ) → ℤ,
      ∀ n α, kk (n, α) = ex ((n : ℤ) - n₀, β (n, α)) :=
    ⟨fun τ => ex ((τ.1 : ℤ) - n₀, β τ), fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ × (Fin C.r →₀ ℕ) → HahnSeries ℝ κ, ∀ n α, s (n, α) =
      (c n).coeff α * (adjMonomial C u ((n : ℤ) - n₀, β (n, α)) * ζ ^ (-kk (n, α))) :=
    ⟨fun τ => (c τ.1).coeff τ.2 * (adjMonomial C u ((τ.1 : ℤ) - n₀, β τ) * ζ ^ (-kk τ)),
      fun _ _ => rfl⟩
  have hsl : ∀ τ, s τ ∈ l' := by
    rintro ⟨n, α⟩
    rw [hs, hkk, hζ]
    exact mul_mem (hSl _ (hcS _ _)) (hexl _)
  have hsζ : ∀ n α, s (n, α) * ζ ^ kk (n, α) = (c n).coeff α * ((∏ j, C.z j ^ α j) * M n) := by
    intro n α
    rw [hs, mul_assoc, mul_assoc, ← zpow_add₀ hζ0, neg_add_cancel, zpow_zero, mul_one, hM, hβ,
      prod_z_pow_eq_zMonomial]
    simp only [adjMonomial, zMonomial_add hz]
    ring
  have hs1 : ∀ t ∈ T, absVal (s t) ≤ 1 ∧
      (absVal (s t) = 1 → t.2 = 0 ∧ t.1 ∈ dominantIndices φ u) := by
    rintro ⟨n, α⟩ ht
    rw [hT] at ht
    have hn : n ∈ φ.support := (Finset.mem_product.1 ht).1
    have habs := congrArg absVal (hsζ n α)
    rw [map_mul, map_zpow₀, hζ1, one_zpow, mul_one, map_mul, map_mul] at habs
    have hx := absVal_prod_z_pow_le_one hC α
    have hMn := hM1 n hn
    have hc := hc1 n α
    refine ⟨habs ▸ mul_le_one' hc (mul_le_one' hx hMn), fun h1 => ⟨?_, ?_⟩⟩
    · by_contra hα
      refine (lt_of_le_of_lt ?_ (absVal_prod_z_pow_lt_one hC hα)).ne' h1.symm
      rw [habs]
      exact (mul_le_of_le_one_left zero_le hc).trans (mul_le_of_le_one_right zero_le hMn)
    · refine hMdom n hn (le_antisymm hMn ?_)
      rw [← h1, habs]
      exact (mul_le_of_le_one_left zero_le hc).trans (mul_le_of_le_one_left zero_le hx)
  have hsdom : ∀ n ∈ dominantIndices φ u, ∀ j : ℕ, n = n₀ + e * j →
      kk (n, 0) = j ∧ residue (s (n, 0)) = residue (residualCoeff C φ u g e j) := by
    intro n hn j hnj
    obtain ⟨hMn, hbj, hfj⟩ := hdom n hn j hnj
    have hβ0 : β (n, 0) = (j : ℤ) • -g := by
      rw [hβ, hbj]
      funext x
      simp
    have hk : kk (n, 0) = j := by
      rw [hkk, hβ0, show (((n : ℤ) - n₀, (j : ℤ) • -g) : ℤ × (Fin C.r → ℤ)) =
          (j : ℤ) • ((e : ℤ), -g) by
        rw [Prod.smul_mk, smul_eq_mul, hnj, Nat.cast_add, Nat.cast_mul]
        congr 1
        ring]
      exact hex j
    have hs0 : s (n, 0) = (c n).coeff 0 := by
      have h := hsζ n 0
      rw [hk, hMn] at h
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] at h
      exact mul_right_cancel₀ (zpow_ne_zero _ hζ0) h
    refine ⟨hk, ?_⟩
    rw [hs0, ← residue_eval_eq hC (hc1 n), ← hfj]
    exact (residue_eq_of_absVal_sub_lt_one ((hcf n).trans_le hδ1)).symm
  have hres0 : ∀ t ∈ T, residue (s t) ≠ 0 →
      ∃ j : ℕ, t = (n₀ + e * j, 0) ∧ n₀ + e * j ∈ dominantIndices φ u := by
    rintro ⟨n, α⟩ ht hne
    have h1 : absVal (s (n, α)) = 1 := le_antisymm (hs1 _ ht).1
      (not_lt.1 fun h => hne (residue_eq_zero_of_absVal_lt_one h))
    obtain ⟨hα, hn⟩ := (hs1 _ ht).2 h1
    have hle : n₀ ≤ n := hn₀ ▸ leastDominant_le hn
    have hdvd := dvd_sub_of_mem_dominantIndices hC hu hker hφ hn h0
    rw [← Nat.cast_sub hle] at hdvd
    obtain ⟨j, hj⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hn' : n = n₀ + e * j := by rw [← hj, Nat.add_sub_cancel' hle]
    refine ⟨j, ?_, hn' ▸ hn⟩
    rw [hn', show α = 0 from hα]
  -- the polynomial `ψ' = ∑_t s_t Z^{k_t + L}`
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = T.sup fun t => (-kk t).toNat := ⟨_, rfl⟩
  have hLk : ∀ t ∈ T, 0 ≤ kk t + L := fun t ht => by
    rw [hL]
    exact le_add_sup_toNat T kk ht
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Polynomial l',
      ψ' = ∑ t ∈ T, monomial (kk t + L).toNat ⟨s t, hsl t⟩ := ⟨_, rfl⟩
  have hψ'map : ψ'.map (algebraMap _ (HahnSeries ℝ κ)) =
      ∑ t ∈ T, monomial (kk t + L).toNat (s t) := by
    rw [hψ', Polynomial.map_sum]
    exact Finset.sum_congr rfl fun t _ => map_monomial _
  have hcoeffΩ : ∀ J, (ψ'.coeff J : HahnSeries ℝ κ) =
      ∑ t ∈ T with (kk t + L).toNat = J, s t := by
    intro J
    have h := coeff_sum_monomial_toNat T s kk L J
    rw [← hψ'map, coeff_map] at h
    exact h
  have hcoef1 : ∀ J, absVal (ψ'.coeff J : HahnSeries ℝ κ) ≤ 1 := fun J => by
    rw [hcoeffΩ]
    exact absVal.map_sum_le fun t ht => (hs1 t (Finset.mem_filter.1 ht).1).1
  have hres : ∀ J, residue (ψ'.coeff J : HahnSeries ℝ κ) =
      (X ^ L * residualPoly C φ u g e).coeff J := by
    intro J
    rw [hcoeffΩ, residue_sum, coeff_X_pow_mul']
    by_cases hJ : L ≤ J ∧ n₀ + e * (J - L) ∈ dominantIndices φ u
    · obtain ⟨hk, hr⟩ := hsdom _ hJ.2 (J - L) rfl
      have hmem : (n₀ + e * (J - L), (0 : Fin C.r →₀ ℕ)) ∈
          T.filter fun t => (kk t + L).toNat = J := by
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [hT, hA]
          exact Finset.mem_product.2 ⟨(Finset.mem_filter.1 hJ.2).1, Finset.mem_insert_self _ _⟩
        · rw [hk]
          omega
      rw [Finset.sum_eq_single_of_mem _ hmem, ite_eq_left hJ.1, coeff_residualPoly he, hr]
      intro t ht hne
      by_contra h
      obtain ⟨j, rfl, hjd⟩ := hres0 t (Finset.mem_filter.1 ht).1 h
      have h2 := (Finset.mem_filter.1 ht).2
      rw [(hsdom _ hjd j rfl).1] at h2
      have hj : j = J - L := by omega
      exact hne (by rw [hj])
    · have hzero : ∑ t ∈ T with (kk t + L).toNat = J, residue (s t) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          by_contra h
          obtain ⟨j, rfl, hjd⟩ := hres0 t (Finset.mem_filter.1 ht).1 h
          have h2 := (Finset.mem_filter.1 ht).2
          rw [(hsdom _ hjd j rfl).1] at h2
          have hj : j = J - L := by omega
          exact hJ ⟨by omega, hj ▸ hjd⟩
      rw [hzero]
      split_ifs with hLJ
      · rw [coeff_residualPoly he, residualCoeff, ← hn₀, ite_eq_right fun h => hJ ⟨hLJ, h⟩]
        simp [residue]
      · rfl
  have hrp0 : residualPoly C φ u g e ≠ 0 := fun h => by
    have h1 := residualPoly_coeff_zero (C := C) (u := u) (g := g) (e := e) hφ0
    rw [h, coeff_zero] at h1
    exact zero_ne_one h1
  have hψ'0 : ψ' ≠ 0 := fun h => by
    have h1 := hres L
    rw [h, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      residualPoly_coeff_zero hφ0] at h1
    simp [residue] at h1
  -- the identity `φ(u) ζ^L = φ_{n_0} u^{n_0} (ψ'(ζ) + ζ^L E_0)`
  have hsum : ∑ t ∈ T, s t * ζ ^ kk t =
      ∑ n ∈ φ.support, MvPolynomial.eval C.z (c n) * M n := by
    rw [hT, Finset.sum_product]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hsub : (c n).support ⊆ A := fun α hα => by
      rw [hA]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨n, hn, hα⟩)
    rw [MvPolynomial.eval_eq', Finset.sum_mul, Finset.sum_subset hsub fun α _ hα => by
      rw [MvPolynomial.notMem_support_iff.1 hα, zero_mul, zero_mul]]
    exact Finset.sum_congr rfl fun α _ => by rw [hsζ, mul_assoc]
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : HahnSeries ℝ κ,
      E₀ = ∑ n ∈ φ.support, (f n - MvPolynomial.eval C.z (c n)) * M n := ⟨_, rfl⟩
  have hE₀δ : absVal E₀ < δ := by
    rw [hE₀]
    exact absVal.map_sum_lt hδ0.ne' fun n hn => by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hM1 n hn)).trans_lt (hcf n)
  obtain ⟨Z, hZ⟩ : ∃ Z : HahnSeries ℝ κ,
      Z = (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval ζ := ⟨_, rfl⟩
  have hidentity : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * ζ ^ L =
      P * (Z + ζ ^ L * E₀) := by
    have hsplit : ∑ n ∈ φ.support, f n * M n =
        ∑ n ∈ φ.support, MvPolynomial.eval C.z (c n) * M n + E₀ := by
      rw [hE₀, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hZ, hψ'map, eval_sum_monomial_toNat T s kk L hLk hζ0, hsum, hφsum,
      Finset.sum_congr rfl hφM, ← Finset.mul_sum, hsplit]
    ring
  have hEL : absVal (ζ ^ L * E₀) < min ε 1 * v₀ := by
    rw [map_mul, map_pow, hζ1, one_pow, one_mul]
    exact hE₀δ.trans_le hδv
  have hV : absVal (Z + ζ ^ L * E₀) = v₀ := by
    have h := congrArg absVal hidentity
    rw [map_mul, map_mul, map_pow, hζ1, one_pow, mul_one] at h
    rw [hv₀, h, mul_div_cancel_left₀ _ hP0'.ne']
  have hEv : absVal (ζ ^ L * E₀) < v₀ :=
    hEL.trans_le (mul_le_of_le_one_left zero_le (min_le_right _ _))
  have hZabs : absVal Z = v₀ := by
    have h : Z = (Z + ζ ^ L * E₀) - ζ ^ L * E₀ := by ring
    rw [h, Valuation.map_sub_eq_of_lt_left _ (by rw [hV]; exact hEv), hV]
  have hZ0 : Z ≠ 0 := fun h => by
    rw [h, map_zero] at hZabs
    exact hv₀0.ne' hZabs.symm
  -- the count of zeros by reduction
  obtain ⟨fO, hfO⟩ : ∃ fO : Polynomial (absVal (κ := κ)).integer,
      fO.map (absVal (κ := κ)).integer.subtype = ψ'.map (algebraMap _ (HahnSeries ℝ κ)) :=
    ⟨(ψ'.map (algebraMap _ (HahnSeries ℝ κ))).toSubring _ fun a ha => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 ha)
      rw [coeff_map]
      exact (Valuation.mem_integer_iff _ _).2 (hcoef1 n), map_toSubring _ _ _⟩
  have hfOc : ∀ n, ((fO.coeff n : (absVal (κ := κ)).integer) : HahnSeries ℝ κ) =
      (ψ'.coeff n : HahnSeries ℝ κ) := fun n => by
    have h := congrArg (fun P => P.coeff n) hfO
    simp only [coeff_map] at h
    exact h
  have hred : fO.map residueRingHom = X ^ L * residualPoly C φ u g e := by
    ext J
    rw [coeff_map, residueRingHom_apply, hfOc, hres]
  have hprod : X ^ L * residualPoly C φ u g e ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hrp0
  have hζI : ζ ∈ (absVal (κ := κ)).integer := (Valuation.mem_integer_iff _ _).2 hζ1.le
  have key := card_roots_filter_absVal_sub_lt_one fO ⟨ζ, hζI⟩ (hred ▸ hprod)
  have ht0 : residueRingHom (⟨ζ, hζI⟩ : (absVal (κ := κ)).integer) ≠ 0 := by
    rw [residueRingHom_apply]
    exact residue_ne_zero_of_absVal_eq_one hζ1
  have hX : (X ^ L : Polynomial κ).rootMultiplicity (residueRingHom ⟨ζ, hζI⟩) = 0 :=
    rootMultiplicity_eq_zero (by simp [ht0])
  rw [hred, rootMultiplicity_mul hprod, hX, zero_add, residueRingHom_apply, hfO] at key
  refine ⟨ψ', L, hψ'0, hcoef1, hres, ⟨ζ ^ L * E₀ / Z, ?_, ?_⟩, key, f, c, M, hfR, hcQ,
    fun n hn => ⟨hM1 n hn, b n - b n₀, hM n⟩, ?_⟩
  · rw [map_div₀, hZabs]
    exact (div_lt_iff₀ hv₀0).2 (hEL.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le))
  · rw [← hZ, hidentity, hP]
    field_simp
  · rw [hidentity, hP, hZ, hE₀]

/-- The construction of `exists_reducedPoly_of_comp_exact_of_exchange` for the exchanged field
`l' = exchangedFieldOut` of the Bezout pair `A g_m + B e = 1`, with `ζ^t` the power of `ζ` in
`u^a x^β = M ζ^t` (`adjMonomial_eq_exchangedMonomial_mul`). -/
theorem exists_reducedPoly_of_comp_exact (hC : IsMonomialChart l C) (hu : u ≠ 0) (he : 0 < e)
    (hker : ∀ b, absVal (adjMonomial C u b) = 1 ↔ ∃ t : ℤ, b = t • ((e : ℤ), -g))
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (hφ0 : φ ≠ 0)
    (hφ : ∀ n ∈ φ.support, Charts.IsMonomial C (φ.coeff n : HahnSeries ℝ κ))
    (hφu : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u ≠ 0) (hθ₁ : absVal θ₁ ≤ 1)
    (Q : HahnSeries ℝ κ → MvPolynomial (Fin C.r) (HahnSeries ℝ κ) → Prop)
    (hexp : ∀ f ∈ C.ring, ∀ ε : ℝ≥0, 0 < ε →
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        absVal (f - MvPolynomial.eval C.z c) < ε ∧ Q f c)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ψ' : Polynomial (exchangedFieldOut C u g e m θ₁)) (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ j, residue (ψ'.coeff j : HahnSeries ℝ κ) =
        (X ^ L * residualPoly C φ u g e).coeff j) ∧
      (∃ E : HahnSeries ℝ κ, absVal E < ε ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) *
              (1 + E)) ∧
      Multiset.card ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).roots.filter
          fun τ => absVal (τ - adjMonomial C u ((e : ℤ), -g)) < 1) =
        (residualPoly C φ u g e).rootMultiplicity (residue (adjMonomial C u ((e : ℤ), -g))) ∧
      ∃ (f : ℕ → HahnSeries ℝ κ) (c : ℕ → MvPolynomial (Fin C.r) (HahnSeries ℝ κ))
        (M : ℕ → HahnSeries ℝ κ), (∀ n, f n ∈ C.ring) ∧ (∀ n, Q (f n) (c n)) ∧
        (∀ n ∈ φ.support, absVal (M n) ≤ 1 ∧
          ∃ β : Fin C.r → ℤ, M n = adjMonomial C u ((n : ℤ) - leastDominant φ u, β)) ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) +
              adjMonomial C u ((e : ℤ), -g) ^ L *
                ∑ n ∈ φ.support, (f n - MvPolynomial.eval C.z (c n)) * M n) :=
  exists_reducedPoly_of_comp_exact_of_exchange hC hu he hker
    (fun _ => mem_exchangedFieldOut_of_mem_sectionRing) (fun b => exchangedExp g e m b.1 b.2)
    (adjMonomial_mul_zpow_mem_exchangedFieldOut hC.z_ne_zero hu hAB) (exchangedExp_zsmul hAB)
    hφ0 hφ hφu hθ₁ Q hexp hε

/-- The second claim after Statement 16.5.6 for `φ(Y) = ψ(Y + c_0)` at `u = U - c_0`: given a
residue section `θ_1` and `ε > 0`, there are a non-zero `ψ' ∈ l'[Z]` and `L ≥ 0` such that the
coefficients of `ψ'` have absolute value at most `1`, the reduction of `ψ'` is `Z^L ψ̄'`,
`φ(u) ζ^L = φ_{n_0} u^{n_0} ψ'(ζ) (1 + E)` with `|E| < ε`, and the zeros `τ` of `ψ'` with
`|τ - ζ| < 1` number the multiplicity of `ζ̄` as a root of `ψ̄'`. -/
theorem exists_reducedPoly_of_comp (hC : IsMonomialChart l C) (hu : u ≠ 0) (he : 0 < e)
    (hker : ∀ b, absVal (adjMonomial C u b) = 1 ↔ ∃ t : ℤ, b = t • ((e : ℤ), -g))
    (hAB : Int.gcdA (g m) e * g m + Int.gcdB (g m) e * e = 1) (hφ0 : φ ≠ 0)
    (hφ : ∀ n ∈ φ.support, Charts.IsMonomial C (φ.coeff n : HahnSeries ℝ κ))
    (hφu : (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u ≠ 0) (hθ₁ : absVal θ₁ ≤ 1)
    (hexp : ∀ f ∈ C.ring, ∀ ε : ℝ≥0, 0 < ε →
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        absVal (f - MvPolynomial.eval C.z c) < ε)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ψ' : Polynomial (exchangedFieldOut C u g e m θ₁)) (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ j, residue (ψ'.coeff j : HahnSeries ℝ κ) =
        (X ^ L * residualPoly C φ u g e).coeff j) ∧
      (∃ E : HahnSeries ℝ κ, absVal E < ε ∧
        (φ.map (algebraMap l (HahnSeries ℝ κ))).eval u * adjMonomial C u ((e : ℤ), -g) ^ L =
          (φ.coeff (leastDominant φ u) : HahnSeries ℝ κ) * u ^ leastDominant φ u *
            (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval (adjMonomial C u ((e : ℤ), -g)) *
              (1 + E)) ∧
      Multiset.card ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).roots.filter
          fun τ => absVal (τ - adjMonomial C u ((e : ℤ), -g)) < 1) =
        (residualPoly C φ u g e).rootMultiplicity (residue (adjMonomial C u ((e : ℤ), -g))) := by
  obtain ⟨ψ', L, h0, h1, h2, h3, h4, -⟩ := exists_reducedPoly_of_comp_exact hC hu he hker hAB hφ0
    hφ hφu hθ₁ (fun _ _ => True)
    (fun f hf ε hε => (hexp f hf ε hε).imp fun _ hc => ⟨hc.1, hc.2, trivial⟩) hε
  exact ⟨ψ', L, h0, h1, h2, h3, h4⟩

end Reduced

section Claim

variable [IsAlgClosed (HahnSeries ℝ κ)] {p i : ℕ} [hp : Fact p.Prime] [CharP k p]
  {l : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {U θ₁ : HahnSeries ℝ κ}
  {g : Fin C.r → ℤ} {m : Fin C.r}

/-- **The second claim after Statement 16.5.6** (the reduced polynomial). Let `C` be a monomial
chart of `l`, `U` transcendental over `l`, `c_0 ∈ l` with `|U - c_0|` outside the value set of
`l`, `u = U - c_0`, and let the kernel of `b ↦ |u^{b_0} x^{b'}|` be `ℤ(p^i, -g)` with `i ≥ 1` and
`A g_m + B p^i = 1`. Let `ψ ≠ 0` over `l` with monomial coefficients of `ψ(Y + c_0)`, and let
`θ_1` be a residue section with `|θ_1| ≤ 1`. For every `ε > 0` there are a non-zero `ψ'` over
`l' = exchangedFieldOut` and `L ≥ 0` such that `ψ'` has coefficients of absolute value at most
`1` and reduction `Z^L ψ̄'`, `ψ(U) ζ^L = φ_{n_0} u^{n_0} ψ'(ζ) (1 + E)` with `|E| < ε`,
`p^i` times the number of zeros of `ψ'` near `ζ` is `pot(l, U, ψ)`, and
`p pot(l', ζ, ψ') ≤ pot(l, U, ψ)`. -/
theorem exists_reducedPoly (hC : IsMonomialChart l C) (hU : Transcendental l U) {c₀ : l}
    (hv : absVal (U - (c₀ : HahnSeries ℝ κ)) ∉ valueSet l) (hi : 1 ≤ i)
    (hker : ∀ b, absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    (hAB : Int.gcdA (g m) (p ^ i : ℕ) * g m + Int.gcdB (g m) (p ^ i : ℕ) * (p ^ i : ℕ) = 1)
    {ψ : Polynomial l} (hψ : ψ ≠ 0)
    (hφ : ∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support,
      Charts.IsMonomial C ((ψ.comp (X + Polynomial.C c₀)).coeff n : HahnSeries ℝ κ))
    (hθ₁ : absVal θ₁ ≤ 1)
    (hexp : ∀ f ∈ C.ring, ∀ ε : ℝ≥0, 0 < ε →
      ∃ c : MvPolynomial (Fin C.r) (HahnSeries ℝ κ), (∀ α, c.coeff α ∈ sectionRing C θ₁) ∧
        absVal (f - MvPolynomial.eval C.z c) < ε)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (ψ' : Polynomial (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁))
      (L : ℕ), ψ' ≠ 0 ∧
      (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
      (∀ j, residue (ψ'.coeff j : HahnSeries ℝ κ) = (X ^ L * residualPoly C
        (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i)).coeff j) ∧
      (∃ E : HahnSeries ℝ κ, absVal E < ε ∧
        (ψ.map (algebraMap l (HahnSeries ℝ κ))).eval U *
            adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g) ^ L =
          ((ψ.comp (X + Polynomial.C c₀)).coeff
              (leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ))) :
              HahnSeries ℝ κ) * (U - (c₀ : HahnSeries ℝ κ)) ^
              leastDominant (ψ.comp (X + Polynomial.C c₀)) (U - (c₀ : HahnSeries ℝ κ)) *
            (ψ'.map (algebraMap _ (HahnSeries ℝ κ))).eval
              (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) * (1 + E)) ∧
      p ^ i * Multiset.card ((ψ'.map (algebraMap _ (HahnSeries ℝ κ))).roots.filter
          fun τ => absVal (τ - adjMonomial C (U - (c₀ : HahnSeries ℝ κ))
            (((p ^ i : ℕ) : ℤ), -g)) < 1) = pot l U ψ ∧
      p * pot (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁)
          (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ψ' ≤
        pot l U ψ := by
  have hUl : U ∉ l := fun h => hU (isAlgebraic_algebraMap (⟨U, h⟩ : l))
  have hu : U - (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h => hUl (by rw [sub_eq_zero.1 h]; exact c₀.2)
  have hφ0 : ψ.comp (X + Polynomial.C c₀) ≠ 0 := fun h => hψ (comp_X_add_C_eq_zero_iff.1 h)
  have hcomp : ((ψ.comp (X + Polynomial.C c₀)).map (algebraMap l (HahnSeries ℝ κ))).eval
      (U - (c₀ : HahnSeries ℝ κ)) = (ψ.map (algebraMap l (HahnSeries ℝ κ))).eval U := by
    rw [Polynomial.map_comp, eval_comp]
    simp
  have hψU : (ψ.map (algebraMap l (HahnSeries ℝ κ))).eval U ≠ 0 := fun h =>
    hU ⟨ψ, hψ, by rwa [← eval_map_algebraMap]⟩
  have hζ1 : absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) = 1 :=
    (hker _).2 ⟨1, (one_smul _ _).symm⟩
  obtain ⟨ψ', L, h0, h1, h2, ⟨E, hE, hid⟩, hcard⟩ := exists_reducedPoly_of_comp hC hu
    (pow_pos hp.out.pos i) hker hAB hφ0 hφ (hcomp ▸ hψU) hθ₁ hexp hε
  have hpot := pot_eq_mul_rootMultiplicity hC hUl hv hker hψ hφ
  rw [← hcard] at hpot
  refine ⟨ψ', L, h0, h1, h2, ⟨E, hE, hcomp ▸ hid⟩, hpot.symm, ?_⟩
  rw [hpot]
  exact Nat.mul_le_mul (Nat.le_self_pow (by omega) p) (pot_le_card_roots_filter hζ1 ψ')

/-- The second and third claims after Statement 16.5.6 together, for one residue section
`θ_1` of the étale generator of `C`. The field `l' = exchangedFieldOut` has the invariants of
`l`, `ζ = u^{p^i} x^{-g}` is transcendental over `l'`, `l(U)^h = l'(ζ)^h`, and every `ψ ≠ 0`
over `l` with monomial coefficients of `ψ(Y + c_0)` has a reduced polynomial `ψ'` over `l'`
as in `exists_reducedPoly`; in particular `p pot(l', ζ, ψ') ≤ pot(l, U, ψ)`. -/
theorem exists_reducedPoly_exchangedFieldOut (hC : IsMonomialChart l C) (hU : IsState l U)
    {c₀ : l} (hv : absVal (U - (c₀ : HahnSeries ℝ κ)) ∉ valueSet l) (hi : 1 ≤ i)
    (hker : ∀ b, absVal (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g))
    (hAB : Int.gcdA (g m) (p ^ i : ℕ) * g m + Int.gcdB (g m) (p ^ i : ℕ) * (p ^ i : ℕ) = 1) :
    ∃ θ₁ : HahnSeries ℝ κ,
      IsFunctionFieldIn (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁) ∧
      Algebra.trdeg k (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁) =
        Algebra.trdeg k l ∧
      ratRank (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁) = ratRank l ∧
      Charts.residueTrdeg (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁) =
        Charts.residueTrdeg l ∧
      Transcendental (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁)
        (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ∧
      henselizationIn (adjoinOne l U) =
        henselizationIn (adjoinOne (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁)
          (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g))) ∧
      ∀ ψ : Polynomial l, ψ ≠ 0 → (∀ n ∈ (ψ.comp (X + Polynomial.C c₀)).support,
        Charts.IsMonomial C ((ψ.comp (X + Polynomial.C c₀)).coeff n : HahnSeries ℝ κ)) →
        ∃ ψ' : Polynomial (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁),
          ψ' ≠ 0 ∧ (∀ j, absVal (ψ'.coeff j : HahnSeries ℝ κ) ≤ 1) ∧
          p * pot (exchangedFieldOut C (U - (c₀ : HahnSeries ℝ κ)) g (p ^ i) m θ₁)
              (adjMonomial C (U - (c₀ : HahnSeries ℝ κ)) (((p ^ i : ℕ) : ℤ), -g)) ψ' ≤
            pot l U ψ := by
  have hR := hC.toIsRegularLocalChart
  obtain ⟨θ, hθR, G, G₀, θ₁, hGS, hGm, hGθ, hG', hring, hG₀S, hG₀m, hdiff, hG₀θ₁, hG₀', hθθ₁,
    hexp⟩ := exists_residueSection hR
  have hUl : U ∉ l := fun h => hU.transcendental (isAlgebraic_algebraMap (⟨U, h⟩ : l))
  have hu : U - (c₀ : HahnSeries ℝ κ) ≠ 0 := fun h => hUl (by rw [sub_eq_zero.1 h]; exact c₀.2)
  have hker' : ∀ b, adjOrder C (U - (c₀ : HahnSeries ℝ κ)) b = 0 →
      ∃ t : ℤ, b = t • (((p ^ i : ℕ) : ℤ), -g) := fun b hb =>
    (hker b).1 ((absVal_adjMonomial_eq_one_iff hu hC.z_ne_zero b).2 hb)
  have hθ : absVal θ ≤ 1 := absVal_le_one_of_mem_localRing hC.model.2.2.2 hθR
  have hθ₁ : absVal θ₁ ≤ 1 := by
    have h := Valuation.map_sub absVal θ (θ - θ₁)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le hθ hθθ₁.le)
  refine ⟨θ₁, isFunctionFieldIn_exchangedFieldOut hC hU.isFunctionFieldIn hu hAB hker',
    trdeg_exchangedFieldOut hR hU.transcendental c₀.2 hAB hG₀S hG₀m hG₀θ₁,
    ratRank_exchangedFieldOut hC hU c₀.2 hAB hker' hθR hGS hGm hGθ hG' hring hG₀S hG₀m hdiff
      hG₀θ₁ hG₀' hθθ₁,
    residueTrdeg_exchangedFieldOut hC hU c₀.2 hAB hθR hGS hGm hGθ hG' hring hG₀S hG₀m hdiff
      hG₀θ₁ hG₀' hθθ₁,
    transcendental_exchangedFieldOut hR hU.transcendental c₀.2 hAB hG₀S hG₀m hG₀θ₁,
    henselizationIn_adjoinOne_exchangedFieldOut hR c₀.2 hu hAB hθR hGS hGm hGθ hG' hring hG₀S
      hG₀m hdiff hG₀θ₁ hG₀' hθθ₁, fun ψ hψ hφ => ?_⟩
  obtain ⟨ψ', L, h0, h1, -, -, -, hpot⟩ := exists_reducedPoly hC hU.transcendental hv hi hker hAB
    hψ hφ hθ₁ hexp one_pos
  exact ⟨ψ', h0, h1, hpot⟩

end Claim

end Singularity.Monomialization
