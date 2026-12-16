/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Fibre

/-!
# Lower bounds for `p`-th power combinations from the tensor norm

This file is step ZC-1 of item F33 of the plan for the proof of Statement F (issue #1434), the
first part of the consumer of the tensor norm on the end level of Route E. Let `(P, w)` be a
valued field. The results do not depend on the route; the second part applies them to the model
field of a level.

## Main results

* `Singularity.Arc.valuation_mul_le_of_hasTensorNorm`: if `A ⊆ B` and `N` satisfy the tensor norm
  condition and `x_s ∈ B` is orthogonal over `A`, that is `|b_s x_s| ≤ |∑_s' b_s' x_s'|` for all
  `b_s ∈ A`, then `|x_s y_s| ≤ |∑_s' x_s' y_s'|` for all `y_s ∈ N`.
* `Singularity.Arc.valuation_mul_le_of_hasTensorNorm_of_fintype`: the same over any finite index
  type.
* `Singularity.Arc.valuation_pow_le_sum_pow_mul_prod_div`: the quotient monomials. If the
  monomials `τ^I` with exponents below `p` are orthogonal over `B^p`, the tensor norm condition
  holds for `B^p ⊆ B` and `N^p`, `θ_m` has a `p`-th root in `N` and `|θ_m| = |τ_m|`, then
  `|a_J|^p ≤ |∑_I a_I^p (τ/θ)^I|` for all `a_I ∈ N`.
* `Singularity.Arc.valuation_pow_le_sum_pow_mul_prod_sub_one`: the binomial change. If
  `|b_J|^p ≤ |∑_I b_I^p u^I|` for all `b_I` in a subfield `L`, then
  `|a_J|^p ≤ |∑_I a_I^p (u - 1)^I|` for all `a_I ∈ L`. It uses the expansions
  `Singularity.Arc.sub_one_pow_eq_sum_fin` and `Singularity.Arc.prod_sub_one_pow_eq_sum`.
* `Singularity.Arc.valuation_pow_le_sum_pow_mul_prod_div_sub_one`: the two together, the bound
  `|a_J|^p ≤ |∑_I a_I^p (τ/θ - 1)^I|` for all `a_I ∈ N`.

## The proof

For the tensor norm, let `c > 1` and rewrite `y_s = e_s + ∑_s' a_ss' y'_s'` as the condition
allows. Then `|x_s e_s| ≤ c |S|`, where `S = ∑_s x_s y_s`, and by orthogonality
`|a_ss' x_s y'_s'| ≤ |∑_t a_ts' x_t| |y'_s'| ≤ c |S|`. Hence `|x_s y_s| ≤ c |S|` for every `c > 1`.

For the quotient monomials, put `x_I = τ^I ∈ B` and `y_I = (a_I / ρ^I)^p ∈ N^p` with `ρ_m^p = θ_m`.
Then `x_I y_I = a_I^p (τ/θ)^I` and `|x_I y_I| = |a_I|^p`.

For the binomial change, `(u - 1)^I = ∑_K e_IK u^K` with integer coefficients `e_IK`, which vanish
unless `K ≤ I` and with `e_II = 1`. So `∑_I a_I^p (u - 1)^I = ∑_K b_K^p u^K` with
`b_K = ∑_I e_IK a_I ∈ L`. Let `m` be the largest `|a_I|`, and take `J` of largest degree among the
`I` with `|a_I| = m`. Every other `I ≥ J` has larger degree, so `|a_I| < m`, and `|b_J| = m`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

noncomputable section

namespace Singularity

namespace Arc

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

section TensorNorm

/-- **Tensor norm and orthogonality.** If `A`, `B` and `N` satisfy the tensor norm condition and
`x_s ∈ B` is orthogonal over `A`, then `|x_s y_s| ≤ |∑_s' x_s' y_s'|` for all `y_s ∈ N`. -/
theorem valuation_mul_le_of_hasTensorNorm {A B N : Subfield P} (htens : HasTensorNorm w A B N)
    {r : ℕ} (x : Fin r → P) (hx : ∀ s, x s ∈ B)
    (horth : ∀ b : Fin r → P, (∀ s, b s ∈ A) → ∀ s, w (b s * x s) ≤ w (∑ s', b s' * x s'))
    (y : Fin r → P) (hy : ∀ s, y s ∈ N) (s : Fin r) :
    w (x s * y s) ≤ w (∑ s', x s' * y s') := by
  refine NNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hc : 1 < a⁻¹ := (one_lt_inv₀ (pos_iff_ne_zero.2 ha0)).2 ha
  obtain ⟨r', y', b, -, hb, herr, hnew⟩ := htens r x y hx hy a⁻¹ hc
  have hsplit : x s * y s = x s * (y s - ∑ s', b s s' * y' s') +
      ∑ s', (b s s' * x s) * y' s' := by
    rw [show ∑ s', (b s s' * x s) * y' s' = x s * ∑ s', b s s' * y' s' by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring, ← mul_add, sub_add_cancel]
  have hle : w (x s * y s) ≤ a⁻¹ * w (∑ s', x s' * y s') := by
    rw [hsplit]
    refine Valuation.map_add_le _ ?_ (Valuation.map_sum_le _ fun s' _ => ?_)
    · rw [map_mul, mul_comm]
      exact herr s
    · rw [map_mul]
      refine le_trans ?_ (hnew s')
      gcongr
      exact horth (fun t => b t s') (fun t => hb t s') s
  calc a * w (x s * y s) ≤ a * (a⁻¹ * w (∑ s', x s' * y s')) := by gcongr
    _ = w (∑ s', x s' * y s') := by rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]

/-- **Tensor norm and orthogonality over a finite index type.** If `A`, `B` and `N` satisfy the
tensor norm condition and `x_s ∈ B` is orthogonal over `A`, then `|x_s y_s| ≤ |∑_s' x_s' y_s'|`
for all `y_s ∈ N`. -/
theorem valuation_mul_le_of_hasTensorNorm_of_fintype {A B N : Subfield P}
    (htens : HasTensorNorm w A B N) {ι : Type*} [Fintype ι] (x : ι → P) (hx : ∀ s, x s ∈ B)
    (horth : ∀ b : ι → P, (∀ s, b s ∈ A) → ∀ s, w (b s * x s) ≤ w (∑ s', b s' * x s'))
    (y : ι → P) (hy : ∀ s, y s ∈ N) (s : ι) :
    w (x s * y s) ≤ w (∑ s', x s' * y s') := by
  let e := Fintype.equivFin ι
  have h := valuation_mul_le_of_hasTensorNorm w htens (x ∘ e.symm) (fun _ => hx _)
    (fun b hb t => by
      have h1 := horth (b ∘ e) (fun _ => hb _) (e.symm t)
      rw [← e.symm.sum_comp] at h1
      simpa using h1) (y ∘ e.symm) (fun _ => hy _) (e s)
  rw [← e.symm.sum_comp]
  simpa using h

end TensorNorm

section Monomials

variable {p : ℕ} [ExpChar P p] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The quotient monomials.** Let the monomials `τ^I` with exponents below `p` be orthogonal
over `B^p`, let `B^p ⊆ B` and `N^p` satisfy the tensor norm condition, and let `θ_m` have a `p`-th
root in `N` with `|θ_m| = |τ_m|`. Then `|a_J|^p ≤ |∑_I a_I^p (τ/θ)^I|` for all `a_I ∈ N`. -/
theorem valuation_pow_le_sum_pow_mul_prod_div {B N : Subfield P}
    (htens : HasTensorNorm w (iterateFrobeniusImage p 1 B) B (iterateFrobeniusImage p 1 N))
    (τ : σ → P) (hτB : ∀ m, τ m ∈ B) (hτ0 : ∀ m, τ m ≠ 0)
    (horth : ∀ c : (σ → Fin p) → P, (∀ I, c I ∈ B) → ∀ J,
      w (c J ^ p * ∏ m, τ m ^ (J m : ℕ)) ≤ w (∑ I, c I ^ p * ∏ m, τ m ^ (I m : ℕ)))
    (θ : σ → P) (hθ : ∀ m, ∃ ρ ∈ N, ρ ^ p = θ m) (hθτ : ∀ m, w (θ m) = w (τ m))
    (a : (σ → Fin p) → P) (ha : ∀ I, a I ∈ N) (J : σ → Fin p) :
    w (a J) ^ p ≤ w (∑ I, a I ^ p * ∏ m, (τ m / θ m) ^ (I m : ℕ)) := by
  choose ρ hρN hρ using hθ
  have hfrob : ∀ z : P, iterateFrobenius P p 1 z = z ^ p := fun z => by
    rw [iterateFrobenius_def, pow_one]
  have hρθ : ∀ I : σ → Fin p, (∏ m, ρ m ^ (I m : ℕ)) ^ p = ∏ m, θ m ^ (I m : ℕ) := fun I => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun m _ => by rw [← hρ, ← pow_mul, ← pow_mul, mul_comm]
  have hxy : ∀ I : σ → Fin p, (∏ m, τ m ^ (I m : ℕ)) * (a I / ∏ m, ρ m ^ (I m : ℕ)) ^ p =
      a I ^ p * ∏ m, (τ m / θ m) ^ (I m : ℕ) := fun I => by
    rw [div_pow, hρθ, Finset.prod_congr rfl fun m _ => div_pow (τ m) (θ m) (I m : ℕ),
      Finset.prod_div_distrib]
    ring
  have horth' : ∀ b : (σ → Fin p) → P, (∀ I, b I ∈ iterateFrobeniusImage p 1 B) → ∀ I,
      w (b I * ∏ m, τ m ^ (I m : ℕ)) ≤ w (∑ I', b I' * ∏ m, τ m ^ (I' m : ℕ)) := by
    intro b hb I
    choose c hcB hc using fun I => Subfield.mem_map.1 (hb I)
    have hb' : ∀ I, b I = c I ^ p := fun I => by rw [← hc I, hfrob]
    simp only [hb']
    exact horth c hcB I
  have h := valuation_mul_le_of_hasTensorNorm_of_fintype w htens
    (fun I => ∏ m, τ m ^ (I m : ℕ)) (fun I => prod_mem fun m _ => pow_mem (hτB m) _) horth'
    (fun I => (a I / ∏ m, ρ m ^ (I m : ℕ)) ^ p)
    (fun I => Subfield.mem_map.2 ⟨_, div_mem (ha I) (prod_mem fun m _ => pow_mem (hρN m) _),
      hfrob _⟩) J
  simp only [hxy] at h
  refine le_trans (le_of_eq ?_) h
  have hone : ∀ m, w (τ m / θ m) = 1 := fun m => by
    rw [map_div₀, hθτ, div_self ((Valuation.ne_zero_iff w).2 (hτ0 m))]
  simp [map_prod, hone]

/-- The expansion of `(x - 1)^i` for `i < p` as a sum over the exponents below `p`, with the
coefficients `(-1)^(k + i) binom(i, k)`, which vanish for `k > i`. -/
theorem sub_one_pow_eq_sum_fin {R : Type*} [CommRing R] (x : R) {q i : ℕ} (hi : i < q) :
    (x - 1) ^ i = ∑ k : Fin q, (-1) ^ ((k : ℕ) + i) * (i.choose k : R) * x ^ (k : ℕ) := by
  rw [sub_pow]
  calc ∑ m ∈ Finset.range (i + 1), (-1) ^ (m + i) * x ^ m * 1 ^ (i - m) * (i.choose m : R)
      = ∑ m ∈ Finset.range (i + 1), (-1) ^ (m + i) * (i.choose m : R) * x ^ m :=
        Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ m ∈ Finset.range q, (-1) ^ (m + i) * (i.choose m : R) * x ^ m :=
        Finset.sum_subset (fun m hm => by simp only [Finset.mem_range] at hm ⊢; omega)
          fun m _ hm => by
            rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at hm; omega),
              Nat.cast_zero, mul_zero, zero_mul]
    _ = _ := (Fin.sum_univ_eq_sum_range
          (fun m => (-1) ^ (m + i) * (i.choose m : R) * x ^ m) q).symm

/-- The expansion of the monomial `(u - 1)^I` with exponents below `q` in the monomials `u^K`,
with the coefficients `∏_m (-1)^(K_m + I_m) binom(I_m, K_m)`. -/
theorem prod_sub_one_pow_eq_sum {R : Type*} [CommRing R] {q : ℕ} (u : σ → R)
    (I : σ → Fin q) :
    ∏ m, (u m - 1) ^ (I m : ℕ) = ∑ K : σ → Fin q,
      (∏ m, (-1) ^ ((K m : ℕ) + I m) * ((I m : ℕ).choose (K m) : R)) *
        ∏ m, u m ^ (K m : ℕ) := by
  rw [Finset.prod_congr rfl fun m _ => sub_one_pow_eq_sum_fin (u m) (I m).2, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun K _ => Finset.prod_mul_distrib

/-- **The binomial change.** If `|b_J|^p ≤ |∑_I b_I^p u^I|` for all `b_I` in a subfield `L`, then
`|a_J|^p ≤ |∑_I a_I^p (u - 1)^I|` for all `a_I ∈ L`. -/
theorem valuation_pow_le_sum_pow_mul_prod_sub_one (L : Subfield P) (u : σ → P)
    (h : ∀ b : (σ → Fin p) → P, (∀ I, b I ∈ L) → ∀ J,
      w (b J) ^ p ≤ w (∑ I, b I ^ p * ∏ m, u m ^ (I m : ℕ)))
    (a : (σ → Fin p) → P) (ha : ∀ I, a I ∈ L) (J : σ → Fin p) :
    w (a J) ^ p ≤ w (∑ I, a I ^ p * ∏ m, (u m - 1) ^ (I m : ℕ)) := by
  obtain ⟨E, hE⟩ : ∃ E : (σ → Fin p) → (σ → Fin p) → P, ∀ I K,
      E I K = ∏ m, (-1) ^ ((K m : ℕ) + I m) * ((I m : ℕ).choose (K m) : P) :=
    ⟨_, fun _ _ => rfl⟩
  have hfix : ∀ x : P, frobenius P p x = x → x ^ p = x := fun x hx => by
    rwa [frobenius_def] at hx
  have hEp : ∀ I K, E I K ^ p = E I K := fun I K =>
    hfix _ (by rw [hE, map_prod]; exact Finset.prod_congr rfl fun m _ => by simp)
  have hEJ : ∀ K, E K K = 1 := fun K => by
    rw [hE]
    exact Finset.prod_eq_one fun m _ => by simp [← two_mul, pow_mul]
  have hE0 : ∀ I K, ¬ (∀ m, K m ≤ I m) → E I K = 0 := fun I K hIK => by
    obtain ⟨m, hm⟩ := not_forall.1 hIK
    rw [hE]
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.1 (not_le.1 hm)), Nat.cast_zero, mul_zero]
  have hnat : ∀ n : ℕ, w (n : P) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact Valuation.map_add_le _ ih (by rw [map_one])
  have hEle : ∀ I K, w (E I K) ≤ 1 := fun I K => by
    rw [hE, map_prod]
    refine Finset.prod_le_one fun m _ => ?_
    rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact hnat _
  have hEL : ∀ I K, E I K ∈ L := fun I K => by
    rw [hE]
    exact prod_mem fun m _ => mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _)
  have hexp : ∀ I, ∏ m, (u m - 1) ^ (I m : ℕ) = ∑ K, E I K * ∏ m, u m ^ (K m : ℕ) := fun I => by
    rw [prod_sub_one_pow_eq_sum]
    simp only [hE]
  have hsum : ∑ I, a I ^ p * ∏ m, (u m - 1) ^ (I m : ℕ) =
      ∑ K, (∑ I, E I K * a I) ^ p * ∏ m, u m ^ (K m : ℕ) := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_pow, hEp]
    ring
  have hb := h (fun K => ∑ I, E I K * a I) fun K => sum_mem fun I _ => mul_mem (hEL I K) (ha I)
  rw [hsum]
  obtain ⟨J₀, -, hJ₀⟩ := Finset.exists_max_image Finset.univ (fun I => w (a I))
    ⟨fun _ => ⟨0, expChar_pos P p⟩, Finset.mem_univ _⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w (a J₀)) with hM | hM
  · have hJ : w (a J) = 0 := le_antisymm ((hJ₀ J (Finset.mem_univ _)).trans hM.symm.le) zero_le
    rw [hJ, zero_pow (expChar_ne_zero P p)]
    exact zero_le
  obtain ⟨J₁, hJ₁mem, hJ₁⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I => w (a I) = w (a J₀)) (fun I => ∑ m, (I m : ℕ))
    ⟨J₀, by simp⟩
  rw [Finset.mem_filter] at hJ₁mem
  have hlt : ∀ I, I ≠ J₁ → (∀ m, J₁ m ≤ I m) → w (a I) < w (a J₀) := fun I hI hle => by
    refine lt_of_le_of_ne (hJ₀ I (Finset.mem_univ _)) fun hIM => ?_
    have h1 := hJ₁ I (by simp [hIM])
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hI
    have h2 : ∑ m, (J₁ m : ℕ) < ∑ m, (I m : ℕ) :=
      Finset.sum_lt_sum (fun m _ => Fin.le_iff_val_le_val.1 (hle m))
        ⟨m, Finset.mem_univ _, lt_of_le_of_ne (Fin.le_iff_val_le_val.1 (hle m))
          (Fin.val_injective.ne (Ne.symm hm))⟩
    exact absurd h1 (not_le.2 h2)
  have hbJ : w (∑ I, E I J₁ * a I) = w (a J₀) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ J₁), hEJ, one_mul, ← hJ₁mem.2]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [add_sub_cancel_left, hJ₁mem.2]
    refine Valuation.map_sum_lt' _ hM fun I hI => ?_
    have hIJ : I ≠ J₁ := Finset.ne_of_mem_erase hI
    by_cases hle : ∀ m, J₁ m ≤ I m
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hEle I J₁)).trans_lt (hlt I hIJ hle)
    · rw [hE0 I J₁ hle, zero_mul, map_zero]
      exact hM
  calc w (a J) ^ p ≤ w (a J₀) ^ p := by
        gcongr
        exact hJ₀ J (Finset.mem_univ _)
    _ = w (∑ I, E I J₁ * a I) ^ p := by rw [hbJ]
    _ ≤ _ := hb J₁

/-- **The normalised monomials.** Under the hypotheses of the quotient monomials,
`|a_J|^p ≤ |∑_I a_I^p (τ/θ - 1)^I|` for all `a_I ∈ N`. -/
theorem valuation_pow_le_sum_pow_mul_prod_div_sub_one {B N : Subfield P}
    (htens : HasTensorNorm w (iterateFrobeniusImage p 1 B) B (iterateFrobeniusImage p 1 N))
    (τ : σ → P) (hτB : ∀ m, τ m ∈ B) (hτ0 : ∀ m, τ m ≠ 0)
    (horth : ∀ c : (σ → Fin p) → P, (∀ I, c I ∈ B) → ∀ J,
      w (c J ^ p * ∏ m, τ m ^ (J m : ℕ)) ≤ w (∑ I, c I ^ p * ∏ m, τ m ^ (I m : ℕ)))
    (θ : σ → P) (hθ : ∀ m, ∃ ρ ∈ N, ρ ^ p = θ m) (hθτ : ∀ m, w (θ m) = w (τ m))
    (a : (σ → Fin p) → P) (ha : ∀ I, a I ∈ N) (J : σ → Fin p) :
    w (a J) ^ p ≤ w (∑ I, a I ^ p * ∏ m, (τ m / θ m - 1) ^ (I m : ℕ)) :=
  valuation_pow_le_sum_pow_mul_prod_sub_one w N (fun m => τ m / θ m)
    (valuation_pow_le_sum_pow_mul_prod_div w htens τ hτB hτ0 horth θ hθ hθτ) a ha J

end Monomials

end Arc

end Singularity
