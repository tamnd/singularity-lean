/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Singularity.Valuation.TaylorDominantIndex

/-!
# The dominant index is a power of `p`

Let `f` be a polynomial over a valued field of characteristic `p`, let `f_k` be its `k`-th Hasse derivative, let `φ_k = ν(f_k(x))`, let `L` be the set of the indices `k ≥ 1` with `f_k ≠ 0`, and let `Λ` be the supremum of the values `ν(x - c)`. Lemma 4.5.10 of the handbook says: if `k ∈ L`, `0 < i < k` and `p ∤ C(k, i)`, then `i ∈ L` and `φ_i + i Λ < φ_k + k Λ`. So each index where `k ↦ φ_k + k Λ` has its minimum on `L` is a power of `p`. This file proves the combinatorial part, the passage from the inequality to the minimum, and the pointwise valuation inequality of the proof.

## Main results

* `Singularity.exists_pow_lt_not_dvd_choose`: if `k ≥ 1` is not a power of the prime `p`, then there is `j` with `p ^ j < k` and `p ∤ C(k, p ^ j)`.
* `Singularity.exists_eq_pow_of_isMin`: let `S` be a finite set of indices `≥ 1`, let `φ_k` and `Λ` be real numbers, and assume the inequality (H) of Lemma 4.5.10 on `S`. Then each index of `S` where `φ_k + k Λ` has its minimum on `S` is a power of `p`.
* `Singularity.exists_pow_dominant_index_window`: under the same hypotheses, with `S` not empty, there are `a` with `p ^ a ∈ S` and `κ > 0` such that `p ^ a` is the only index of the minimum of `φ_k + k μ` on `S` for each `μ` in `(Λ - κ, Λ)`. This is the part of Lemma 4.5.11 that says that the dominant index is a power of `p`.
* `Singularity.valuation_natCast_eq_one`: in characteristic `p`, a natural number `n` with `p ∤ n` has value `1`.
* `Singularity.valuation_hasseDeriv_mul_lt_of_near`: the pointwise inequality of the proof of Lemma 4.5.10, in multiplicative notation. Let `h = f_i`. If `v(h(c) - h(x)) < v(h(x))` and the Taylor term of index `k - i` of `h` at `x` in the direction `c - x` is at most `v(h(c) - h(x))`, then `v(f_k(x)) * v(c - x)^(k - i) < v(f_i(x))`.
* `Singularity.valuation_hasseDeriv_mul_lt_of_dominant`: the same inequality when the Taylor expansion of `h` at `x` in the direction `c - x` has a unique dominant index.

## The proof

Layer A follows the proof of `Choose.eq_pow_multiplicity_of_choose_modEq_zero` in Mathlib. Write `k = p ^ e * m` with `p ∤ m`. Since `k` is not a power of `p`, `m ≥ 2` and `p ^ e < k`. By the theorem of Lucas, `C(p ^ e * m, p ^ e * 1) ≡ C(m, 1) = m` modulo `p` (`Choose.choose_pow_mul_pow_mul_modEq_choose_nat`). So `p ∤ C(k, p ^ e)`. Layer B: an index of the minimum that is not a power of `p` gives by Layer A an index `p ^ j` with a strictly smaller value, which is a contradiction. The window comes from `exists_dominant_index_window`, applied to the largest index of the minimum. Layer C: the rule for Hasse derivatives gives `(f_i)_{k - i} = C(k, i) f_k` (`hasseDeriv_hasseDeriv_eq`). By the little theorem of Fermat, `C(k, i) ^ (p - 1) = 1` in `L`, so `v(C(k, i)) = 1`. Then `v(f_k(x)) * v(c - x)^(k - i)` is the Taylor term of index `k - i` of `h`, and it is at most `v(h(c) - h(x)) < v(h(x))`.

## What is not proved

* In Lemma 4.5.10 the element `c` near `x` comes from Lemma 4.5.9: part 1 gives `ν(h(c) - h(x)) > ν(h(x))`, and part 2 gives `ν(h(c) - h(x)) = m_h(ν(x - c))` for `ν(x - c)` outside a finite set. Lemma 4.5.9 is not proved. In `valuation_hasseDeriv_mul_lt_of_near` and `valuation_hasseDeriv_mul_lt_of_dominant` these two properties of `c` are hypotheses.
* The passage to the limit is not proved. The Lean theorems give the inequality `φ_k + (k - i) ν(x - c) > φ_i` for one element `c`. The handbook takes `ν(x - c) < Λ` and gets `φ_k + (k - i) Λ > φ_i`. This needs a valuation of rank one, an immediate extension and the supremum `Λ(x)`. In `exists_eq_pow_of_isMin` and `exists_pow_dominant_index_window` the inequality (H) at `Λ` is a hypothesis.
* There is no real-valued corollary that connects the valuation inequality to the real numbers `φ_k`. A multiplicative valuation in Mathlib has values in an ordered group with zero, and its additive form needs a choice of an embedding into the real numbers. This file does not make this choice.
* Theorem 4.5.14 (the cone theorem) of the handbook is not proved.
* Local uniformization in positive characteristic and dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, Lemmas 4.5.10 and 4.5.11.
* E. Lucas, "Théorie des fonctions numériques simplement périodiques", Amer. J. Math. 1 (1878), for the congruence of binomial coefficients.
-/

open Finset Polynomial

namespace Singularity

/-- **Layer A.** Let `p` be a prime and let `k ≥ 1` be not a power of `p`. Then there is `j` with `p ^ j < k` and `p ∤ C(k, p ^ j)`. -/
theorem exists_pow_lt_not_dvd_choose {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpow : ¬ ∃ a, k = p ^ a) : ∃ j, p ^ j < k ∧ ¬ p ∣ k.choose (p ^ j) := by
  have := Fact.mk hp
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) p hp.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk
  have hm1 : m ≠ 1 := by rintro rfl; exact hpow ⟨e, by simp⟩
  have hpe : 0 < p ^ e := pow_pos hp.pos e
  refine ⟨e, lt_mul_of_one_lt_right hpe (by omega), fun hd => hm ?_⟩
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e) (a := m) (b := 1)
  rw [mul_one, Nat.choose_one_right] at h
  exact (h.dvd_iff dvd_rfl).mp hd

/-- **Layer B.** Let `S` be a finite set of indices `≥ 1`, let `φ_k` and `Λ` be real numbers, and assume the inequality (H) of Volume 5, Lemma 4.5.10 of the handbook: for `k ∈ S` and `0 < i < k` with `p ∤ C(k, i)`, `i ∈ S` and `φ_i + i Λ < φ_k + k Λ`. Then each index `k_* ∈ S` where `φ_k + k Λ` has its minimum on `S` is a power of `p`. -/
theorem exists_eq_pow_of_isMin {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (φ : ℕ → ℝ) (Λ : ℝ)
    (hS : ∀ k ∈ S, 1 ≤ k)
    (H : ∀ k ∈ S, ∀ i, 0 < i → i < k → ¬ p ∣ k.choose i →
      i ∈ S ∧ φ i + i * Λ < φ k + k * Λ)
    {kstar : ℕ} (hk : kstar ∈ S) (hmin : ∀ k ∈ S, φ kstar + kstar * Λ ≤ φ k + k * Λ) :
    ∃ a, kstar = p ^ a := by
  by_contra hpow
  obtain ⟨j, hj, hd⟩ := exists_pow_lt_not_dvd_choose hp (hS kstar hk) hpow
  obtain ⟨hjS, hlt⟩ := H kstar hk (p ^ j) (pow_pos hp.pos j) hj hd
  exact absurd (hmin _ hjS) (not_le.mpr hlt)

/-- **The dominant index is a power of `p`** (Volume 5, Lemma 4.5.11 of the handbook, with the inequality (H) of Lemma 4.5.10 as a hypothesis). Let `S` be a finite nonempty set of indices `≥ 1`, let `φ_k` and `Λ` be real numbers, and assume (H). Then there are `a` with `p ^ a ∈ S` and `κ > 0` such that `φ_{p^a} + p^a μ < φ_k + k μ` for each `μ` with `Λ - κ < μ < Λ` and each `k ∈ S` with `k ≠ p ^ a`. -/
theorem exists_pow_dominant_index_window {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (φ : ℕ → ℝ)
    (Λ : ℝ) (hne : S.Nonempty) (hS : ∀ k ∈ S, 1 ≤ k)
    (H : ∀ k ∈ S, ∀ i, 0 < i → i < k → ¬ p ∣ k.choose i →
      i ∈ S ∧ φ i + i * Λ < φ k + k * Λ) :
    ∃ a, p ^ a ∈ S ∧ ∃ κ > 0, ∀ μ, Λ - κ < μ → μ < Λ → ∀ k ∈ S, k ≠ p ^ a →
      φ (p ^ a) + ((p ^ a : ℕ) : ℝ) * μ < φ k + k * μ := by
  classical
  set g : ℕ → ℝ := fun k => φ k + k * Λ with hg
  set T := S.filter (fun k => g k = S.inf' hne g) with hT
  have hTne : T.Nonempty := by
    obtain ⟨k, hk, hkeq⟩ := S.exists_mem_eq_inf' hne g
    exact ⟨k, mem_filter.mpr ⟨hk, hkeq.symm⟩⟩
  have hkT : T.max' hTne ∈ S ∧ g (T.max' hTne) = S.inf' hne g := mem_filter.mp (T.max'_mem hTne)
  set kstar := T.max' hTne
  have hmin : ∀ k ∈ S, φ kstar + kstar * Λ ≤ φ k + k * Λ := fun k hk => by
    change g kstar ≤ g k
    rw [hkT.2]
    exact S.inf'_le g hk
  have hmax : ∀ k ∈ S, φ k + k * Λ = φ kstar + kstar * Λ → k ≤ kstar := fun k hk he => by
    refine T.le_max' k (mem_filter.mpr ⟨hk, ?_⟩)
    rw [← hkT.2]
    exact he
  obtain ⟨a, ha⟩ := exists_eq_pow_of_isMin hp S φ Λ hS H hkT.1 hmin
  obtain ⟨κ, hκ, hw⟩ := exists_dominant_index_window S φ Λ hmin hmax
  refine ⟨a, ha ▸ hkT.1, κ, hκ, fun μ h1 h2 k hk hk' => ?_⟩
  have := hw μ h1 h2 k hk (ha ▸ hk')
  rwa [ha] at this

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

/-- In characteristic `p`, a natural number `n` with `p ∤ n` has value `1`. By the little theorem of Fermat, `n ^ (p - 1) = 1` in `L`, and `v(n) ≤ 1`. -/
theorem valuation_natCast_eq_one {p : ℕ} [CharP L p] (hp : p.Prime) {n : ℕ} (hn : ¬ p ∣ n) :
    v (n : L) = 1 := by
  have hcop : n.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
  have hF : ((n ^ (p - 1) : ℕ) : L) = ((1 : ℕ) : L) :=
    CharP.natCast_eq_natCast' L p (Nat.ModEq.pow_card_sub_one_eq_one hp hcop)
  have h1 : v (n : L) ^ (p - 1) = 1 := by
    rw [← map_pow, ← Nat.cast_pow, hF, Nat.cast_one, map_one]
  refine le_antisymm (valuation_natCast_le_one v n) (not_lt.mp fun hlt => ?_)
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  exact absurd h1 (ne_of_lt (pow_lt_one₀ zero_le hlt hp1))

/-- The Taylor coefficient of index `k - i` of `f_i` is `C(k, i) f_k`, for `i ≤ k`. -/
theorem hasseDeriv_sub_hasseDeriv_eq (f : L[X]) {i k : ℕ} (hik : i ≤ k) :
    hasseDeriv (k - i) (hasseDeriv i f) = (k.choose i : L[X]) * hasseDeriv k f := by
  rw [hasseDeriv_hasseDeriv_eq, Nat.sub_add_cancel hik, Nat.choose_symm hik]

/-- **Layer C, the pointwise inequality of Volume 5, Lemma 4.5.10 of the handbook**, in multiplicative notation. Let `L` have characteristic `p`, let `0 < i < k` with `p ∤ C(k, i)`, let `h = f_i`, and let `c, x ∈ L`. Assume `hnear`: `v(h(c) - h(x)) < v(h(x))`, which Lemma 4.5.9, part 1, gives for `c` near `x`. Assume `hdom`: the Taylor term of index `k - i` of `h` at `x` in the direction `c - x` is at most `v(h(c) - h(x))`. This holds when the Taylor expansion has a dominant index, by `valuation_eval_sub_eval_eq_of_dominant`; it is Lemma 4.5.9, part 2. Then `v(f_k(x)) * v(c - x)^(k - i) < v(f_i(x))`. In additive notation: `φ_k + (k - i) ν(x - c) > φ_i`. -/
theorem valuation_hasseDeriv_mul_lt_of_near {p : ℕ} [CharP L p] (hp : p.Prime) (f : L[X])
    {i k : ℕ} (hik : i < k) (hd : ¬ p ∣ k.choose i) (c x : L)
    (hnear : v ((hasseDeriv i f).eval c - (hasseDeriv i f).eval x) < v ((hasseDeriv i f).eval x))
    (hdom : v ((hasseDeriv (k - i) (hasseDeriv i f)).eval x) * v (c - x) ^ (k - i) ≤
      v ((hasseDeriv i f).eval c - (hasseDeriv i f).eval x)) :
    v ((hasseDeriv k f).eval x) * v (c - x) ^ (k - i) < v ((hasseDeriv i f).eval x) := by
  rw [hasseDeriv_sub_hasseDeriv_eq f hik.le, eval_mul, eval_natCast, map_mul,
    valuation_natCast_eq_one v hp hd, one_mul] at hdom
  exact lt_of_le_of_lt hdom hnear

/-- Under the hypotheses of `valuation_hasseDeriv_mul_lt_of_near`, `f_i(x) ≠ 0`, so `f_i ≠ 0` and `i ∈ L` in the notation of Volume 5, Lemma 4.5.10 of the handbook. -/
theorem hasseDeriv_ne_zero_of_near {p : ℕ} [CharP L p] (hp : p.Prime) (f : L[X])
    {i k : ℕ} (hik : i < k) (hd : ¬ p ∣ k.choose i) (c x : L)
    (hnear : v ((hasseDeriv i f).eval c - (hasseDeriv i f).eval x) < v ((hasseDeriv i f).eval x))
    (hdom : v ((hasseDeriv (k - i) (hasseDeriv i f)).eval x) * v (c - x) ^ (k - i) ≤
      v ((hasseDeriv i f).eval c - (hasseDeriv i f).eval x)) :
    (hasseDeriv i f).eval x ≠ 0 ∧ hasseDeriv i f ≠ 0 := by
  have h := valuation_hasseDeriv_mul_lt_of_near v hp f hik hd c x hnear hdom
  have hx : (hasseDeriv i f).eval x ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  exact ⟨hx, fun h0 => hx (by rw [h0, eval_zero])⟩

/-- **Layer C with a unique dominant index.** Let `L` have characteristic `p`, let `0 < i < k` with `p ∤ C(k, i)`, let `h = f_i`, and let `c, x ∈ L`. Assume `hnear`: `v(h(c) - h(x)) < v(h(x))` (Lemma 4.5.9, part 1). Assume that the Taylor expansion of `h` at `x` in the direction `c - x` has a unique dominant index `j_* ∈ [1, deg h]` (Lemma 4.5.9, part 2, for `ν(x - c)` outside the finite set `E_h`). Then `v(f_k(x)) * v(c - x)^(k - i) < v(f_i(x))`. -/
theorem valuation_hasseDeriv_mul_lt_of_dominant {p : ℕ} [CharP L p] (hp : p.Prime) (f : L[X])
    {i k : ℕ} (hik : i < k) (hd : ¬ p ∣ k.choose i) (c x : L)
    (hnear : v ((hasseDeriv i f).eval c - (hasseDeriv i f).eval x) < v ((hasseDeriv i f).eval x))
    {jstar : ℕ} (hj : jstar ∈ Icc 1 (hasseDeriv i f).natDegree)
    (hlt : ∀ j ∈ Icc 1 (hasseDeriv i f).natDegree, j ≠ jstar →
      v ((hasseDeriv j (hasseDeriv i f)).eval x) * v (c - x) ^ j <
        v ((hasseDeriv jstar (hasseDeriv i f)).eval x) * v (c - x) ^ jstar) :
    v ((hasseDeriv k f).eval x) * v (c - x) ^ (k - i) < v ((hasseDeriv i f).eval x) := by
  refine valuation_hasseDeriv_mul_lt_of_near v hp f hik hd c x hnear ?_
  rw [valuation_eval_sub_eval_eq_of_dominant v _ x c hj hlt]
  by_cases hdeg : k - i ≤ (hasseDeriv i f).natDegree
  · by_cases hje : k - i = jstar
    · rw [hje]
    · exact (hlt (k - i) (mem_Icc.mpr ⟨by omega, hdeg⟩) hje).le
  · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (not_le.mp hdeg), eval_zero, map_zero, zero_mul]
    exact zero_le

end Singularity
