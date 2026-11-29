/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.MvHasse
import Singularity.Valuation.DominantIndexPower

/-!
# The least index in two variables is a power of `p` on an axis

Let `p` be a prime. For a pair `k = (k₁, k₂)` of natural numbers and a pair `i ≤ k` write `C(k, i) = C(k₁, i₁) C(k₂, i₂)`. This is the coefficient in the rule `(f_i)_{k - i} = C(k, i) f_k` for the iterated Hasse derivatives of a polynomial in two variables. The theorem of Lucas gives a test for the pairs `k ≠ 0` of the form `(p^a, 0)` or `(0, p^a)`: these are the pairs that have no index `0 < i < k` with `p ∤ C(k, i)`. So if a function `V` on a set `S` of indices drops strictly from `k` to each such `i`, then each index where `V` has its least value on `S` is `(p^a, 0)` or `(0, p^a)`. This file proves these statements for pairs and for multi-indices in `σ →₀ ℕ`, and it connects the hypothesis to the Hasse derivatives of `Singularity.Algebra.MvHasse`.

## Main definitions

* `Singularity.LeastIndex.pairChoose`: the coefficient `C(k, i) = C(k₁, i₁) C(k₂, i₂)` of two pairs.
* `Singularity.LeastIndex.IsAxisPow`: the property `k = (p^a, 0)` or `k = (0, p^a)` for some `a`.

## Main results

* `Singularity.LeastIndex.isAxisPow_iff`: the theorem of Lucas for pairs. For `k ≠ 0`, `k` is `(p^a, 0)` or `(0, p^a)` if and only if there is no `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`.
* `Singularity.LeastIndex.isAxisPow_of_min`: under the hypothesis (H), each index of the least value of `V` on `S` is `(p^a, 0)` or `(0, p^a)`.
* `Singularity.LeastIndex.exists_isAxisPow_min`: if `S` is finite and not empty, then such an index exists.
* `Singularity.LeastIndex.eq_single_pow_iff`, `Singularity.LeastIndex.eq_single_pow_of_min`, `Singularity.LeastIndex.exists_single_pow_min`: the same statements for multi-indices in `σ →₀ ℕ`, with `MvHasse.choose`. The least indices are `single j (p^a)`.
* `Singularity.LeastIndex.hasseDeriv_ne_zero_of_not_dvd`: in characteristic `p`, if `D^k f ≠ 0`, `i ≤ k` and `p ∤ C(k, i)`, then `D^i f ≠ 0`. This is the part `i ∈ S` of (H) for `S = {k ≠ 0 | D^k f ≠ 0}`.

## The proof

Let `k ≠ 0` be a pair that is not `(p^a, 0)` or `(0, p^a)`. If `k₁ ≥ 1` and `k₂ ≥ 1`, take `i = (k₁, 0)`. Then `C(k, i) = 1`. If `k = (k₁, 0)`, then `k₁` is not a power of `p`, and `exists_pow_lt_not_dvd_choose` gives `p^e < k₁` with `p ∤ C(k₁, p^e)`. Take `i = (p^e, 0)`. The second axis is the same. Conversely, for `0 < i₁ < p^a` the prime `p` divides `C(p^a, i₁)` (`Nat.Prime.dvd_choose_pow`). For the least value, an index of the least value that is not on an axis with a power of `p` gives an index `i ∈ S` with `V i < V k`, which is a contradiction. For multi-indices, take a coordinate `j` with `k_j ≠ 0`. If `k ≠ single j k_j`, take `i = single j k_j`. Otherwise use the one-variable case on the coordinate `j`. For the Hasse derivatives, the composition rule `MvHasse.hasseDeriv_comp` gives `D^(k - i) (D^i f) = C(k, i) D^k f`, and `C(k, i)` is a unit modulo `p`.

## What is not proved

* The module is combinatorial. It does not construct the valued field, the polynomial or the two limits of the handbook argument, and it does not compute the values `V k`.
* The hypothesis (H) is an input. The file proves only its part `i ∈ S` for the Hasse derivatives (`hasseDeriv_ne_zero_of_not_dvd`). The strict inequality `V i < V k` is not proved.
* The file does not prove local uniformization or resolution of singularities in positive characteristic.

## References

* E. Lucas, "Théorie des fonctions numériques simplement périodiques", Amer. J. Math. 1 (1878), for the congruence of binomial coefficients.
* The handbook, Volume 5, Chapter 4. The one-variable form of the least index is in Sections 4.5 to 4.7 (Lemmas 4.5.10 and 4.5.11), and it is in Lean in `Singularity/Valuation/DominantIndexPower.lean`.
-/

open Finsupp Singularity.Algebra

namespace Singularity

namespace LeastIndex

/-! ### Indices in `ℕ × ℕ` -/

/-- The coefficient `C(k, i) = C(k₁, i₁) C(k₂, i₂)` of two pairs of natural numbers. It is the coefficient in the rule `(f_i)_{k - i} = C(k, i) f_k` for the Hasse derivatives in two variables. -/
def pairChoose (k i : ℕ × ℕ) : ℕ :=
  k.1.choose i.1 * k.2.choose i.2

/-- The pair `k` is a power of `p` on one of the two axes: `k = (p^a, 0)` or `k = (0, p^a)` for some `a`. -/
def IsAxisPow (p : ℕ) (k : ℕ × ℕ) : Prop :=
  ∃ a, k = (p ^ a, 0) ∨ k = (0, p ^ a)

variable (p : ℕ) [hp : Fact p.Prime]

/-- Let `k ≠ 0` be a pair that is not `(p^a, 0)` or `(0, p^a)`. Then there is a pair `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`. -/
theorem exists_not_dvd_pairChoose {k : ℕ × ℕ} (hk : k ≠ 0) (ha : ¬ IsAxisPow p k) :
    ∃ i, i ≠ 0 ∧ i ≤ k ∧ i ≠ k ∧ ¬ p ∣ pairChoose k i := by
  obtain ⟨k1, k2⟩ := k
  rcases Nat.eq_zero_or_pos k2 with rfl | h2
  · have h1 : 1 ≤ k1 := Nat.pos_of_ne_zero fun h => hk (by simp [h])
    obtain ⟨j, hj, hd⟩ := exists_pow_lt_not_dvd_choose hp.out h1
      fun ⟨a, h⟩ => ha ⟨a, Or.inl (by rw [h])⟩
    refine ⟨(p ^ j, 0), by simp [hp.out.ne_zero], Prod.mk_le_mk.mpr ⟨hj.le, le_rfl⟩,
      fun h => hj.ne (Prod.mk.inj h).1, by simpa [pairChoose] using hd⟩
  rcases Nat.eq_zero_or_pos k1 with rfl | h1
  · obtain ⟨j, hj, hd⟩ := exists_pow_lt_not_dvd_choose hp.out h2
      fun ⟨a, h⟩ => ha ⟨a, Or.inr (by rw [h])⟩
    refine ⟨(0, p ^ j), by simp [hp.out.ne_zero], Prod.mk_le_mk.mpr ⟨le_rfl, hj.le⟩,
      fun h => hj.ne (Prod.mk.inj h).2, by simpa [pairChoose] using hd⟩
  · refine ⟨(k1, 0), by simp [h1.ne'], Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩,
      fun h => h2.ne (Prod.mk.inj h).2, ?_⟩
    simp [pairChoose, hp.out.ne_one]

/-- Let `k = (p^a, 0)` or `k = (0, p^a)`. Then `p ∣ C(k, i)` for each pair `i` with `i ≠ 0`, `i ≤ k` and `i ≠ k`. -/
theorem dvd_pairChoose {k i : ℕ × ℕ} (hk : IsAxisPow p k) (hi0 : i ≠ 0) (hik : i ≤ k)
    (hne : i ≠ k) : p ∣ pairChoose k i := by
  obtain ⟨i1, i2⟩ := i
  obtain ⟨a, rfl | rfl⟩ := hk
  · obtain ⟨-, h2⟩ := Prod.mk_le_mk.mp hik
    obtain rfl : i2 = 0 := Nat.le_zero.mp h2
    have h0 : i1 ≠ 0 := fun h => hi0 (by simp [h])
    have hn : i1 ≠ p ^ a := fun h => hne (by simp [h])
    exact Dvd.dvd.mul_right (Nat.Prime.dvd_choose_pow hp.out h0 hn) _
  · obtain ⟨h1, -⟩ := Prod.mk_le_mk.mp hik
    obtain rfl : i1 = 0 := Nat.le_zero.mp h1
    have h0 : i2 ≠ 0 := fun h => hi0 (by simp [h])
    have hn : i2 ≠ p ^ a := fun h => hne (by simp [h])
    exact Dvd.dvd.mul_left (Nat.Prime.dvd_choose_pow hp.out h0 hn) _

/-- **The theorem of Lucas for pairs.** Let `k ≠ 0`. Then `k = (p^a, 0)` or `k = (0, p^a)` for some `a` if and only if there is no pair `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`. -/
theorem isAxisPow_iff {k : ℕ × ℕ} (hk : k ≠ 0) :
    IsAxisPow p k ↔ ¬ ∃ i, i ≠ 0 ∧ i ≤ k ∧ i ≠ k ∧ ¬ p ∣ pairChoose k i := by
  refine ⟨fun h ⟨i, hi0, hik, hne, hd⟩ => hd (dvd_pairChoose p h hi0 hik hne), fun h => ?_⟩
  by_contra ha
  exact h (exists_not_dvd_pairChoose p hk ha)

/-- **The least index for pairs.** Let `S` be a set of pairs with `0 ∉ S` and let `V` be a function on the pairs. Assume (H): for `k ∈ S` and each `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`, we have `i ∈ S` and `V i < V k`. Then each `k ∈ S` where `V` has its least value on `S` is `(p^a, 0)` or `(0, p^a)` for some `a`. -/
theorem isAxisPow_of_min {M : Type*} [Preorder M] (V : ℕ × ℕ → M) {S : Set (ℕ × ℕ)}
    (hS : (0 : ℕ × ℕ) ∉ S)
    (H : ∀ k ∈ S, ∀ i, i ≠ 0 → i ≤ k → i ≠ k → ¬ p ∣ pairChoose k i → i ∈ S ∧ V i < V k)
    {k : ℕ × ℕ} (hk : k ∈ S) (hmin : ∀ j ∈ S, V k ≤ V j) : IsAxisPow p k := by
  by_contra ha
  obtain ⟨i, hi0, hik, hne, hd⟩ := exists_not_dvd_pairChoose p (fun h => hS (h ▸ hk)) ha
  obtain ⟨hiS, hlt⟩ := H k hk i hi0 hik hne hd
  exact lt_irrefl _ (hlt.trans_le (hmin i hiS))

/-- **The least index exists.** Let `S` be a finite nonempty set of pairs with `0 ∉ S`, let `V` have values in a linear order, and assume (H) as in `isAxisPow_of_min`. Then `V` has its least value on `S` at an index `(p^a, 0)` or `(0, p^a)`. -/
theorem exists_isAxisPow_min {M : Type*} [LinearOrder M] (V : ℕ × ℕ → M) {S : Set (ℕ × ℕ)}
    (hfin : S.Finite) (hne : S.Nonempty) (hS : (0 : ℕ × ℕ) ∉ S)
    (H : ∀ k ∈ S, ∀ i, i ≠ 0 → i ≤ k → i ≠ k → ¬ p ∣ pairChoose k i → i ∈ S ∧ V i < V k) :
    ∃ k ∈ S, IsAxisPow p k ∧ ∀ j ∈ S, V k ≤ V j := by
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image V hfin hne
  exact ⟨k, hk, isAxisPow_of_min p V hS H hk hmin, hmin⟩

/-! ### Multi-indices in `σ →₀ ℕ` -/

variable {σ : Type*}

/-- Let `k ≠ 0` be a multi-index that is not `single j (p^a)`. Then there is a multi-index `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`, where `C(k, i) = ∏_l C(k_l, i_l)` is `MvHasse.choose k i`. -/
theorem exists_not_dvd_choose {k : σ →₀ ℕ} (hk : k ≠ 0) (ha : ¬ ∃ j a, k = single j (p ^ a)) :
    ∃ i, i ≠ 0 ∧ i ≤ k ∧ i ≠ k ∧ ¬ p ∣ MvHasse.choose k i := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hk
  rw [Finsupp.mem_support_iff] at hj
  by_cases hs : k = single j (k j)
  · obtain ⟨e, he, hd⟩ := exists_pow_lt_not_dvd_choose hp.out (Nat.pos_of_ne_zero hj)
      fun ⟨a, h⟩ => ha ⟨j, a, by rw [hs, h]⟩
    refine ⟨single j (p ^ e), single_ne_zero.mpr (pow_pos hp.out.pos e).ne',
      single_le_iff.mpr he.le, fun h => he.ne ?_, by rwa [MvHasse.choose_single]⟩
    simpa using congrArg (· j) h
  · refine ⟨single j (k j), single_ne_zero.mpr hj, single_le_iff.mpr le_rfl, Ne.symm hs, ?_⟩
    rw [MvHasse.choose_single, Nat.choose_self]
    exact hp.out.not_dvd_one

/-- Let `k = single j (p^a)`. Then `p ∣ C(k, i)` for each multi-index `i` with `i ≠ 0`, `i ≤ k` and `i ≠ k`. -/
theorem dvd_choose_single_pow {j : σ} {a : ℕ} {i : σ →₀ ℕ} (hi0 : i ≠ 0)
    (hik : i ≤ single j (p ^ a)) (hne : i ≠ single j (p ^ a)) :
    p ∣ MvHasse.choose (single j (p ^ a)) i := by
  have hs : i = single j (i j) :=
    support_subset_singleton.mp ((support_mono hik).trans support_single_subset)
  have h0 : i j ≠ 0 := fun h => hi0 (by rw [hs, h, single_zero])
  have hn : i j ≠ p ^ a := fun h => hne (by rw [hs, h])
  rw [hs, MvHasse.choose_single, single_eq_same]
  exact Nat.Prime.dvd_choose_pow hp.out h0 hn

/-- **The theorem of Lucas for multi-indices.** Let `k ≠ 0`. Then `k = single j (p^a)` for some `j` and `a` if and only if there is no multi-index `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`. -/
theorem eq_single_pow_iff {k : σ →₀ ℕ} (hk : k ≠ 0) :
    (∃ j a, k = single j (p ^ a)) ↔
      ¬ ∃ i, i ≠ 0 ∧ i ≤ k ∧ i ≠ k ∧ ¬ p ∣ MvHasse.choose k i := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨j, a, rfl⟩ ⟨i, hi0, hik, hne, hd⟩
    exact hd (dvd_choose_single_pow p hi0 hik hne)
  · by_contra ha
    exact h (exists_not_dvd_choose p hk ha)

/-- **The least index for multi-indices.** Let `S` be a set of multi-indices with `0 ∉ S` and let `V` be a function on the multi-indices. Assume (H): for `k ∈ S` and each `i` with `i ≠ 0`, `i ≤ k`, `i ≠ k` and `p ∤ C(k, i)`, we have `i ∈ S` and `V i < V k`. Then each `k ∈ S` where `V` has its least value on `S` is `single j (p^a)` for some `j` and `a`. -/
theorem eq_single_pow_of_min {M : Type*} [Preorder M] (V : (σ →₀ ℕ) → M) {S : Set (σ →₀ ℕ)}
    (hS : (0 : σ →₀ ℕ) ∉ S)
    (H : ∀ k ∈ S, ∀ i, i ≠ 0 → i ≤ k → i ≠ k → ¬ p ∣ MvHasse.choose k i →
      i ∈ S ∧ V i < V k)
    {k : σ →₀ ℕ} (hk : k ∈ S) (hmin : ∀ j ∈ S, V k ≤ V j) : ∃ j a, k = single j (p ^ a) := by
  by_contra ha
  obtain ⟨i, hi0, hik, hne, hd⟩ := exists_not_dvd_choose p (fun h => hS (h ▸ hk)) ha
  obtain ⟨hiS, hlt⟩ := H k hk i hi0 hik hne hd
  exact lt_irrefl _ (hlt.trans_le (hmin i hiS))

/-- **The least index exists for multi-indices.** Let `S` be a finite nonempty set of multi-indices with `0 ∉ S`, let `V` have values in a linear order, and assume (H) as in `eq_single_pow_of_min`. Then `V` has its least value on `S` at an index `single j (p^a)`. -/
theorem exists_single_pow_min {M : Type*} [LinearOrder M] (V : (σ →₀ ℕ) → M)
    {S : Set (σ →₀ ℕ)} (hfin : S.Finite) (hne : S.Nonempty) (hS : (0 : σ →₀ ℕ) ∉ S)
    (H : ∀ k ∈ S, ∀ i, i ≠ 0 → i ≤ k → i ≠ k → ¬ p ∣ MvHasse.choose k i →
      i ∈ S ∧ V i < V k) :
    ∃ k ∈ S, (∃ j a, k = single j (p ^ a)) ∧ ∀ l ∈ S, V k ≤ V l := by
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image V hfin hne
  exact ⟨k, hk, eq_single_pow_of_min p V hS H hk hmin, hmin⟩

/-! ### The link with the Hasse derivatives -/

omit hp in
/-- The symmetry of the binomial coefficient of multi-indices: `C(k, k - i) = C(k, i)` for `i ≤ k`. -/
theorem choose_tsub {k i : σ →₀ ℕ} (hik : i ≤ k) :
    MvHasse.choose k (k - i) = MvHasse.choose k i := by
  rw [MvHasse.choose_eq_prod_of_subset k (k - i) (support_mono tsub_le_self),
    MvHasse.choose_eq_prod_of_subset k i (support_mono hik)]
  exact Finset.prod_congr rfl fun l _ => by rw [tsub_apply, Nat.choose_symm (hik l)]

/-- **The Hasse derivatives satisfy the part `i ∈ S` of (H).** Let `R` have characteristic `p`. If `D^k f ≠ 0`, `i ≤ k` and `p ∤ C(k, i)`, then `D^i f ≠ 0`. The proof uses the composition rule `D^(k - i) (D^i f) = C(k, i) D^k f`. -/
theorem hasseDeriv_ne_zero_of_not_dvd {R : Type*} [CommSemiring R] [CharP R p]
    {f : MvPolynomial σ R} {k i : σ →₀ ℕ} (hik : i ≤ k) (hd : ¬ p ∣ MvHasse.choose k i)
    (hf : MvHasse.hasseDeriv k f ≠ 0) : MvHasse.hasseDeriv i f ≠ 0 := by
  intro h0
  have hc := MvHasse.hasseDeriv_comp (k - i) i f
  rw [h0, map_zero, tsub_add_cancel_of_le hik, choose_tsub hik] at hc
  have hco : Nat.Coprime (MvHasse.choose k i) p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hd)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hp.out.one_lt
  have h1 : ((MvHasse.choose k i * m : ℕ) : R) = 1 :=
    MvHasse.natCast_eq_one_of_modEq p (by rw [Nat.ModEq, hm, Nat.mod_eq_of_lt hp.out.one_lt])
  apply hf
  calc MvHasse.hasseDeriv k f
      = ((MvHasse.choose k i * m : ℕ) : R) • MvHasse.hasseDeriv k f := by rw [h1, one_smul]
    _ = m • (MvHasse.choose k i • MvHasse.hasseDeriv k f) := by
      rw [Nat.cast_smul_eq_nsmul, mul_comm, mul_smul]
    _ = 0 := by rw [← hc, smul_zero]

end LeastIndex

end Singularity
