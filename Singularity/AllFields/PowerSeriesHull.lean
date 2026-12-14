/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.ClosureIntersection
import Singularity.AllFields.FiniteType
import Singularity.AllFields.Questions

/-!
# The hull of a power series

Proposition 25.2.5 of Volume 10 of the handbook. Let `L = 𝔽_p(t₁, t₂, …)`, `K = L((s))` and `y = ∑_{n ≥ 1} t_n^{p^n} s^n` (`hullExampleSeries`). Every subfield `E ⊆ K` with `K/E` separable and `s, y ∈ E` has infinite `p`-degree. So the hull `C_K({s, y})` is an own-hull field of infinite `p`-degree, and `{s, y}` lies in no `K_{B₀}` with `B₀ ⊆ K` finite and `p`-independent.

## Main definitions

* `InfLaurent.hullPiece p e j`: the series `y_{e,j} = ∑ t_n^{p^{n-e}} s^{(n-j)/p^e}`, the sum over the `n ≥ 1` with `n ≡ j mod p^e`.

## Main results

* `InfLaurent.hullPiece_zero_zero`: `y_{0,0} = y`.
* `InfLaurent.hullPiece_eq`: Step 2, the recursion `y_{e,r} = ∑_{i < p} s^i y_{e+1, r + i p^e}^p`.
* `InfLaurent.mem_of_eq_sum_s_pow`: Lemma 23.1.2(c) for `B₀ = {s}`. If `E` is separably placed in `K`, `s ∈ E` and `z = ∑_{i < p} s^i c_i^p` lies in `E`, then every `c_i` lies in `E`.
* `InfLaurent.hullPiece_mem_of_isSeparablyPlaced`, `InfLaurent.hullPiece_self_mem`: Step 3, the descent along the path `j_e = p^m mod p^e`, which ends at `w_m = y_{p^m, p^m} ∈ E`.
* `InfLaurent.hullPiece_self_sub_mem_adjoin`: Step 4, `w_m - t_{p^m}` lies in `K^p(s)`.
* `InfLaurent.not_isFFiniteField_of_isSeparablyPlaced_hull`: Proposition 25.2.5, `[E : E^p] = ∞`.
* `InfLaurent.isOwnHull_sepHull_hull`, `InfLaurent.not_isFFiniteField_sepHull_hull`, `InfLaurent.not_subset_pClosure_hull`: Step 5, the consequences.
* `not_questionHullExample`: the question of Section 25.2 (`QuestionHullExample`) has a negative answer.

## The proof

The proof follows the book, with one change in Step 1. The coefficient of `s^q` in `y_{e,j}` is `t_n^{p^{n-e}}` for `n = j + p^e q ≥ 1`, with the truncated subtraction `n - e`, so `y_{e,j}` is defined for every pair `(e, j)`. The recursion of Step 2 is proved under the condition that `r = 0` or `r ≥ e + 1`, which is what the book uses: every `n ≥ 1` with `n ≡ r mod p^e` then has `n ≥ e + 1`. The recursion is a comparison of coefficients, with `f = ∑_{i < p} X^i f_i(X^p)` (`eq_sum_X_pow_mul_expand`) and `g^p = g(X^p)` with the coefficients raised to the `p`-th power. In Step 4 the series `w_m - t_{p^m}` has coefficients in `L^p`, so it lies in `L^p((s)) = K^p(s)` (`closure_pow_eq_laurentSubfield` with `T = ∅`). Then `K^p(s, w_0, …, w_M) = K^p(s, t_1, t_p, …, t_{p^M})`, which has degree `p^{M+2}` over `K^p` by Worked example 23.2.8(i) (`InfLaurent.isPIndependent_closureBasis`), so `{s, w_0, …, w_M}` is `p`-independent in `K`, hence in `E`.
-/

open Singularity.Algebra

namespace Singularity

variable (p : ℕ) [hp : Fact p.Prime]

/-- The coefficient `t_n^{p^{n-e}}` of `y_{e,j}`, and `0` for `n = 0`. -/
private noncomputable def pieceCoeff (e n : ℕ) : InfRatFun p :=
  if n = 0 then 0 else InfRatFun.t p (n - 1).succPNat ^ p ^ (n - e)

/-- The power series `y_{e,j} = ∑_{q ≥ 0} t_n^{p^{n-e}} X^q` with `n = j + p^e q`. -/
private noncomputable def hullPieceSeries (e j : ℕ) : PowerSeries (InfRatFun p) :=
  PowerSeries.mk fun q => pieceCoeff p e (j + p ^ e * q)

/-- The series `y_{e,j} = ∑ t_n^{p^{n-e}} s^{(n-j)/p^e}` of Proposition 25.2.5, the sum over the `n ≥ 1` with `n ≡ j mod p^e`, for `j < p^e`. -/
noncomputable def InfLaurent.hullPiece (e j : ℕ) : InfLaurent p :=
  HahnSeries.ofPowerSeries ℤ _ (hullPieceSeries p e j)

/-- The series `y_{0,0}` is `y = ∑_{n ≥ 1} t_n^{p^n} s^n`. -/
theorem InfLaurent.hullPiece_zero_zero : InfLaurent.hullPiece p 0 0 = hullExampleSeries p := by
  rw [InfLaurent.hullPiece, hullExampleSeries]
  congr 1
  ext q
  rw [hullPieceSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pieceCoeff, pow_zero, one_mul,
    zero_add, Nat.sub_zero]
  split_ifs with h0 h1 h1
  · exact absurd h1 (by omega)
  · rfl
  · rw [show (q - 1).succPNat = ⟨q, h1⟩ from PNat.eq (by rw [Nat.succPNat_coe, PNat.mk_coe]; omega)]
  · exact absurd h0 (by omega)

private theorem pieceCoeff_eq_pow {e n : ℕ} (h : n = 0 ∨ e + 1 ≤ n) :
    pieceCoeff p e n = pieceCoeff p (e + 1) n ^ p := by
  unfold pieceCoeff
  rcases h with rfl | h
  · simp [hp.out.ne_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show n - e = n - (e + 1) + 1 by omega,
      pow_succ, pow_mul]

/-- The recursion of Step 2 in `L[[X]]`. -/
private theorem hullPieceSeries_eq (e r : ℕ) (hr : r = 0 ∨ e + 1 ≤ r) :
    hullPieceSeries p e r = ∑ i ∈ Finset.range p,
      PowerSeries.X ^ i * hullPieceSeries p (e + 1) (r + p ^ e * i) ^ p := by
  rw [eq_sum_X_pow_mul_expand p hp.out.ne_zero (hullPieceSeries p e r)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero]
  congr 1
  ext n
  simp only [PowerSeries.coeff_expand, PowerSeries.coeff_map]
  split_ifs
  · simp only [hullPieceSeries, PowerSeries.coeff_mk, frobenius_def]
    rw [show r + p ^ e * (p * (n / p) + i) = r + p ^ e * i + p ^ (e + 1) * (n / p) by ring]
    apply pieceCoeff_eq_pow
    rcases hr with rfl | hr
    · rw [zero_add, show p ^ e * i + p ^ (e + 1) * (n / p) = p ^ e * (i + p * (n / p)) by ring]
      rcases Nat.eq_zero_or_pos (i + p * (n / p)) with h0 | h0
      · exact Or.inl (by rw [h0, mul_zero])
      · exact Or.inr ((Nat.lt_pow_self hp.out.one_lt).trans_le (Nat.le_mul_of_pos_right _ h0))
    · exact Or.inr (Nat.le_add_right_of_le (Nat.le_add_right_of_le hr))
  · rw [map_zero]

/-- **Step 2 of Proposition 25.2.5** (the recursion). If `r = 0` or `r ≥ e + 1`, then `y_{e,r} = ∑_{i < p} s^i y_{e+1, r + i p^e}^p`. -/
theorem InfLaurent.hullPiece_eq (e r : ℕ) (hr : r = 0 ∨ e + 1 ≤ r) :
    InfLaurent.hullPiece p e r = ∑ i ∈ Finset.range p,
      InfLaurent.s p ^ i * InfLaurent.hullPiece p (e + 1) (r + p ^ e * i) ^ p := by
  rw [InfLaurent.hullPiece, hullPieceSeries_eq p e r hr, map_sum]
  simp only [map_mul, map_pow, HahnSeries.ofPowerSeries_X, InfLaurent.s, InfLaurent.hullPiece]

/-- The series `y_{e,e} - t_e` has its coefficients in `L^p`. -/
private theorem coeff_hullPieceSeries_self_sub_mem (e : ℕ) (he : 0 < e) (q : ℕ) :
    PowerSeries.coeff q (hullPieceSeries p e e - PowerSeries.C (InfRatFun.t p (e - 1).succPNat)) ∈
      Subfield.closure (Set.range (fun x : InfRatFun p => x ^ p ^ 1) ∪
        ((∅ : Finset (InfRatFun p)) : Set (InfRatFun p))) := by
  rw [map_sub, hullPieceSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C, pieceCoeff,
    ite_eq_right (by omega)]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [ite_eq_right hq.ne', sub_zero, Nat.add_sub_cancel_left]
    refine Subfield.subset_closure (Or.inl ⟨InfRatFun.t p (e + p ^ e * q - 1).succPNat ^
      p ^ (p ^ e * q - 1), ?_⟩)
    dsimp only
    rw [← pow_mul, pow_one, ← pow_succ, Nat.sub_add_cancel (Nat.mul_pos (pow_pos hp.out.pos e) hq)]

local notation "Lp" => pSubring (K := InfLaurent p) (⊥ : Subfield (InfLaurent p)) p

/-- **Step 4 of Proposition 25.2.5**, first part. For `e ≥ 1`, the series `y_{e,e} - t_e` lies in `K^p(s)`, so in `K^p(S)` for every `S` that contains `s`. -/
theorem InfLaurent.hullPiece_self_sub_mem_adjoin (e : ℕ) (he : 0 < e) {S : Finset (InfLaurent p)}
    (hS : InfLaurent.s p ∈ S) :
    InfLaurent.hullPiece p e e - HahnSeries.C (InfRatFun.t p (e - 1).succPNat) ∈
      IntermediateField.adjoin Lp (S : Set (InfLaurent p)) := by
  classical
  have h := ofPowerSeries_mem_laurentSubfield (coeff_hullPieceSeries_self_sub_mem p e he)
  rw [map_sub, HahnSeries.ofPowerSeries_C, ← closure_pow_eq_laurentSubfield] at h
  refine (Subfield.closure_le (t := (IntermediateField.adjoin Lp (S : Set (InfLaurent p))).toSubfield)).mpr
    ?_ h
  rintro x (⟨y, rfl⟩ | hx)
  · show y ^ p ^ 1 ∈ IntermediateField.adjoin Lp (S : Set (InfLaurent p))
    rw [pow_one]
    exact IntermediateField.algebraMap_mem _ (⟨y ^ p, pow_mem_pSubring y⟩ : Lp)
  · simp only [Finset.image_empty, Finset.coe_insert, Finset.coe_empty, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false] at hx
    subst hx
    exact IntermediateField.subset_adjoin _ _ hS

variable {p}

/-- **Lemma 23.1.2(c) for `B₀ = {s}`.** Let `E` be separably placed in `K` with `s ∈ E`. If `z = ∑_{i < p} s^i c_i^p` lies in `E`, then every `c_i` with `i < p` lies in `E`. -/
theorem InfLaurent.mem_of_eq_sum_s_pow {E : Subfield (InfLaurent p)} (hE : IsSeparablyPlaced p E)
    (hs : InfLaurent.s p ∈ E) {z : InfLaurent p} (hz : z ∈ E) {c : ℕ → InfLaurent p}
    (hzc : z = ∑ i ∈ Finset.range p, InfLaurent.s p ^ i * c i ^ p) {i : ℕ} (hi : i < p) :
    c i ∈ E := by
  classical
  set B₀ : Finset (InfLaurent p) := {InfLaurent.s p}
  let b : B₀ := ⟨InfLaurent.s p, Finset.mem_singleton_self _⟩
  have : Unique B₀ := ⟨⟨b⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  have hexp : z = ∑ α : B₀ → Fin p, c (α b) ^ p * pMonomial B₀ α := by
    rw [hzc, ← Fin.sum_univ_eq_sum_range (fun i => InfLaurent.s p ^ i * c i ^ p)]
    refine Fintype.sum_equiv (Equiv.funUnique B₀ (Fin p)).symm _ _ fun j => ?_
    simp only [Equiv.funUnique_symm_apply, pMonomial, Fintype.prod_unique, uniqueElim_const,
      ← Unique.uniq _ b]
    exact mul_comm _ _
  have hB₀E : (B₀ : Set (InfLaurent p)) ⊆ E := by simpa [B₀] using hs
  exact mem_of_expansion hE hB₀E (InfLaurent.isPIndependent_s p) hz
    (c := fun α => c (α b)) hexp fun _ => ⟨i, hi⟩

/-- **Step 3 of Proposition 25.2.5** (descent along a path). Let `E` be separably placed in `K` with `s, y ∈ E`. For `m ≥ 0` and `e ≤ p^m`, the series `y_{e, j_e}` lies in `E`, where `j_e` is the remainder of `p^m` modulo `p^e`. -/
theorem InfLaurent.hullPiece_mem_of_isSeparablyPlaced {E : Subfield (InfLaurent p)}
    (hE : IsSeparablyPlaced p E) (hs : InfLaurent.s p ∈ E) (hy : hullExampleSeries p ∈ E)
    (m : ℕ) : ∀ e ≤ p ^ m, InfLaurent.hullPiece p e (p ^ m % p ^ e) ∈ E := by
  intro e
  induction e with
  | zero =>
    intro _
    rw [pow_zero, Nat.mod_one, InfLaurent.hullPiece_zero_zero]
    exact hy
  | succ e ih =>
    intro he
    have hmem := ih (Nat.le_of_succ_le he)
    have hr : p ^ m % p ^ e = 0 ∨ e + 1 ≤ p ^ m % p ^ e := by
      by_cases hle : p ^ e ≤ p ^ m
      · exact Or.inl (Nat.mod_eq_zero_of_dvd
          (pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle)))
      · rw [Nat.mod_eq_of_lt (not_le.mp hle)]
        exact Or.inr he
    rw [InfLaurent.hullPiece_eq p e _ hr] at hmem
    rw [Nat.mod_pow_succ]
    exact InfLaurent.mem_of_eq_sum_s_pow hE hs hmem
      (c := fun i => InfLaurent.hullPiece p (e + 1) (p ^ m % p ^ e + p ^ e * i)) rfl
      (Nat.mod_lt _ hp.out.pos)

/-- **Step 3 of Proposition 25.2.5**, the end of the path: `w_m = y_{p^m, p^m}` lies in `E`. -/
theorem InfLaurent.hullPiece_self_mem {E : Subfield (InfLaurent p)} (hE : IsSeparablyPlaced p E)
    (hs : InfLaurent.s p ∈ E) (hy : hullExampleSeries p ∈ E) (m : ℕ) :
    InfLaurent.hullPiece p (p ^ m) (p ^ m) ∈ E := by
  have h := InfLaurent.hullPiece_mem_of_isSeparablyPlaced hE hs hy m (p ^ m) le_rfl
  rwa [Nat.mod_eq_of_lt (Nat.lt_pow_self hp.out.one_lt)] at h

/-- **Proposition 25.2.5.** Let `E` be a subfield of `K = L((s))` with `K/E` separable and `s, y ∈ E`, where `y = ∑_{n ≥ 1} t_n^{p^n} s^n`. Then `E` has infinite `p`-degree. -/
theorem InfLaurent.not_isFFiniteField_of_isSeparablyPlaced_hull {E : Subfield (InfLaurent p)}
    (hE : IsSeparablyPlaced p E) (hs : InfLaurent.s p ∈ E) (hy : hullExampleSeries p ∈ E) :
    ¬ IsFFiniteField E p := by
  classical
  intro hF
  set d := Module.finrank (frobenius E p).range E
  let w : ℕ → InfLaurent p := fun m => InfLaurent.hullPiece p (p ^ m) (p ^ m)
  let τ : ℕ → InfLaurent p := fun m => HahnSeries.C (InfRatFun.t p (p ^ m - 1).succPNat)
  let B : Finset (InfLaurent p) := insert (InfLaurent.s p) ((Finset.range (d + 1)).image τ)
  let B' : Finset (InfLaurent p) := insert (InfLaurent.s p) ((Finset.range (d + 1)).image w)
  have hsB : InfLaurent.s p ∈ B := Finset.mem_insert_self _ _
  have hsB' : InfLaurent.s p ∈ B' := Finset.mem_insert_self _ _
  have hwτ : ∀ m (S : Finset (InfLaurent p)), InfLaurent.s p ∈ S →
      w m - τ m ∈ IntermediateField.adjoin Lp (S : Set (InfLaurent p)) := fun m _ hS =>
    InfLaurent.hullPiece_self_sub_mem_adjoin p (p ^ m) (pow_pos hp.out.pos m) hS
  -- Step 4: `K^p(s, w_0, …, w_d) = K^p(s, t_1, t_p, …, t_{p^d})`.
  have hadj : IntermediateField.adjoin Lp (B' : Set (InfLaurent p)) =
      IntermediateField.adjoin Lp (B : Set (InfLaurent p)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact IntermediateField.subset_adjoin _ _ hsB
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [← sub_add_cancel (w m) (τ m)]
        exact add_mem (hwτ m B hsB) (IntermediateField.subset_adjoin _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem τ hm)))
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact IntermediateField.subset_adjoin _ _ hsB'
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [← sub_sub_cancel (w m) (τ m)]
        exact sub_mem (IntermediateField.subset_adjoin _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hm))) (hwτ m B' hsB')
  -- The set `{s, t_1, t_p, …, t_{p^d}}` has `d + 2` elements and is `p`-independent.
  have ht : Function.Injective fun i : ℕ => InfRatFun.t p i.succPNat :=
    (IsFractionRing.injective _ _).comp (MvPolynomial.X_injective.comp Nat.succPNat_injective)
  have hτ : Function.Injective τ := fun m m' h => by
    have h1 : p ^ m - 1 = p ^ m' - 1 := ht (HahnSeries.C_injective h)
    have := Nat.one_le_pow m p hp.out.pos
    have := Nat.one_le_pow m' p hp.out.pos
    exact Nat.pow_right_injective hp.out.two_le (show p ^ m = p ^ m' by omega)
  have hsτ : InfLaurent.s p ∉ (Finset.range (d + 1)).image τ := by
    rw [Finset.mem_image]
    rintro ⟨m, -, h⟩
    have h1 := congrArg (fun x : InfLaurent p => x.coeff 1) h
    simp only [τ, InfLaurent.s, HahnSeries.C_apply, HahnSeries.coeff_single_same,
      HahnSeries.coeff_single_of_ne one_ne_zero] at h1
    exact zero_ne_one h1
  have hcardB : B.card = d + 2 := by
    rw [Finset.card_insert_of_notMem hsτ, Finset.card_image_of_injective _ hτ, Finset.card_range]
  have hBind : IsPIndependent (⊥ : Subfield (InfLaurent p)) p B := by
    have hCB := InfLaurent.isPIndependent_closureBasis p (p ^ d)
    have hsub : B ⊆ InfLaurent.closureBasis p (p ^ d) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp only [InfLaurent.closureBasis, Finset.mem_insert, true_or]
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hmd : p ^ m ≤ p ^ d :=
          Nat.pow_le_pow_right hp.out.pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        have := Nat.one_le_pow m p hp.out.pos
        simp only [InfLaurent.closureBasis, InfRatFun.tSet, Finset.mem_insert, Finset.mem_image,
          Finset.mem_range]
        exact Or.inr ⟨_, ⟨p ^ m - 1, by omega, rfl⟩, rfl⟩
    rw [isPIndependent_iff] at hCB ⊢
    exact fun b hb hmem => hCB b (hsub hb) (IntermediateField.adjoin.mono _ _ _
      (Finset.coe_subset.mpr (Finset.erase_subset_erase b hsub)) hmem)
  -- So `{s, w_0, …, w_d}` has `d + 2` elements and is `p`-independent in `K`.
  have hfin := (isPIndependent_iff_finrank B).mp hBind
  rw [← hadj, hcardB] at hfin
  have hle := finrank_adjoin_le (k := (⊥ : Subfield (InfLaurent p))) (p := p) B'
  rw [hfin] at hle
  have hcardB' : B'.card = d + 2 := le_antisymm
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (Finset.card_range _).le) 1))
    ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle)
  have hB'ind : IsPIndependent (⊥ : Subfield (InfLaurent p)) p B' := by
    rw [isPIndependent_iff_finrank, hfin, hcardB']
  -- Hence `p^{d+2} ≤ [E : E^p] = d`.
  have hBE : ∀ x ∈ B', x ∈ E := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hs
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hx
      exact InfLaurent.hullPiece_self_mem hE hs hy m
  have himg : (B'.subtype (· ∈ E)).image (algebraMap E (InfLaurent p)) = B' := by
    ext x
    simp only [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype, Finset.mem_image,
      Finset.mem_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hBE x hx⟩, hx, rfl⟩⟩
  have hind : IsPIndependent (⊥ : Subfield E) p (B'.subtype (· ∈ E)) := by
    refine IsPIndependent.of_image (K := InfLaurent p) ?_
    rw [himg]
    exact hB'ind
  have hcard : d ≤ (B'.subtype (· ∈ E)).card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hBE, hcardB']
    omega
  exact (Nat.lt_pow_self hp.out.one_lt).not_ge
    ((Nat.pow_le_pow_right hp.out.pos hcard).trans (IsPIndependent.pow_card_le hF hind))

/-- **Proposition 25.2.5**, the hull is an own-hull field: `C_K({s, y})` is the hull of a finite set. -/
theorem InfLaurent.isOwnHull_sepHull_hull :
    IsOwnHull p (sepHull p {InfLaurent.s p, hullExampleSeries p}) := by
  classical
  have h := Singularity.isOwnHull_sepHull (p := p)
    ({InfLaurent.s p, hullExampleSeries p} : Finset (InfLaurent p))
  rwa [Finset.coe_pair] at h

/-- **Proposition 25.2.5**, the hull `C_K({s, y})` has infinite `p`-degree. -/
theorem InfLaurent.not_isFFiniteField_sepHull_hull :
    ¬ IsFFiniteField (sepHull p {InfLaurent.s p, hullExampleSeries p}) p :=
  InfLaurent.not_isFFiniteField_of_isSeparablyPlaced_hull (sepHull_spec _).1.2
    (subset_sepHull _ (Set.mem_insert _ _)) (subset_sepHull _ (Set.mem_insert_of_mem _ rfl))

/-- **Proposition 25.2.5**, last claim. The set `{s, y}` lies in no `K_{B₀}` with `B₀ ⊆ K` finite and `p`-independent. -/
theorem InfLaurent.not_subset_pClosure_hull {B₀ : Finset (InfLaurent p)}
    (hB₀ : IsPIndependent (⊥ : Subfield (InfLaurent p)) p B₀) :
    ¬ ({InfLaurent.s p, hullExampleSeries p} : Set (InfLaurent p)) ⊆ pClosure p B₀ := fun h =>
  InfLaurent.not_isFFiniteField_of_isSeparablyPlaced_hull (isSeparablyPlaced_pClosure hB₀)
    (h (Set.mem_insert _ _)) (h (Set.mem_insert_of_mem _ rfl)) (isFFiniteField_pClosure hB₀)

variable (p) in
/-- **The question of Section 25.2 has a negative answer.** The hull `C_K({s, y})` is not F-finite (Proposition 25.2.5). -/
theorem not_questionHullExample : ¬ QuestionHullExample p :=
  InfLaurent.not_isFFiniteField_sepHull_hull

end Singularity
