/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Kaplansky
import Singularity.Monomialization.Valuation.KaplanskyDominant

/-!
# Kaplansky's uniqueness theorem: one step towards a root

Lemma 4 of the proof of A.4.15 of Volume 10 of the handbook, Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A. Let `(a_ρ)` be a pseudo-Cauchy sequence of algebraic type in a valued field `(K, v)` of characteristic `p`, with minimal polynomial `q` of degree `d` (`Singularity.Kaplansky.IsMinimalPoly`), and let `(L, w)` be an extension of `(K, v)` with the same value group that satisfies hypothesis A (`Singularity.Monomialization.SatisfiesHypothesisA`). Let `x ∈ L` be a limit of `(a_ρ)` with `q(x) ≠ 0` and put `δ = w(q(x))`. With `β_i` the eventual value of `v(q_[i](a_ρ))`, the radius `ε` of `δ` is the smallest element with `β_{p^k} ε^{p^k} ≤ δ` for all `k` (`Singularity.Monomialization.IsRadius`), in multiplicative notation. Lemma 4 finds `y` with `w(y) = ε` such that `x + y` is again a limit and `w(q(x + y)) < δ`. This file proves the estimates (i) to (iii) that the step uses.

Valuations are multiplicative, as in `Singularity/Valuation/Kaplansky`. The value group of `w` is the value group `W.ValueGroup` of the valuation subring `W` of `L`, and `v` takes values in it. In additive notation of the book, `ε` is the largest of the elements `ε_k` with `p^k ε_k = δ - β_{p^k}`.

## Main results

* `Singularity.Monomialization.exists_isRadius`: the radius exists when the value group is `p`-divisible.
* `Singularity.Monomialization.IsRadius.lt_of_lt`: the radius is a strictly monotone function of `δ`.
* `Singularity.Monomialization.infinite_residueField`: under hypothesis A the residue field is infinite.
* `Singularity.Monomialization.exists_le_valuation_sum`: over an infinite residue field, some `t` with `w(t) ≤ 1` gives `∑ e_j t^j` the largest value of its terms.
* `Singularity.Monomialization.IsRadius.lt_gap`: Lemma 4(i), the radius is below every gap.
* `Singularity.Monomialization.IsRadius.mul_pow_lt_of_not_dvd`: Lemma 4(ii), the estimate within the breadth. For `i = p^e m` with `p ∤ m` and `m ≥ 2` and `q_[i] ≠ 0`, `β_i ε^i < δ`.
* `Singularity.Monomialization.IsRadius.valuation_aeval_add_sub_le`: Lemma 4(iii). For `w(y) ≤ ε`, `x + y` is a limit and `w(q(x + y) - q(x)) ≤ δ`.

Lemma 4(iv), the step itself, is in `Singularity/Monomialization/Valuation/KaplanskyImprove.lean`.

## The proof

For (ii), take `c` of value `ε` and put `g = q_[p^e]`, of degree less than `d`. For `t` with `w(t) ≤ 1` the element `x + ct` is a limit, so `w(g(x + ct) - g(x)) < β_{p^e}` by Lemma 2 (`Singularity.Monomialization.valuation_aeval_sub_aeval_lt`). The Taylor coefficients of `g(x + cT) - g(x)` are `g_[j](x) c^j`, and the one of index `i - p^e` has value `β_i ε^{i - p^e}` by the composition rule. Since the residue field is infinite, some `t` makes the value of the sum the largest value of the coefficients. So `β_i ε^{i - p^e} < β_{p^e}`, and `β_i ε^i < β_{p^e} ε^{p^e} ≤ δ`. For (iii), every term of the Taylor expansion of `q(x + y) - q(x)` has value at most `β_i ε^i ≤ δ`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemmas 10 to 12 and Theorem 5.
-/

open Filter Polynomial

open Singularity.Kaplansky (evalVal gap IsMinimalPoly Extends evalVal_zero mul_lt_mul_of_ne_zero_left)

namespace Singularity.Monomialization

section Radius

variable {ι K Γ₀ : Type*} [LinearOrder ι] [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The radius of `δ`.** In multiplicative notation, `ε ≠ 0` is the smallest element with `β_{p^k} ε^{p^k} ≤ δ` for all powers `p^k` with `1 ≤ p^k ≤ deg q`, where `β_i` is the eventual value of `v(q_[i](a_ρ))`: these inequalities hold, and one of them is an equality with `β_{p^k} ≠ 0`. In additive notation of the book, `ε` is the largest of the elements `ε_k` with `p^k ε_k = δ - β_{p^k}`. -/
def IsRadius (v : Valuation K Γ₀) (a : ι → K) (q : K[X]) (p : ℕ) (δ ε : Γ₀) : Prop :=
  ε ≠ 0 ∧ (∀ k, p ^ k ∈ Finset.Icc 1 q.natDegree →
    evalVal v a (hasseDeriv (p ^ k) q) * ε ^ p ^ k ≤ δ) ∧
    ∃ k, p ^ k ∈ Finset.Icc 1 q.natDegree ∧ evalVal v a (hasseDeriv (p ^ k) q) ≠ 0 ∧
      evalVal v a (hasseDeriv (p ^ k) q) * ε ^ p ^ k = δ

variable {v : Valuation K Γ₀} {a : ι → K} {q : K[X]} {p : ℕ} {δ δ' ε ε' : Γ₀}

/-- The radius is a monotone function of `δ`. -/
theorem IsRadius.le_of_le (h : IsRadius v a q p δ ε) (h' : IsRadius v a q p δ' ε') (hδ : δ ≤ δ') :
    ε ≤ ε' := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hkd, hkc, hk⟩ := h'.2.2
  have hk0 : p ^ k ≠ 0 := by have := (Finset.mem_Icc.1 hkd).1; omega
  have h1 := mul_lt_mul_of_ne_zero_left hkc (pow_lt_pow_left₀ hlt zero_le hk0)
  rw [hk] at h1
  exact absurd ((h1.trans_le (h.2.1 k hkd)).trans_le hδ) (lt_irrefl _)

/-- The radius of `δ` is unique. -/
theorem IsRadius.eq (h : IsRadius v a q p δ ε) (h' : IsRadius v a q p δ ε') : ε = ε' :=
  le_antisymm (h.le_of_le h' le_rfl) (h'.le_of_le h le_rfl)

/-- The radius is a strictly monotone function of `δ`. -/
theorem IsRadius.lt_of_lt (h : IsRadius v a q p δ ε) (h' : IsRadius v a q p δ' ε') (hδ : δ < δ') :
    ε < ε' := by
  by_contra hle
  push Not at hle
  obtain ⟨k, hkd, -, hk⟩ := h'.2.2
  have h1 : evalVal v a (hasseDeriv (p ^ k) q) * ε' ^ p ^ k ≤
      evalVal v a (hasseDeriv (p ^ k) q) * ε ^ p ^ k :=
    mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hle _)
  rw [hk] at h1
  exact absurd ((h1.trans (h.2.1 k hkd)).trans_lt hδ) (lt_irrefl _)

/-- In a `p`-divisible group, every element has a `p^k`-th root. -/
theorem exists_pow_pow_eq {G : Type*} [Monoid G] (hdiv : ∀ γ : G, ∃ r : G, r ^ p = γ) (k : ℕ)
    (γ : G) : ∃ r : G, r ^ p ^ k = γ := by
  induction k generalizing γ with
  | zero => exact ⟨γ, by rw [pow_zero, pow_one]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih γ
    obtain ⟨s, hs⟩ := hdiv r
    exact ⟨s, by rw [pow_succ', pow_mul, hs, hr]⟩

/-- **The radius exists.** If the group of units of `Γ₀` is `p`-divisible, some power `p^k` with `1 ≤ p^k ≤ deg q` has `β_{p^k} ≠ 0`, and `δ ≠ 0`, then `δ` has a radius. -/
theorem exists_isRadius (hdiv : ∀ γ : Γ₀ˣ, ∃ r : Γ₀ˣ, r ^ p = γ)
    (hP : ∃ k, p ^ k ∈ Finset.Icc 1 q.natDegree ∧ evalVal v a (hasseDeriv (p ^ k) q) ≠ 0)
    (hδ : δ ≠ 0) : ∃ ε, IsRadius v a q p δ ε := by
  classical
  set S := (Finset.Icc 1 q.natDegree).filter
    fun i => (∃ k, p ^ k = i) ∧ evalVal v a (hasseDeriv i q) ≠ 0 with hS
  have hex : ∀ i ∈ S, ∃ r : Γ₀, r ≠ 0 ∧ evalVal v a (hasseDeriv i q) * r ^ i = δ := by
    intro i hi
    obtain ⟨-, ⟨k, rfl⟩, hβ⟩ := Finset.mem_filter.1 hi
    obtain ⟨r, hr⟩ := exists_pow_pow_eq hdiv k (Units.mk0 (δ / evalVal v a (hasseDeriv (p ^ k) q))
      (div_ne_zero hδ hβ))
    refine ⟨r, r.ne_zero, ?_⟩
    rw [← Units.val_pow_eq_pow_val, hr, Units.val_mk0, mul_comm, div_mul_cancel₀ δ hβ]
  choose! r hr0 hr using hex
  obtain ⟨k, hkd, hkc⟩ := hP
  have hkS : p ^ k ∈ S := Finset.mem_filter.2 ⟨hkd, ⟨k, rfl⟩, hkc⟩
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image r ⟨_, hkS⟩
  obtain ⟨hid, ⟨k', rfl⟩, hβ⟩ := Finset.mem_filter.1 hiS
  refine ⟨r (p ^ k'), hr0 _ hiS, fun j hj => ?_, k', hid, hβ, hr _ hiS⟩
  by_cases hj0 : evalVal v a (hasseDeriv (p ^ j) q) = 0
  · rw [hj0, zero_mul]
    exact zero_le
  have hjS : p ^ j ∈ S := Finset.mem_filter.2 ⟨hj, ⟨j, rfl⟩, hj0⟩
  rw [← hr _ hjS]
  exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hmin _ hjS) _)

variable [SuccOrder ι] {L : Type*} [Field L] [Algebra K L] {u : Valuation L Γ₀}

omit [LinearOrder ι] [SuccOrder ι] in
/-- The Taylor formula at `x` for a polynomial over `K`: for each `n ≥ deg g`, `g(x + y) = ∑_{0 ≤ j ≤ n} g_[j](x) y^j`. -/
theorem aeval_add_eq_sum (g : K[X]) {n : ℕ} (hn : g.natDegree ≤ n) (x y : L) :
    aeval (x + y) g = ∑ j ∈ Finset.Icc 0 n, aeval x (hasseDeriv j g) * y ^ j := by
  have hdeg : (g.map (algebraMap K L)).natDegree ≤ n := natDegree_map_le.trans hn
  simp only [aeval_def, ← eval_map]
  rw [Singularity.eval_eq_sum_hasseDeriv _ hdeg x (x + y), add_sub_cancel_left]
  simp only [hasseDeriv_map]

omit [LinearOrder ι] [SuccOrder ι] in
/-- The Taylor formula for the difference: `g(x + y) - g(x) = ∑_{1 ≤ j ≤ deg g} g_[j](x) y^j`. -/
theorem aeval_add_sub_aeval (g : K[X]) (x y : L) :
    aeval (x + y) g - aeval x g =
      ∑ j ∈ Finset.Icc 1 g.natDegree, aeval x (hasseDeriv j g) * y ^ j := by
  have hdeg : (g.map (algebraMap K L)).natDegree ≤ g.natDegree := natDegree_map_le
  simp only [aeval_def, ← eval_map]
  rw [Singularity.eval_sub_eval_eq_sum_hasseDeriv _ hdeg x (x + y), add_sub_cancel_left]
  simp only [hasseDeriv_map]

/-- If `x` is a limit of `(a_ρ)` and `u(y)` is below every gap, then `x + y` is a limit. -/
theorem isPseudoLimit_add [NoMaxOrder ι] (hu : Extends v u) (ha : Kaplansky.IsPseudoCauchy v a)
    {x y : L} (hx : Kaplansky.IsPseudoLimit u (fun n => algebraMap K L (a n)) x)
    (hy : ∀ n, u y < gap v a n) :
    Kaplansky.IsPseudoLimit u (fun n => algebraMap K L (a n)) (x + y) := by
  rw [ha.isPseudoLimit_map_iff hu] at hx ⊢
  intro n
  rw [add_sub_right_comm, u.map_add_eq_of_lt_left (by rw [hx n]; exact hy n), hx n]

/-- At a limit `x` of `(a_ρ)`, the Hasse derivatives `q_[i]`, `i ≥ 1`, of the minimal polynomial have the values `β_i`. -/
theorem valuation_aeval_hasseDeriv [NoMaxOrder ι] [Nonempty ι] (hu : Extends v u)
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) {x : L}
    (hx : Kaplansky.IsPseudoLimit u (fun n => algebraMap K L (a n)) x) {i : ℕ} (hi : 1 ≤ i) :
    u (aeval x (hasseDeriv i q)) = evalVal v a (hasseDeriv i q) := by
  have hlt : (hasseDeriv i q).natDegree < q.natDegree :=
    (natDegree_hasseDeriv_le q i).trans_lt (by have := hq.natDegree_pos; omega)
  exact ha.valuation_aeval_eq_evalVal hu hx (hq.hasseConst_of_lt hlt)
    (hq.valEventuallyConst_of_lt _ hlt)

end Radius

section Residue

variable {L : Type*} [Field L] {W : ValuationSubring L}

/-- An element of `W` with nonzero residue has value `1`. -/
theorem valuation_eq_one_of_residue_ne_zero {t : W} (h : IsLocalRing.residue W t ≠ 0) :
    W.valuation (t : L) = 1 :=
  (W.valuation_eq_one_iff t).1 ((IsLocalRing.residue_ne_zero_iff_isUnit t).1 h)

/-- An element of `W` with residue `0` has value less than `1`. -/
theorem valuation_lt_one_of_residue_eq_zero {t : W} (h : IsLocalRing.residue W t = 0) :
    W.valuation (t : L) < 1 :=
  (W.valuation_lt_one_iff t).1 ((IsLocalRing.residue_eq_zero_iff t).1 h)

/-- **Hypothesis A makes the residue field infinite.** By hypothesis A with `n = 1`, the map `x ↦ x^p - x` of the residue field onto itself is surjective. It sends `0` and `1` to `0`, which is impossible for a surjective map of a finite set to itself. -/
theorem infinite_residueField {p : ℕ} [hp : Fact p.Prime] (hA : SatisfiesHypothesisA W p) :
    Infinite (IsLocalRing.ResidueField W) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let f : IsLocalRing.ResidueField W → IsLocalRing.ResidueField W := fun x => x ^ p - x
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hA.2 1 le_rfl (fun _ => -1) (-y)
    refine ⟨x, ?_⟩
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, pow_one] at hx
    show x ^ p - x = y
    linear_combination hx
  have h01 : f 0 = f 1 := by simp [f, hp.out.ne_zero]
  exact zero_ne_one (Finite.injective_iff_surjective.2 hs h01)

/-- **Gauss's lemma for one value.** If the residue field of `W` is infinite, then for each finite family `e_j` there is `t ∈ W` such that `w(∑_j e_j t^j)` is at least each `w(e_j)`, in multiplicative notation. Choose `j_1` with `w(e_{j_1})` largest. The polynomial `∑_j (e_j / e_{j_1}) T^j` has coefficients in `W`, and its residue polynomial has the coefficient `1` at `j_1`, so it has a non-root `t̄` in the infinite residue field. A lift `t` of `t̄` makes `∑_j (e_j / e_{j_1}) t^j` a unit. -/
theorem exists_le_valuation_sum (hinf : Infinite (IsLocalRing.ResidueField W)) (s : Finset ℕ)
    (e : ℕ → L) : ∃ t ∈ W, ∀ j ∈ s, W.valuation (e j) ≤ W.valuation (∑ j ∈ s, e j * t ^ j) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, W.zero_mem, by simp⟩
  obtain ⟨j1, hj1, hmax⟩ := s.exists_max_image (fun j => W.valuation (e j)) hs
  by_cases h0 : e j1 = 0
  · refine ⟨0, W.zero_mem, fun j hj => (hmax j hj).trans ?_⟩
    rw [h0, map_zero]
    exact zero_le
  have hv0 : W.valuation (e j1) ≠ 0 := by rwa [Ne, map_eq_zero]
  have hmem : ∀ j ∈ s, e j / e j1 ∈ W := fun j hj => by
    rw [← W.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 hv0)).2 (hmax j hj)
  let c : ℕ → W := fun j => if h : j ∈ s then ⟨e j / e j1, hmem j h⟩ else 0
  have hc : ∀ j ∈ s, (c j : L) = e j / e j1 := fun j hj => by simp [c, hj]
  have hc1 : c j1 = 1 := Subtype.ext (by rw [hc j1 hj1, div_self h0]; rfl)
  set G : (IsLocalRing.ResidueField W)[X] :=
    ∑ j ∈ s, C (IsLocalRing.residue W (c j)) * X ^ j with hG
  have hGc : G.coeff j1 = 1 := by
    rw [hG, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq s j1]
    simp [hj1, hc1]
  have hG0 : G ≠ 0 := fun h => by
    rw [h, coeff_zero] at hGc
    exact zero_ne_one hGc
  obtain ⟨tb, htb⟩ := Infinite.exists_notMem_finset G.roots.toFinset
  have hev : G.eval tb ≠ 0 := fun h => htb (Multiset.mem_toFinset.2 ((mem_roots hG0).2 h))
  obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective tb
  have hres : IsLocalRing.residue W (∑ j ∈ s, c j * t ^ j) = G.eval (IsLocalRing.residue W t) := by
    rw [map_sum, hG, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, eval_mul, eval_C, eval_pow, eval_X]
  have h1 := valuation_eq_one_of_residue_ne_zero (hres ▸ hev)
  have hsum : ∑ j ∈ s, e j * (t : L) ^ j = e j1 * ((∑ j ∈ s, c j * t ^ j : W) : L) := by
    rw [← W.algebraMap_apply (∑ j ∈ s, c j * t ^ j), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, map_pow, W.algebraMap_apply, W.algebraMap_apply, hc j hj]
    field_simp
  refine ⟨t, t.2, fun j hj => ?_⟩
  rw [hsum, map_mul, h1, mul_one]
  exact hmax j hj

end Residue

section Step

variable {ι K L : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [Field L] [Algebra K L] {W : ValuationSubring L} {v : Valuation K W.ValueGroup} {a : ι → K}
  {q : K[X]} {p : ℕ} [hp : Fact p.Prime] [CharP K p] {x : L} {ε : W.ValueGroup}

omit [Algebra K L] in
/-- Under hypothesis A every `δ ≠ 0` has a radius, since the value group is `p`-divisible and some `β_{p^k}` is nonzero (`Singularity.Monomialization.exists_dominant_pow`). -/
theorem exists_isRadius_of_satisfiesHypothesisA (hA : SatisfiesHypothesisA W p)
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) {δ : W.ValueGroup}
    (hδ : δ ≠ 0) : ∃ ε, IsRadius v a q p δ ε := by
  obtain ⟨k, hkd, hkc, -⟩ := exists_dominant_pow p ha hq
  exact exists_isRadius hA.1 ⟨k, hkd, hkc⟩ hδ

/-- **Lemma 4(i) of the proof of A.4.15.** The radius of `w(q(x))` is below every gap: in additive notation, `ε > γ_ρ` for all `ρ`. -/
theorem IsRadius.lt_gap (hu : Extends v W.valuation) (ha : Kaplansky.IsPseudoCauchy v a)
    (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x)
    (hr : IsRadius v a q p (W.valuation (aeval x q)) ε) (n : ι) : ε < gap v a n := by
  obtain ⟨k, hkd, -, hev⟩ := exists_valuation_aeval_lt p hu ha hq hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  by_contra hle
  push Not at hle
  have hm := hN (max N n) (le_max_left _ _)
  have hg : gap v a (max N n) ≤ ε := (ha.gap_strictAnti.antitone (le_max_right _ _)).trans hle
  have h1 : evalVal v a (hasseDeriv (p ^ k) q) * gap v a (max N n) ^ p ^ k ≤
      evalVal v a (hasseDeriv (p ^ k) q) * ε ^ p ^ k :=
    mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hg _)
  exact absurd (hm.trans_le (h1.trans (hr.2.1 k hkd))) (lt_irrefl _)

/-- **Lemma 4(ii) of the proof of A.4.15, the estimate within the breadth.** Let `i = p^e m` with `p ∤ m`, `m ≥ 2` and `q_[i] ≠ 0`. Then `β_i ε^i < w(q(x))`. In additive notation, `β_i + i ε > δ`. -/
theorem IsRadius.mul_pow_lt_of_not_dvd (hinf : Infinite (IsLocalRing.ResidueField W))
    (hu : Extends v W.valuation) (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x)
    (hr : IsRadius v a q p (W.valuation (aeval x q)) ε) {e m : ℕ} (hm : ¬ p ∣ m) (hm2 : 2 ≤ m)
    (hne : hasseDeriv (p ^ e * m) q ≠ 0) :
    evalVal v a (hasseDeriv (p ^ e * m) q) * ε ^ (p ^ e * m) < W.valuation (aeval x q) := by
  have hpe : 0 < p ^ e := pow_pos hp.out.pos e
  have hlt : p ^ e < p ^ e * m := lt_mul_of_one_lt_right hpe (by omega)
  obtain ⟨hg0, -⟩ := eventually_mul_gap_pow_lt_of_not_dvd p ha hq hm hm2 hne
  have hC : (((p ^ e * m).choose (p ^ e) : ℕ) : K) ≠ 0 := natCast_choose_pow_mul_ne_zero K p hm
  have hcomp : hasseDeriv (p ^ e * m - p ^ e) (hasseDeriv (p ^ e) q) =
      C (((p ^ e * m).choose (p ^ e) : ℕ) : K) * hasseDeriv (p ^ e * m) q := by
    rw [Singularity.hasseDeriv_hasseDeriv_eq, Nat.sub_add_cancel hlt.le, Nat.choose_symm hlt.le,
      map_natCast]
  have hid : p ^ e * m ≤ q.natDegree := by
    by_contra h
    exact hne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
  have hpeI : p ^ e ∈ Finset.Icc 1 q.natDegree := Finset.mem_Icc.2 ⟨hpe, by omega⟩
  have hgdeg : (hasseDeriv (p ^ e) q).natDegree < q.natDegree :=
    (natDegree_hasseDeriv_le q (p ^ e)).trans_lt (by omega)
  have hjI : p ^ e * m - p ^ e ∈ Finset.Icc 1 (hasseDeriv (p ^ e) q).natDegree := by
    refine Finset.mem_Icc.2 ⟨by omega, ?_⟩
    by_contra hgt
    push Not at hgt
    have h0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt
    rw [hcomp] at h0
    exact hne ((mul_eq_zero.1 h0).resolve_left (C_ne_zero.2 hC))
  have hval : W.valuation (aeval x (hasseDeriv (p ^ e * m - p ^ e) (hasseDeriv (p ^ e) q))) =
      evalVal v a (hasseDeriv (p ^ e * m) q) := by
    rw [hcomp, map_mul, aeval_C, map_mul, hu, valuation_natCast_eq_one_of_ne_zero v p hC, one_mul,
      valuation_aeval_hasseDeriv hu ha hq hx (by omega)]
  obtain ⟨c, hc⟩ := W.valuation_surjective ε
  obtain ⟨t, htW, hle⟩ := exists_le_valuation_sum hinf
    (Finset.Icc 1 (hasseDeriv (p ^ e) q).natDegree)
    (fun j => aeval x (hasseDeriv j (hasseDeriv (p ^ e) q)) * c ^ j)
  have hct : W.valuation (c * t) ≤ ε := by
    rw [map_mul, hc]
    exact mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff t).2 htW)
  have hy := isPseudoLimit_add hu ha hx fun n => hct.trans_lt (hr.lt_gap hu ha hq hx n)
  have hlt2 := valuation_aeval_sub_aeval_lt hu ha hq hgdeg hg0 hy hx
  have h1 : W.valuation (aeval x (hasseDeriv (p ^ e * m - p ^ e) (hasseDeriv (p ^ e) q)) *
      c ^ (p ^ e * m - p ^ e)) ≤ W.valuation (∑ j ∈ Finset.Icc 1 (hasseDeriv (p ^ e) q).natDegree,
        aeval x (hasseDeriv j (hasseDeriv (p ^ e) q)) * c ^ j * t ^ j) := hle _ hjI
  have hS : ∑ j ∈ Finset.Icc 1 (hasseDeriv (p ^ e) q).natDegree,
      aeval x (hasseDeriv j (hasseDeriv (p ^ e) q)) * c ^ j * t ^ j =
        aeval (x + c * t) (hasseDeriv (p ^ e) q) - aeval x (hasseDeriv (p ^ e) q) := by
    rw [aeval_add_sub_aeval]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [map_mul, map_pow, hc, hval, hS] at h1
  have hkey := h1.trans_lt hlt2
  calc evalVal v a (hasseDeriv (p ^ e * m) q) * ε ^ (p ^ e * m)
      = evalVal v a (hasseDeriv (p ^ e * m) q) * ε ^ (p ^ e * m - p ^ e) * ε ^ p ^ e := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
    _ < evalVal v a (hasseDeriv (p ^ e) q) * ε ^ p ^ e :=
        mul_lt_mul_of_pos_right hkey (zero_lt_iff.2 (pow_ne_zero _ hr.1))
    _ ≤ _ := hr.2.1 e hpeI

/-- **Lemma 4(ii), the inequality.** At the radius `ε` of `w(q(x))`, `β_i ε^i ≤ w(q(x))` for every `1 ≤ i ≤ deg q`. In additive notation, `β_i + i ε ≥ δ`. -/
theorem IsRadius.mul_pow_le (hinf : Infinite (IsLocalRing.ResidueField W))
    (hu : Extends v W.valuation) (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x)
    (hr : IsRadius v a q p (W.valuation (aeval x q)) ε) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 q.natDegree) :
    evalVal v a (hasseDeriv i q) * ε ^ i ≤ W.valuation (aeval x q) := by
  have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0 p hp.out.ne_one
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hi ⊢
    exact hr.2.1 e hi
  by_cases hne : hasseDeriv (p ^ e * m) q = 0
  · rw [hne, evalVal_zero, zero_mul]
    exact zero_le
  have hm0 : m ≠ 0 := by rintro rfl; simp at hi0
  exact (hr.mul_pow_lt_of_not_dvd hinf hu ha hq hx hm (by omega) hne).le

/-- **Lemma 4(ii), the case of equality.** If `β_i ε^i = w(q(x)) ≠ 0` for some `1 ≤ i ≤ deg q`, then `i` is a power of `p`. -/
theorem IsRadius.exists_eq_pow (hinf : Infinite (IsLocalRing.ResidueField W))
    (hu : Extends v W.valuation) (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x)
    (hr : IsRadius v a q p (W.valuation (aeval x q)) ε) (hδ : W.valuation (aeval x q) ≠ 0)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 q.natDegree)
    (heq : evalVal v a (hasseDeriv i q) * ε ^ i = W.valuation (aeval x q)) : ∃ k, i = p ^ k := by
  have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.1 hi).1; omega
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0 p hp.out.ne_one
  by_cases hm1 : m = 1
  · exact ⟨e, by rw [hm1, mul_one]⟩
  by_cases hne : hasseDeriv (p ^ e * m) q = 0
  · rw [hne, evalVal_zero, zero_mul] at heq
    exact absurd heq.symm hδ
  have hm0 : m ≠ 0 := by rintro rfl; simp at hi0
  exact absurd heq (hr.mul_pow_lt_of_not_dvd hinf hu ha hq hx hm (by omega) hne).ne

/-- **Lemma 4(iii) of the proof of A.4.15.** If `w(y) ≤ ε` in multiplicative notation, then `x + y` is a limit of `(a_ρ)` and `w(q(x + y) - q(x)) ≤ w(q(x))`. -/
theorem IsRadius.valuation_aeval_add_sub_le (hinf : Infinite (IsLocalRing.ResidueField W))
    (hu : Extends v W.valuation) (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q)
    (hx : Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) x)
    (hr : IsRadius v a q p (W.valuation (aeval x q)) ε) {y : L} (hy : W.valuation y ≤ ε) :
    Kaplansky.IsPseudoLimit W.valuation (fun n => algebraMap K L (a n)) (x + y) ∧
      W.valuation (aeval (x + y) q - aeval x q) ≤ W.valuation (aeval x q) := by
  refine ⟨isPseudoLimit_add hu ha hx fun n => hy.trans_lt (hr.lt_gap hu ha hq hx n), ?_⟩
  rw [aeval_add_sub_aeval]
  refine W.valuation.map_sum_le fun i hi => ?_
  rw [map_mul, map_pow, valuation_aeval_hasseDeriv hu ha hq hx (Finset.mem_Icc.1 hi).1]
  exact (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy _)).trans
    (hr.mul_pow_le hinf hu ha hq hx hi)

end Step

end Singularity.Monomialization
