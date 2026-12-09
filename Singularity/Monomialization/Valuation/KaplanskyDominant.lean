/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Singularity.Valuation.Kaplansky.Algebraic

/-!
# Kaplansky's uniqueness theorem: the dominant term is a power of `p`

The first lemmas of the proof of A.4.15 of Volume 10 of the handbook, Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A. Let `(a_ρ)` be a pseudo-Cauchy sequence of algebraic type in a valued field `(K, v)` of characteristic `p`, and `q` a monic polynomial of least degree `d` for which `v(q(a_ρ))` is not eventually constant (`Singularity.Kaplansky.IsMinimalPoly`). Write `q_[i]` for the Hasse derivatives of `q` and `β_i` for the eventual value of `v(q_[i](a_ρ))`. This file proves Lemmas 1 to 3 of the proof in the handbook, Kaplansky's Lemmas 8 and 9 [Kap42] in the form that the proof uses.

Valuations are multiplicative, as in `Singularity/Valuation/Kaplansky`, and the sequences are indexed by an order with successors. The additive term `β_i + i γ_ρ` of the book is the multiplicative term `β_i * γ_ρ ^ i` here, with `γ_ρ = gap v a ρ`, and the smallest additive term is the largest multiplicative one.

## Main results

* `Singularity.Monomialization.exists_eventually_dominant_hasseDeriv`: Lemma 1. For `f` whose Hasse derivatives of order at least `1` have eventually constant values, one term `β_h * γ_ρ ^ h` of the Taylor expansion eventually dominates, and it is the value of `f(a_{ρ+1}) - f(a_ρ)`.
* `Singularity.Monomialization.eventually_forall_mul_gap_pow_lt`: if moreover `v(f(a_ρ))` is eventually constant and nonzero, every term `β_j * γ_ρ ^ j` with `j ≥ 1` is eventually below it.
* `Singularity.Monomialization.valuation_aeval_sub_aeval_lt`: Lemma 2. For `g ≠ 0` of degree less than `d` and two limits `x, y` of `(a_ρ)` in an extension, `w(g(x) - g(y))` is below the eventual value of `v(g(a_ρ))`.
* `Singularity.Monomialization.eventually_mul_gap_pow_lt_of_not_dvd`: the comparison of the proof of Lemma 3(a). For `i = p^e m` with `p ∤ m` and `m ≥ 2` and `q_[i] ≠ 0`, the polynomial `q_[p^e]` is nonzero and `β_i * γ_ρ ^ (i - p^e) < β_{p^e}` eventually.
* `Singularity.Monomialization.exists_dominant_pow`: Lemma 3(a), Kaplansky's Lemma 9. The dominant index of `q` is a power of `p`.
* `Singularity.Monomialization.exists_valuation_aeval_lt`: Lemma 3(b). At a limit `x` of `(a_ρ)` in an extension, `w(q(x))` is eventually below the dominant term, in multiplicative notation.

## The proof

Lemma 1 is Kaplansky's Lemma 5 (`Singularity.Kaplansky.exists_eventually_dominant`) applied to the Taylor expansion of `f` at `a_ρ`. For Lemma 3(a), write a non-`p`-power index `h` as `p^e m` and put `g = q_[p^e]`. The composition rule gives `g_[h - p^e] = C(h, p^e) q_[h]`, and `C(p^e m, p^e) ≡ m` modulo `p` by Lucas' theorem, so this coefficient has value `1`. The terms of `g` are eventually below `v(g(a_ρ)) = β_{p^e}`, so `β_h γ_ρ^h < β_{p^e} γ_ρ^{p^e}`, which contradicts the dominance of `h`. Lemma 3(b): eventually `w(q(x) - q(a_ρ))` is the dominant term, which decreases strictly, so if `w(q(x))` were not below it from some index on, `v(q(a_ρ))` would be eventually constant.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemmas 5, 8 and 9 and Theorem 5.
-/

open Filter Polynomial

open Singularity.Kaplansky (evalVal gap HasseConst ValEventuallyConst IsMinimalPoly Extends evalVal_eq
  evalVal_C evalVal_mul evalVal_zero valEventuallyConst_C exists_eventually_dominant
  strictAnti_const_mul_pow eventually_lt_and_eq eval_hasseDeriv_natDegree)

namespace Singularity.Monomialization

section Arithmetic

/-- In characteristic `p`, a natural number that is nonzero in `K` has value `1`: it is a root of unity, by Fermat's little theorem. -/
theorem valuation_natCast_eq_one_of_ne_zero {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] {n : ℕ} (hn : (n : K) ≠ 0) : v (n : K) = 1 := by
  have hz : (n : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hn ((CharP.cast_eq_zero_iff K p n).2 h)
  have h1 : (n : K) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card_sub_one_eq_one hz)
    simpa using this
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have h3 : v (n : K) ^ (p - 1) = 1 := by rw [← map_pow, h1, map_one]
  rcases lt_trichotomy (v (n : K)) 1 with h | h | h
  · exact absurd h3 (pow_lt_one₀ zero_le h hp1).ne
  · exact h
  · exact absurd h3 (one_lt_pow₀ h hp1).ne'

/-- Lucas' theorem: `C(p^e m, p^e) ≡ m` modulo `p`, so it is nonzero in characteristic `p` if `p ∤ m`. -/
theorem natCast_choose_pow_mul_ne_zero (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {e m : ℕ} (hm : ¬ p ∣ m) : (((p ^ e * m).choose (p ^ e) : ℕ) : K) ≠ 0 := by
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e) (a := m) (b := 1)
  rw [mul_one, Nat.choose_one_right] at h
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hd
  exact hm (Nat.modEq_zero_iff_dvd.1 (h.symm.trans (Nat.modEq_zero_iff_dvd.2 hd)))

end Arithmetic

section Dominant

variable {ι K Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] [Field K]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {a : ι → K}

/-- **Lemma 1 of the proof of A.4.15, the dominant term.** Let `(a_ρ)` be pseudo-Cauchy, and let `f` have degree at least `1` with Hasse derivatives `f_[j]`, `j ≥ 1`, of eventually constant values `β_j`. There is `1 ≤ h ≤ deg f` with `β_h ≠ 0` such that eventually the term `β_h * γ_ρ ^ h` is strictly larger than every other term `β_j * γ_ρ ^ j`, and it is the value of `f(a_{ρ+1}) - f(a_ρ)`. -/
theorem exists_eventually_dominant_hasseDeriv (ha : Kaplansky.IsPseudoCauchy v a) {f : K[X]}
    (hf : 0 < f.natDegree) (hH : HasseConst v a f) :
    ∃ h ∈ Finset.Icc 1 f.natDegree, evalVal v a (hasseDeriv h f) ≠ 0 ∧ ∀ᶠ n in atTop,
      (∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ h →
        evalVal v a (hasseDeriv j f) * gap v a n ^ j <
          evalVal v a (hasseDeriv h f) * gap v a n ^ h) ∧
      v (f.eval (a (Order.succ n)) - f.eval (a n)) =
        evalVal v a (hasseDeriv h f) * gap v a n ^ h := by
  classical
  have hdI : f.natDegree ∈ Finset.Icc 1 f.natDegree := Finset.mem_Icc.2 ⟨hf, le_rfl⟩
  have hβd : evalVal v a (hasseDeriv f.natDegree f) ≠ 0 := by
    rw [evalVal_eq (Eventually.of_forall fun n => by rw [eval_hasseDeriv_natDegree]), ne_eq,
      map_eq_zero, leadingCoeff_eq_zero]
    exact ne_zero_of_natDegree_gt hf
  set S := (Finset.Icc 1 f.natDegree).filter fun k => evalVal v a (hasseDeriv k f) ≠ 0 with hS
  have hdS : f.natDegree ∈ S := Finset.mem_filter.2 ⟨hdI, hβd⟩
  obtain ⟨h, hhS, hev⟩ := exists_eventually_dominant ha.gap_strictAnti
    (fun k => evalVal v a (hasseDeriv k f)) ⟨_, hdS⟩ fun k hk => (Finset.mem_filter.1 hk).2
  have hhc : evalVal v a (hasseDeriv h f) ≠ 0 := (Finset.mem_filter.1 hhS).2
  have hhd : h ∈ Finset.Icc 1 f.natDegree := (Finset.mem_filter.1 hhS).1
  have hdom : ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ h →
      evalVal v a (hasseDeriv j f) * gap v a n ^ j <
        evalVal v a (hasseDeriv h f) * gap v a n ^ h := by
    filter_upwards [hev] with n hn j hj hne
    by_cases hcj : evalVal v a (hasseDeriv j f) = 0
    · rw [hcj, zero_mul]
      exact zero_lt_iff.2 (mul_ne_zero hhc (pow_ne_zero _ (ha.gap_ne_zero n)))
    · exact hn j (Finset.mem_filter.2 ⟨hj, hcj⟩) hne
  refine ⟨h, hhd, hhc, ?_⟩
  filter_upwards [hdom, (eventually_all_finset _).2 fun j hj => (hH j hj).eventually_eq] with
    n hn hβn
  refine ⟨hn, ?_⟩
  have hg : v (a (Order.succ n) - a n) = gap v a n := rfl
  rw [Singularity.valuation_eval_sub_eval_eq_of_dominant v f (a n) (a (Order.succ n)) hhd, hβn h hhd,
    hg]
  intro k hk hne
  rw [hβn k hk, hβn h hhd, hg]
  exact hn k hk hne

/-- **The terms are below the value.** Let `(a_ρ)` be pseudo-Cauchy, and let `f` and its Hasse derivatives of order at least `1` have eventually constant values along `(a_ρ)`, with `β = v(f(a_ρ)) ≠ 0` eventually. Then eventually `β_j * γ_ρ ^ j < β` for every `1 ≤ j ≤ deg f`. In additive notation, every term of order at least `1` of the Taylor expansion is eventually above the value of `f`. -/
theorem eventually_forall_mul_gap_pow_lt (ha : Kaplansky.IsPseudoCauchy v a) {f : K[X]}
    (hH : HasseConst v a f) (hf : ValEventuallyConst v a f) (hne : evalVal v a f ≠ 0) :
    ∀ᶠ n in atTop, ∀ j ∈ Finset.Icc 1 f.natDegree,
      evalVal v a (hasseDeriv j f) * gap v a n ^ j < evalVal v a f := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · refine Eventually.of_forall fun n j hj => ?_
    rw [h0, Finset.mem_Icc] at hj
    omega
  obtain ⟨h, hhd, hhc, hev⟩ := exists_eventually_dominant_hasseDeriv ha hpos hH
  have hh1 : h ≠ 0 := by have := (Finset.mem_Icc.1 hhd).1; omega
  have hlt := (eventually_lt_and_eq v (y := fun n => f.eval (a (Order.succ n)))
    (w := fun n => f.eval (a n)) (strictAnti_const_mul_pow ha.gap_strictAnti hhc hh1)
    (hev.mono fun n hn => hn.2) hf.eventually_eq
    ((tendsto_atTop_mono Order.le_succ tendsto_id).eventually hf.eventually_eq)).2
  filter_upwards [hev, hlt] with n hn hn' j hj
  rcases eq_or_ne j h with rfl | hjh
  · exact hn'
  · exact (hn.1 j hj hjh).trans hn'

variable {q : K[X]}

/-- **The comparison of Lemma 3(a).** Let `p` be the characteristic of `K`, let `i = p^e m` with `p ∤ m` and `m ≥ 2`, and let `q_[i] ≠ 0`. Then `q_[p^e] ≠ 0`, and eventually `β_i * γ_ρ ^ (i - p^e) < β_{p^e}`. In additive notation, `β_i + (i - p^e) γ_ρ > β_{p^e}`. -/
theorem eventually_mul_gap_pow_lt_of_not_dvd (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) {e m : ℕ} (hm : ¬ p ∣ m)
    (hm2 : 2 ≤ m) (hne : hasseDeriv (p ^ e * m) q ≠ 0) :
    hasseDeriv (p ^ e) q ≠ 0 ∧ ∀ᶠ n in atTop,
      evalVal v a (hasseDeriv (p ^ e * m) q) * gap v a n ^ (p ^ e * m - p ^ e) <
        evalVal v a (hasseDeriv (p ^ e) q) := by
  have hpe : 0 < p ^ e := pow_pos hp.out.pos e
  have hlt : p ^ e < p ^ e * m := lt_mul_of_one_lt_right hpe (by omega)
  have hd := hq.natDegree_pos
  have hC : (((p ^ e * m).choose (p ^ e) : ℕ) : K) ≠ 0 := natCast_choose_pow_mul_ne_zero K p hm
  have hcomp : hasseDeriv (p ^ e * m - p ^ e) (hasseDeriv (p ^ e) q) =
      C (((p ^ e * m).choose (p ^ e) : ℕ) : K) * hasseDeriv (p ^ e * m) q := by
    rw [Singularity.hasseDeriv_hasseDeriv_eq, Nat.sub_add_cancel hlt.le, Nat.choose_symm hlt.le,
      map_natCast]
  have hg0 : hasseDeriv (p ^ e) q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcomp
    exact hne ((mul_eq_zero.1 hcomp.symm).resolve_left (C_ne_zero.2 hC))
  have hgdeg : (hasseDeriv (p ^ e) q).natDegree < q.natDegree :=
    (natDegree_hasseDeriv_le q (p ^ e)).trans_lt (by omega)
  have hgc := hq.valEventuallyConst_of_lt _ hgdeg
  have hgv : evalVal v a (hasseDeriv (p ^ e) q) ≠ 0 := fun h => hg0 ((ha.evalVal_eq_zero_iff hgc).1 h)
  have hjI : p ^ e * m - p ^ e ∈ Finset.Icc 1 (hasseDeriv (p ^ e) q).natDegree := by
    refine Finset.mem_Icc.2 ⟨by omega, ?_⟩
    by_contra hgt
    push Not at hgt
    have h0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ hgt
    rw [hcomp] at h0
    exact hne ((mul_eq_zero.1 h0).resolve_left (C_ne_zero.2 hC))
  have hic := hq.valEventuallyConst_of_lt (hasseDeriv (p ^ e * m) q)
    ((natDegree_hasseDeriv_le q _).trans_lt (by omega))
  have heq : evalVal v a (hasseDeriv (p ^ e * m - p ^ e) (hasseDeriv (p ^ e) q)) =
      evalVal v a (hasseDeriv (p ^ e * m) q) := by
    rw [hcomp, evalVal_mul (valEventuallyConst_C _) hic, evalVal_C,
      valuation_natCast_eq_one_of_ne_zero v p hC, one_mul]
  refine ⟨hg0, ?_⟩
  filter_upwards [eventually_forall_mul_gap_pow_lt ha (hq.hasseConst_of_lt hgdeg) hgc hgv] with n hn
  rw [← heq]
  exact hn _ hjI

/-- **Lemma 3(a) of the proof of A.4.15, Kaplansky's Lemma 9.** In characteristic `p`, the dominant index of the minimal polynomial `q` in Lemma 1 is a power `p^k` of `p`: eventually `β_{p^k} * γ_ρ ^ (p^k)` is strictly larger than every other term `β_j * γ_ρ ^ j`, `1 ≤ j ≤ d`, and it is the value of `q(a_{ρ+1}) - q(a_ρ)`. -/
theorem exists_dominant_pow (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) :
    ∃ k, p ^ k ∈ Finset.Icc 1 q.natDegree ∧ evalVal v a (hasseDeriv (p ^ k) q) ≠ 0 ∧
      ∀ᶠ n in atTop,
        (∀ j ∈ Finset.Icc 1 q.natDegree, j ≠ p ^ k →
          evalVal v a (hasseDeriv j q) * gap v a n ^ j <
            evalVal v a (hasseDeriv (p ^ k) q) * gap v a n ^ (p ^ k)) ∧
        v (q.eval (a (Order.succ n)) - q.eval (a n)) =
          evalVal v a (hasseDeriv (p ^ k) q) * gap v a n ^ (p ^ k) := by
  obtain ⟨h, hhd, hhc, hev⟩ := exists_eventually_dominant_hasseDeriv ha hq.natDegree_pos
    hq.hasseConst
  have hh0 : h ≠ 0 := by have := (Finset.mem_Icc.1 hhd).1; omega
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh0 p hp.out.ne_one
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hhd hhc hev
    exact ⟨e, hhd, hhc, hev⟩
  exfalso
  have hm0 : m ≠ 0 := by rintro rfl; simp at hh0
  have hne : hasseDeriv (p ^ e * m) q ≠ 0 := fun h0 => hhc (by rw [h0, evalVal_zero])
  obtain ⟨-, hev'⟩ := eventually_mul_gap_pow_lt_of_not_dvd p ha hq hm (by omega) hne
  have hpe : 0 < p ^ e := pow_pos hp.out.pos e
  have hlt : p ^ e < p ^ e * m := lt_mul_of_one_lt_right hpe (by omega)
  have hpeI : p ^ e ∈ Finset.Icc 1 q.natDegree :=
    Finset.mem_Icc.2 ⟨hpe, hlt.le.trans (Finset.mem_Icc.1 hhd).2⟩
  obtain ⟨n, hn, hn'⟩ := (hev.and hev').exists
  have h1 := hn.1 _ hpeI hlt.ne
  have hgap : gap v a n ^ (p ^ e * m) = gap v a n ^ (p ^ e * m - p ^ e) * gap v a n ^ (p ^ e) := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  have h2 : evalVal v a (hasseDeriv (p ^ e * m) q) * gap v a n ^ (p ^ e * m) <
      evalVal v a (hasseDeriv (p ^ e) q) * gap v a n ^ (p ^ e) := by
    rw [hgap, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hn' (zero_lt_iff.2 (pow_ne_zero _ (ha.gap_ne_zero n)))
  exact lt_asymm h1 h2

variable {L : Type*} [Field L] [Algebra K L] {u : Valuation L Γ₀}

omit [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι] in
/-- The Hasse derivatives of the image of `g` in `L[X]`, at the image of `c`, have the values of those of `g` at `c`. -/
theorem valuation_eval_map_hasseDeriv (hu : Extends v u) (g : K[X]) (j : ℕ) (c : K) :
    u ((hasseDeriv j (g.map (algebraMap K L))).eval (algebraMap K L c)) =
      v ((hasseDeriv j g).eval c) := by
  rw [hasseDeriv_map, eval_map, eval₂_at_apply, hu]

/-- **Lemma 2 of the proof of A.4.15, the polynomials of smaller degree.** Let `(L, w)` extend `(K, v)`, let `g ≠ 0` have degree less than `d = deg q`, and let `x, y ∈ L` be limits of `(a_ρ)`. Then `w(g(x) - g(y))` is strictly below the eventual value of `v(g(a_ρ))`, which is `w(g(x))` and `w(g(y))` (`Singularity.Kaplansky.IsPseudoCauchy.valuation_aeval_eq_evalVal`). -/
theorem valuation_aeval_sub_aeval_lt (hu : Extends v u) (ha : Kaplansky.IsPseudoCauchy v a)
    (hq : IsMinimalPoly v a q) {g : K[X]} (hg : g.natDegree < q.natDegree) (hg0 : g ≠ 0) {x y : L}
    (hx : Kaplansky.IsPseudoLimit u (fun n => algebraMap K L (a n)) x)
    (hy : Kaplansky.IsPseudoLimit u (fun n => algebraMap K L (a n)) y) :
    u (aeval x g - aeval y g) < evalVal v a g := by
  have hH := hq.hasseConst_of_lt hg
  have hc := hq.valEventuallyConst_of_lt g hg
  have hne : evalVal v a g ≠ 0 := fun h => hg0 ((ha.evalVal_eq_zero_iff hc).1 h)
  obtain ⟨n, h1, h2⟩ := ((ha.eventually_valuation_aeval_sub_lt hu hx hH hc hne).and
    (ha.eventually_valuation_aeval_sub_lt hu hy hH hc hne)).exists
  rw [ha.valuation_aeval_eq_evalVal hu hx hH hc] at h1
  rw [ha.valuation_aeval_eq_evalVal hu hy hH hc] at h2
  have : aeval x g - aeval y g = (aeval x g - algebraMap K L (g.eval (a n))) -
      (aeval y g - algebraMap K L (g.eval (a n))) := by ring
  rw [this]
  exact u.map_sub_lt h1 h2

/-- **Lemma 3(b) of the proof of A.4.15.** Let `(L, w)` extend `(K, v)` and let `x ∈ L` be a limit of `(a_ρ)`. Then there is a power `p^k` of the characteristic with `q_[p^k] ≠ 0` such that eventually `w(q(x)) < β_{p^k} * γ_ρ ^ (p^k)`. In additive notation, `w(q(x)) > β_{p^k} + p^k γ_ρ` for all large `ρ`. -/
theorem exists_valuation_aeval_lt (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hu : Extends v u)
    (ha : Kaplansky.IsPseudoCauchy v a) (hq : IsMinimalPoly v a q) {x : L}
    (hx : Kaplansky.IsPseudoLimit u (fun n => algebraMap K L (a n)) x) :
    ∃ k, p ^ k ∈ Finset.Icc 1 q.natDegree ∧ evalVal v a (hasseDeriv (p ^ k) q) ≠ 0 ∧
      ∀ᶠ n in atTop, u (aeval x q) < evalVal v a (hasseDeriv (p ^ k) q) * gap v a n ^ (p ^ k) := by
  obtain ⟨k, hkd, hkc, hev⟩ := exists_dominant_pow p ha hq
  have hE := strictAnti_const_mul_pow ha.gap_strictAnti hkc (pow_ne_zero k hp.out.ne_zero)
  set Q := q.map (algebraMap K L) with hQ
  have hdeg : Q.natDegree = q.natDegree := natDegree_map_eq_of_injective (algebraMap K L).injective q
  have hx' := (ha.isPseudoLimit_map_iff hu).1 hx
  have hdiff : ∀ᶠ n in atTop, u (aeval x q - algebraMap K L (q.eval (a n))) =
      evalVal v a (hasseDeriv (p ^ k) q) * gap v a n ^ (p ^ k) := by
    filter_upwards [hev, (eventually_all_finset _).2 fun j hj => (hq.hasseConst j hj).eventually_eq]
      with n hn hβn
    have hkQ : p ^ k ∈ Finset.Icc 1 Q.natDegree := by rw [hdeg]; exact hkd
    rw [aeval_def, ← eval_map, ← hQ, show algebraMap K L (q.eval (a n)) =
        Q.eval (algebraMap K L (a n)) by rw [hQ, eval_map, eval₂_at_apply],
      valuation_eval_sub_eval_eq_of_dominant u Q _ x hkQ, valuation_eval_map_hasseDeriv hu,
      hβn _ hkd, hx' n]
    intro j hj hne
    rw [hdeg] at hj
    rw [valuation_eval_map_hasseDeriv hu, valuation_eval_map_hasseDeriv hu, hβn _ hj, hβn _ hkd,
      hx' n]
    exact hn.1 j hj hne
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdiff
  refine ⟨k, hkd, hkc, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  by_contra hle
  push Not at hle
  apply hq.not_valEventuallyConst
  refine ⟨u (aeval x q), eventually_atTop.2 ⟨Order.succ n, fun m hm => ?_⟩⟩
  have hnm : n < m := Order.succ_le_iff.1 hm
  have hEm : u (aeval x q - algebraMap K L (q.eval (a m))) < u (aeval x q) := by
    rw [hN m (hn.trans hnm.le)]
    exact (hE hnm).trans_le hle
  have : algebraMap K L (q.eval (a m)) =
      aeval x q - (aeval x q - algebraMap K L (q.eval (a m))) := by ring
  rw [← hu, this, u.map_sub_eq_of_lt_left hEm]

end Dominant

end Singularity.Monomialization
