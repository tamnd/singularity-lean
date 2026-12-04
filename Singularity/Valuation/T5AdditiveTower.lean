/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Field

/-!
# Towers of contracting additive polynomials

This file is part of the Lean work on Target T5 of the milestone HR3 (milestone S13, issue #678), box G8. It proves Theorem 9.13.1 (additive towers), parts 1 to 5, of Volume 9 of the handbook.

Let `V` be a valued field of characteristic `p` with real values. For each `n` let `φ_n(Y) = Y ^ q_n - ∑_{i < e_n} c_{n,i} Y ^ (p ^ i)` with `q_n = p ^ e_n`, `e_n ≥ 1`, and with coefficients of value at least `β > 0`. A tower is a sequence `(s_n)` with `s_n = φ_n(s_{n+1})`. Under the conditions (V1) and (V2) on `V`, the theorem shows that each `s_n` is integral, that `s_n` is near an element of the residue subfield `k`, that `s_n` lies in each closed subfield that contains `k` and all `c_{n,i}`, and that the tower is fixed by the residue of `s_0`. If `V` is complete and `k` is perfect, then for each residue there is a tower.

## The form of the statements

* A valued field with real values is a field with a nonarchimedean absolute value. So the file uses a normed field `V` with an ultrametric norm (`[NormedField V] [IsUltrametricDist V]`). The value `ν(x)` of the handbook corresponds to `‖x‖ = exp(-ν(x))`. So `ν(x) ≥ 0` is `‖x‖ ≤ 1`, `ν(x) > 0` is `‖x‖ < 1`, and `ν(x) ≥ β` is `‖x‖ ≤ r` with `r = exp(-β)`. The topology of `V` is the valuation topology, so closures and completeness are those of the handbook.
* The real number `β > 0` becomes a real number `r < 1`, and the condition `ν(c_{n,i}) ≥ β` becomes `‖c n i‖ ≤ r`. The structure `IsContracting e c r` collects `r < 1`, `e n ≥ 1` and `‖c n i‖ ≤ r` for `i < e n`.
* The polynomial `φ_n` is the map `phi p (e n) (c n)` on `V`. It is `T5Isoclinic.additivePoly p (e n) (-c n)` of `Singularity/Valuation/T5Isoclinic.lean` as a map, with the opposite sign of the lower coefficients. The file does not import `T5Isoclinic`, so that it depends only on Mathlib.
* (V1) is `CondV1 V p`: if `x ≠ 0` and for each `j` there is `y` with `‖x‖ = ‖y‖ ^ (p ^ j)`, then `‖x‖ = 1`. This is `⋂_j p^j Δ = 0` in multiplicative form.
* (V2) is `CondV2 k`: each element of the subfield `k` has the norm at most `1`, and for each `x` with `‖x‖ ≤ 1` there is `a ∈ k` with `‖x - a‖ < 1`. So `k` lies in the valuation ring and maps onto the residue field. Two elements `x` and `y` with `‖x‖, ‖y‖ ≤ 1` have the same residue if and only if `‖x - y‖ < 1`.
* In part 2 the handbook takes the element `a_n ∈ k` with the residue of `s_n`. The file takes any sequence `a` with `a n ∈ k` and `‖s n - a n‖ < 1`. Such a sequence exists by `IsTower.exists_residue`, and it is unique by `residue_unique`.
* In part 3 the field `N` is a `Subfield V` with `IsClosed (N : Set V)`. The field `k(c_{n,i})` is `coeffField k e c`, and its closure is `(coeffField k e c).topologicalClosure`.
* In part 5 completeness is `[CompleteSpace V]`, and `k` is perfect in the form `∀ a ∈ k, ∃ b ∈ k, b ^ p = a`. In characteristic `p` this says that the Frobenius map of `k` is onto. The conclusion gives `ν(s_0 - b) ≥ β`, as in the proof of the handbook, so `s_0` has the residue of `b`.

## Main results

* `IsTower.norm_le_one`: Theorem 9.13.1, part 1.
* `IsTower.residue_eq_pow` and `IsTower.norm_sub_residue_le`: Theorem 9.13.1, part 2.
* `IsTower.exists_approx`, `IsTower.mem_closure`, `IsTower.mem_of_isClosed` and `IsTower.mem_topologicalClosure`: Theorem 9.13.1, part 3.
* `IsTower.eq_of_norm_sub_lt_one`: Theorem 9.13.1, part 4.
* `exists_isTower`: Theorem 9.13.1, part 5.

## What is not proved

* Corollary 9.13.2 and the rest of Section 9.13 of the handbook are not proved here.
* The file does not prove that the data of Target T5 satisfy (V1) and (V2). Part 4 of Theorem 9.5.32 of the handbook, which uses Theorem 9.13.1, is not proved. Box G8, Target T5 and `Res(p, 4)` are not proved.

## References

* The handbook, Volume 9, Theorem 9.13.1.
* The plan of Target T5 (issue #678): box G8.
-/

open Filter Topology

namespace Singularity

namespace T5AdditiveTower

section Defs

variable {V : Type*} [NormedField V]

/-- **The additive polynomial** `φ(Y) = Y ^ (p ^ e) - ∑_{i < e} c i Y ^ (p ^ i)` of Theorem 9.13.1 (Volume 9), as a map on `V`. Only the values `c i` with `i < e` are used. -/
def phi (p e : ℕ) (c : ℕ → V) (y : V) : V :=
  y ^ (p ^ e) - ∑ i ∈ Finset.range e, c i * y ^ (p ^ i)

/-- **A tower** for `(φ_n)` (Volume 9, Theorem 9.13.1). The sequence `s` has `s n = φ_n (s (n + 1))` for each `n`, with `φ_n = phi p (e n) (c n)`. -/
def IsTower (p : ℕ) (e : ℕ → ℕ) (c : ℕ → ℕ → V) (s : ℕ → V) : Prop :=
  ∀ n, s n = phi p (e n) (c n) (s (n + 1))

variable (V) in
/-- **The condition (V1)** (Volume 9, Theorem 9.13.1). A value that is divisible by each power of `p` in the value group is `0`. In multiplicative form: if `x ≠ 0` and for each `j` there is `y` with `‖x‖ = ‖y‖ ^ (p ^ j)`, then `‖x‖ = 1`. -/
def CondV1 (p : ℕ) : Prop :=
  ∀ x : V, x ≠ 0 → (∀ j : ℕ, ∃ y : V, ‖x‖ = ‖y‖ ^ (p ^ j)) → ‖x‖ = 1

/-- **The condition (V2)** (Volume 9, Theorem 9.13.1). The subfield `k` lies in the valuation ring, and it maps onto the residue field: each `x` with `‖x‖ ≤ 1` has some `a ∈ k` with `‖x - a‖ < 1`. -/
def CondV2 (k : Subfield V) : Prop :=
  (∀ a ∈ k, ‖a‖ ≤ 1) ∧ ∀ x : V, ‖x‖ ≤ 1 → ∃ a ∈ k, ‖x - a‖ < 1

/-- **Contracting coefficients** (Volume 9, Theorem 9.13.1). The real number `r < 1` is `exp(-β)` for the number `β > 0` of the handbook. Each `e n` is at least `1`, and each coefficient `c n i` with `i < e n` has `‖c n i‖ ≤ r`, that is `ν(c n i) ≥ β`. -/
structure IsContracting (e : ℕ → ℕ) (c : ℕ → ℕ → V) (r : ℝ) : Prop where
  /-- The bound is less than `1`, that is `β > 0`. -/
  lt_one : r < 1
  /-- Each exponent `e n` is at least `1`. -/
  one_le : ∀ n, 1 ≤ e n
  /-- Each coefficient has the norm at most `r`. -/
  norm_le : ∀ n, ∀ i < e n, ‖c n i‖ ≤ r

/-- **The field of the coefficients** `k(c_{n,i} : n ≥ 0, i < e_n)` (Volume 9, Theorem 9.13.1, parts 3 and 5). -/
def coeffField (k : Subfield V) (e : ℕ → ℕ) (c : ℕ → ℕ → V) : Subfield V :=
  Subfield.closure ((k : Set V) ∪ {x | ∃ n i, i < e n ∧ c n i = x})

/-- The field `k` lies in the field of the coefficients. -/
theorem le_coeffField {k : Subfield V} {e : ℕ → ℕ} {c : ℕ → ℕ → V} : k ≤ coeffField k e c :=
  fun _ hx => Subfield.subset_closure (Set.mem_union_left _ hx)

/-- Each coefficient lies in the field of the coefficients. -/
theorem coeff_mem_coeffField {k : Subfield V} {e : ℕ → ℕ} {c : ℕ → ℕ → V} {n i : ℕ}
    (hi : i < e n) : c n i ∈ coeffField k e c :=
  Subfield.subset_closure
    (Set.mem_union_right _ (show ∃ n' i', i' < e n' ∧ c n' i' = c n i from ⟨n, i, hi, rfl⟩))

/-- The map `φ` sends a subfield that contains the coefficients to itself. -/
theorem phi_mem {N : Subfield V} {p e : ℕ} {c : ℕ → V} (hc : ∀ i < e, c i ∈ N) {y : V}
    (hy : y ∈ N) : phi p e c y ∈ N :=
  N.sub_mem (N.pow_mem hy _)
    (N.sum_mem fun i hi => N.mul_mem (hc i (Finset.mem_range.1 hi)) (N.pow_mem hy _))

/-- The map `φ` is continuous. -/
theorem continuous_phi (p e : ℕ) (c : ℕ → V) : Continuous (phi p e c) := by
  show Continuous fun y : V => y ^ (p ^ e) - ∑ i ∈ Finset.range e, c i * y ^ (p ^ i)
  exact (continuous_pow _).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow _))

/-- The bound `r` is not negative. -/
theorem IsContracting.nonneg {e : ℕ → ℕ} {c : ℕ → ℕ → V} {r : ℝ} (h : IsContracting e c r) :
    0 ≤ r :=
  (norm_nonneg _).trans (h.norm_le 0 0 (h.one_le 0))

/-- **Repeated division by `p`** (Volume 9, Theorem 9.13.1, proof of parts 1 and 2). Let `P` be a property of the indices, and let `P n` give `P (n + 1)` and `‖t n‖ = ‖t (n + 1)‖ ^ (p ^ e n)` with `e n ≥ 1`. If `P n` holds, then `‖t n‖` is a `p ^ j`-th power of a norm for each `j`. -/
theorem exists_pow_of_descent {p : ℕ} {e : ℕ → ℕ} (he : ∀ n, 1 ≤ e n) {P : ℕ → Prop}
    {t : ℕ → V} (h : ∀ n, P n → P (n + 1) ∧ ‖t n‖ = ‖t (n + 1)‖ ^ (p ^ e n)) :
    ∀ j n, P n → ∃ y : V, ‖t n‖ = ‖y‖ ^ (p ^ j) := by
  intro j
  induction j with
  | zero => exact fun n _ => ⟨t n, by rw [pow_zero, pow_one]⟩
  | succ j ih =>
    intro n hn
    obtain ⟨hn1, heq⟩ := h n hn
    obtain ⟨y, hy⟩ := ih (n + 1) hn1
    refine ⟨y ^ (p ^ (e n - 1)), ?_⟩
    have := he n
    have hexp : p ^ (e n - 1) * p ^ (j + 1) = p ^ j * p ^ e n := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [heq, hy, norm_pow, ← pow_mul, ← pow_mul, hexp]

/-- **The use of (V1)** (Volume 9, Theorem 9.13.1, proof of parts 1 and 2). In the situation of `exists_pow_of_descent`, (V1) gives `‖t n‖ = 1` for `t n ≠ 0`. -/
theorem norm_eq_one_of_descent {p : ℕ} (hV1 : CondV1 V p) {e : ℕ → ℕ} (he : ∀ n, 1 ≤ e n)
    {P : ℕ → Prop} {t : ℕ → V} (h : ∀ n, P n → P (n + 1) ∧ ‖t n‖ = ‖t (n + 1)‖ ^ (p ^ e n))
    {n : ℕ} (hn : P n) (ht : t n ≠ 0) : ‖t n‖ = 1 :=
  hV1 (t n) ht fun j => exists_pow_of_descent he h j n hn

section Additive

variable {p : ℕ} [Fact p.Prime] [CharP V p]

/-- **The map `φ` is additive** (Volume 9, Theorem 9.13.1, proof). In characteristic `p` the map `Y ↦ Y ^ (p ^ i)` is additive, so `φ(y + z) = φ(y) + φ(z)`. -/
theorem phi_add (e : ℕ) (c : ℕ → V) (y z : V) :
    phi p e c (y + z) = phi p e c y + phi p e c z := by
  simp only [phi, add_pow_char_pow, mul_add, Finset.sum_add_distrib]
  ring

/-- The map `φ` takes differences to differences. -/
theorem phi_sub (e : ℕ) (c : ℕ → V) (y z : V) :
    phi p e c (y - z) = phi p e c y - phi p e c z := by
  rw [eq_sub_iff_add_eq, ← phi_add, sub_add_cancel]

/-- **The difference of two towers is a tower** (Volume 9, Theorem 9.13.1, proof of part 4). -/
theorem IsTower.sub {e : ℕ → ℕ} {c : ℕ → ℕ → V} {s s' : ℕ → V} (hs : IsTower p e c s)
    (hs' : IsTower p e c s') : IsTower p e c fun n => s n - s' n := by
  intro n
  show s n - s' n = phi p (e n) (c n) (s (n + 1) - s' (n + 1))
  rw [phi_sub, ← hs n, ← hs' n]

end Additive

end Defs

section Ultra

variable {V : Type*} [NormedField V] [IsUltrametricDist V]

/-- The ultrametric inequality for a difference. -/
theorem ultra_norm_sub_le (x y : V) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- In an ultrametric field, `‖y‖ < ‖x‖` gives `‖x + y‖ = ‖x‖`. -/
theorem ultra_norm_add_eq {x y : V} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

/-- **The residue representative is unique** (Volume 9, Theorem 9.13.1, proof). Let each element of `k` have the norm at most `1`. If `a, a' ∈ k` both have the residue of `x`, then `a = a'`. A nonzero element of `k` has the norm `1`, because its inverse also lies in `k`. -/
theorem residue_unique {k : Subfield V} (hk : ∀ a ∈ k, ‖a‖ ≤ 1) {x a a' : V} (ha : a ∈ k)
    (ha' : a' ∈ k) (hxa : ‖x - a‖ < 1) (hxa' : ‖x - a'‖ < 1) : a = a' := by
  by_contra hne
  have hd : a - a' ≠ 0 := sub_ne_zero.2 hne
  have hlt : ‖a - a'‖ < 1 := by
    rw [show a - a' = (x - a') - (x - a) by ring]
    exact (ultra_norm_sub_le _ _).trans_lt (max_lt hxa' hxa)
  have hinv : ‖(a - a')⁻¹‖ ≤ 1 := hk _ (k.inv_mem (k.sub_mem ha ha'))
  have h1 : ‖a - a'‖ * ‖(a - a')⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ hd, norm_one]
  nlinarith [norm_nonneg (a - a'), norm_nonneg (a - a')⁻¹]

variable {p : ℕ} [Fact p.Prime]

/-- **The lower terms** (Volume 9, Theorem 9.13.1, proof). If `‖c i‖ ≤ r` for `i < e` and `‖y‖ ≤ 1`, then the sum of the lower terms of `φ(y)` has the norm at most `r ‖y‖`. -/
theorem norm_lower_le {e : ℕ} {c : ℕ → V} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i < e, ‖c i‖ ≤ r)
    {y : V} (hy : ‖y‖ ≤ 1) : ‖∑ i ∈ Finset.range e, c i * y ^ (p ^ i)‖ ≤ r * ‖y‖ := by
  have hp : p.Prime := Fact.out
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr (norm_nonneg y))
    fun i hi => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hc i (Finset.mem_range.1 hi))
    (pow_le_of_le_one (norm_nonneg y) hy (pow_ne_zero _ hp.ne_zero))
    (pow_nonneg (norm_nonneg y) _) hr

/-- **The map `φ` contracts** (Volume 9, Theorem 9.13.1, proof of part 3). If `e ≥ 1`, `‖c i‖ ≤ r ≤ 1` for `i < e` and `‖w‖ ≤ r`, then `‖φ(w)‖ ≤ r ‖w‖`. In additive notation, `ν(w) ≥ jβ` with `j ≥ 1` gives `ν(φ(w)) ≥ (j + 1)β`. -/
theorem norm_phi_le {e : ℕ} (he : 1 ≤ e) {c : ℕ → V} {r : ℝ} (hc : ∀ i < e, ‖c i‖ ≤ r)
    (hr1 : r ≤ 1) {w : V} (hw : ‖w‖ ≤ r) : ‖phi p e c w‖ ≤ r * ‖w‖ := by
  have hp : p.Prime := Fact.out
  have hr : 0 ≤ r := (norm_nonneg w).trans hw
  have hw1 : ‖w‖ ≤ 1 := hw.trans hr1
  have h2 : 2 ≤ p ^ e :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  rw [phi]
  refine (ultra_norm_sub_le _ _).trans (max_le ?_ (norm_lower_le hr hc hw1))
  rw [norm_pow]
  calc ‖w‖ ^ (p ^ e) ≤ ‖w‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg w) hw1 h2
    _ = ‖w‖ * ‖w‖ := sq _
    _ ≤ r * ‖w‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg w)

/-- **The leading term** (Volume 9, Theorem 9.13.1, proof of part 2). If `‖c i‖ ≤ r` for `i < e` and `‖y‖ ≤ 1`, then `‖y ^ (p ^ e) - φ(y)‖ ≤ r`. -/
theorem norm_pow_sub_phi_le {e : ℕ} {c : ℕ → V} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i < e, ‖c i‖ ≤ r)
    {y : V} (hy : ‖y‖ ≤ 1) : ‖y ^ (p ^ e) - phi p e c y‖ ≤ r := by
  rw [phi, sub_sub_cancel]
  exact (norm_lower_le hr hc hy).trans (mul_le_of_le_one_right hr hy)

/-- The map `φ` sends the valuation ring to itself if its coefficients lie in the valuation ring. -/
theorem norm_phi_le_one {e : ℕ} {c : ℕ → V} (hc : ∀ i < e, ‖c i‖ ≤ 1) {y : V} (hy : ‖y‖ ≤ 1) :
    ‖phi p e c y‖ ≤ 1 := by
  rw [phi]
  refine (ultra_norm_sub_le _ _).trans (max_le ?_ ((norm_lower_le zero_le_one hc hy).trans ?_))
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg y) hy
  · rw [one_mul]
    exact hy

variable {e : ℕ → ℕ} {c : ℕ → ℕ → V} {r : ℝ} {k : Subfield V} {s : ℕ → V}

/-- **The members of a tower are integral** (Volume 9, Theorem 9.13.1, part 1). Under (V1), each member of a tower has `‖s n‖ ≤ 1`, that is `ν(s_n) ≥ 0`. If `‖s n‖ > 1`, then `‖s (n + 1)‖ > 1` and `‖s n‖ = ‖s (n + 1)‖ ^ (p ^ e n)`, so `‖s n‖` is a `p ^ j`-th power for each `j`, and (V1) gives `‖s n‖ = 1`. -/
theorem IsTower.norm_le_one (hs : IsTower p e c s) (hV1 : CondV1 V p) (hc : IsContracting e c r)
    (n : ℕ) : ‖s n‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hc1 : ∀ m, ∀ i < e m, ‖c m i‖ ≤ 1 := fun m i hi =>
    (hc.norm_le m i hi).trans hc.lt_one.le
  have step : ∀ m, 1 < ‖s m‖ → 1 < ‖s (m + 1)‖ ∧ ‖s m‖ = ‖s (m + 1)‖ ^ (p ^ e m) := by
    intro m hm
    have h1 : 1 < ‖s (m + 1)‖ := by
      by_contra hle
      rw [not_lt] at hle
      rw [hs m] at hm
      exact not_lt.2 (norm_phi_le_one (p := p) (hc1 m) hle) hm
    refine ⟨h1, ?_⟩
    have hem := hc.one_le m
    have hlow : ‖∑ i ∈ Finset.range (e m), c m i * s (m + 1) ^ (p ^ i)‖ <
        ‖s (m + 1) ^ (p ^ e m)‖ := by
      rw [norm_pow]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (C := ‖s (m + 1)‖ ^ (p ^ (e m - 1))) (pow_nonneg (norm_nonneg _) _) fun i hi => ?_) ?_
      · have hi' := Finset.mem_range.1 hi
        rw [norm_mul, norm_pow]
        calc ‖c m i‖ * ‖s (m + 1)‖ ^ (p ^ i) ≤ 1 * ‖s (m + 1)‖ ^ (p ^ i) :=
              mul_le_mul_of_nonneg_right (hc1 m i hi') (pow_nonneg (norm_nonneg _) _)
          _ = ‖s (m + 1)‖ ^ (p ^ i) := one_mul _
          _ ≤ ‖s (m + 1)‖ ^ (p ^ (e m - 1)) :=
              pow_le_pow_right₀ h1.le (Nat.pow_le_pow_right hp.pos (by omega))
      · exact pow_lt_pow_right₀ h1 (Nat.pow_lt_pow_right hp.one_lt (by omega))
    have hlow' : ‖-∑ i ∈ Finset.range (e m), c m i * s (m + 1) ^ (p ^ i)‖ <
        ‖s (m + 1) ^ (p ^ e m)‖ := by
      rwa [norm_neg]
    rw [hs m, phi, sub_eq_add_neg, ultra_norm_add_eq hlow', norm_pow]
  by_contra hgt
  rw [not_le] at hgt
  have hne : s n ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgt
    linarith
  have := norm_eq_one_of_descent (P := fun m => 1 < ‖s m‖) (t := s) hV1 hc.one_le step hgt hne
  linarith

/-- **Residue representatives exist** (Volume 9, Theorem 9.13.1, part 2). Under (V1) and (V2), there is a sequence `a` in `k` such that `a n` has the residue of `s n` for each `n`. -/
theorem IsTower.exists_residue (hs : IsTower p e c s) (hV1 : CondV1 V p) (hV2 : CondV2 k)
    (hc : IsContracting e c r) : ∃ a : ℕ → V, ∀ n, a n ∈ k ∧ ‖s n - a n‖ < 1 := by
  choose a ha hsa using fun n => hV2.2 (s n) (hs.norm_le_one hV1 hc n)
  exact ⟨a, fun n => ⟨ha n, hsa n⟩⟩

variable [CharP V p]

/-- **The residues form a tower of powers** (Volume 9, Theorem 9.13.1, part 2). Let `a n ∈ k` have the residue of `s n` for each `n`. Then `a n = a (n + 1) ^ q_n` with `q_n = p ^ e n`. -/
theorem IsTower.residue_eq_pow (hs : IsTower p e c s) (hV1 : CondV1 V p) (hV2 : CondV2 k)
    (hc : IsContracting e c r) {a : ℕ → V} (ha : ∀ n, a n ∈ k ∧ ‖s n - a n‖ < 1) (n : ℕ) :
    a n = a (n + 1) ^ (p ^ e n) := by
  have hp : p.Prime := Fact.out
  have hs1 := hs.norm_le_one hV1 hc (n + 1)
  refine residue_unique hV2.1 (ha n).1 (k.pow_mem (ha (n + 1)).1 _) (ha n).2 ?_
  have hid : s n - a (n + 1) ^ (p ^ e n) = (s (n + 1) - a (n + 1)) ^ (p ^ e n) -
      (s (n + 1) ^ (p ^ e n) - phi p (e n) (c n) (s (n + 1))) := by
    rw [sub_pow_char_pow, hs n]
    ring
  rw [hid]
  refine (ultra_norm_sub_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (ha (n + 1)).2 (pow_ne_zero _ hp.ne_zero)
  · exact (norm_pow_sub_phi_le hc.nonneg (hc.norm_le n) hs1).trans_lt hc.lt_one

/-- **The members are near their residues** (Volume 9, Theorem 9.13.1, part 2). Let `a n ∈ k` have the residue of `s n` for each `n`. Then `‖s n - a n‖ ≤ r`, that is `ν(s_n - a_n) ≥ β`. If `‖s n - a n‖ > r`, then `‖s n - a n‖ = ‖s (n + 1) - a (n + 1)‖ ^ q_n` and `‖s (n + 1) - a (n + 1)‖ > r`, and (V1) gives `‖s n - a n‖ = 1`. -/
theorem IsTower.norm_sub_residue_le (hs : IsTower p e c s) (hV1 : CondV1 V p) (hV2 : CondV2 k)
    (hc : IsContracting e c r) {a : ℕ → V} (ha : ∀ n, a n ∈ k ∧ ‖s n - a n‖ < 1) (n : ℕ) :
    ‖s n - a n‖ ≤ r := by
  have hp : p.Prime := Fact.out
  have hR : ∀ m, ‖(s (m + 1) - a (m + 1)) ^ (p ^ e m) - (s m - a m)‖ ≤ r := by
    intro m
    have ha1 : ‖a (m + 1)‖ ≤ 1 := hV2.1 _ (ha (m + 1)).1
    have hz1 : ‖s (m + 1) - a (m + 1)‖ ≤ 1 := (ha (m + 1)).2.le
    have hsplit : s m = phi p (e m) (c m) (a (m + 1)) +
        phi p (e m) (c m) (s (m + 1) - a (m + 1)) := by
      rw [← phi_add, show a (m + 1) + (s (m + 1) - a (m + 1)) = s (m + 1) by ring]
      exact hs m
    have hid : (s (m + 1) - a (m + 1)) ^ (p ^ e m) - (s m - a m) =
        (a (m + 1) ^ (p ^ e m) - phi p (e m) (c m) (a (m + 1))) +
          ((s (m + 1) - a (m + 1)) ^ (p ^ e m) - phi p (e m) (c m) (s (m + 1) - a (m + 1))) := by
      rw [hs.residue_eq_pow hV1 hV2 hc ha m, hsplit]
      ring
    rw [hid]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_pow_sub_phi_le hc.nonneg (hc.norm_le m) ha1)
        (norm_pow_sub_phi_le hc.nonneg (hc.norm_le m) hz1))
  have step : ∀ m, r < ‖s m - a m‖ → r < ‖s (m + 1) - a (m + 1)‖ ∧
      ‖s m - a m‖ = ‖s (m + 1) - a (m + 1)‖ ^ (p ^ e m) := by
    intro m hm
    have heq : ‖s m - a m‖ = ‖s (m + 1) - a (m + 1)‖ ^ (p ^ e m) := by
      calc ‖s m - a m‖ = ‖(s m - a m) + ((s (m + 1) - a (m + 1)) ^ (p ^ e m) - (s m - a m))‖ :=
            (ultra_norm_add_eq ((hR m).trans_lt hm)).symm
        _ = ‖(s (m + 1) - a (m + 1)) ^ (p ^ e m)‖ := by congr 1; abel
        _ = ‖s (m + 1) - a (m + 1)‖ ^ (p ^ e m) := norm_pow _ _
    refine ⟨?_, heq⟩
    calc r < ‖s m - a m‖ := hm
      _ = ‖s (m + 1) - a (m + 1)‖ ^ (p ^ e m) := heq
      _ ≤ ‖s (m + 1) - a (m + 1)‖ :=
          pow_le_of_le_one (norm_nonneg _) (ha (m + 1)).2.le (pow_ne_zero _ hp.ne_zero)
  by_contra hgt
  rw [not_le] at hgt
  have hne : s n - a n ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hgt
    linarith [hc.nonneg]
  have h1 : ‖s n - a n‖ = 1 :=
    norm_eq_one_of_descent (P := fun m => r < ‖s m - a m‖) (t := fun m => s m - a m) hV1
      hc.one_le step hgt hne
  linarith [(ha n).2]

/-- **Approximation in a subfield** (Volume 9, Theorem 9.13.1, proof of part 3). Let `N` be a subfield that contains `k` and all coefficients. For each `j` there are `y n ∈ N` with `‖s n - y n‖ ≤ r ^ (j + 1)` for each `n`, that is `ν(s_n - y_n) ≥ (j + 1)β`. -/
theorem IsTower.exists_approx (hs : IsTower p e c s) (hV1 : CondV1 V p) (hV2 : CondV2 k)
    (hc : IsContracting e c r) {N : Subfield V} (hkN : k ≤ N) (hcN : ∀ n, ∀ i < e n, c n i ∈ N)
    (j : ℕ) : ∃ y : ℕ → V, (∀ n, y n ∈ N) ∧ ∀ n, ‖s n - y n‖ ≤ r ^ (j + 1) := by
  induction j with
  | zero =>
    obtain ⟨a, ha⟩ := hs.exists_residue hV1 hV2 hc
    refine ⟨a, fun n => hkN (ha n).1, fun n => ?_⟩
    rw [zero_add, pow_one]
    exact hs.norm_sub_residue_le hV1 hV2 hc ha n
  | succ j ih =>
    obtain ⟨y, hyN, hy⟩ := ih
    refine ⟨fun n => phi p (e n) (c n) (y (n + 1)), fun n => phi_mem (hcN n) (hyN (n + 1)),
      fun n => ?_⟩
    have hw : ‖s (n + 1) - y (n + 1)‖ ≤ r :=
      (hy (n + 1)).trans (pow_le_of_le_one hc.nonneg hc.lt_one.le (Nat.succ_ne_zero j))
    calc ‖s n - phi p (e n) (c n) (y (n + 1))‖ =
          ‖phi p (e n) (c n) (s (n + 1) - y (n + 1))‖ := by rw [phi_sub, ← hs n]
      _ ≤ r * ‖s (n + 1) - y (n + 1)‖ :=
          norm_phi_le (hc.one_le n) (hc.norm_le n) hc.lt_one.le hw
      _ ≤ r * r ^ (j + 1) := mul_le_mul_of_nonneg_left (hy (n + 1)) hc.nonneg
      _ = r ^ (j + 1 + 1) := (pow_succ' r (j + 1)).symm

/-- **The members lie in the closure** (Volume 9, Theorem 9.13.1, part 3). Let `N` be a subfield that contains `k` and all coefficients. Then each `s n` lies in the closure of `N`. -/
theorem IsTower.mem_closure (hs : IsTower p e c s) (hV1 : CondV1 V p) (hV2 : CondV2 k)
    (hc : IsContracting e c r) {N : Subfield V} (hkN : k ≤ N) (hcN : ∀ n, ∀ i < e n, c n i ∈ N)
    (n : ℕ) : s n ∈ closure (N : Set V) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hc.lt_one
  obtain ⟨y, hyN, hy⟩ := hs.exists_approx hV1 hV2 hc hkN hcN j
  refine ⟨y n, hyN n, ?_⟩
  rw [dist_eq_norm]
  exact (hy n).trans_lt
    ((pow_le_pow_of_le_one hc.nonneg hc.lt_one.le (Nat.le_succ j)).trans_lt hj)

/-- **The members lie in each closed subfield** (Volume 9, Theorem 9.13.1, part 3). Let `N` be a closed subfield of `V` that contains `k` and all coefficients `c n i` with `i < e n`. Then `s n ∈ N` for each `n`. -/
theorem IsTower.mem_of_isClosed (hs : IsTower p e c s) (hV1 : CondV1 V p) (hV2 : CondV2 k)
    (hc : IsContracting e c r) {N : Subfield V} (hN : IsClosed (N : Set V)) (hkN : k ≤ N)
    (hcN : ∀ n, ∀ i < e n, c n i ∈ N) (n : ℕ) : s n ∈ N := by
  have h := hs.mem_closure hV1 hV2 hc hkN hcN n
  rwa [hN.closure_eq] at h

/-- **The members lie in the closure of `k(c_{n,i})`** (Volume 9, Theorem 9.13.1, part 3). Each `s n` lies in the closure of the field `k(c_{n,i} : n ≥ 0, i < e_n)` in `V`. -/
theorem IsTower.mem_topologicalClosure (hs : IsTower p e c s) (hV1 : CondV1 V p)
    (hV2 : CondV2 k) (hc : IsContracting e c r) (n : ℕ) :
    s n ∈ (coeffField k e c).topologicalClosure :=
  hs.mem_of_isClosed hV1 hV2 hc (Subfield.isClosed_topologicalClosure _)
    (le_coeffField.trans (Subfield.le_topologicalClosure _))
    (fun _ _ hi => Subfield.le_topologicalClosure _ (coeff_mem_coeffField hi)) n

/-- **A tower is fixed by the residue of its first member** (Volume 9, Theorem 9.13.1, part 4). Let `s` and `s'` be towers for the same `(φ_n)`, and let `s' 0` have the residue of `s 0`, that is `‖s' 0 - s 0‖ < 1`. Then `s' = s`. -/
theorem IsTower.eq_of_norm_sub_lt_one {s' : ℕ → V} (hs : IsTower p e c s)
    (hs' : IsTower p e c s') (hV1 : CondV1 V p) (hV2 : CondV2 k) (hc : IsContracting e c r)
    (h0 : ‖s' 0 - s 0‖ < 1) : s' = s := by
  have hp : p.Prime := Fact.out
  have hd := hs.sub hs'
  obtain ⟨a, ha⟩ := hd.exists_residue hV1 hV2 hc
  have ha0 : ∀ n, a n = 0 := by
    intro n
    induction n with
    | zero =>
      refine residue_unique hV2.1 (ha 0).1 k.zero_mem (ha 0).2 ?_
      show ‖s 0 - s' 0 - 0‖ < 1
      rw [sub_zero, norm_sub_rev]
      exact h0
    | succ n ih =>
      have h := hd.residue_eq_pow hV1 hV2 hc ha n
      rw [ih] at h
      exact (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)).1 h.symm
  have hd1 : ∀ n, ‖s n - s' n‖ ≤ r := fun n => by
    have h := hd.norm_sub_residue_le hV1 hV2 hc ha n
    rw [ha0 n, sub_zero] at h
    exact h
  have hdj : ∀ j n, ‖s n - s' n‖ ≤ r ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro n
      rw [zero_add, pow_one]
      exact hd1 n
    | succ j ih =>
      intro n
      calc ‖s n - s' n‖ = ‖phi p (e n) (c n) (s (n + 1) - s' (n + 1))‖ := by
            rw [phi_sub, ← hs n, ← hs' n]
        _ ≤ r * ‖s (n + 1) - s' (n + 1)‖ :=
            norm_phi_le (hc.one_le n) (hc.norm_le n) hc.lt_one.le (hd1 (n + 1))
        _ ≤ r * r ^ (j + 1) := mul_le_mul_of_nonneg_left (ih (n + 1)) hc.nonneg
        _ = r ^ (j + 1 + 1) := (pow_succ' r (j + 1)).symm
  funext n
  by_contra hne
  have hpos : 0 < ‖s n - s' n‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos hc.lt_one
  have := (hdj j n).trans (pow_le_pow_of_le_one hc.nonneg hc.lt_one.le (Nat.le_succ j))
  linarith

/-- **Towers exist** (Volume 9, Theorem 9.13.1, part 5). Let `V` be complete, and let `k` be perfect, that is each element of `k` is a `p`-th power of an element of `k`. For each `b ∈ k` there is a tower `s` with `‖s 0 - b‖ ≤ r`, that is `ν(s_0 - b) ≥ β`, so `s 0` has the residue of `b`. Each member of the tower lies in the closure of `k(c_{n,i} : n ≥ 0, i < e_n)`. The condition (V1) is not used. -/
theorem exists_isTower [CompleteSpace V] (hV2 : CondV2 k) (hperf : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hc : IsContracting e c r) {b : V} (hb : b ∈ k) :
    ∃ s : ℕ → V, IsTower p e c s ∧ ‖s 0 - b‖ ≤ r ∧
      ∀ n, s n ∈ (coeffField k e c).topologicalClosure := by
  have hr0 := hc.nonneg
  have hr1 := hc.lt_one.le
  choose! rt hrtk hrtp using hperf
  have hiter : ∀ m, ∀ x ∈ k, rt^[m] x ∈ k ∧ (rt^[m] x) ^ (p ^ m) = x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      exact ⟨hx, by rw [Function.iterate_zero_apply, pow_zero, pow_one]⟩
    | succ m ih =>
      intro x hx
      obtain ⟨h1, h2⟩ := ih (rt x) (hrtk x hx)
      refine ⟨by rw [Function.iterate_succ_apply]; exact h1, ?_⟩
      rw [Function.iterate_succ_apply, pow_succ p m, pow_mul, h2, hrtp x hx]
  -- The roots `b n` with `b 0 = b` and `b (n + 1) ^ q_n = b n`.
  obtain ⟨bs, hbs0, hbssucc⟩ : ∃ bs : ℕ → V, bs 0 = b ∧ ∀ n, bs (n + 1) = rt^[e n] (bs n) :=
    ⟨fun n => Nat.rec (motive := fun _ => V) b (fun m x => rt^[e m] x) n, rfl, fun _ => rfl⟩
  have hbsk : ∀ n, bs n ∈ k := by
    intro n
    induction n with
    | zero => rw [hbs0]; exact hb
    | succ n ih => rw [hbssucc]; exact (hiter _ _ ih).1
  have hbsp : ∀ n, bs (n + 1) ^ (p ^ e n) = bs n := fun n => by
    rw [hbssucc]
    exact (hiter _ _ (hbsk n)).2
  -- The approximations `y j n`, with `y 0 n = b n` and `y (j + 1) n = φ_n (y j (n + 1))`.
  obtain ⟨y, hy0, hysucc⟩ : ∃ y : ℕ → ℕ → V, y 0 = bs ∧
      ∀ j n, y (j + 1) n = phi p (e n) (c n) (y j (n + 1)) :=
    ⟨fun j => Nat.rec (motive := fun _ => ℕ → V) bs
      (fun _ yj n => phi p (e n) (c n) (yj (n + 1))) j, rfl, fun _ _ => rfl⟩
  have hstep : ∀ j n, ‖y (j + 1) n - y j n‖ ≤ r ^ (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro n
      rw [hysucc, hy0, zero_add, pow_one, ← hbsp n, norm_sub_rev]
      exact norm_pow_sub_phi_le hr0 (hc.norm_le n) (hV2.1 _ (hbsk (n + 1)))
    | succ j ih =>
      intro n
      rw [hysucc (j + 1) n, hysucc j n, ← phi_sub]
      calc ‖phi p (e n) (c n) (y (j + 1) (n + 1) - y j (n + 1))‖ ≤
            r * ‖y (j + 1) (n + 1) - y j (n + 1)‖ :=
            norm_phi_le (hc.one_le n) (hc.norm_le n) hr1
              ((ih (n + 1)).trans (pow_le_of_le_one hr0 hr1 (Nat.succ_ne_zero j)))
        _ ≤ r * r ^ (j + 1) := mul_le_mul_of_nonneg_left (ih (n + 1)) hr0
        _ = r ^ (j + 1 + 1) := (pow_succ' r (j + 1)).symm
  have hmem : ∀ j n, y j n ∈ coeffField k e c := by
    intro j
    induction j with
    | zero =>
      intro n
      rw [hy0]
      exact le_coeffField (hbsk n)
    | succ j ih =>
      intro n
      rw [hysucc]
      exact phi_mem (fun i hi => coeff_mem_coeffField hi) (ih (n + 1))
  have hcauchy : ∀ n, CauchySeq fun j => y j n := fun n =>
    cauchySeq_of_le_geometric r r hc.lt_one fun j => by
      rw [dist_eq_norm, norm_sub_rev, ← pow_succ']
      exact hstep j n
  choose s hs using fun n => cauchySeq_tendsto_of_complete (hcauchy n)
  have htower : IsTower p e c s := by
    intro n
    have h1 : Tendsto (fun j => y (j + 1) n) atTop (𝓝 (s n)) :=
      (hs n).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun j => y (j + 1) n) atTop (𝓝 (phi p (e n) (c n) (s (n + 1)))) := by
      simp only [hysucc]
      exact ((continuous_phi p (e n) (c n)).tendsto _).comp (hs (n + 1))
    exact tendsto_nhds_unique h1 h2
  have hb0 : ∀ j, ‖y j 0 - b‖ ≤ r := by
    intro j
    induction j with
    | zero =>
      rw [hy0, hbs0, sub_self, norm_zero]
      exact hr0
    | succ j ih =>
      calc ‖y (j + 1) 0 - b‖ = ‖(y (j + 1) 0 - y j 0) + (y j 0 - b)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max ‖y (j + 1) 0 - y j 0‖ ‖y j 0 - b‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ r := max_le ((hstep j 0).trans (pow_le_of_le_one hr0 hr1 (Nat.succ_ne_zero j))) ih
  refine ⟨s, htower, le_of_tendsto' ((hs 0).sub_const b).norm hb0, fun n => ?_⟩
  exact (Subfield.isClosed_topologicalClosure _).mem_of_tendsto (hs n)
    (Eventually.of_forall fun j => Subfield.le_topologicalClosure _ (hmem j n))

/-- **The first member has the residue of `b`** (Volume 9, Theorem 9.13.1, part 5). The tower of `exists_isTower` has `‖s 0 - b‖ < 1`. -/
theorem exists_isTower_residue [CompleteSpace V] (hV2 : CondV2 k)
    (hperf : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a) (hc : IsContracting e c r) {b : V} (hb : b ∈ k) :
    ∃ s : ℕ → V, IsTower p e c s ∧ ‖s 0 - b‖ < 1 ∧
      ∀ n, s n ∈ (coeffField k e c).topologicalClosure := by
  obtain ⟨s, hs, h0, hmem⟩ := exists_isTower hV2 hperf hc hb
  exact ⟨s, hs, h0.trans_lt hc.lt_one, hmem⟩

end Ultra

end T5AdditiveTower

end Singularity
