/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-sided bookkeeping for case (R) of the kernel K1

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the combinatorial core of the two-sided bookkeeping of Lemma 14.1 of the research note on small `b` for Core R of the kernel K1, the coefficient arithmetic of Sections 14.5 and 15.5 of that note, and the abstract part 1 of Lemma 15.1. The statements are about coefficient functions and numbers. Nothing about blowups is stated as an axiom.

In Lemma 14.1, a sequence of blowups along centers `C_i ⊂ Supp D_i ∩ Supp G_i` replaces `(D_i, G_i, A_i)` by `D_{i+1} = π^* D_i - m_i E_i`, `G_{i+1} = π^* G_i - m_i E_i` and `A_{i+1} = π^* A_i + m_i E_i`, with `m_i = min(ord D_i, ord G_i)`. On coefficient functions `ι → ℕ` over the prime divisors, the pullback keeps the old coefficients and gives the new divisor `E_i = e` the orders `oD`, `oG` and `oA`. Here this is `Function.update` at a fresh index `e`.

## Main definitions and results

* `NoCommon`, `noCommon_update`, `one_le_min`: Lemma 14.1, part 1. If the center lies in `Supp D ∩ Supp G`, then `m ≥ 1`, and the new pair has no common component.
* `add_update_D`, `add_update_G`: Lemma 14.1, part 2. `A' + D'` and `A' + G'` are the pullbacks of `A + D` and `A + G`.
* `sub_update`: Lemma 14.1, part 4, for one step. `G' - D'` is the pullback of `G - D`.
* `update_of_lt`, `update_of_gt`, `update_of_eq`: the new divisor goes to the `G` side if `oD < oG`, to the `D` side if `oG < oD`, and to neither side if `oD = oG`.
* `seqSub`, `seqSub_of_lt`, `seq_coeff`, `seq_noCommon`, `seq_D_zero`: Lemma 14.1 for a sequence of steps with injective new indices. The coefficient `v_j(G) - v_j(D)` of `E_j` does not change after `E_j` is created, and if `oD ≤ oG` at every step, all `D`-side coefficients are `0` (the first remark after Lemma 14.1).
* `exists_le_of_disjoint`: the two-sided form of `exists_eq_of_disjoint` of `T8KernelOneCaseR`, without the hypothesis `vD ≤ vG`. If `K` meets the preimage of `Supp G` but not `Supp G_N`, then `K` meets a divisor `E c` with `vG c ≤ vD c`.
* `valR0`, `valR'`, `phi`, `val_p_W0`, `val_p_W'`, `phi_p`, `val_euclid_W0`, `val_euclid_W'`, `phi_euclid`, `phi_p_odd`, `vG_vD_W0`, `vG_vD_W'`, `nu_p_odd`: Section 14.5. The coefficients `a - 2(j + 1)` of the rays `p_j`, the coefficient `0` of the Euclid ray, and the `D`-side ray `p_m` for odd `a`.
* `psi`, `psi_sum_le`, `psi_sum_eq_iff`: Lemma 15.1, part 1, for a maximum of additive maps. `ψ(ρ_1 + ... + ρ_k) ≤ ψ(ρ_1) + ... + ψ(ρ_k)`, with equality if and only if one map attains the maximum at every `ρ_i`.
* `psiR0_eq`, `min_eq_sub_psi`: the concrete `ψ = max(0, φ)` of Section 15.2 is the maximum of `L_0, ..., L_3`, and `min(a w_x, val) = a w_x - ψ`.
* `b5_pair`, `phi5_beta_zero`, `b5_chain`, `b5_stageB1`, `b5_E1_chain`, `b5_Y_chain`: Section 15.5, the case `b = 5`.

## The corrections of the referees

* The referee of Section 14 (fix F1.3) asks to require codimension at least 2 for the centers of Lemma 14.1. The combinatorial core here does not depend on the codimension. The referee also asks (fix F1.5) to state that the sequences of Lemma 14.1 are not the sequences of Theorem 12.16.27: here `exists_le_of_disjoint` drops the order hypothesis `vD ≤ vG`.
* The referee of Section 15 (item 1) qualifies the word "exactly" in Lemma 15.1 and adds one sentence to two steps of its proof. Part 1, which is the part here, is correct as stated.
* The referee of Section 15 (item 3) restricts Theorem 15.4 to the open set `W0`. The arithmetic of Stage B2 here is local to `W0`.

## References

* The research note on small `b` for Core R of the kernel K1, Lemma 14.1, Lemma 14.5, part 4, Sections 14.5, 15.2 and 15.5, and Lemma 15.1.
* The referee reports on Sections 14 and 15 of that note.
* The handbook, Volume 9, Section 12.16, items 12.16.68 to 12.16.81, and Section 12.22.
-/

namespace Singularity.T8KernelOneTwoSided

section Step

variable {ι : Type*} [DecidableEq ι]

/-- Two coefficient functions have no common component if, at each prime divisor, one of the two coefficients is `0`. -/
def NoCommon (D G : ι → ℕ) : Prop := ∀ i, D i = 0 ∨ G i = 0

/-- **Lemma 14.1 of the note, part 1, `m ≥ 1`.** If the center lies in `Supp D ∩ Supp G`, then `ord D ≥ 1` and `ord G ≥ 1`, so `m = min(ord D, ord G) ≥ 1`. -/
theorem one_le_min {oD oG : ℕ} (hD : 1 ≤ oD) (hG : 1 ≤ oG) : 1 ≤ min oD oG :=
  le_min hD hG

/-- **Lemma 14.1 of the note, part 1, no common component.** After one step, the new divisor `e` has the coefficients `oD - m` in `D'` and `oG - m` in `G'`, and one of them is `0`. The other coefficients do not change. So `D'` and `G'` have no common component. -/
theorem noCommon_update {D G : ι → ℕ} (h : NoCommon D G) (e : ι) (oD oG : ℕ) :
    NoCommon (Function.update D e (oD - min oD oG)) (Function.update G e (oG - min oD oG)) := by
  intro i
  simp only [Function.update_apply]
  split_ifs
  · omega
  · exact h i

/-- **Lemma 14.1 of the note, part 2, the `D` side.** `A' + D'` is the pullback of `A + D`: the new divisor has the coefficient `oA + oD`. -/
theorem add_update_D (A D : ι → ℕ) (e : ι) (oA oD oG : ℕ) (i : ι) :
    Function.update A e (oA + min oD oG) i + Function.update D e (oD - min oD oG) i =
      Function.update (fun i => A i + D i) e (oA + oD) i := by
  simp only [Function.update_apply]
  split_ifs <;> omega

/-- **Lemma 14.1 of the note, part 2, the `G` side.** `A' + G'` is the pullback of `A + G`. -/
theorem add_update_G (A G : ι → ℕ) (e : ι) (oA oD oG : ℕ) (i : ι) :
    Function.update A e (oA + min oD oG) i + Function.update G e (oG - min oD oG) i =
      Function.update (fun i => A i + G i) e (oA + oG) i := by
  simp only [Function.update_apply]
  split_ifs <;> omega

/-- **Lemma 14.1 of the note, part 4, for one step.** `G' - D'` is the pullback of `G - D`: the `m E` cancel, and the new divisor has the coefficient `oG - oD`. -/
theorem sub_update (D G : ι → ℕ) (e : ι) (oD oG : ℕ) (i : ι) :
    (Function.update G e (oG - min oD oG) i : ℤ) - Function.update D e (oD - min oD oG) i =
      Function.update (fun i => (G i : ℤ) - D i) e ((oG : ℤ) - oD) i := by
  simp only [Function.update_apply]
  split_ifs <;> omega

/-- If `oD < oG`, the new divisor goes to the `G` side, with coefficient `oG - oD`. -/
theorem update_of_lt {oD oG : ℕ} (h : oD < oG) : oD - min oD oG = 0 ∧ oG - min oD oG = oG - oD := by
  omega

/-- If `oG < oD`, the new divisor goes to the `D` side, with coefficient `oD - oG`. -/
theorem update_of_gt {oD oG : ℕ} (h : oG < oD) : oD - min oD oG = oD - oG ∧ oG - min oD oG = 0 := by
  omega

/-- If `oD = oG`, the new divisor goes to neither side. -/
theorem update_of_eq {oD oG : ℕ} (h : oD = oG) : oD - min oD oG = 0 ∧ oG - min oD oG = 0 := by
  omega

end Step

section Sequence

variable {ι : Type*} [DecidableEq ι]

/-- The coefficient functions along a sequence of steps. At step `k` the new divisor is `e k`, and its coefficient is `o k - m k`. With `o = oD` this is `D_k`, and with `o = oG` it is `G_k`, for `m k = min (oD k) (oG k)`. -/
def seqSub (S : ι → ℕ) (e : ℕ → ι) (o m : ℕ → ℕ) : ℕ → ι → ℕ
  | 0 => S
  | k + 1 => Function.update (seqSub S e o m k) (e k) (o k - m k)

/-- If the new indices are distinct, then after step `j` the coefficient of `e j` stays `o j - m j`. -/
theorem seqSub_of_lt (S : ι → ℕ) {e : ℕ → ι} (he : Function.Injective e) (o m : ℕ → ℕ)
    {j k : ℕ} (hjk : j < k) : seqSub S e o m k (e j) = o j - m j := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [seqSub, Function.update_apply]
    split_ifs with h
    · rw [he h]
    · have hne : j ≠ k := by
        rintro rfl
        exact h rfl
      exact ih (by omega)

/-- **Lemma 14.1 of the note, part 4.** For `j < k`, the coefficient of `E_j` in `G_k - D_k` is `oG j - oD j`, so it does not change after `E_j` is created. -/
theorem seq_coeff (D G : ι → ℕ) {e : ℕ → ι} (he : Function.Injective e) (oD oG : ℕ → ℕ)
    {j k : ℕ} (hjk : j < k) :
    (seqSub G e oG (fun i => min (oD i) (oG i)) k (e j) : ℤ) -
        seqSub D e oD (fun i => min (oD i) (oG i)) k (e j) = (oG j : ℤ) - oD j := by
  rw [seqSub_of_lt G he _ _ hjk, seqSub_of_lt D he _ _ hjk]
  omega

/-- **Lemma 14.1 of the note, part 1, along a sequence.** If `D` and `G` have no common component, then neither do `D_k` and `G_k`. -/
theorem seq_noCommon {D G : ι → ℕ} (h : NoCommon D G) (e : ℕ → ι) (oD oG : ℕ → ℕ) (k : ℕ) :
    NoCommon (seqSub D e oD (fun i => min (oD i) (oG i)) k)
      (seqSub G e oG (fun i => min (oD i) (oG i)) k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact noCommon_update ih (e k) (oD k) (oG k)

/-- **The first remark after Lemma 14.1 of the note.** If `oD ≤ oG` at every step, then every new divisor has the coefficient `0` in `D_k`. This is the one-sided bookkeeping of Proposition 12.16.15 of the handbook. -/
theorem seq_D_zero (D : ι → ℕ) {e : ℕ → ι} (he : Function.Injective e) {oD oG : ℕ → ℕ}
    (hle : ∀ j, oD j ≤ oG j) {j k : ℕ} (hjk : j < k) :
    seqSub D e oD (fun i => min (oD i) (oG i)) k (e j) = 0 := by
  rw [seqSub_of_lt D he _ _ hjk]
  have := hle j
  omega

end Sequence

section TwoSidedMeet

variable {X ι κ : Type*}

/-- **The two-sided form of `exists_eq_of_disjoint`.** Let `K` be a set, let `S j` be the strict transforms of the components of `G`, and let `E c` be the exceptional divisors, with the orders `vD c` and `vG c`. By Lemma 14.1, part 4, the coefficient of `E c` in `G_N` is `vG c - vD c` if it is positive. There is no hypothesis `vD ≤ vG`. Assume that `K` meets the preimage of `Supp G` and does not meet `Supp G_N`. Then `K` meets some `E c` with `vG c ≤ vD c`: a divisor of the `D` side or of neither side. -/
theorem exists_le_of_disjoint (K : Set X) (S : κ → Set X) (E : ι → Set X) (vD vG : ι → ℕ)
    (hmeet : (K ∩ ((⋃ j, S j) ∪ ⋃ c, E c)).Nonempty)
    (hdisj : Disjoint K ((⋃ j, S j) ∪ ⋃ c, ⋃ (_ : 0 < vG c - vD c), E c)) :
    ∃ c, (K ∩ E c).Nonempty ∧ vG c ≤ vD c := by
  obtain ⟨q, hqK, hq⟩ := hmeet
  rcases hq with hq | hq
  · exact absurd (Or.inl hq) (Set.disjoint_left.mp hdisj hqK)
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hq
    refine ⟨c, ⟨q, hqK, hc⟩, ?_⟩
    by_contra hne
    have hlt : 0 < vG c - vD c := by omega
    exact Set.disjoint_left.mp hdisj hqK (Or.inr (Set.mem_iUnion₂.mpr ⟨c, hlt, hc⟩))

end TwoSidedMeet

section Section14

/-- The value `val(w) = min(2 w_β, 2 w_u + 7 w_t, w_x + 3 w_u)` of `h_R0` for the monomial valuation with weights `w = (w_x, w_β, w_u, w_t)` (Section 15.2 of the note). -/
def valR0 (wx wβ wu wt : ℤ) : ℤ := min (2 * wβ) (min (2 * wu + 7 * wt) (wx + 3 * wu))

/-- The value `val(w) = min(2 w_β, w_u + 2 w_t, w_x + 12 w_u + 3 w_t)` of `h_R'`. -/
def valR' (wx wβ wu wt : ℤ) : ℤ := min (2 * wβ) (min (wu + 2 * wt) (wx + 12 * wu + 3 * wt))

/-- The coefficient `φ(w) = a w_x - val(w)` of the toric divisor of `w` in `G - D` (Lemma 14.5, part 4). -/
def phi (a wx val : ℤ) : ℤ := a * wx - val

/-- **Section 14.5 of the note, the rays `p_j` in `W0`.** `p_j = (1, j + 1, j + 1, 0)` has `val = 2(j + 1)`. -/
theorem val_p_W0 {j : ℤ} (hj : 0 ≤ j) : valR0 1 (j + 1) (j + 1) 0 = 2 * (j + 1) := by
  simp only [valR0, min_def]
  split_ifs <;> omega

/-- **Section 14.5 of the note, the rays `p_j` in `W'`.** `p_j = (1, j + 1, 0, j + 1)` has `val = 2(j + 1)`. -/
theorem val_p_W' {j : ℤ} (hj : 0 ≤ j) : valR' 1 (j + 1) 0 (j + 1) = 2 * (j + 1) := by
  simp only [valR', min_def]
  split_ifs <;> omega

/-- **Section 14.5 of the note, the coefficients of Stage 2.** `φ(p_j) = a - 2(j + 1)`. -/
theorem phi_p (a j : ℤ) : phi a 1 (2 * (j + 1)) = a - 2 * (j + 1) := by
  unfold phi
  ring

/-- **Section 14.5 of the note, the Euclid ray in `W0`.** `q = (2, 2m + 1, 2m + 1, 0)` has `val = 2(2m + 1)`. -/
theorem val_euclid_W0 {m : ℤ} (hm : 0 ≤ m) : valR0 2 (2 * m + 1) (2 * m + 1) 0 = 2 * (2 * m + 1) := by
  simp only [valR0, min_def]
  split_ifs <;> omega

/-- **Section 14.5 of the note, the Euclid ray in `W'`.** `q = (2, 2m + 1, 0, 2m + 1)` has `val = 2(2m + 1)`. -/
theorem val_euclid_W' {m : ℤ} (hm : 0 ≤ m) : valR' 2 (2 * m + 1) 0 (2 * m + 1) = 2 * (2 * m + 1) := by
  simp only [valR', min_def]
  split_ifs <;> omega

/-- **Section 14.5 of the note.** For odd `a = 2m + 1`, the Euclid ray has the coefficient `2a - 2a = 0`. -/
theorem phi_euclid (m : ℤ) : phi (2 * m + 1) 2 (2 * (2 * m + 1)) = 0 := by
  unfold phi
  ring

/-- **Section 14.5 of the note, the `D`-side ray.** For odd `a = 2m + 1`, `p_m` has the coefficient `-1`, so it is `D`-side with coefficient `1`. For even `a = 2m` and `m ≥ 1`, the last ray `p_{m-1}` has the coefficient `0`. -/
theorem phi_p_odd (m : ℤ) :
    phi (2 * m + 1) 1 (2 * (m + 1)) = -1 ∧ phi (2 * m) 1 (2 * (m - 1 + 1)) = 0 := by
  unfold phi
  constructor <;> ring

/-- **Lemma 14.5 of the note, part 4, in `W0`.** With `v(G) = a w_x + 6 (2 w_u)` and `v(D) = 12 w_u + val`, `v(G) - v(D) = a w_x - val`. -/
theorem vG_vD_W0 (a wx wu val : ℤ) : (a * wx + 6 * (2 * wu)) - (12 * wu + val) = phi a wx val := by
  unfold phi
  ring

/-- **Lemma 14.5 of the note, part 4, in `W'`.** With `v(G) = a w_x + 6 (8 w_u + 2 w_t)` and `v(D) = 48 w_u + 12 w_t + val`, `v(G) - v(D) = a w_x - val`. -/
theorem vG_vD_W' (a wx wu wt val : ℤ) :
    (a * wx + 6 * (8 * wu + 2 * wt)) - (48 * wu + 12 * wt + val) = phi a wx val := by
  unfold phi
  ring

/-- **Section 14.5 of the note, the valuation `ν_m` for odd `a`.** For `a = 2m + 1`, the ray `p_m = (1, m + 1, m + 1, 0)` of `W0` has `v(G) = 14(m + 1) - 1` and `v(D) = 14(m + 1)`. So `v(G) < v(D)`. -/
theorem nu_p_odd {m : ℤ} (hm : 0 ≤ m) :
    (2 * m + 1) * 1 + 6 * (2 * (m + 1)) = 14 * (m + 1) - 1 ∧
      12 * (m + 1) + valR0 1 (m + 1) (m + 1) 0 = 14 * (m + 1) := by
  rw [val_p_W0 hm]
  constructor <;> ring

end Section14

section Psi

variable {V κ ι : Type*} [AddCommMonoid V]

/-- The maximum `ψ(v) = max_{j ∈ J} L_j(v)` of a nonempty finite family of additive maps `L_j : V → ℤ`. -/
def psi (J : Finset κ) (hJ : J.Nonempty) (L : κ → V →+ ℤ) (v : V) : ℤ :=
  J.sup' hJ fun j => L j v

/-- **Lemma 15.1 of the note, part 1, the inequality `(*)`.** `ψ(ρ_1 + ... + ρ_k) ≤ ψ(ρ_1) + ... + ψ(ρ_k)`. -/
theorem psi_sum_le (J : Finset κ) (hJ : J.Nonempty) (L : κ → V →+ ℤ) (I : Finset ι) (ρ : ι → V) :
    psi J hJ L (∑ i ∈ I, ρ i) ≤ ∑ i ∈ I, psi J hJ L (ρ i) := by
  unfold psi
  refine Finset.sup'_le hJ _ fun j hj => ?_
  rw [map_sum]
  exact Finset.sum_le_sum fun i _ => Finset.le_sup' (fun j => L j (ρ i)) hj

/-- **Lemma 15.1 of the note, part 1.** Equality holds in `(*)` if and only if one map `L_j` attains the maximum at every `ρ_i`. -/
theorem psi_sum_eq_iff (J : Finset κ) (hJ : J.Nonempty) (L : κ → V →+ ℤ) (I : Finset ι)
    (ρ : ι → V) :
    psi J hJ L (∑ i ∈ I, ρ i) = ∑ i ∈ I, psi J hJ L (ρ i) ↔
      ∃ j ∈ J, ∀ i ∈ I, L j (ρ i) = psi J hJ L (ρ i) := by
  have hle : ∀ j ∈ J, ∀ i ∈ I, L j (ρ i) ≤ psi J hJ L (ρ i) := fun j hj i _ =>
    Finset.le_sup' (fun j => L j (ρ i)) hj
  constructor
  · intro h
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' hJ fun j => L j (∑ i ∈ I, ρ i)
    refine ⟨j, hj, ?_⟩
    have hsum : ∑ i ∈ I, L j (ρ i) = ∑ i ∈ I, psi J hJ L (ρ i) := by
      rw [← map_sum, ← h]
      exact hjmax.symm
    exact (Finset.sum_eq_sum_iff_of_le (hle j hj)).1 hsum
  · rintro ⟨j, hj, hall⟩
    refine le_antisymm (psi_sum_le J hJ L I ρ) ?_
    calc ∑ i ∈ I, psi J hJ L (ρ i) = ∑ i ∈ I, L j (ρ i) :=
          Finset.sum_congr rfl fun i hi => (hall i hi).symm
      _ = L j (∑ i ∈ I, ρ i) := (map_sum _ _ _).symm
      _ ≤ psi J hJ L (∑ i ∈ I, ρ i) := Finset.le_sup' (fun j => L j (∑ i ∈ I, ρ i)) hj

/-- **Section 15.2 of the note, the concrete `ψ`.** `max(0, a w_x - val(w)) = max(0, a w_x - 2 w_β, a w_x - 2 w_u - 7 w_t, (a - 1) w_x - 3 w_u)`. These are the four maps `L_0, ..., L_3` of Lemma 15.1. -/
theorem psiR0_eq (a wx wβ wu wt : ℤ) :
    max 0 (phi a wx (valR0 wx wβ wu wt)) =
      max (max 0 (a * wx - 2 * wβ)) (max (a * wx - 2 * wu - 7 * wt) ((a - 1) * wx - 3 * wu)) := by
  have e : (a - 1) * wx - 3 * wu = a * wx - (wx + 3 * wu) := by ring
  rw [e]
  unfold phi valR0
  generalize a * wx = X
  simp only [max_def, min_def]
  split_ifs <;> omega

/-- **Lemma 15.1 of the note, part 4.** The minimum over the generators of `J_0 = (x^a, β^2, u^2 t^7, x u^3)` is `min(a w_x, val(w)) = a w_x - ψ(w)`. -/
theorem min_eq_sub_psi (a wx val : ℤ) : min (a * wx) val = a * wx - max 0 (phi a wx val) := by
  unfold phi
  generalize a * wx = X
  simp only [max_def, min_def]
  split_ifs <;> omega

end Psi

section B5

variable {R : Type*} [CommRing R]

/-- **Section 15.5 of the note, the pair for `b = 5` in `W0`.** `G = x^a y^5` with `y^5 = u^10 (1 + β)^5`, and `D = F = u^12 (1 + β)^6 h_R0`. After the common part `u^10 (1 + β)^5` is removed, the pair is `(x^a, u^2 (1 + β) h_R0)`. -/
theorem b5_pair (u β h : R) :
    (u ^ 2 * (1 + β)) ^ 5 = u ^ 10 * (1 + β) ^ 5 ∧
      u ^ 12 * (1 + β) ^ 6 * h = u ^ 10 * (1 + β) ^ 5 * (u ^ 2 * (1 + β) * h) := by
  constructor <;> ring

/-- **Proposition 15.3 of the note, part 1.** On a ray with `β`-entry `0`, `val = 0`, so `φ_5(i, 0, j, k) = a i - 2j - val = a i - 2j`. -/
theorem phi5_beta_zero {a i j k : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    a * i - 2 * j - valR0 i 0 j k = a * i - 2 * j := by
  have : valR0 i 0 j k = 0 := by
    simp only [valR0, min_def]
    split_ifs <;> omega
  rw [this, sub_zero]

/-- **Stage B2 of Section 15.5 of the note.** The chain rays `q_k = (1, 0, k, 0)` have the coefficients `a - 2k`. For odd `a = 2m + 1` the Euclid ray `q_e = q_m + q_{m+1} = (2, 0, 2m + 1, 0)` has the coefficient `0`, and `q_{m+1}` has the coefficient `-1`. -/
theorem b5_chain (a k m : ℤ) :
    a * 1 - 2 * k = a - 2 * k ∧ (2 * m + 1) * 2 - 2 * (m + (m + 1)) = 0 ∧
      (2 * m + 1) * 1 - 2 * (m + 1) = -1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Stage B1 of Section 15.5 of the note.** The coefficients `5 v(y) - v(H)` of the steps 1 to 6 of Section 10, with `(v(y), v(H)) = (1, 4), (1, 6), (2, 12), (2, 7), (3, 14), (4, 21)`, are `1, -1, -2, 3, 1, -1`. The equality center `E3 ∩ E4` has `v(y) = 4` and `v(H) = 20`, so the coefficient `0`. -/
theorem b5_stageB1 :
    (5 * 1 - 4 : ℤ) = 1 ∧ (5 * 1 - 6 : ℤ) = -1 ∧ (5 * 2 - 12 : ℤ) = -2 ∧ (5 * 2 - 7 : ℤ) = 3 ∧
      (5 * 3 - 14 : ℤ) = 1 ∧ (5 * 4 - 21 : ℤ) = -1 ∧ (5 * 4 - 20 : ℤ) = 0 := by
  norm_num

/-- **Section 15.5 of the note, `E3` against `E1`.** On the ray lattice of `(E1, E3)` the coefficient is `i - 2j`. The rays `(1, 1)` and `(2, 1) = (1, 0) + (1, 1)` have the coefficients `-1` and `0`. -/
theorem b5_E1_chain :
    ((1 : ℤ) - 2 * 1 = -1) ∧ ((2 : ℤ) - 2 * 1 = 0) ∧ ((1 : ℤ) + 1 = 2 ∧ (0 : ℤ) + 1 = 1) := by
  norm_num

/-- **Section 15.5 of the note, `E3` against `Y`.** On the ray lattice of `(Y, E3)` the coefficient is `5i - 2j`. The chain rays `(1, 1)`, `(1, 2)`, `(1, 3)` and `(2, 5) = (1, 2) + (1, 3)` have the coefficients `3, 1, -1, 0`. -/
theorem b5_Y_chain :
    ((5 : ℤ) * 1 - 2 * 1 = 3) ∧ ((5 : ℤ) * 1 - 2 * 2 = 1) ∧ ((5 : ℤ) * 1 - 2 * 3 = -1) ∧
      ((5 : ℤ) * 2 - 2 * 5 = 0) ∧ ((1 : ℤ) + 1 = 2 ∧ (2 : ℤ) + 3 = 5) := by
  norm_num

end B5

end Singularity.T8KernelOneTwoSided
