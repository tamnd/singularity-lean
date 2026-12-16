/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ProjectiveTrans

/-!
# Supporting faces of rational polyhedral cones

This file proves `PolyhedralSupportingFace` (`polyhedralSupportingFace`): if `x` lies in the cone `⟨s⟩` spanned by finitely many integer vectors and `x - ε v` leaves the cone for every `ε > 0`, then some rational `m ∈ ⟨s⟩^∨` vanishes at `x` and is positive at `v`.

## The proof

The main step is Farkas' lemma over `ℚ` (`Toric.farkas_fin`): if `y` is not a nonnegative combination of the vectors `S_i`, then some `m` has `m ⬝ S_i ≥ 0` for all `i` and `m ⬝ y < 0`. The proof is by induction on the number of vectors, with no topology. Drop `w = S_0` and take `m'` for the others. If `m' ⬝ w ≥ 0` it works. If not, project the other vectors and `y` along `w` onto the kernel of `m'`, take `m''` for the projected vectors, and correct it by a multiple of `m'` so that it vanishes at `w`.

For the supporting face write `x = ∑ a_w w` with `a_w ≥ 0` over `w ∈ s`, and let `s₊` be the `w` with `a_w > 0`. If `-v` were a nonnegative combination of the vectors of `s` and the vectors `-w` with `w ∈ s₊`, then `x - ε v` would stay in the cone for small `ε > 0`. So Farkas' lemma gives a rational `m` with `m ≥ 0` on `s`, `m ≤ 0` on `s₊` and `m ⬝ v > 0`. Then `m` vanishes on `s₊`, hence at `x`.

## Main results

* `Toric.farkas_fin`, `Toric.farkas_finset`: Farkas' lemma over `ℚ`.
* `polyhedralSupportingFace`: `PolyhedralSupportingFace`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- The correction step of Farkas' lemma: `m'' - (m'' ⬝ w / m' ⬝ w) m'` agrees at `u` with `m''` at the projection of `u` along `w` onto the kernel of `m'`. -/
lemma farkas_step_dot (m' m'' w u : Fin r → ℚ) :
    (m'' - ((m'' ⬝ᵥ w) / (m' ⬝ᵥ w)) • m') ⬝ᵥ u =
      m'' ⬝ᵥ (u - ((m' ⬝ᵥ u) / (m' ⬝ᵥ w)) • w) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Farkas' lemma over `ℚ`: if `y` is not a nonnegative combination of `S_0, …, S_{k-1}`, then some `m` is nonnegative at every `S_i` and negative at `y`. -/
lemma farkas_fin : ∀ (k : ℕ) (S : Fin k → Fin r → ℚ) (y : Fin r → ℚ),
    (∀ c : Fin k → ℚ, (∀ i, 0 ≤ c i) → y ≠ ∑ i, c i • S i) →
      ∃ m : Fin r → ℚ, (∀ i, 0 ≤ m ⬝ᵥ S i) ∧ m ⬝ᵥ y < 0
  | 0, S, y, h => by
    have hy : y ≠ 0 := by simpa using h 0 (fun _ => le_rfl)
    refine ⟨-y, fun i => i.elim0, ?_⟩
    rw [neg_dotProduct, neg_lt_zero]
    refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hy))
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  | k + 1, S, y, h => by
    have h' : ∀ c : Fin k → ℚ, (∀ i, 0 ≤ c i) → y ≠ ∑ i, c i • S i.succ := by
      intro c hc hy
      refine h (Fin.cons 0 c) (fun i => ?_) ?_
      · cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j => exact hc j
      · rw [Fin.sum_univ_succ]
        simpa using hy
    obtain ⟨m', hm'S, hm'y⟩ := farkas_fin k (fun i => S i.succ) y h'
    by_cases hw : 0 ≤ m' ⬝ᵥ S 0
    · refine ⟨m', fun i => ?_, hm'y⟩
      cases i using Fin.cases with
      | zero => exact hw
      | succ j => exact hm'S j
    rw [not_le] at hw
    set w := S 0 with hw_def
    set d := m' ⬝ᵥ w with hd_def
    have h'' : ∀ c : Fin k → ℚ, (∀ i, 0 ≤ c i) →
        y - ((m' ⬝ᵥ y) / d) • w ≠ ∑ i, c i • (S i.succ - ((m' ⬝ᵥ S i.succ) / d) • w) := by
      intro c hc hy
      refine h (Fin.cons ((m' ⬝ᵥ y) / d - ∑ i, c i * ((m' ⬝ᵥ S i.succ) / d)) c)
        (fun i => ?_) ?_
      · cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          have h1 : 0 ≤ (m' ⬝ᵥ y) / d := (div_pos_of_neg_of_neg hm'y hw).le
          have h2 : ∑ i, c i * ((m' ⬝ᵥ S i.succ) / d) ≤ 0 :=
            Finset.sum_nonpos fun i _ =>
              mul_nonpos_of_nonneg_of_nonpos (hc i) (div_nonpos_of_nonneg_of_nonpos (hm'S i) hw.le)
          linarith
        | succ j => exact hc j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← hw_def]
        have e : ∑ i, c i • (S i.succ - ((m' ⬝ᵥ S i.succ) / d) • w) =
            ∑ i, c i • S i.succ - (∑ i, c i * ((m' ⬝ᵥ S i.succ) / d)) • w := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
        rw [e, sub_eq_iff_eq_add] at hy
        conv_lhs => rw [hy]
        rw [sub_smul]
        abel
    obtain ⟨m'', hm''S, hm''y⟩ := farkas_fin k _ _ h''
    refine ⟨m'' - ((m'' ⬝ᵥ w) / d) • m', fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero =>
        rw [← hw_def, farkas_step_dot, ← hd_def, div_self hw.ne, one_smul, sub_self,
          dotProduct_zero]
      | succ j =>
        rw [farkas_step_dot]
        exact hm''S j
    · rw [farkas_step_dot]
      exact hm''y

/-- Farkas' lemma over `ℚ` for a family indexed by a finite set. -/
lemma farkas_finset {α : Type*} (T : Finset α) (S : α → Fin r → ℚ) (y : Fin r → ℚ)
    (h : ∀ c : α → ℚ, (∀ i ∈ T, 0 ≤ c i) → y ≠ ∑ i ∈ T, c i • S i) :
    ∃ m : Fin r → ℚ, (∀ i ∈ T, 0 ≤ m ⬝ᵥ S i) ∧ m ⬝ᵥ y < 0 := by
  classical
  let e := T.equivFin
  obtain ⟨m, hm, hy⟩ := farkas_fin T.card (fun j => S (e.symm j)) y fun c hc hyc => by
    refine h (fun i => if hi : i ∈ T then c (e ⟨i, hi⟩) else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact hc _) ?_
    rw [hyc, ← Finset.sum_coe_sort T (fun i => (if hi : i ∈ T then c (e ⟨i, hi⟩) else 0) • S i),
      ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  refine ⟨m, fun i hi => ?_, hy⟩
  simpa using hm (e ⟨i, hi⟩)

end Toric

open Toric

/-- `PolyhedralSupportingFace`: if `x` lies in the cone `⟨s⟩` and `x - ε v` leaves it for every `ε > 0`, then some rational `m ∈ ⟨s⟩^∨` vanishes at `x` and is positive at `v`. -/
theorem polyhedralSupportingFace : PolyhedralSupportingFace := by
  classical
  intro r s x v hx hε
  obtain ⟨a, ha, rfl⟩ := mem_cone.mp hx
  set sp := s.filter (fun w => 0 < a w) with hsp
  let S : (Fin r → ℤ) ⊕ (Fin r → ℤ) → Fin r → ℚ := Sum.elim toRat fun w => -toRat w
  obtain ⟨m, hm, hmv⟩ := farkas_finset (s.disjSum sp) S (-toRat v) fun c hc hcv => by
    rw [Finset.sum_disjSum] at hcv
    simp only [S, Sum.elim_inl, Sum.elim_inr] at hcv
    set c₁ : (Fin r → ℤ) → ℚ := fun w => c (Sum.inl w)
    set c₂ : (Fin r → ℤ) → ℚ := fun w => c (Sum.inr w)
    have hc₁ : ∀ w ∈ s, 0 ≤ c₁ w := fun w hw => hc _ (Finset.inl_mem_disjSum.mpr hw)
    have hc₂ : ∀ w ∈ sp, 0 ≤ c₂ w := fun w hw => hc _ (Finset.inr_mem_disjSum.mpr hw)
    have hreal : toReal v = ∑ w ∈ sp, (c₂ w : ℝ) • toReal w - ∑ w ∈ s, (c₁ w : ℝ) • toReal w := by
      funext i
      have := congrArg (fun q : ℚ => (q : ℝ)) (congrFun hcv i)
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        toRat] at this
      push_cast at this
      simp only [mul_neg, Finset.sum_neg_distrib] at this
      simp only [c₁, c₂, toReal, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    obtain ⟨ε, hε0, hεle⟩ := exists_pos_rat_forall sp
      (P := fun w ε => (ε : ℝ) * c₂ w ≤ a w) fun w hw => by
        have haw : 0 < a w := (Finset.mem_filter.mp hw).2
        have hc : (0 : ℝ) ≤ c₂ w := by exact_mod_cast hc₂ w hw
        obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (div_pos haw (by linarith : (0 : ℝ) < c₂ w + 1))
        refine ⟨q, by exact_mod_cast hq0, fun ε hε hεq => ?_⟩
        have hq' : (q : ℝ) * (c₂ w + 1) < a w := (lt_div_iff₀ (by linarith)).mp hq
        have hεq' : (ε : ℝ) ≤ q := by exact_mod_cast hεq
        have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
        nlinarith
    refine hε ε (by exact_mod_cast hε0) ?_
    have e1 : ∑ w ∈ s, a w • toReal w - (ε : ℝ) • toReal v =
        ∑ w ∈ s, (a w - if 0 < a w then (ε : ℝ) * c₂ w else 0) • toReal w +
          ∑ w ∈ s, ((ε : ℝ) * c₁ w) • toReal w := by
      have e2 : ∑ w ∈ s, (if 0 < a w then (ε : ℝ) * c₂ w else 0) • toReal w =
          (ε : ℝ) • ∑ w ∈ sp, (c₂ w : ℝ) • toReal w := by
        rw [hsp, Finset.sum_filter, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp [smul_smul]
      have e3 : ∑ w ∈ s, ((ε : ℝ) * c₁ w) • toReal w = (ε : ℝ) • ∑ w ∈ s, (c₁ w : ℝ) • toReal w := by
        rw [Finset.smul_sum]
        simp [smul_smul]
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e2, e3, hreal, smul_sub]
      abel
    rw [e1]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun w hw => ?_)
      (Submodule.sum_mem _ fun w hw => ?_)
    · refine smul_mem_of_nonneg ?_ (subset_cone hw)
      split_ifs with h
      · exact sub_nonneg.mpr (hεle ε hε0 le_rfl w (Finset.mem_filter.mpr ⟨hw, h⟩))
      · simpa using ha w hw
    · exact smul_mem_of_nonneg (mul_nonneg (by exact_mod_cast hε0.le)
        (by exact_mod_cast hc₁ w hw)) (subset_cone hw)
  have hms : ∀ w ∈ s, 0 ≤ ratToReal m ⬝ᵥ toReal w := fun w hw => by
    rw [ratToReal_dotProduct_toReal]
    exact_mod_cast hm _ (Finset.inl_mem_disjSum.mpr hw)
  have hmsp : ∀ w ∈ sp, ratToReal m ⬝ᵥ toReal w = 0 := fun w hw => by
    have h1 := hm _ (Finset.inr_mem_disjSum.mpr hw)
    simp only [S, Sum.elim_inr, dotProduct_neg, neg_nonneg] at h1
    refine le_antisymm ?_ (hms w (Finset.mem_filter.mp hw).1)
    rw [ratToReal_dotProduct_toReal]
    exact_mod_cast h1
  refine ⟨m, mem_dual_cone.mpr hms, ?_, ?_⟩
  · change ratToReal m ⬝ᵥ _ = 0
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    rw [dotProduct_smul, smul_eq_mul]
    by_cases h : 0 < a w
    · rw [hmsp w (Finset.mem_filter.mpr ⟨hw, h⟩), mul_zero]
    · rw [le_antisymm (not_lt.mp h) (ha w hw), zero_mul]
  · change 0 < ratToReal m ⬝ᵥ toReal v
    rw [dotProduct_neg, neg_lt_zero] at hmv
    rw [ratToReal_dotProduct_toReal]
    exact_mod_cast hmv

end Singularity
