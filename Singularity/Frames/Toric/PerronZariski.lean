/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Toric
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Perron-Zariski bases

This file proves Theorem 6.5.5 (`PerronZariskiBases`): for an additive map `ℓ : ℤ^m → ℝ` and a finite set `S` of vectors with `ℓ > 0`, there is a basis `b` of `ℤ^m` whose last vectors form a basis of `ker ℓ`, whose first `r'` vectors have `ℓ > 0`, and in which every vector of `S` has first `r'` coordinates at least `1`.

## The proof

The book applies Theorem 6.5.3(3) to a cube around `ℓ`. Here the regular cone is found directly, by an algorithm on integer matrices that amounts to a sequence of star subdivisions of a simplicial cone.

The image `R = ℓ(ℤ^m)` is a free abelian group of some rank `n`, with a basis `e_1, …, e_n`, and `ℓ` becomes the vector `L = (e_1, …, e_n)` of `ℝ^n`. It is injective on `ℤ^n`: `∑ a_i L_i = 0` with `a` integral forces `a = 0`. A state of the algorithm is an integer matrix `U` with rows `u_j` and weights `μ_j ≥ 0` with `L = ∑ μ_j u_j`, where every row is positive on the image `S'` of `S` (`PerronZariski.Good`). Every such `U` has `det U ≠ 0`: a nonzero integer `a` with `U a = 0` would give `∑ a_i L_i = ∑ μ_j (U a)_j = 0`.

* Start (`PerronZariski.exists_start`). With `q = ⌊D L⌋` for a large real `D`, the `2n` integer vectors `q ± n e_j` are positive on `S'`, and `L` is a nonnegative combination of them. A nonnegative combination can be thinned out to one over linearly independent vectors (`PerronZariski.caratheodory`), so to at most `n` of them, and repeating a vector with weight `0` gives a square matrix.
* Step (`PerronZariski.step`). If `det U = d` is not a unit, some entry of row `k` of the adjugate is not divisible by `d`. Reducing the row modulo `d` gives an integer vector `w` with `|d| w = ∑ ρ_j u_j`, `0 ≤ ρ_j < |d|` and some `ρ_j > 0`. So `w` is positive on `S'`. Replacing the row `u_{j₀}` with `ρ_{j₀} > 0` and `μ_{j₀} / ρ_{j₀}` smallest by `w` keeps the weights nonnegative, and the new determinant has absolute value `ρ_{j₀} < |d|`.
* End. When `det U = ±1`, every weight is positive: a row of weight `0` could be replaced by `0`, and the determinant would vanish. The basis `b` with `b.repr a = U a` has `L(b_j) = μ_j > 0`, and `b.repr a j = u_j · a ≥ 1` for `a ∈ S'` (`PerronZariski.core`).

Finally `ℤ^m ≅ R × ker ℓ` by a section of `ℓ : ℤ^m → R`, which exists because `R` is free, and a basis of `R` from the core step together with a basis of `ker ℓ` gives `b`.

## Main results

* `PerronZariski.core`: the case of an injective `L` on `ℤ^n`.
* `perronZariskiBases`: Theorem 6.5.5.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Matrix

namespace Singularity

namespace Toric

namespace PerronZariski

variable {n : ℕ}

/-- A state of the algorithm: integer rows `U j` and weights `μ j ≥ 0` with `L = ∑ μ j U j`, every row positive on `S`. -/
def Good (L : Fin n → ℝ) (S : Finset (Fin n → ℤ)) (U : Matrix (Fin n) (Fin n) ℤ) (μ : Fin n → ℝ) :
    Prop :=
  (∀ j, 0 ≤ μ j) ∧ (∀ i, L i = ∑ j, μ j * (U j i : ℝ)) ∧ ∀ a ∈ S, ∀ j, 0 < (U *ᵥ a) j

/-- The vector `L` is injective on integer vectors. -/
def IsInjective (L : Fin n → ℝ) : Prop :=
  ∀ a : Fin n → ℤ, ∑ i, (a i : ℝ) * L i = 0 → a = 0

lemma pair_eq {L : Fin n → ℝ} {U : Matrix (Fin n) (Fin n) ℤ} {μ : Fin n → ℝ}
    (hL : ∀ i, L i = ∑ j, μ j * (U j i : ℝ)) (v : Fin n → ℤ) :
    ∑ i, (v i : ℝ) * L i = ∑ j, μ j * ((U *ᵥ v) j : ℝ) := by
  simp only [hL, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma det_ne_zero {L : Fin n → ℝ} {U : Matrix (Fin n) (Fin n) ℤ} {μ : Fin n → ℝ}
    (hinj : IsInjective L) (hL : ∀ i, L i = ∑ j, μ j * (U j i : ℝ)) : U.det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv0
  apply hinj
  rw [pair_eq hL, hv]
  simp

lemma mu_pos {L : Fin n → ℝ} {U : Matrix (Fin n) (Fin n) ℤ} {μ : Fin n → ℝ}
    (hinj : IsInjective L) (hμ : ∀ j, 0 ≤ μ j) (hL : ∀ i, L i = ∑ j, μ j * (U j i : ℝ))
    (k : Fin n) : 0 < μ k := by
  rcases (hμ k).lt_or_eq with h | h
  · exact h
  exfalso
  have hL' : ∀ i, L i = ∑ j, μ j * ((U.updateRow k 0) j i : ℝ) := by
    intro i
    rw [hL i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = k
    · subst hj
      simp [← h]
    · simp [Matrix.updateRow_ne hj]
  exact det_ne_zero hinj hL' (Matrix.det_eq_zero_of_row_eq_zero k (by simp))

lemma isUnit_det_of_dvd {U : Matrix (Fin n) (Fin n) ℤ} (hd : U.det ≠ 0)
    (h : ∀ k j, U.det ∣ U.adjugate k j) : IsUnit U.det := by
  choose V hV using h
  have hUV : U * Matrix.of V = 1 := by
    have h1 : U.adjugate = U.det • Matrix.of V := by
      ext k j
      simp [hV k j]
    have h2 := Matrix.mul_adjugate U
    rw [h1, Matrix.mul_smul] at h2
    exact smul_right_injective _ hd h2
  have := congrArg Matrix.det hUV
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact IsUnit.of_mul_eq_one _ this

/-- One step of the algorithm: a state whose determinant is not a unit gives a state whose determinant has smaller absolute value. -/
lemma step {L : Fin n → ℝ} {S : Finset (Fin n → ℤ)} {U : Matrix (Fin n) (Fin n) ℤ}
    {μ : Fin n → ℝ} (hinj : IsInjective L) (hG : Good L S U μ) (hU : ¬ IsUnit U.det) :
    ∃ U' μ', Good L S U' μ' ∧ U'.det.natAbs < U.det.natAbs := by
  obtain ⟨hμ, hL, hS⟩ := hG
  have hd : U.det ≠ 0 := det_ne_zero hinj hL
  obtain ⟨k, j1, hkj⟩ : ∃ k j, ¬ U.det ∣ U.adjugate k j := by
    by_contra h
    push Not at h
    exact hU (isUnit_det_of_dvd hd h)
  set d := U.det with hd_def
  let ρ : Fin n → ℤ := fun j => U.adjugate k j % d
  let q : Fin n → ℤ := fun j => U.adjugate k j / d
  have hρq : ∀ j, ρ j = U.adjugate k j - d * q j := by
    intro j
    have := Int.emod_add_ediv_mul (U.adjugate k j) d
    simp only [ρ, q]
    linarith [mul_comm d (U.adjugate k j / d)]
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => Int.emod_nonneg _ hd
  have hρd : ∀ j, ρ j < |d| := fun j => Int.emod_lt_abs _ hd
  have hρ1 : 0 < ρ j1 :=
    lt_of_le_of_ne (hρ0 j1) (fun h => hkj (Int.dvd_of_emod_eq_zero h.symm))
  let w : Fin n → ℤ := d.sign • (Pi.single k 1 - ∑ j, q j • U j)
  have hrow : ∑ j, U.adjugate k j • U j = d • Pi.single k 1 := by
    funext i
    have := congrFun (congrFun (Matrix.adjugate_mul U) k) i
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at this
    rw [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [this]
    by_cases h : i = k
    · subst h
      simp [hd_def]
    · simp [h, Ne.symm h]
  have hw : |d| • w = ∑ j, ρ j • U j := by
    have hsd : |d| * d.sign = d := by rw [mul_comm]; exact Int.sign_mul_abs d
    simp only [w, smul_smul, hsd, smul_sub, Finset.smul_sum, hρq, sub_smul,
      Finset.sum_sub_distrib, hrow]
    simp only [← mul_assoc, hsd]
  let P := Finset.univ.filter (fun j => 0 < ρ j)
  have hP : P.Nonempty := ⟨j1, by simp [P, hρ1]⟩
  obtain ⟨j0, hj0P, hj0min⟩ := Finset.exists_min_image P (fun j => μ j / (ρ j : ℝ)) hP
  have hρj0 : 0 < ρ j0 := (Finset.mem_filter.mp hj0P).2
  have hρj0' : (0 : ℝ) < ρ j0 := by exact_mod_cast hρj0
  set κ := μ j0 / (ρ j0 : ℝ) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (hμ j0) hρj0'.le
  have hκj0 : μ j0 - κ * ρ j0 = 0 := by
    rw [hκ, div_mul_cancel₀ _ hρj0'.ne', sub_self]
  have hdR : (0 : ℝ) < ((|d| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hd
  refine ⟨U.updateRow j0 w, fun j => if j = j0 then ((|d| : ℤ) : ℝ) * κ else μ j - κ * ρ j,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    dsimp only
    split_ifs with hj
    · exact mul_nonneg hdR.le hκ0
    · rcases (hρ0 j).lt_or_eq with h | h
      · have hle := hj0min j (by simp [P, h])
        have hρj : (0 : ℝ) < ρ j := by exact_mod_cast h
        have := (le_div_iff₀ hρj).mp hle
        linarith
      · rw [← h]
        simpa using hμ j
  · intro i
    have hwi : ((|d| : ℤ) : ℝ) * (w i : ℝ) = ∑ j, (ρ j : ℝ) * (U j i : ℝ) := by
      have := congrFun hw i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
      exact_mod_cast this
    have hterm : ∀ j, (if j = j0 then ((|d| : ℤ) : ℝ) * κ else μ j - κ * ρ j) *
        ((U.updateRow j0 w) j i : ℝ) =
        (μ j - κ * ρ j) * (U j i : ℝ) + if j = j0 then κ * (((|d| : ℤ) : ℝ) * w i) else 0 := by
      intro j
      by_cases hj : j = j0
      · subst hj
        rw [if_pos rfl, if_pos rfl, Matrix.updateRow_self, hκj0]
        ring
      · rw [if_neg hj, if_neg hj, Matrix.updateRow_ne hj]
        ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), hwi, hL i]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    ring
  · intro a ha j
    by_cases hj : j = j0
    · subst hj
      have hmv : (U.updateRow j w *ᵥ a) j = w ⬝ᵥ a := by
        simp [Matrix.mulVec]
      rw [hmv]
      have key : |d| * (w ⬝ᵥ a) = ∑ j, ρ j * (U *ᵥ a) j := by
        rw [← smul_eq_mul, ← smul_dotProduct, hw, sum_dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        rfl
      have hpos : 0 < ∑ j, ρ j * (U *ᵥ a) j :=
        Finset.sum_pos' (fun j _ => mul_nonneg (hρ0 j) (hS a ha j).le)
          ⟨j1, Finset.mem_univ _, mul_pos hρ1 (hS a ha j1)⟩
      rw [← key] at hpos
      exact pos_of_mul_pos_right hpos (abs_nonneg d)
    · simpa [Matrix.mulVec, Matrix.updateRow_ne hj] using hS a ha j
  · have h1 : (U.updateRow j0 (|d| • w)).det = |d| * (U.updateRow j0 w).det := by
      rw [Matrix.det_updateRow_smul]
    have h2 : (U.updateRow j0 (|d| • w)).det = ρ j0 * d := by
      rw [hw, Matrix.det_updateRow_sum]
      rfl
    have h3 : |d| * (U.updateRow j0 w).det = ρ j0 * d := h1.symm.trans h2
    have h4 := congrArg Int.natAbs h3
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_abs, mul_comm (ρ j0).natAbs] at h4
    have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
    have h5 : (U.updateRow j0 w).det.natAbs = (ρ j0).natAbs :=
      Nat.eq_of_mul_eq_mul_left hdpos h4
    rw [h5]
    have := hρd j0
    rw [Int.abs_eq_natAbs] at this
    omega

/-- The algorithm ends: from every state there is a state with a unimodular matrix. -/
lemma exists_unimodular {L : Fin n → ℝ} {S : Finset (Fin n → ℤ)} (hinj : IsInjective L) :
    ∀ (N : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) (μ : Fin n → ℝ), U.det.natAbs = N →
      Good L S U μ → ∃ U' μ', Good L S U' μ' ∧ IsUnit U'.det := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro U μ hN hG
    by_cases hU : IsUnit U.det
    · exact ⟨U, μ, hG, hU⟩
    · obtain ⟨U', μ', hG', hlt⟩ := step hinj hG hU
      exact ih _ (hN ▸ hlt) U' μ' rfl hG'

/-- Caratheodory for cones: a nonnegative combination of integer vectors is a nonnegative combination of linearly independent ones among them. -/
lemma caratheodory {ι : Type*} [DecidableEq ι] (V : ι → Fin n → ℤ) (L : Fin n → ℝ)
    (t : Finset ι) : ∀ (w : ι → ℝ), (∀ i ∈ t, 0 ≤ w i) →
      (∀ k, L k = ∑ i ∈ t, w i * (V i k : ℝ)) →
      ∃ t' ⊆ t, ∃ w' : ι → ℝ, LinearIndependent ℤ (fun i : t' => V i) ∧
        (∀ i ∈ t', 0 ≤ w' i) ∧ ∀ k, L k = ∑ i ∈ t', w' i * (V i k : ℝ) := by
  induction t using Finset.strongInduction with
  | H t ih =>
    intro w hw hL
    by_cases hli : LinearIndependent ℤ (fun i : t => V i)
    · exact ⟨t, subset_rfl, w, hli, hw, hL⟩
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, i0, hi0⟩ := hli
    obtain ⟨G, hG, i1', hi1't, hi1'pos⟩ :
        ∃ G : ι → ℤ, (∑ i ∈ t, G i • V i = 0) ∧ ∃ i ∈ t, 0 < G i := by
      let G0 : ι → ℤ := fun i => if h : i ∈ t then g ⟨i, h⟩ else 0
      have hG0 : ∑ i ∈ t, G0 i • V i = 0 := by
        rw [← Finset.sum_coe_sort t]
        simpa [G0] using hg
      rcases lt_or_gt_of_ne hi0 with h | h
      · refine ⟨-G0, ?_, i0, i0.2, ?_⟩
        · show ∑ i ∈ t, (-G0 i) • V i = 0
          simp only [neg_smul, Finset.sum_neg_distrib, hG0, neg_zero]
        simp [G0, h]
      · exact ⟨G0, hG0, i0, i0.2, by simp [G0, h]⟩
    let P := t.filter (fun i => 0 < G i)
    have hP : P.Nonempty := ⟨i1', Finset.mem_filter.mpr ⟨hi1't, hi1'pos⟩⟩
    obtain ⟨i1, hi1P, hmin⟩ := Finset.exists_min_image P (fun i => w i / (G i : ℝ)) hP
    obtain ⟨hi1t, hi1pos⟩ := Finset.mem_filter.mp hi1P
    have hGi1 : (0 : ℝ) < G i1 := by exact_mod_cast hi1pos
    set κ := w i1 / (G i1 : ℝ) with hκ
    have hκ0 : 0 ≤ κ := div_nonneg (hw i1 hi1t) hGi1.le
    let w'' : ι → ℝ := fun i => w i - κ * G i
    have hw''0 : ∀ i ∈ t, 0 ≤ w'' i := by
      intro i hi
      rcases le_or_gt (G i) 0 with h | h
      · have h' : (G i : ℝ) ≤ 0 := by exact_mod_cast h
        have := hw i hi
        simp only [w'']
        nlinarith
      · have hle := hmin i (Finset.mem_filter.mpr ⟨hi, h⟩)
        have hGi : (0 : ℝ) < G i := by exact_mod_cast h
        have := (le_div_iff₀ hGi).mp hle
        simp only [w'']
        linarith
    have hw''i1 : w'' i1 = 0 := by
      simp only [w'', hκ, div_mul_cancel₀ _ hGi1.ne', sub_self]
    have hGk : ∀ k, ∑ i ∈ t, (G i : ℝ) * (V i k : ℝ) = 0 := by
      intro k
      have := congrFun hG k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact_mod_cast this
    have hL'' : ∀ k, L k = ∑ i ∈ t.erase i1, w'' i * (V i k : ℝ) := by
      intro k
      rw [Finset.sum_erase _ (by simp [hw''i1])]
      have : ∑ i ∈ t, w'' i * (V i k : ℝ) =
          ∑ i ∈ t, w i * (V i k : ℝ) - κ * ∑ i ∈ t, (G i : ℝ) * (V i k : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [w'']; ring
      rw [this, hGk k, hL k]
      ring
    obtain ⟨t', ht', w', h1, h2, h3⟩ := ih (t.erase i1) (Finset.erase_ssubset hi1t) w''
      (fun i hi => hw''0 i (Finset.mem_of_mem_erase hi)) hL''
    exact ⟨t', ht'.trans (Finset.erase_subset _ _), w', h1, h2, h3⟩

/-- The start of the algorithm: `2n` integer vectors `q ± n e_j`, positive on `S`, with `L` a nonnegative combination of them. -/
lemma exists_start (hn : 0 < n) (L : Fin n → ℝ) (S : Finset (Fin n → ℤ))
    (hS : ∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * L i) :
    ∃ (V : Fin n × Bool → Fin n → ℤ) (w : Fin n × Bool → ℝ), (∀ x, 0 ≤ w x) ∧
      (∀ k, L k = ∑ x, w x * (V x k : ℝ)) ∧ ∀ x, ∀ a ∈ S, 0 < V x ⬝ᵥ a := by
  let nm : (Fin n → ℤ) → ℝ := fun a => ∑ i, |(a i : ℝ)|
  let D : ℝ := (∑ a ∈ S, ((n : ℝ) + 1) * nm a / ∑ i, (a i : ℝ) * L i) + 1
  have hnm : ∀ a, 0 ≤ nm a := fun a => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsum0 : 0 ≤ ∑ a ∈ S, ((n : ℝ) + 1) * nm a / ∑ i, (a i : ℝ) * L i :=
    Finset.sum_nonneg fun a ha => div_nonneg (by have := hnm a; positivity) (hS a ha).le
  have hD : 0 < D := by simp only [D]; linarith
  have hDa : ∀ a ∈ S, ((n : ℝ) + 1) * nm a < D * ∑ i, (a i : ℝ) * L i := by
    intro a ha
    have h1 : ((n : ℝ) + 1) * nm a / ∑ i, (a i : ℝ) * L i < D := by
      have := Finset.single_le_sum (f := fun a => ((n : ℝ) + 1) * nm a / ∑ i, (a i : ℝ) * L i)
        (fun a ha => div_nonneg (by have := hnm a; positivity) (hS a ha).le) ha
      simp only [D]
      linarith
    exact (div_lt_iff₀ (hS a ha)).mp h1
  let q : Fin n → ℤ := fun i => ⌊D * L i⌋
  let ε : Fin n → ℝ := fun i => D * L i - q i
  have hε0 : ∀ i, 0 ≤ ε i := fun i => by simp only [ε, q]; linarith [Int.floor_le (D * L i)]
  have hε1 : ∀ i, ε i < 1 := fun i => by simp only [ε, q]; linarith [Int.lt_floor_add_one (D * L i)]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let V : Fin n × Bool → Fin n → ℤ := fun x =>
    q + (if x.2 then (n : ℤ) else -(n : ℤ)) • Pi.single x.1 1
  let w : Fin n × Bool → ℝ := fun x => (1 + if x.2 then ε x.1 else -ε x.1) / (2 * n * D)
  refine ⟨V, w, ?_, ?_, ?_⟩
  · intro x
    simp only [w]
    apply div_nonneg _ (by positivity)
    split_ifs
    · linarith [hε0 x.1]
    · linarith [hε1 x.1]
  · intro k
    have hterm : ∀ j : Fin n, ∑ b : Bool, w (j, b) * (V (j, b) k : ℝ) =
        (q k : ℝ) / (n * D) + if k = j then ε k / D else 0 := by
      intro j
      rw [Fintype.sum_bool]
      simp only [w, V, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, if_true,
        Bool.false_eq_true, if_false]
      split_ifs with h
      · subst h
        push_cast
        field_simp
        ring
      · push_cast
        field_simp
        ring
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq,
      if_pos (Finset.mem_univ _)]
    simp only [ε]
    field_simp
    ring
  · intro x a ha
    have hcast : ((V x ⬝ᵥ a : ℤ) : ℝ) = ∑ i, ((V x i : ℤ) : ℝ) * (a i : ℝ) := by
      simp [dotProduct]
    have hbound : ∀ i, D * ((a i : ℝ) * L i) - |(a i : ℝ)| -
        (if i = x.1 then (n : ℝ) * |(a i : ℝ)| else 0) ≤ ((V x i : ℤ) : ℝ) * (a i : ℝ) := by
      intro i
      have hqi : (q i : ℝ) = D * L i - ε i := by simp only [ε]; ring
      have h1 : ε i * (a i : ℝ) ≤ |(a i : ℝ)| := by
        rcases le_or_gt 0 (a i : ℝ) with h | h
        · rw [abs_of_nonneg h]; nlinarith [hε0 i, hε1 i]
        · rw [abs_of_neg h]; nlinarith [hε0 i, hε1 i]
      simp only [V, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs with hi hb hb
      · push_cast
        rw [hqi]
        nlinarith [neg_abs_le (a i : ℝ), le_abs_self (a i : ℝ)]
      · push_cast
        rw [hqi]
        nlinarith [neg_abs_le (a i : ℝ), le_abs_self (a i : ℝ)]
      · push_cast
        rw [hqi]
        nlinarith [neg_abs_le (a i : ℝ), le_abs_self (a i : ℝ)]
      · push_cast
        rw [hqi]
        nlinarith [neg_abs_le (a i : ℝ), le_abs_self (a i : ℝ)]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), ← Finset.mul_sum] at hsum
    have hj : |(a x.1 : ℝ)| ≤ nm a :=
      Finset.single_le_sum (f := fun i => |(a i : ℝ)|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ x.1)
    have hDa' := hDa a ha
    have hpos : (0 : ℝ) < ((V x ⬝ᵥ a : ℤ) : ℝ) := by
      rw [hcast]
      have : (n : ℝ) * |(a x.1 : ℝ)| ≤ n * nm a := mul_le_mul_of_nonneg_left hj hnR.le
      simp only [nm] at *
      nlinarith
    exact_mod_cast hpos

/-- The case of an injective `L` on `ℤ^n`: there is a basis `c` of `ℤ^n` with `L(c_j) > 0` in which every vector of `S` has all coordinates at least `1`. -/
theorem core (L : Fin n → ℝ) (hinj : IsInjective L) (S : Finset (Fin n → ℤ))
    (hS : ∀ a ∈ S, 0 < ∑ i, (a i : ℝ) * L i) :
    ∃ c : Module.Basis (Fin n) ℤ (Fin n → ℤ),
      (∀ j, 0 < ∑ i, ((c j) i : ℝ) * L i) ∧ ∀ a ∈ S, ∀ j, 1 ≤ c.repr a j := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Pi.basisFun ℤ (Fin 0), fun j => j.elim0, fun _ _ j => j.elim0⟩
  obtain ⟨V, w, hw, hL, hVS⟩ := exists_start hn L S hS
  obtain ⟨t', -, w', hli, hw', hL'⟩ := caratheodory V L Finset.univ w (fun x _ => hw x)
    (fun k => by rw [hL k])
  have hcard : Fintype.card t' ≤ n := by
    simpa using hli.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := t') (β := Fin n)
    (by rw [Fintype.card_fin]; exact hcard)
  let x00 : Fin n × Bool := (⟨0, hn⟩, true)
  let U : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of (Function.extend e (fun x : t' => V x) (fun _ => V x00))
  let μ : Fin n → ℝ := Function.extend e (fun x : t' => w' x) 0
  have hU : ∀ j, (∃ x, e x = j ∧ U j = V x) ∨ U j = V x00 := by
    intro j
    by_cases h : ∃ x, e x = j
    · obtain ⟨x, rfl⟩ := h
      exact Or.inl ⟨x, rfl, e.injective.extend_apply (fun x : t' => V x) (fun _ => V x00) x⟩
    · right
      show Function.extend e (fun x : t' => V x) (fun _ => V x00) j = V x00
      exact Function.extend_apply' _ _ _ h
  have hG : Good L S U μ := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases h : ∃ x, e x = j
      · obtain ⟨x, rfl⟩ := h
        simp only [μ, e.injective.extend_apply]
        exact hw' x x.2
      · simp [μ, Function.extend_apply' _ _ _ h]
    · intro k
      rw [hL' k, ← Finset.sum_coe_sort t']
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp [μ, U, e.injective.extend_apply]
      · intro j _ hj
        have h : ¬ ∃ x, e x = j := by
          rintro ⟨x, rfl⟩
          exact hj (Finset.mem_map_of_mem e (Finset.mem_univ x))
        simp [μ, Function.extend_apply' _ _ _ h]
    · intro a ha j
      have hmv : (U *ᵥ a) j = U j ⬝ᵥ a := rfl
      rw [hmv]
      rcases hU j with ⟨x, -, hx⟩ | hx <;> rw [hx] <;> exact hVS _ a ha
  obtain ⟨U', μ', ⟨hμ', hL'', hS'⟩, hunit⟩ := exists_unimodular hinj _ U μ rfl hG
  let E := Matrix.toLinearEquiv' U' (Matrix.invertibleOfIsUnitDet U' hunit)
  have hE : ∀ v, E v = U' *ᵥ v := fun v => rfl
  refine ⟨(Pi.basisFun ℤ (Fin n)).map E.symm, ?_, ?_⟩
  · intro j
    have hy : U' *ᵥ ((Pi.basisFun ℤ (Fin n)).map E.symm j) = Pi.single j 1 := by
      rw [Module.Basis.map_apply, ← hE, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    rw [pair_eq hL'', hy]
    simpa [Pi.single_apply] using mu_pos hinj hμ' hL'' j
  · intro a ha j
    have h := hS' a ha j
    have hrepr : ((Pi.basisFun ℤ (Fin n)).map E.symm).repr a j = (U' *ᵥ a) j := by
      simp [Module.Basis.map_repr, hE]
    rw [hrepr]
    omega

end PerronZariski

end Toric

open Toric PerronZariski

/-- Theorem 6.5.5 (Perron-Zariski bases). -/
theorem perronZariskiBases : PerronZariskiBases := by
  classical
  intro m ℓ S hS
  let f : (Fin m → ℤ) →ₗ[ℤ] ℝ := ℓ.toIntLinearMap
  let R := LinearMap.range f
  let f' : (Fin m → ℤ) →ₗ[ℤ] R := f.rangeRestrict
  have hf' : ∀ a, ((f' a : R) : ℝ) = ℓ a := fun a => rfl
  let n := Module.finrank ℤ R
  let bR := Module.finBasis ℤ R
  let L : Fin n → ℝ := fun i => (bR i : ℝ)
  have hcoe : ∀ y : R, ∑ i, ((bR.equivFun y i : ℤ) : ℝ) * L i = (y : ℝ) := by
    intro y
    have hv : ∀ v : Fin n → ℤ, ((∑ i, v i • bR i : R) : ℝ) = ∑ i, (v i : ℝ) * L i := by
      intro v
      simp [L, zsmul_eq_mul]
    rw [← hv, bR.sum_equivFun]
  have hinj : IsInjective L := by
    intro a ha
    have h0 : ∑ i, a i • bR i = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, zsmul_eq_mul, L] using ha
    funext i
    exact Fintype.linearIndependent_iff.mp bR.linearIndependent a h0 i
  let S' := S.image (fun a => bR.equivFun (f' a))
  have hS' : ∀ a ∈ S', 0 < ∑ i, (a i : ℝ) * L i := by
    intro a ha
    obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ha
    rw [hcoe]
    exact hS a0 ha0
  obtain ⟨c, hc1, hc2⟩ := core L hinj S' hS'
  let cR : Module.Basis (Fin n) ℤ R := c.map bR.equivFun.symm
  have hcR : ∀ y j, cR.repr y j = c.repr (bR.equivFun y) j := fun y j => by
    simp [cR, Module.Basis.map_repr]
  have hcRv : ∀ j, ((cR j : R) : ℝ) = ∑ i, ((c j i : ℤ) : ℝ) * L i := by
    intro j
    rw [show cR j = bR.equivFun.symm (c j) from Module.Basis.map_apply _ _ _, ← hcoe,
      LinearEquiv.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f' LinearMap.id
    (LinearMap.surjective_rangeRestrict f)
  have hσy : ∀ y, f' (σ y) = y := fun y => LinearMap.congr_fun hσ y
  let K := LinearMap.ker f'
  let bK := Module.finBasis ℤ K
  have hmemK : ∀ a, a - σ (f' a) ∈ K := fun a => by
    simp [K, LinearMap.mem_ker, hσy]
  let E : (Fin m → ℤ) ≃ₗ[ℤ] R × K := LinearEquiv.ofLinearMap
    (f'.prod ((LinearMap.id - σ ∘ₗ f').codRestrict K hmemK))
    (σ.coprod K.subtype)
    (by
      apply LinearMap.ext
      intro p
      have hk : f' (p.2 : Fin m → ℤ) = 0 := p.2.2
      ext
      · simp [hσy, hk]
      · simp [hσy, hk])
    (by
      apply LinearMap.ext
      intro a
      simp)
  let B0 := (cR.prod bK).map E.symm
  have hB0repr : ∀ a j, B0.repr a (Sum.inl j) = cR.repr (f' a) j := fun a j => by
    simp [B0, Module.Basis.map_repr, Module.Basis.prod_repr_inl, E]
  have hB0 : ∀ j, B0 (Sum.inl j) = σ (cR j) := fun j => by
    simp [B0, Module.Basis.map_apply, Module.Basis.prod_apply, E]
  have hcard : n + Module.finrank ℤ K = m := by
    have := Module.finrank_eq_card_basis B0
    simpa [Module.finrank_fin_fun] using this.symm
  let e : Fin n ⊕ Fin (Module.finrank ℤ K) ≃ Fin m := finSumFinEquiv.trans (finCongr hcard)
  have he : ∀ j : Fin m, (h : j.val < n) → e.symm j = Sum.inl ⟨j.val, h⟩ := by
    intro j h
    rw [Equiv.symm_apply_eq]
    ext
    simp [e]
  refine ⟨n, B0.reindex e, by omega, ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro ha j hj
      have h0 : f' a = 0 := Subtype.ext (by simpa [hf'] using ha)
      rw [Module.Basis.repr_reindex_apply, he j hj, hB0repr, h0]
      simp
    · intro h
      have h0 : cR.repr (f' a) = 0 := by
        ext j
        have := h ⟨j.val, by omega⟩ (by simp)
        rw [Module.Basis.repr_reindex_apply, he _ (by simp), hB0repr] at this
        simpa using this
      have : f' a = 0 := by simpa using h0
      rw [← hf', this]
      rfl
  · intro j hj
    rw [Module.Basis.reindex_apply, he j hj, hB0, ← hf', hσy, hcRv]
    exact hc1 _
  · intro a ha j hj
    rw [Module.Basis.repr_reindex_apply, he j hj, hB0repr, hcR]
    exact hc2 _ (Finset.mem_image_of_mem _ ha) _

end Singularity
