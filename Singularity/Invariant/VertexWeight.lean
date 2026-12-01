/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.PolyhedronInvariants
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Finsupp.PWO

/-!
# A weight that selects a vertex of the projected polyhedron

This file proves the existence statement in Volume 6, Definition 3.1.3 of the handbook. Let `y` be a vertex of the projected Newton polyhedron `Δ(h; u; X)`. Then there is `α ∈ ℝ_{>0}^n` such that `y` is the only point of `Δ(h; u; X)` where `|·|_α` is minimal. The polyhedron is `projPolyhedron f` of `Singularity.Invariant.CharacteristicPolyhedron`, and the weight `|x|_w = ∑_j w_j x_j` is `linWeight w`.

The set of the points `α / i` can be infinite, because a power series can have infinitely many monomials. By the lemma of Dickson, the exponents of the monomials of each coefficient have only finitely many minimal elements. Each other exponent is the sum of a minimal one and an element of `ℕ^σ`. So the polyhedron is `conv(F) + ℝ_{≥0}^σ` for a finite set `F` of points `α / i`.

For a finite set `F`, the proof uses the theorem of Hahn and Banach. Let `y` be a vertex of `Δ = conv(F) + ℝ_{≥0}^σ`, and let `T = F \ {y}`. The point `y` is not in the closed convex set `conv(T) + ℝ_{≥0}^σ`. A separating linear form `g` has nonnegative coefficients, because the set is stable under the orthant. A small positive perturbation of `g` gives a weight `w > 0` with `|y|_w < |b|_w` for each `b ∈ T`. Such a weight has `y` as its only minimum point on `Δ`.

## Main results

* `isUniqueMinimizer_of_forall_lt`: if `w > 0` and `|y|_w < |b|_w` for each `b ∈ F` with `b ≠ y`, then `y` is the only minimum point of `|·|_w` on `conv(F) + ℝ_{≥0}^σ`.
* `exists_pos_isUniqueMinimizer_of_finite`: for a finite set `F`, each vertex of `conv(F) + ℝ_{≥0}^σ` is the only minimum point of `|·|_w` for a weight `w > 0`.
* `exists_finite_projPolyhedron_eq`: the polyhedron `Δ(f; x; z)` is `conv(F) + ℝ_{≥0}^σ` for a finite set `F` of points `α / i`.
* `exists_pos_isUniqueMinimizer_of_mem_extremePoints_projPolyhedron`: Volume 6, Definition 3.1.3. Each vertex of `Δ(f; x; z)` is the only minimum point of `|·|_w` for a weight `w > 0`.

## References

* [Hir67] H. Hironaka, *Characteristic polyhedra of singularities*, J. Math. Kyoto Univ. 7 (1967).
-/

open Polynomial Pointwise

namespace Singularity

variable {σ : Type*}

/-! ### Polyhedra with a finite set of generators -/

theorem isClosed_orthant : IsClosed (orthant σ) := by
  have h : orthant σ = ⋂ j, {v : σ → ℝ | 0 ≤ v j} := by
    ext v
    simp [orthant]
  rw [h]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)

/-- For a finite set `F`, the set `conv(F) + ℝ_{≥0}^σ` is closed. -/
theorem isClosed_convexHull_add_orthant {F : Set (σ → ℝ)} (hF : F.Finite) :
    IsClosed (convexHull ℝ F + orthant σ) :=
  isClosed_orthant.add_left_of_isCompact (hF.isCompact_convexHull ℝ)

/-- Let `y` be a vertex of `conv(F) + ℝ_{≥0}^σ`. Then `y` is not in `conv(F \ {y}) + ℝ_{≥0}^σ`. -/
theorem notMem_convexHull_diff_add_orthant {F : Set (σ → ℝ)} {y : σ → ℝ}
    (hy : y ∈ (convexHull ℝ F + orthant σ).extremePoints ℝ) :
    y ∉ convexHull ℝ (F \ {y}) + orthant σ := by
  rintro ⟨c, hc, v, hv, hcv⟩
  have hsub : convexHull ℝ (F \ {y}) ⊆ convexHull ℝ F + orthant σ :=
    fun u hu => ⟨u, convexHull_mono Set.sdiff_subset hu, 0, zero_mem_orthant, add_zero u⟩
  have h2 : c + (2 : ℝ) • v ∈ convexHull ℝ F + orthant σ :=
    ⟨c, convexHull_mono Set.sdiff_subset hc, (2 : ℝ) • v, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by norm_num) (hv i), rfl⟩
  have hseg : y ∈ openSegment ℝ c (c + (2 : ℝ) • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← hcv]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcy : c = y := hy.2 (hsub hc) h2 hseg
  rw [hcy] at hc
  have hext := inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hc, hy⟩
  exact (extremePoints_convexHull_subset hext).2 (Set.mem_singleton y)

/-! ### The projected polyhedron has a finite set of generators -/

/-- The projected polyhedron `Δ(f; x; z)` is `conv(F) + ℝ_{≥0}^σ` for a finite set `F` of points `α / i`. For each `i`, the set `F` contains the points `β / i` for the minimal exponents `β` of the monomials of `a_i`. There are only finitely many of them by the lemma of Dickson. -/
theorem exists_finite_projPolyhedron_eq {k : Type*} [CommSemiring k] [Finite σ]
    (f : (MvPowerSeries σ k)[X]) :
    ∃ F : Set (σ → ℝ), F.Finite ∧ F ⊆ projPoints f ∧
      projPolyhedron f = convexHull ℝ F + orthant σ := by
  classical
  let S : ℕ → Set (σ →₀ ℕ) :=
    fun i => {α | MvPowerSeries.coeff α (f.coeff (f.natDegree - i)) ≠ 0}
  let M : ℕ → Set (σ →₀ ℕ) := fun i => {α | Minimal (· ∈ S i) α}
  have hM : ∀ i, (M i).Finite := fun i =>
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hsub : (⋃ i ∈ Set.Icc 1 f.natDegree,
      (fun α => (i : ℝ)⁻¹ • expToReal α) '' M i) ⊆ projPoints f := by
    refine Set.iUnion₂_subset fun i hi => ?_
    rintro _ ⟨α, hα, rfl⟩
    exact ⟨i, hi.1, hi.2, α, hα.prop, rfl⟩
  refine ⟨_, (Set.finite_Icc 1 f.natDegree).biUnion fun i _ => (hM i).image _, hsub, ?_⟩
  rw [projPolyhedron]
  refine subset_antisymm ?_ (Set.add_subset_add_right (convexHull_mono hsub))
  refine convexHull_add_orthant_subset ?_ (convex_convexHull_add_orthant _)
    (convexHull_add_orthant_add_orthant _).subset
  rintro _ ⟨i, hi1, him, α, hα, rfl⟩
  obtain ⟨β, hβα, hβ⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S i) α hα
  refine ⟨(i : ℝ)⁻¹ • expToReal β, subset_convexHull ℝ _ ?_,
    (i : ℝ)⁻¹ • expToReal (α - β), fun l => ?_, ?_⟩
  · exact Set.mem_biUnion (show i ∈ Set.Icc 1 f.natDegree from ⟨hi1, him⟩) ⟨β, hβ, rfl⟩
  · simp only [Pi.smul_apply, expToReal_apply, smul_eq_mul]
    positivity
  · dsimp only
    rw [← smul_add, ← map_add, add_tsub_cancel_of_le hβα]

variable [Fintype σ]

/-- A continuous linear form on `ℝ^σ` is the weight `|·|_w`, where `w_i` is the value of the form at the `i`-th unit vector. -/
theorem strongDual_apply_eq_linWeight [DecidableEq σ] (g : StrongDual ℝ (σ → ℝ)) (x : σ → ℝ) :
    g x = linWeight (fun i => g fun j => if i = j then 1 else 0) x := by
  have h := (g : (σ → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ x
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
  rw [h, linWeight]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem linWeight_add_const (w : σ → ℝ) (ε : ℝ) (x : σ → ℝ) :
    linWeight (fun j => w j + ε) x = linWeight w x + ε * ∑ j, x j := by
  simp only [linWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Let `y ∈ F` and let `w > 0` be a weight with `|y|_w < |b|_w` for each other point `b` of `F`. Then `y` is the only minimum point of `|·|_w` on `conv(F) + ℝ_{≥0}^σ`. The set `F` can be infinite. -/
theorem isUniqueMinimizer_of_forall_lt {F : Set (σ → ℝ)} {y : σ → ℝ} (hyF : y ∈ F)
    {w : σ → ℝ} (hw : ∀ j, 0 < w j) (h : ∀ b ∈ F \ {y}, linWeight w y < linWeight w b) :
    IsUniqueMinimizer w (convexHull ℝ F + orthant σ) y := by
  have hlin := isLinearMap_linWeight w
  have hT : convexHull ℝ (F \ {y}) ⊆ {x | linWeight w y < linWeight w x} :=
    convexHull_min h (convex_halfSpace_gt hlin _)
  have key : ∀ c ∈ convexHull ℝ F, linWeight w y ≤ linWeight w c ∧
      (linWeight w c = linWeight w y → c = y) := by
    intro c hc
    have hFeq : F = insert y (F \ {y}) := (Set.insert_sdiff_self_of_mem hyF).symm
    rcases (F \ {y}).eq_empty_or_nonempty with hE | hne
    · rw [hFeq, hE] at hc
      simp only [insert_empty_eq, convexHull_singleton, Set.mem_singleton_iff] at hc
      rw [hc]
      exact ⟨le_rfl, fun _ => rfl⟩
    · rw [hFeq, convexHull_insert hne, mem_convexJoin] at hc
      obtain ⟨a, ha, c', hc', s, t, hs, ht, hst, rfl⟩ := hc
      rw [Set.mem_singleton_iff] at ha
      rw [ha]
      have hlt : linWeight w y < linWeight w c' := hT hc'
      have hval : linWeight w (s • y + t • c') =
          linWeight w y + t * (linWeight w c' - linWeight w y) := by
        rw [hlin.map_add, hlin.map_smul, hlin.map_smul, smul_eq_mul, smul_eq_mul,
          show s = 1 - t by linarith]
        ring
      rw [hval]
      have hprod : 0 ≤ t * (linWeight w c' - linWeight w y) := mul_nonneg ht (by linarith)
      refine ⟨by linarith, fun heq => ?_⟩
      have hm : t * (linWeight w c' - linWeight w y) = 0 := by linarith
      rcases mul_eq_zero.mp hm with h0 | h0
      · rw [h0, show s = 1 by linarith, one_smul, zero_smul, add_zero]
      · linarith
  refine ⟨subset_convexHull_add_orthant F hyF, ?_⟩
  rintro _ ⟨c, hc, v, hv, rfl⟩
  obtain ⟨hle, heq⟩ := key c hc
  have hv0 : 0 ≤ linWeight w v := linWeight_nonneg (fun j => (hw j).le) hv
  rw [hlin.map_add]
  refine ⟨by linarith, fun h' => ?_⟩
  have hLv : linWeight w v = 0 := by linarith
  have hv' : v = 0 := by
    funext j
    rw [linWeight] at hLv
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i).le (hv i)).mp hLv j
      (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with h0 | h0
    · exact absurd h0 (hw j).ne'
    · exact h0
  dsimp only
  rw [hv', add_zero]
  exact heq (by linarith)

/-- Let `F` be finite and let `y` be a vertex of `conv(F) + ℝ_{≥0}^σ`. Then there is a weight `w > 0` with `|y|_w < |b|_w` for each `b ∈ F` with `b ≠ y`. -/
theorem exists_pos_forall_linWeight_lt_of_finite {F : Set (σ → ℝ)} (hF : F.Finite) {y : σ → ℝ}
    (hy : y ∈ (convexHull ℝ F + orthant σ).extremePoints ℝ) :
    ∃ w : σ → ℝ, (∀ j, 0 < w j) ∧ ∀ b ∈ F \ {y}, linWeight w y < linWeight w b := by
  classical
  rcases (F \ {y}).eq_empty_or_nonempty with hE | ⟨b0, hb0⟩
  · refine ⟨fun _ => 1, fun _ => one_pos, fun b hb => ?_⟩
    rw [hE] at hb
    simp at hb
  have hTf : (F \ {y}).Finite := hF.subset Set.sdiff_subset
  obtain ⟨g, u, hgy, hgC⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull_add_orthant (F \ {y})) (isClosed_convexHull_add_orthant hTf)
    (notMem_convexHull_diff_add_orthant hy)
  set w0 : σ → ℝ := fun i => g fun j => if i = j then 1 else 0 with hw0
  have hg : ∀ x, g x = linWeight w0 x := strongDual_apply_eq_linWeight g
  have hb0C : b0 ∈ convexHull ℝ (F \ {y}) + orthant σ := subset_convexHull_add_orthant _ hb0
  have hgb0 := hgC b0 hb0C
  have hw0nn : ∀ j, 0 ≤ w0 j := by
    intro j
    by_contra hneg
    push_neg at hneg
    set e : σ → ℝ := fun l => if j = l then 1 else 0 with he
    set t : ℝ := (g b0 - g y) / (-w0 j) with htdef
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have hmem : b0 + t • e ∈ convexHull ℝ (F \ {y}) + orthant σ := by
      rw [← convexHull_add_orthant_add_orthant]
      refine ⟨b0, hb0C, t • e, fun l => ?_, rfl⟩
      simp only [e, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [ht]
    have h1 := hgC _ hmem
    have hge : g e = w0 j := rfl
    rw [map_add, map_smul, smul_eq_mul, hge] at h1
    have hne0 : -w0 j ≠ 0 := by linarith
    have h2 : t * w0 j = -(g b0 - g y) := by
      calc t * w0 j = -((g b0 - g y) / (-w0 j) * (-w0 j)) := by rw [htdef]; ring
        _ = -(g b0 - g y) := by rw [div_mul_cancel₀ _ hne0]
    linarith
  obtain ⟨R, hR⟩ := (hTf.image fun b => ∑ j, y j - ∑ j, b j).bddAbove
  set m : ℝ := u - g y with hm
  have hm0 : 0 < m := by linarith
  set ε : ℝ := m / (max R 0 + 1) with hε
  have hR1 : 0 < max R 0 + 1 := by positivity
  have hε0 : 0 < ε := div_pos hm0 hR1
  have hεR : ε * (max R 0 + 1) = m := div_mul_cancel₀ _ hR1.ne'
  refine ⟨fun j => w0 j + ε, fun j => by linarith [hw0nn j], fun b hb => ?_⟩
  rw [linWeight_add_const, linWeight_add_const, ← hg, ← hg]
  have hgb := hgC b (subset_convexHull_add_orthant _ hb)
  have hRb : ∑ j, y j - ∑ j, b j ≤ max R 0 := (hR ⟨b, hb, rfl⟩).trans (le_max_left _ _)
  have h3 : ε * (∑ j, y j - ∑ j, b j) ≤ ε * max R 0 := mul_le_mul_of_nonneg_left hRb hε0.le
  linarith

/-- Let `F` be a finite set, and let `y` be a vertex of `conv(F) + ℝ_{≥0}^σ`. Then there is a weight `w > 0` such that `y` is the only point of `conv(F) + ℝ_{≥0}^σ` where `|·|_w` is minimal. -/
theorem exists_pos_isUniqueMinimizer_of_finite {F : Set (σ → ℝ)} (hF : F.Finite) {y : σ → ℝ}
    (hy : y ∈ (convexHull ℝ F + orthant σ).extremePoints ℝ) :
    ∃ w : σ → ℝ, (∀ j, 0 < w j) ∧ IsUniqueMinimizer w (convexHull ℝ F + orthant σ) y := by
  obtain ⟨w, hw, hlt⟩ := exists_pos_forall_linWeight_lt_of_finite hF hy
  exact ⟨w, hw, isUniqueMinimizer_of_forall_lt (extremePoints_convexHull_add_orthant_subset F hy)
    hw hlt⟩

/-! ### The weight of a vertex of the projected polyhedron -/

variable {k : Type*} [CommSemiring k]

/-- Volume 6, Definition 3.1.3. Let `y` be a vertex of the projected polyhedron `Δ(f; x; z)`. Then there is a weight `w` with `w_j > 0` for each `j` such that `y` is the only point of `Δ(f; x; z)` where `|·|_w` is minimal. -/
theorem exists_pos_isUniqueMinimizer_of_mem_extremePoints_projPolyhedron
    {f : (MvPowerSeries σ k)[X]} {y : σ → ℝ} (hy : y ∈ (projPolyhedron f).extremePoints ℝ) :
    ∃ w : σ → ℝ, (∀ j, 0 < w j) ∧ IsUniqueMinimizer w (projPolyhedron f) y := by
  obtain ⟨F, hF, -, hEq⟩ := exists_finite_projPolyhedron_eq f
  rw [hEq] at hy ⊢
  exact exists_pos_isUniqueMinimizer_of_finite hF hy

end Singularity
