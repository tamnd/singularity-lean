/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Functionals of almost norm one on ultrametric normed spaces

Part of item R-W of the plan for Statement F (issue #1434). Let `K` be a complete normed field
and `E` an ultrametric normed space over `K`. For a vector `e` of norm `1`, finitely many vectors
`a i` and a constant `C > 1`, there is a `K`-linear map `φ : E → K` with `φ e = 1` and
`‖φ (a i)‖ ≤ C * ‖a i‖` for every `i`. No spherical completeness is needed, since only finitely
many vectors are controlled and `C` may be any constant above `1`.

## Main results

* `Singularity.Seminorm.mul_infDist_le_norm_smul_add`: for `v` in a subspace `V`, the norm of
  `c • y + v` is at least `‖c‖` times the distance from `y` to `V`.
* `Singularity.Seminorm.isClosed_sup_span_singleton`: over a complete normed field, a closed
  subspace plus a line is closed.
* `Singularity.Seminorm.exists_le_sup_span_singleton_norm_le`: a linear functional on a closed
  subspace, bounded by `C₀`, extends to the subspace plus a line with any bound `C > C₀`.
* `Singularity.Seminorm.exists_linearPMap_eq_one_of_finset`: a functional with value `1` at `e`,
  bounded by `C`, on a closed subspace containing a given finite set.
* `Singularity.Seminorm.exists_functional_eq_one_norm_le_mul`: the linear map `φ : E → K` above.

## Proof

Let `V` be closed and `y ∉ V`, so that `δ`, the distance from `y` to `V`, is positive. If
`c n • y + v n` converges with `v n ∈ V`, then `‖c n - c m‖ * δ` is at most the distance between
the `n`-th and the `m`-th terms, so `c n` is a Cauchy sequence. Its limit `c` exists since `K` is
complete, and `v n` then converges to a point of `V`. So `V ⊔ K ∙ y` is sequentially closed.

For the extension step, let `f` be bounded by `C₀` on the closed domain `D`, let `x ∉ D` and let
`d > 0` be the distance from `x` to `D`. Choose `u₀ ∈ D` with `‖x - u₀‖ < d * C / C₀` and send
`x` to `f u₀`. On `u + c • x` the new functional is `f (u + c • u₀)`, and
`u + c • u₀ = (u + c • x) + c • (u₀ - x)`. Here `‖c • (u₀ - x)‖ ≤ ‖c‖ * d * C / C₀`, which is at
most `‖u + c • x‖ * C / C₀` by the first result. The ultrametric inequality gives
`‖u + c • u₀‖ ≤ ‖u + c • x‖ * C / C₀`, hence the bound `C`. Starting from the functional
`c • e ↦ c` on `K ∙ e`, induction over a finite set adds one vector at a time, with constants
chosen strictly between `1` and `C`. The final functional on its domain extends to all of `E`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Metric Topology

namespace Singularity.Seminorm

variable {K : Type*} [NormedField K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]

/-- For `v` in a subspace `V`, the norm of `c • y + v` is at least `‖c‖` times the distance from
`y` to `V`. -/
theorem mul_infDist_le_norm_smul_add (V : Submodule K E) (y : E) (c : K) {v : E} (hv : v ∈ V) :
    ‖c‖ * infDist y V ≤ ‖c • y + v‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h : c • y + v = c • (y - -(c⁻¹ • v)) := by
    rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h, norm_smul, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    (infDist_le_dist_of_mem (V.neg_mem (V.smul_mem _ hv))) (norm_nonneg c)

/-- Over a complete normed field, a closed subspace plus a line is closed. -/
theorem isClosed_sup_span_singleton [CompleteSpace K] {V : Submodule K E}
    (hV : IsClosed (V : Set E)) (y : E) : IsClosed ((V ⊔ K ∙ y : Submodule K E) : Set E) := by
  by_cases hy : y ∈ V
  · rwa [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem y V).2 hy)]
  have hδ : 0 < infDist y V := (hV.notMem_iff_infDist_pos ⟨0, V.zero_mem⟩).1 hy
  refine IsSeqClosed.isClosed ?_
  intro z x hz hzx
  have hz' : ∀ n, ∃ c : K, ∃ v ∈ V, z n = c • y + v := fun n => by
    obtain ⟨v, hv, w, hw, h⟩ := Submodule.mem_sup.1 (hz n)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact ⟨c, v, hv, by rw [← h, add_comm]⟩
  choose c v hv hzcv using hz'
  have hc : CauchySeq c := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hzx.cauchySeq (ε * infDist y V) (mul_pos hε hδ)
    refine ⟨N, fun n hn => ?_⟩
    have hd : (c n - c N) • y + (v n - v N) = z n - z N := by
      rw [hzcv, hzcv, sub_smul]
      abel
    have h := (mul_infDist_le_norm_smul_add V y (c n - c N) (V.sub_mem (hv n) (hv N))).trans_lt
      (by rw [hd, ← dist_eq_norm]; exact hN n hn)
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_right h hδ.le
  obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hc
  have hv₀ : Tendsto v atTop (𝓝 (x - c₀ • y)) :=
    (hzx.sub (hc₀.smul_const y)).congr fun n => by
      show z n - c n • y = v n
      rw [hzcv]
      abel
  have hmem : x - c₀ • y ∈ V := hV.mem_of_tendsto hv₀ (Eventually.of_forall hv)
  have hx : x = (x - c₀ • y) + c₀ • y := by abel
  rw [SetLike.mem_coe, hx]
  exact Submodule.add_mem_sup hmem (Submodule.mem_span_singleton.2 ⟨c₀, rfl⟩)

variable [IsUltrametricDist E]

/-- **The extension step.** A linear functional `f` on a closed subspace, with
`‖f u‖ ≤ C₀ * ‖u‖`, extends to the subspace plus the line through `x` with the bound
`‖g u‖ ≤ C * ‖u‖`, for any `C > C₀`. -/
theorem exists_le_sup_span_singleton_norm_le (f : E →ₗ.[K] K) (hD : IsClosed (f.domain : Set E))
    {C₀ C : ℝ} (hC₀ : 0 < C₀) (hC : C₀ < C) (hf : ∀ u : f.domain, ‖f u‖ ≤ C₀ * ‖(u : E)‖)
    (x : E) :
    ∃ g : E →ₗ.[K] K, f ≤ g ∧ g.domain = f.domain ⊔ K ∙ x ∧
      ∀ u : g.domain, ‖g u‖ ≤ C * ‖(u : E)‖ := by
  by_cases hx : x ∈ f.domain
  · refine ⟨f, le_rfl, (sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem x _).2 hx)).symm,
      fun u => (hf u).trans (mul_le_mul_of_nonneg_right hC.le (norm_nonneg _))⟩
  have hd : 0 < infDist x f.domain := (hD.notMem_iff_infDist_pos ⟨0, f.domain.zero_mem⟩).1 hx
  have hr : 1 < C / C₀ := (one_lt_div hC₀).2 hC
  obtain ⟨u₀, hu₀, hxu₀⟩ := (infDist_lt_iff ⟨0, f.domain.zero_mem⟩).1
    (lt_mul_of_one_lt_right hd hr)
  refine ⟨f.supSpanSingleton x (f ⟨u₀, hu₀⟩) hx, LinearPMap.left_le_sup _ _ _, rfl, ?_⟩
  rintro ⟨_, hy⟩
  obtain ⟨u, hu, _, hw, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ hx _ hu]
  have h1 : ‖c • (u₀ - x)‖ ≤ C / C₀ * ‖u + c • x‖ := by
    rw [norm_smul, ← dist_eq_norm, dist_comm]
    calc ‖c‖ * dist x u₀ ≤ ‖c‖ * (infDist x f.domain * (C / C₀)) :=
          mul_le_mul_of_nonneg_left hxu₀.le (norm_nonneg c)
      _ = C / C₀ * (‖c‖ * infDist x f.domain) := by ring
      _ ≤ C / C₀ * ‖u + c • x‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm]
          exact mul_infDist_le_norm_smul_add _ x c hu
  have h2 : ‖u + c • u₀‖ ≤ C / C₀ * ‖u + c • x‖ := by
    have h := IsUltrametricDist.norm_add_le_max (u + c • x) (c • (u₀ - x))
    rw [show u + c • x + c • (u₀ - x) = u + c • u₀ by rw [smul_sub]; abel] at h
    exact h.trans (max_le (le_mul_of_one_le_left (norm_nonneg _) hr.le) h1)
  calc ‖f ⟨u, hu⟩ + c • f ⟨u₀, hu₀⟩‖ = ‖f (⟨u, hu⟩ + c • ⟨u₀, hu₀⟩)‖ := by
        rw [LinearPMap.map_add, LinearPMap.map_smul]
    _ ≤ C₀ * ‖u + c • u₀‖ := hf _
    _ ≤ C₀ * (C / C₀ * ‖u + c • x‖) := mul_le_mul_of_nonneg_left h2 hC₀.le
    _ = C * ‖u + c • x‖ := by field_simp

/-- For `e` of norm `1`, a finite set `s` and `C > 1`, there is a linear functional on a closed
subspace containing `e` and `s`, with value `1` at `e` and bounded by `C`. -/
theorem exists_linearPMap_eq_one_of_finset [CompleteSpace K] {e : E} (he : ‖e‖ = 1)
    (s : Finset E) {C : ℝ} (hC : 1 < C) :
    ∃ f : E →ₗ.[K] K, IsClosed (f.domain : Set E) ∧ (∃ h : e ∈ f.domain, f ⟨e, h⟩ = 1) ∧
      (s : Set E) ⊆ f.domain ∧ ∀ u : f.domain, ‖f u‖ ≤ C * ‖(u : E)‖ := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
    refine ⟨LinearPMap.mkSpanSingleton e (1 : K) he0, ?_,
      ⟨Submodule.mem_span_singleton_self e, LinearPMap.mkSpanSingleton_apply K K he0 1⟩,
      by simp, ?_⟩
    · rw [LinearPMap.domain_mkSpanSingleton, ← bot_sup_eq (K ∙ e)]
      exact isClosed_sup_span_singleton (by rw [Submodule.bot_coe]; exact isClosed_singleton) e
    · rintro ⟨_, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      simp only [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, norm_smul, norm_one, he,
        mul_one]
      exact le_mul_of_one_le_left (norm_nonneg c) hC.le
  | insert x s _ ih =>
    obtain ⟨C₀, h1, h2⟩ := exists_between hC
    obtain ⟨f, hfc, ⟨hef, hfe⟩, hs, hf⟩ := ih h1
    obtain ⟨g, hfg, hgd, hg⟩ :=
      exists_le_sup_span_singleton_norm_le f hfc (one_pos.trans h1) h2 hf x
    refine ⟨g, ?_, ⟨hfg.1 hef, ?_⟩, ?_, hg⟩
    · rw [hgd]
      exact isClosed_sup_span_singleton hfc x
    · rw [← hfe]
      exact (hfg.2 (x := ⟨e, hef⟩) (y := ⟨e, hfg.1 hef⟩) rfl).symm
    · rw [Finset.coe_insert, Set.insert_subset_iff, hgd]
      exact ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self x),
        hs.trans fun z hz => Submodule.mem_sup_left hz⟩

/-- **Functionals of almost norm one.** Over a complete normed field `K`, for `e` of norm `1` in
an ultrametric normed space `E`, finitely many vectors `a i` and `C > 1`, there is a `K`-linear
map `φ : E → K` with `φ e = 1` and `‖φ (a i)‖ ≤ C * ‖a i‖` for every `i`. -/
theorem exists_functional_eq_one_norm_le_mul [CompleteSpace K] {e : E} (he : ‖e‖ = 1)
    {ι : Type*} [Finite ι] (a : ι → E) {C : ℝ} (hC : 1 < C) :
    ∃ φ : E →ₗ[K] K, φ e = 1 ∧ ∀ i, ‖φ (a i)‖ ≤ C * ‖a i‖ := by
  classical
  obtain ⟨f, -, ⟨hef, hfe⟩, hs, hf⟩ :=
    exists_linearPMap_eq_one_of_finset (K := K) he (Set.finite_range a).toFinset hC
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f.toFun
  have hφf : ∀ u : f.domain, φ u = f u := fun u => LinearMap.congr_fun hφ u
  refine ⟨φ, (hφf ⟨e, hef⟩).trans hfe, fun i => ?_⟩
  have hi : a i ∈ f.domain := hs (by simp)
  exact (congrArg norm (hφf ⟨a i, hi⟩)).trans_le (hf ⟨a i, hi⟩)

end Singularity.Seminorm
