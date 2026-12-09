/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Known.TameRestrict

/-!
# The tame coordinate theorem in the form of the book

This file proves Theorem 19.2.6 of Volume 10 in the form of the book, as a corollary of the abstract form `Singularity.RatFuncTranslation.tameTranslation_isApproximateAdditiveFlow` of `Known/TameRestrict.lean`. Let `L` be a complete nonarchimedean normed field of characteristic `p` that is algebraically closed; in the book `L = Ω̂`. Let `M ⊆ L` be a subfield, `M̄` the algebraic closure of `M` in `L`, `C` the closure of `M̄` in `L`, `y ∈ L` and `E` the closure of `C(y)` in `L`. Let `K ⊆ L` be a subfield containing `M` and `y`, with a finite `p`-basis `B` whose members are `y` or lie in `M`; in the book `M = k(x_1, …, x_{n-1})` and `B = B_k ∪ {x_1, …, x_{n-1}, y}`, a `p`-basis of `K` by `Singularity.RatFuncTranslation.exists_pBasisSet_of_isSeparable`. Assume

* (a) `ρ = dist(y, C) > 0`;
* (b) `|y - c| > ρ` for every `c ∈ C`;
* (c) `K ⊆ E`.

Then the Hasse-Schmidt map `θ` of `K` with `θ(y) = y + t` and `θ(b) = b` for the other members `b` of `B` (`Singularity.RatFuncTranslation.tameTranslation`) is iterative, fixes `M` pointwise, and is an approximate additive flow of radius `ρ`. It is unique by `Singularity.RatFuncTranslation.eq_tameTranslation`, and `θ_1 = ∂_y` by `Singularity.RatFuncTranslation.derivation_tameTranslation`.

## Proof

The abstract form is applied with `F = M̄`. Every root of a nonzero polynomial over `M̄` is algebraic over `M`, so it lies in `M̄ ⊆ C`, and (b) gives the bound on the roots that the abstract form asks for; with the root `y` it also shows that `y` is transcendental over `M̄`. The passage from `M̄` to its closure `C` happens in two places. First, the closure of `M̄(y)` is closed and contains `M̄` and `y`, so it contains `C` and `C(y)`, hence `E`, and (c) gives the hypothesis `K ⊆ closure of M̄(y)` of the abstract form. Second, Step 5 of the book: for `Λ₁ > ρ`, (a) gives `c ∈ C` with `|y - c| < Λ₁`, the density of `M̄` in `C` gives `α ∈ M̄` with `|c - α| < Λ₁`, so `|y - α| < Λ₁`, and the minimal polynomial `P` of `α` over `M` has `P(y) ∈ K` and the root `α`.

## Main definitions

* `Singularity.RatFuncTranslation.closureAlgClosure`: the closure `C` of `M̄`.
* `Singularity.RatFuncTranslation.tameField`: the closure `E` of `C(y)`.

## Main results

* `Singularity.RatFuncTranslation.mem_algebraicClosure_of_mem_roots`: the roots of a nonzero polynomial over `M̄` lie in `M̄`.
* `Singularity.RatFuncTranslation.exists_near_root_of_infDist`: Step 5 of the book, from (a), a root of a polynomial over `M` near `y`.
* `Singularity.RatFuncTranslation.tameField_le_closureField`: `E` lies in the closure of `M̄(y)`.
* `Singularity.RatFuncTranslation.tameTranslation_isApproximateAdditiveFlow_of_infDist`: **Theorem 19.2.6**, `θ` is an approximate additive flow of radius `ρ`.
* `Singularity.RatFuncTranslation.tameTranslation_isIterative_of_infDist`: `θ` is iterative.
* `Singularity.RatFuncTranslation.tameTranslation_eq_C_of_mem`: `θ` fixes `M` pointwise.
-/

open Polynomial NNReal

noncomputable section

namespace Singularity

namespace RatFuncTranslation

section Defs

variable {L : Type*} [NormedField L] (M : Subfield L) (y : L)

/-- The closure `C` of the algebraic closure `M̄` of `M` in `L`. -/
def closureAlgClosure : Subfield L :=
  (algebraicClosure M L).toSubfield.topologicalClosure

/-- The closure `E` of `C(y)` in `L`. -/
def tameField : Subfield L :=
  (Subfield.closure (insert y (closureAlgClosure M : Set L))).topologicalClosure

theorem algebraicClosure_le_closureAlgClosure :
    (algebraicClosure M L).toSubfield ≤ closureAlgClosure M :=
  Subfield.le_topologicalClosure _

end Defs

variable {L : Type*} [NormedField L] {M : Subfield L} {y : L} {ρ : ℝ≥0}

/-- The roots of a nonzero polynomial over `M̄` are algebraic over `M`, so they lie in `M̄`. -/
theorem mem_algebraicClosure_of_mem_roots {P : (algebraicClosure M L)[X]} (hP : P ≠ 0) {α : L}
    (hα : α ∈ (P.map (algebraMap (algebraicClosure M L) L)).roots) :
    α ∈ algebraicClosure M L := by
  rw [mem_algebraicClosure_iff]
  refine IsAlgebraic.restrictScalars (R := M) (S := algebraicClosure M L) ⟨P, hP, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  exact (mem_roots'.1 hα).2

variable [IsUltrametricDist L]

/-- **Theorem 19.2.6**, hypothesis (b) for `F = M̄`: every root `α` of every nonzero polynomial over `M̄` has `|y - α| > ρ`. -/
theorem lt_valuation_of_mem_roots (hb : ∀ c ∈ closureAlgClosure M, (ρ : ℝ) < ‖y - c‖)
    (P : (algebraicClosure M L)[X]) (hP : P ≠ 0) (α : L)
    (hα : α ∈ (P.map (algebraMap (algebraicClosure M L) L)).roots) :
    ρ < NormedField.valuation (y - α) := by
  have h := hb α (algebraicClosure_le_closureAlgClosure M (mem_algebraicClosure_of_mem_roots hP hα))
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm]
  exact h

/-- Under (b), `y` is transcendental over `M̄`. -/
theorem eval₂_ne_zero_of_lt_norm (hb : ∀ c ∈ closureAlgClosure M, (ρ : ℝ) < ‖y - c‖)
    (P : (algebraicClosure M L)[X]) (hP : P ≠ 0) :
    eval₂ (algebraMap (algebraicClosure M L) L) y P ≠ 0 := fun h => by
  have hlt := lt_valuation_of_mem_roots hb P hP y
    (by rw [mem_roots (Polynomial.map_ne_zero hP), IsRoot, eval_map]; exact h)
  rw [sub_self, map_zero] at hlt
  exact absurd hlt (not_lt.2 zero_le)

/-- **Theorem 19.2.6, Step 5**, the root near `y`. If `ρ = dist(y, C)`, then for every `Λ₁ > ρ` there is `α ∈ M̄` with `|y - α| ≤ Λ₁`, a root of the minimal polynomial `P` of `α` over `M`, and `P(y) ∈ K` for every subfield `K` containing `M` and `y`. -/
theorem exists_near_root_of_infDist
    (ha : (ρ : ℝ) = Metric.infDist y (closureAlgClosure M : Set L)) {K : Subfield L}
    (hMK : M ≤ K) (hyK : y ∈ K) {Λ₁ : ℝ≥0} (hΛ : ρ < Λ₁) :
    ∃ P : (algebraicClosure M L)[X], P ≠ 0 ∧
      eval₂ (algebraMap (algebraicClosure M L) L) y P ∈ K ∧
      ∃ α ∈ (P.map (algebraMap (algebraicClosure M L) L)).roots,
        NormedField.valuation (y - α) ≤ Λ₁ := by
  have hne : (closureAlgClosure M : Set L).Nonempty := ⟨0, zero_mem _⟩
  have h₁ : Metric.infDist y (closureAlgClosure M : Set L) < Λ₁ := by
    rw [← ha]
    exact_mod_cast hΛ
  obtain ⟨c, hc, hyc⟩ := (Metric.infDist_lt_iff hne).1 h₁
  have hΛ0 : (0 : ℝ) < Λ₁ := by exact_mod_cast (zero_le.trans_lt hΛ : (0 : ℝ≥0) < Λ₁)
  obtain ⟨α, hα, hcα⟩ := Metric.mem_closure_iff.1 hc (Λ₁ : ℝ) hΛ0
  have hyα : dist y α < Λ₁ := (dist_triangle_max y c α).trans_lt (max_lt hyc hcα)
  have hint : IsIntegral M α := (mem_algebraicClosure_iff.1 hα).isIntegral
  refine ⟨(minpoly M α).map (algebraMap M (algebraicClosure M L)),
    ((minpoly.monic hint).map _).ne_zero, ?_, α, ?_, ?_⟩
  · rw [eval₂_map, ← IsScalarTower.algebraMap_eq, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hMK ((minpoly M α).coeff i).2) (pow_mem hyK i)
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)), IsRoot, eval_map, ← aeval_def,
      minpoly.aeval]
  · rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, ← dist_eq_norm]
    exact hyα.le

omit [IsUltrametricDist L] in
/-- The closure `E` of `C(y)` lies in the closure of `M̄(y)`, since the latter is closed and contains `M̄` and `y`. -/
theorem tameField_le_closureField
    (hy : ∀ P : (algebraicClosure M L)[X], P ≠ 0 →
      eval₂ (algebraMap (algebraicClosure M L) L) y P ≠ 0) :
    tameField M y ≤ closureField hy := by
  refine Subfield.topologicalClosure_minimal _ ?_ (Subfield.isClosed_topologicalClosure _)
  rw [Subfield.closure_le]
  rintro x (rfl | hx)
  · have h := ev_mem_closureField hy (algebraMap _ (RatFunc _) (X : (algebraicClosure M L)[X]))
    rwa [ev_algebraMap, eval₂_X] at h
  · refine Subfield.topologicalClosure_minimal _ (fun a ha => ?_)
      (Subfield.isClosed_topologicalClosure _) hx
    have h := ev_mem_closureField hy
      (algebraMap _ (RatFunc _) (C (⟨a, ha⟩ : algebraicClosure M L)))
    rw [ev_algebraMap, eval₂_C] at h
    exact h

variable [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime]
  [CharP L p] (K : Subfield L) {B : Set K} (hB : IsPBasisSet (⊥ : Subfield K) p B)

omit [IsUltrametricDist L] [IsAlgClosed L] [CompleteSpace L] in
/-- The members of the `p`-basis that lie in `M` lie in the image of `M̄`. -/
theorem basis_mem_of_mem (hBM : ∀ b ∈ B, (b : L) = y ∨ (b : L) ∈ M) :
    ∀ b ∈ B, (b : L) = y ∨ ∃ c : algebraicClosure M L,
      (b : L) = algebraMap (algebraicClosure M L) L c := fun b hb =>
  (hBM b hb).imp_right fun h =>
    ⟨⟨(b : L), IntermediateField.algebraMap_mem _ (⟨_, h⟩ : M)⟩, rfl⟩

/-- **Theorem 19.2.6** in the form of the book. Let `C` be the closure of the algebraic closure of `M` in `L`, and `K ⊆ L` a subfield containing `M` and `y` with a finite `p`-basis `B` whose members are `y` or lie in `M`. If (a) `ρ = dist(y, C) > 0`, (b) `|y - c| > ρ` for every `c ∈ C`, and (c) `K` lies in the closure `E` of `C(y)`, then the Hasse-Schmidt map `θ` of `K` with `θ(y) = y + t` and `θ(b) = b` for the other members of `B` is an approximate additive flow of radius `ρ`. -/
theorem tameTranslation_isApproximateAdditiveFlow_of_infDist (hρ : 0 < ρ)
    (ha : (ρ : ℝ) = Metric.infDist y (closureAlgClosure M : Set L))
    (hb : ∀ c ∈ closureAlgClosure M, (ρ : ℝ) < ‖y - c‖) (hc : K ≤ tameField M y)
    (hMK : M ≤ K) (hyK : y ∈ K) (hBf : B.Finite)
    (hBM : ∀ b ∈ B, (b : L) = y ∨ (b : L) ∈ M) :
    IsApproximateAdditiveFlow p (subfieldValuation K) (tameTranslation (y := y) K hB).toRingHom
      ρ :=
  tameTranslation_isApproximateAdditiveFlow (eval₂_ne_zero_of_lt_norm hb) hρ
    (lt_valuation_of_mem_roots hb) K (hc.trans (tameField_le_closureField _)) hB
    (basis_mem_of_mem K hBM) hBf fun _ hΛ => exists_near_root_of_infDist ha hMK hyK hΛ

/-- **Theorem 19.2.6**: under (b) and (c), the map `θ` is iterative. -/
theorem tameTranslation_isIterative_of_infDist (hρ : 0 < ρ)
    (hb : ∀ c ∈ closureAlgClosure M, (ρ : ℝ) < ‖y - c‖) (hc : K ≤ tameField M y)
    (hBM : ∀ b ∈ B, (b : L) = y ∨ (b : L) ∈ M) :
    (tameTranslation (y := y) K hB).IsIterative :=
  tameTranslation_isIterative (eval₂_ne_zero_of_lt_norm hb) hρ (lt_valuation_of_mem_roots hb) K
    (hc.trans (tameField_le_closureField _)) hB (basis_mem_of_mem K hBM)

/-- **Theorem 19.2.6**: under (b) and (c), the map `θ` fixes `M` pointwise, so it fixes `k`. -/
theorem tameTranslation_eq_C_of_mem (hρ : 0 < ρ)
    (hb : ∀ c ∈ closureAlgClosure M, (ρ : ℝ) < ‖y - c‖) (hc : K ≤ tameField M y)
    (hBM : ∀ b ∈ B, (b : L) = y ∨ (b : L) ∈ M) {g : K} (hg : (g : L) ∈ M) :
    (tameTranslation (y := y) K hB).toRingHom g = PowerSeries.C g := by
  have hK := hc.trans (tameField_le_closureField (eval₂_ne_zero_of_lt_norm hb))
  have h := RingHom.congr_fun (map_tameTranslation (eval₂_ne_zero_of_lt_norm hb) hρ
    (lt_valuation_of_mem_roots hb) K hK hB (basis_mem_of_mem K hBM)) g
  rw [RingHom.comp_apply, RingHom.comp_apply, closureTranslate_eq_C (eval₂_ne_zero_of_lt_norm hb)
    hρ (lt_valuation_of_mem_roots hb) ⟨(g : L), IntermediateField.algebraMap_mem _ (⟨_, hg⟩ : M)⟩
    _ rfl] at h
  refine PowerSeries.ext fun n => ?_
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C] at hn
  rw [PowerSeries.coeff_C]
  split_ifs at hn ⊢
  · exact (Subfield.inclusion hK).injective hn
  · exact (map_eq_zero_iff _ (Subfield.inclusion hK).injective).1 hn

end RatFuncTranslation

end Singularity
