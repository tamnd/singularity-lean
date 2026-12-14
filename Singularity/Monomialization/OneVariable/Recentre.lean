/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Recentring a resolving chart

Lemma 15.2.4 of Volume 10 of the handbook. The tame step produces resolving charts for `U - a` over the base, and the induction needs resolving charts for `U`. When `a` is close to `U`, compared with `|U|`, the translation costs nothing.

Let `a = a_1 / a_2` with `a_1, a_2 ∈ A`. A resolving chart `C_0` for `(l, U - a, ψ(Y + a); A, Ψ ∪ {a, a_2})` has monomial denominators over `A[U]`, because multiplying an element of `A[U - a]` by a power of the monomial `a_2` puts it in `A[U]` (Lemma 13.2.1(a)). One toric refinement (Proposition 13.2.2(b)) makes `β / a` adapted, where `β` is the monomial part of `U - a`, and then `U / a = 1 + (β / a) ((U - a) / β)` lies in the ring of the chart.

## Main results

* `mul_pow_mem_adjoin_insert`: every element of `A[U - a]` times a power of `a_2` lies in `A[U]`.
* `resolvingChart_recentre`: Lemma 15.2.4.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- If `a_2 a = a_1` with `a_1, a_2 ∈ A`, every element `d` of `A[U - a]` has `d a_2^N ∈ A[U]` for some `N` (proof of Lemma 15.2.4). -/
theorem mul_pow_mem_adjoin_insert {A : Subalgebra k (HahnSeries ℝ κ)} {U a a₁ a₂ : HahnSeries ℝ κ}
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha : a₂ * a = a₁) {d : HahnSeries ℝ κ}
    (hd : d ∈ Algebra.adjoin k (insert (U - a) (A : Set (HahnSeries ℝ κ)))) :
    ∃ N : ℕ, d * a₂ ^ N ∈ Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) := by
  set B := Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))
  have hAB : ∀ x ∈ A, x ∈ B := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hUB : U ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  induction hd using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · refine ⟨1, ?_⟩
      rw [pow_one, sub_mul, mul_comm a, ha]
      exact B.sub_mem (B.mul_mem hUB (hAB _ ha₂)) (hAB _ ha₁)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hAB x hx⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact B.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    rw [add_mul, pow_add]
    have h1 : x * (a₂ ^ N * a₂ ^ M) = x * a₂ ^ N * a₂ ^ M := by ring
    have h2 : y * (a₂ ^ N * a₂ ^ M) = y * a₂ ^ M * a₂ ^ N := by ring
    rw [h1, h2]
    exact B.add_mem (B.mul_mem hN (B.pow_mem (hAB _ ha₂) _))
      (B.mul_mem hM (B.pow_mem (hAB _ ha₂) _))
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have h : x * y * a₂ ^ (N + M) = x * a₂ ^ N * (y * a₂ ^ M) := by ring
    rw [h]
    exact B.mul_mem hN hM

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- Lemma 15.2.4, recentring: let `U` be transcendental over `l`, `ψ ∈ l[Y]`, `a ∈ l` and `ρ` with `|U - a| < ρ ≤ |U| ≤ 1`. If `(l, U - a, ψ(Y + a); A, Ψ)` has a resolving chart for every affine model `A` of `l` and every finite `Ψ ⊆ l^×`, then for every `A` and `Ψ` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a monomial `β` of `C` with `|β| < ρ` and `(U - a) / β ∈ R_C`. -/
theorem resolvingChart_recentre (hU : Transcendental l U) (ψ : l[X]) (a : l) {ρ : ℝ≥0}
    (hUa : absVal (U - (a : HahnSeries ℝ κ)) < ρ) (hρU : ρ ≤ absVal U) (hU1 : absVal U ≤ 1)
    (h : ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ D : Chart k κ, IsResolvingChart l (U - (a : HahnSeries ℝ κ)) (ψ.comp (X + C a)) A Ψ D)
    (A : Subalgebra k (HahnSeries ℝ κ)) (hA : IsAffineModelIn l A)
    (Ψ : Finset (HahnSeries ℝ κ)) (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) :
    ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C ∧
      ∃ β, IsMonomial C β ∧ absVal β < ρ ∧ (U - (a : HahnSeries ℝ κ)) / β ∈ C.ring := by
  classical
  have hUa1 : absVal (U - (a : HahnSeries ℝ κ)) < absVal U := hUa.trans_le hρU
  have haU : absVal (a : HahnSeries ℝ κ) = absVal U :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hUa0 : U - (a : HahnSeries ℝ κ) ≠ 0 := sub_ne_zero.2 fun hUa' =>
    hU (hUa' ▸ isAlgebraic_algebraMap a)
  have ha0 : (a : HahnSeries ℝ κ) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at haU
    rw [← haU] at hUa1
    exact absurd hUa1 (by simp)
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₂0, ha⟩ := hA.2.2.1 a a.2
  have haa : a₂ * a = a₁ := by rw [ha, mul_div_cancel₀ _ ha₂0]
  -- The chart `C₀` for `U - a`.
  set Ψ' := insert (a : HahnSeries ℝ κ) (insert a₂ Ψ) with hΨ'
  have hΨ'l : ∀ f ∈ Ψ', f ∈ l ∧ f ≠ 0 := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨a.2, ha0⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨hA.2.1 ha₂, ha₂0⟩
    · exact hΨ f hf
  obtain ⟨C₀, hC₀⟩ := h A hA Ψ' hΨ'l
  have hmc₀ : IsMonomialChart (adjoinOne l U) C₀ := by
    have := hC₀.isMonomialChart
    rwa [adjoinOne_sub_eq a.2] at this
  have hz₀ := hmc₀.z_ne_zero
  obtain ⟨β, hβ, hβU, hβmem⟩ := hC₀.exists_monomial (hUa1.trans_le hU1)
  have hβ0 : β ≠ 0 := fun h0 => by
    rw [h0, map_zero, eq_comm, map_eq_zero] at hβU
    exact hUa0 hβU
  have hψU : aeval U ψ = aeval (U - (a : HahnSeries ℝ κ)) (ψ.comp (X + C a)) := by
    rw [aeval_comp, map_add, aeval_X, aeval_C, IntermediateField.algebraMap_apply, sub_add_cancel]
  have hadapt₀ : ∀ f ∈ Ψ', IsAdapted C₀ f := hC₀.isAdapted
  have haR : (a : HahnSeries ℝ κ) ∈ C₀.ring :=
    (hadapt₀ _ (Finset.mem_insert_self _ _)).2.1 (haU.trans_le hU1)
  have ha₂mon : IsMonomial C₀ a₂ :=
    (hadapt₀ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).1
  -- Monomial denominators over `A[U]`.
  set B := Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) with hB
  have hden₀ := hC₀.hasMonomialDenominators
  have hAR : ∀ x ∈ A, x ∈ C₀.ring := fun x hx =>
    hden₀.1 (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx))
  have hBR : (B : Set (HahnSeries ℝ κ)) ⊆ C₀.ring := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · rw [← sub_add_cancel x a]
        exact add_mem (hden₀.1 (Algebra.subset_adjoin (Set.mem_insert _ _))) haR
      · exact hAR x hx
    | algebraMap r => exact hAR _ (A.algebraMap_mem r)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hdenB : HasMonomialDenominators C₀ (B.toSubring : Set (HahnSeries ℝ κ)) := by
    refine hasMonomialDenominators_trans hz₀ hBR hden₀ fun d hd => ?_
    obtain ⟨N, hN⟩ := mul_pow_mem_adjoin_insert ha₁ ha₂ haa hd
    exact ⟨a₂ ^ N, B.pow_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ha₂)) N,
      isMonomial_pow hz₀ ha₂mon N, hN⟩
  -- One toric refinement.
  set Ψ'' := insert (a : HahnSeries ℝ κ) (insert β (insert (aeval U ψ) Ψ)) with hΨ''
  have hΨ''mon : ∀ f ∈ Ψ'', IsMonomial C₀ f := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact (hadapt₀ _ (Finset.mem_insert_self _ _)).1
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact hβ
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rw [hψU]
      exact hC₀.isMonomial_aeval
    · exact (hadapt₀ f (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hf))).1
  obtain ⟨b, hC, hR, -, -, -, hden, hadapt, hquot⟩ := exists_toricRefinement hmc₀ Ψ'' hΨ''mon
  have hβa : absVal (β / (a : HahnSeries ℝ κ)) < 1 := by
    rw [map_div₀, hβU, haU]
    exact (div_lt_one (hUa1.trans_le' (by positivity))).2 hUa1
  have hβaR : β / (a : HahnSeries ℝ κ) ∈ (toricChart C₀ b).ring :=
    (hquot β (by simp [hΨ'']) a (Finset.mem_insert_self _ _) hβa.le).2.1 hβa.le
  refine ⟨toricChart C₀ b, ⟨hC, hden _ hdenB, fun f hf => hadapt f (by simp [hΨ'', hf]),
    (hadapt _ (by simp [hΨ''])).1, fun _ => ⟨a, (hadapt _ (by simp [hΨ''])).1, haU, ?_⟩⟩,
    β, (hadapt _ (by simp [hΨ''])).1, hβU ▸ hUa, hR hβmem⟩
  have hUa' : U / (a : HahnSeries ℝ κ) = 1 + β / (a : HahnSeries ℝ κ) * ((U - (a : HahnSeries ℝ κ)) / β) := by
    field_simp
    ring
  rw [hUa']
  exact add_mem (one_mem _) (mul_mem hβaR (hR hβmem))

end Singularity.Monomialization
