/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Questions
import Singularity.Flows.Terminal.FlowContraction
import Singularity.Flows.Terminal.HasseBound

/-!
# Approximate additive flows are overconvergent

This file answers Question 19.3.5 of Volume 10 (overconvergence) in the affirmative, and is item T2 of the passage from Statement F to Statement T (Question 25.2.2). Let `k` be a perfect field of characteristic `p`, `K / k` a function field, and `θ : K → K⟦X⟧` an approximate additive flow of radius `Λ` for a valuation `v` of `K`. Then there are a radius `Λ' > Λ` and a finitely generated `k`-subalgebra `A ⊆ K` with fraction field `K`, stable under every coefficient `θ_m`, such that for every `g ∈ A` the terms `|θ_m θ_l g| Λ'^{m + l}` are bounded. In particular the terms `|θ_m g| Λ'^m` are bounded, which is the overconvergence asked by the book.

## Main results

* `Singularity.IsApproximateAdditiveFlow.isOverconvergent_flow` and `Singularity.IsApproximateAdditiveFlow.isOverconvergent_doubleFlow`: `θ(g)` and `Θ(g)` are overconvergent for every `g`.
* `Singularity.IsApproximateAdditiveFlow.exists_overconvergent`: the radius `Λ'` and the subalgebra `A`.
* `Singularity.questionOverconvergent`: the answer to Question 19.3.5, `QuestionOverconvergent p`.

## Proof

The flow `θ` fixes the perfect field `k` (Lemma 18.2.3, `Singularity.HasseSchmidtMap.map_algebraMap`), and it is a polynomial on some `p`-basis `τ` of `K`. Over the perfect field `k`, the field `K` is separable algebraic over `k(τ)` (`Singularity.IsAbsolutePBasis.isSeparable_adjoin`), so every `g ∈ K` is a simple root of a polynomial `F_g` with coefficients in `k[τ]` (`Singularity.exists_eval_eq_zero_of_isSeparable`).

The series `θ(c)` for `c ∈ k[τ]` are overconvergent at `Λ`, since `θ(τ_i)` is a polynomial. The flow is a contraction at `Λ` (`Singularity.IsApproximateAdditiveFlow.isSeriesContraction`), so Newton's method (`Singularity.IsSeriesContraction.isOverconvergent_of_eval_eq_zero`) makes `θ(g)` overconvergent for every `g ∈ K`. The same argument applies to the iterate `Θ = θ^{(t)} ∘ θ^{(s)}` (`Singularity.doubleFlow`), with `Θ(τ_i)` a finite sum of the overconvergent series `θ(θ_l τ_i)` times `s^l`.

The algebra `A` is generated over `k` by the `τ_i`, generators of the field `K`, the coefficients of the polynomials `θ(τ_i)`, and the inverses `F_g'(g)⁻¹` for these elements `g`. Newton's method for coefficients (`Singularity.mem_coeffSubring_of_eval_eq_zero`) shows that the coefficients of `θ(g)` lie in `A` for each generator `g`, hence for every `g ∈ A`. The finitely many generators have overconvergent `Θ`, bounded at a common radius `Λ' > Λ`, and the series bounded at `Λ'` form a ring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

variable {K : Type*} [Field K] {σ : Type*} {v : Valuation K ℝ≥0}

section Adjoin

variable {k : Type*} [Field k] [Algebra k K]

/-- If the ring map `Φ` sends the elements of `k` and of `T` to series with coefficients in a subring `S`, it does so for every element of `k[T]`. -/
theorem map_mem_coeffSubring_of_mem_adjoin (Φ : K →+* MvPowerSeries σ K) {S : Subring K}
    {T : Set K} (hk : ∀ c : k, Φ (algebraMap k K c) ∈ coeffSubring S)
    (hT : ∀ x ∈ T, Φ x ∈ coeffSubring S) {g : K} (hg : g ∈ Algebra.adjoin k T) :
    Φ g ∈ coeffSubring S := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c => exact hk c
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- If the ring map `Φ` sends the elements of `k` and of `T` to series bounded at the radius `ρ`, it does so for every element of `k[T]`. -/
theorem exists_seriesBdd_of_mem_adjoin (Φ : K →+* MvPowerSeries σ K) {ρ : ℝ≥0} {T : Set K}
    (hk : ∀ c : k, ∃ B, SeriesBdd v ρ B (Φ (algebraMap k K c)))
    (hT : ∀ x ∈ T, ∃ B, SeriesBdd v ρ B (Φ x)) {g : K} (hg : g ∈ Algebra.adjoin k T) :
    ∃ B, SeriesBdd v ρ B (Φ g) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap c => exact hk c
  | add x y _ _ hx hy =>
    obtain ⟨B, hB⟩ := hx
    obtain ⟨B', hB'⟩ := hy
    exact ⟨_, by rw [map_add]; exact hB.add hB'⟩
  | mul x y _ _ hx hy =>
    obtain ⟨B, hB⟩ := hx
    obtain ⟨B', hB'⟩ := hy
    exact ⟨_, by rw [map_mul]; exact hB.mul hB'⟩

/-- If the ring map `Φ` sends the elements of `k` and of `T` to series overconvergent at `Λ`, it does so for every element of `k[T]`. -/
theorem isOverconvergent_of_mem_adjoin (Φ : K →+* MvPowerSeries σ K) {Λ : ℝ≥0} {T : Set K}
    (hk : ∀ c : k, IsOverconvergent v Λ (Φ (algebraMap k K c)))
    (hT : ∀ x ∈ T, IsOverconvergent v Λ (Φ x)) {g : K} (hg : g ∈ Algebra.adjoin k T) :
    IsOverconvergent v Λ (Φ g) := by
  rw [← mem_overconvergentSubring]
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact mem_overconvergentSubring.2 (hT x hx)
  | algebraMap c => exact mem_overconvergentSubring.2 (hk c)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- **Overconvergence on a separable extension.** Let `Φ` be a contraction at `Λ` and `K` separable algebraic over `k(T)`. If `Φ(c)` is overconvergent at `Λ` for `c ∈ k` and for `c ∈ T`, then `Φ(g)` is overconvergent at `Λ` for every `g ∈ K`. -/
theorem IsSeriesContraction.isOverconvergent_of_isSeparable {Φ : K →+* MvPowerSeries σ K}
    {Λ : ℝ≥0} (hΦ : IsSeriesContraction v Φ Λ) (T : Set K)
    [Algebra.IsSeparable (IntermediateField.adjoin k T) K]
    (hk : ∀ c : k, IsOverconvergent v Λ (Φ (algebraMap k K c)))
    (hT : ∀ x ∈ T, IsOverconvergent v Λ (Φ x)) (g : K) : IsOverconvergent v Λ (Φ g) := by
  obtain ⟨F, hF, hF', hc⟩ := exists_eval_eq_zero_of_isSeparable (k := k) T g
  exact hΦ.isOverconvergent_of_eval_eq_zero hF hF' fun j =>
    isOverconvergent_of_mem_adjoin Φ hk hT (hc j)

end Adjoin

section Flow

variable {θ : K →+* PowerSeries K}

/-- A polynomial is overconvergent at every radius. -/
theorem isOverconvergent_polynomial (P : Polynomial K) (Λ : ℝ≥0) :
    IsOverconvergent v Λ ((P : PowerSeries K) : MvPowerSeries Unit K) := by
  refine ⟨Λ + 1, lt_add_one Λ, P.support.sup fun j => v (P.coeff j) * (Λ + 1) ^ j, ?_⟩
  rw [seriesBdd_powerSeries_iff]
  intro m
  rw [Polynomial.coeff_coe]
  by_cases hm : m ∈ P.support
  · exact Finset.le_sup (f := fun j => v (P.coeff j) * (Λ + 1) ^ j) hm
  · rw [Polynomial.notMem_support_iff.1 hm, v.map_zero, zero_mul]
    exact zero_le

theorem seriesBdd_of_map_eq_C {x : K} (hx : θ x = PowerSeries.C x) (ρ : ℝ≥0) :
    SeriesBdd v ρ (v x) ((θ x : PowerSeries K) : MvPowerSeries Unit K) := by
  rw [seriesBdd_powerSeries_iff]
  intro m
  rw [hx, PowerSeries.coeff_C]
  split_ifs with hm
  · rw [hm, pow_zero, mul_one]
  · rw [v.map_zero, zero_mul]
    exact zero_le

theorem seriesBdd_doubleFlow_of_map_eq_C {x : K} (hx : θ x = PowerSeries.C x) (ρ : ℝ≥0) :
    SeriesBdd v ρ (v x) (doubleFlow θ x) := by
  rw [seriesBdd_doubleFlow_iff]
  intro l m
  rw [hx, PowerSeries.coeff_C]
  split_ifs with hl
  · rw [hx, PowerSeries.coeff_C]
    split_ifs with hm
    · rw [hl, hm, pow_zero, mul_one]
    · rw [v.map_zero, zero_mul]
      exact zero_le
  · rw [map_zero, map_zero, v.map_zero, zero_mul]
    exact zero_le

/-- If `θ(x)` is a polynomial `P` and the series `θ(P_j)` are overconvergent at `Λ`, then `Θ(x)` is overconvergent at `Λ`. -/
theorem isOverconvergent_doubleFlow_of_polynomial {Λ : ℝ≥0} {x : K} {P : Polynomial K}
    (hx : θ x = (P : PowerSeries K))
    (hP : ∀ j, IsOverconvergent v Λ ((θ (P.coeff j) : PowerSeries K) : MvPowerSeries Unit K)) :
    IsOverconvergent v Λ (doubleFlow θ x) := by
  obtain ⟨ρ, hρ, B, hB⟩ := IsOverconvergent.exists_finset (Finset.range (P.natDegree + 1))
    (fun j _ => hP j)
  refine ⟨ρ, hρ, B * max 1 ρ ^ P.natDegree, ?_⟩
  rw [seriesBdd_doubleFlow_iff]
  intro l m
  rw [hx, Polynomial.coeff_coe]
  by_cases hl : l ≤ P.natDegree
  · have h := (seriesBdd_powerSeries_iff v).1 (hB l (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) m
    rw [pow_add, ← mul_assoc]
    calc _ ≤ B * ρ ^ l := mul_le_mul_of_nonneg_right h zero_le
      _ ≤ B * max 1 ρ ^ P.natDegree := mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ zero_le (le_max_right 1 ρ) l).trans
            (pow_le_pow_right₀ (le_max_left 1 ρ) hl)) zero_le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hl), map_zero, map_zero, v.map_zero,
      zero_mul]
    exact zero_le

theorem mem_coeffSubring_powerSeries {S : Subring K} {f : PowerSeries K} :
    (f : MvPowerSeries Unit K) ∈ coeffSubring S ↔ ∀ m, PowerSeries.coeff m f ∈ S := by
  refine ⟨fun h m => ?_, fun h => mem_coeffSubring.2 fun α => ?_⟩
  · have := mem_coeffSubring.1 h (Finsupp.single () m)
    rwa [coeff_powerSeries, Finsupp.single_eq_same] at this
  · rw [coeff_powerSeries]
    exact h _

variable {k : Type*} [Field k] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p] [CharP K p]
  [PerfectRing k p] {Λ : ℝ≥0}

/-- Over a perfect field `k`, an approximate additive flow `θ` of radius `Λ` on a function field `K / k` is overconvergent: `θ(g)` is bounded at some radius larger than `Λ`, for every `g`. -/
theorem IsApproximateAdditiveFlow.isOverconvergent_flow (hK : IsFunctionField k K)
    (hθ : IsApproximateAdditiveFlow p v θ Λ) (g : K) :
    IsOverconvergent v Λ ((θ g : PowerSeries K) : MvPowerSeries Unit K) := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : PerfectField k := PerfectRing.toPerfectField k p
  have hθk : ∀ c : k, θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := fun c =>
    HasseSchmidtMap.map_algebraMap p hθ.toIsApproximateFlow.toHasseSchmidtMap c
  obtain ⟨d, τ, hτ, hP⟩ := hθ.polynomial
  choose P hP using hP
  have := hτ.isSeparable_adjoin (k := k)
  exact hθ.isSeriesContraction.isOverconvergent_of_isSeparable (Set.range τ)
    (fun c => ⟨Λ + 1, lt_add_one Λ, _, seriesBdd_of_map_eq_C (hθk c) _⟩)
    (by
      rintro _ ⟨i, rfl⟩
      exact (hP i).symm ▸ isOverconvergent_polynomial (P i) Λ) g

/-- Over a perfect field `k`, the double flow `Θ` of an approximate additive flow `θ` of radius `Λ` on a function field `K / k` is overconvergent: `Θ(g)` is bounded at some radius larger than `Λ`, for every `g`. -/
theorem IsApproximateAdditiveFlow.isOverconvergent_doubleFlow (hK : IsFunctionField k K)
    (hθ : IsApproximateAdditiveFlow p v θ Λ) (g : K) :
    IsOverconvergent v Λ (doubleFlow θ g) := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : PerfectField k := PerfectRing.toPerfectField k p
  have hθk : ∀ c : k, θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := fun c =>
    HasseSchmidtMap.map_algebraMap p hθ.toIsApproximateFlow.toHasseSchmidtMap c
  obtain ⟨d, τ, hτ, hP⟩ := hθ.polynomial
  choose P hP using hP
  have := hτ.isSeparable_adjoin (k := k)
  exact hθ.isSeriesContraction_doubleFlow.isOverconvergent_of_isSeparable (Set.range τ)
    (fun c => ⟨Λ + 1, lt_add_one Λ, _, seriesBdd_doubleFlow_of_map_eq_C (hθk c) _⟩)
    (by
      rintro _ ⟨i, rfl⟩
      exact isOverconvergent_doubleFlow_of_polynomial (hP i) fun j =>
        hθ.isOverconvergent_flow hK _) g

/-- **Question 19.3.5, overconvergence.** Over a perfect field `k`, an approximate additive flow `θ` of radius `Λ` on a function field `K / k` has a radius `Λ' > Λ` and a finitely generated `k`-subalgebra `A ⊆ K` with fraction field `K`, stable under the coefficients `θ_m`, such that for each `g ∈ A` the terms `|θ_m θ_l g| Λ'^{m + l}` are bounded. -/
theorem IsApproximateAdditiveFlow.exists_overconvergent (hK : IsFunctionField k K)
    (hθ : IsApproximateAdditiveFlow p v θ Λ) :
    ∃ Λ' > Λ, ∃ A : Subalgebra k K, A.FG ∧ (∀ g, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ g = a / b) ∧
      (∀ g ∈ A, ∀ m, PowerSeries.coeff m (θ g) ∈ A) ∧
      ∀ g ∈ A, ∃ C, ∀ l m,
        v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g)))) * Λ' ^ (m + l) ≤ C := by
  classical
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : PerfectField k := PerfectRing.toPerfectField k p
  have hθk : ∀ c : k, θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := fun c =>
    HasseSchmidtMap.map_algebraMap p hθ.toIsApproximateFlow.toHasseSchmidtMap c
  obtain ⟨d, τ, hτ, hP⟩ := hθ.polynomial
  choose P hP using hP
  have := hτ.isSeparable_adjoin (k := k)
  have hover2 : ∀ g, IsOverconvergent v Λ (doubleFlow θ g) := hθ.isOverconvergent_doubleFlow hK
  -- the generators of `A`
  obtain ⟨t, ht⟩ := hK
  choose F hF hF' hFc using fun s => exists_eval_eq_zero_of_isSeparable (k := k) (Set.range τ) s
  set S₀ : Finset K := Finset.univ.image τ ∪ (t ∪ Finset.univ.biUnion fun i =>
    (P i).support.image (P i).coeff) with hS₀
  set U : Finset K := S₀.image fun s => ((F s).derivative.eval s)⁻¹ with hU
  set A := Algebra.adjoin k ((S₀ ∪ U : Finset K) : Set K) with hA
  have hS₀A : ∀ s ∈ S₀, s ∈ A := fun s hs =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ hs))
  have hUA : ∀ s ∈ S₀, ((F s).derivative.eval s)⁻¹ ∈ A := fun s hs =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hs)))
  have hτS : ∀ i, τ i ∈ S₀ := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem τ (Finset.mem_univ i))
  have hPS : ∀ i j, (P i).coeff j ∈ A := by
    intro i j
    by_cases hj : j ∈ (P i).support
    · exact hS₀A _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩)))
    · rw [Polynomial.notMem_support_iff.1 hj]
      exact zero_mem A
  -- the stability of `A`
  set S := A.toSubring
  have hk : ∀ c : k, ((θ (algebraMap k K c) : PowerSeries K) : MvPowerSeries Unit K) ∈
      coeffSubring S := fun c => by
    refine mem_coeffSubring_powerSeries.2 fun m => ?_
    rw [hθk, PowerSeries.coeff_C]
    split_ifs
    · exact A.algebraMap_mem c
    · exact zero_mem A
  have hτA : ∀ g ∈ Algebra.adjoin k (Set.range τ),
      ((θ g : PowerSeries K) : MvPowerSeries Unit K) ∈ coeffSubring S := by
    intro g hg
    refine map_mem_coeffSubring_of_mem_adjoin (θ : K →+* MvPowerSeries Unit K) hk ?_ hg
    rintro _ ⟨i, rfl⟩
    refine mem_coeffSubring_powerSeries.2 fun m => ?_
    rw [hP i, Polynomial.coeff_coe]
    exact hPS i m
  have hS₀θ : ∀ s ∈ S₀, ((θ s : PowerSeries K) : MvPowerSeries Unit K) ∈ coeffSubring S :=
    fun s hs => mem_coeffSubring_of_eval_eq_zero (Φ := (θ : K →+* MvPowerSeries Unit K))
      hθ.constantCoeff_eq S (hF s) (hF' s) (hS₀A s hs) (fun j => hτA _ (hFc s j)) (hUA s hs)
  have hS₀' : ∀ g ∈ Algebra.adjoin k (S₀ : Set K),
      ((θ g : PowerSeries K) : MvPowerSeries Unit K) ∈ coeffSubring S :=
    fun g hg => map_mem_coeffSubring_of_mem_adjoin (θ : K →+* MvPowerSeries Unit K) hk hS₀θ hg
  have hUθ : ∀ s ∈ S₀, ((θ ((F s).derivative.eval s)⁻¹ : PowerSeries K) :
      MvPowerSeries Unit K) ∈ coeffSubring S := by
    intro s hs
    set w := (F s).derivative.eval s
    have hw : w ∈ Algebra.adjoin k (S₀ : Set K) := by
      refine eval_mem_of_coeff_mem (Algebra.adjoin k (S₀ : Set K)).toSubring (fun j => ?_)
        (Algebra.subset_adjoin (Finset.mem_coe.2 hs))
      rw [Polynomial.coeff_derivative, ← Nat.cast_succ]
      refine mul_mem ?_ (natCast_mem _ _)
      refine Algebra.adjoin_mono ?_ (hFc s (j + 1))
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_coe.2 (hτS i)
    have hQ : ∀ j, (Polynomial.C w * Polynomial.X - 1).coeff j ∈ Algebra.adjoin k (S₀ : Set K) := by
      intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one]
      refine sub_mem ?_ ?_
      · split_ifs
        · exact hw
        · exact zero_mem _
      · split_ifs
        · exact one_mem _
        · exact zero_mem _
    refine mem_coeffSubring_of_eval_eq_zero (Φ := (θ : K →+* MvPowerSeries Unit K))
      (F := Polynomial.C w * Polynomial.X - 1) hθ.constantCoeff_eq S ?_ ?_ (hUA s hs)
      (fun j => hS₀' _ (hQ j)) ?_
    · rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, mul_inv_cancel₀ (hF' s), sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_one,
        sub_zero, Polynomial.eval_C]
      exact hF' s
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul_X, Polynomial.derivative_one,
        sub_zero, Polynomial.eval_C]
      exact hUA s hs
  have hθA : ∀ g ∈ A, ((θ g : PowerSeries K) : MvPowerSeries Unit K) ∈ coeffSubring S := by
    intro g hg
    refine map_mem_coeffSubring_of_mem_adjoin (θ : K →+* MvPowerSeries Unit K) hk ?_ hg
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact hS₀θ x hx
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      exact hUθ s hs
  -- the common radius
  obtain ⟨ρ, hρ, B, hB⟩ := IsOverconvergent.exists_finset (S₀ ∪ U) fun x _ => hover2 x
  refine ⟨ρ, hρ, A, ⟨S₀ ∪ U, rfl⟩, fun g => ?_, fun g hg => mem_coeffSubring_powerSeries.1 (hθA g hg),
    fun g hg => ?_⟩
  · have hg : g ∈ IntermediateField.adjoin k (t : Set K) := by
      rw [ht]
      exact IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.1 hg
    have hmono : Algebra.adjoin k (t : Set K) ≤ A := Algebra.adjoin_mono fun x hx =>
      Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_coe.1 hx))))
    by_cases hb0 : b = 0
    · exact ⟨0, zero_mem A, 1, one_mem A, one_ne_zero, by rw [hab, hb0, div_zero, zero_div]⟩
    · exact ⟨a, hmono ha, b, hmono hb, hb0, hab⟩
  · obtain ⟨C, hC⟩ := exists_seriesBdd_of_mem_adjoin (doubleFlow θ)
      (fun c => ⟨_, seriesBdd_doubleFlow_of_map_eq_C (hθk c) ρ⟩)
      (fun x hx => ⟨B, hB x (Finset.mem_coe.1 hx)⟩) hg
    exact ⟨C, (seriesBdd_doubleFlow_iff v θ).1 hC⟩

end Flow

/-- **Question 19.3.5 has a positive answer**: over a perfect field, every approximate additive flow is overconvergent. -/
theorem questionOverconvergent (p : ℕ) [Fact p.Prime] : QuestionOverconvergent.{u} p := by
  intro k _ _ _ K _ _ _ hK v _ _ _ _ _ θ Λ hθ
  obtain ⟨Λ', hΛ', A, hA, hfrac, -, hbd⟩ := hθ.exists_overconvergent (k := k) hK
  refine ⟨Λ', hΛ', A, hA, hfrac, fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := hbd g hg
  refine ⟨C, ?_⟩
  rintro _ ⟨m, rfl⟩
  have := hC 0 m
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ.constantCoeff_eq, add_zero] at this

end Singularity
