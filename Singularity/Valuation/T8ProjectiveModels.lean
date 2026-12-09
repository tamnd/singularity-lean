/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8RemovalModel

/-!
# Projective normal models: the Segre lemma and the normalization of a join

Target T8, milestone S16, issue #686. The design for the faithfulness gaps of the kernels K1 and K2 makes the whole route through `Fund_4` projective, as the handbook writes it. In Definition 12.6.1 of Volume 9 of the handbook, `Fund_n` takes normal projective models `V_0` and `V_1` and gives a normal projective model `W`. This file gives the facts on projective models that this projective form of the route needs. They are pure commutative algebra and hold over each field `k`. No hypothesis on `k` is necessary.

A normal projective model of `K/k` is the normalization of the projective closure of `Spec k[T]` for a finite set `T ⊆ K` with `1 ∈ T`. The predicate is `T8RemovalModel.IsProjectiveNormal k Y T`.

## Main definitions

* `IsQuasiProjectiveModel k W`: the model `W` has its local rings in a complete normal projective model. Thus `W` is an open set of a normal projective model.

## Main results

* `projectiveChart_mul`, `projModel_mul`: the Segre lemma for models. The projective closure of `Spec k[T T']` is the join of the projective closures of `Spec k[T]` and `Spec k[T']`.
* `isProjectiveNormal_normalization_projModel`: the normalization of the projective closure of `Spec k[T]` is projective normal for `T`.
* `isProjectiveNormal_normalization_join`: the normalization of the join of two projective models is projective. The models need not be normal.
* `exists_complete_of_finite_proj`, `exists_completion_of_isModel_proj`: the complete model of `T8Completion.exists_complete_of_finite` is a projective closure, and the completion of `T8Completion.exists_completion_of_isModel` is projective normal.
* `exists_isNormalCompletion_singleton_proj`: an affine model has a projective normal completion.

## The choices

The charts of the projective closure of `Spec k[T]` are `k[x/t : x ∈ T]` for `t ∈ T` with `t ≠ 0`. For `t ∈ T` and `t' ∈ T'`, the equations `x/t = (x t')/(t t')` and `x'/t' = (t x')/(t t')` give `k[z/(t t') : z ∈ T T'] = k[x/t : x ∈ T] ⊔ k[x'/t' : x' ∈ T']`. This is the Segre lemma.

The lemma on the normalization of a join uses only the two clauses of `IsProjectiveNormal`. At a chart of the normalization of `projModel k (T T')`, the hypotheses give a chart `A ⊔ B` of the join in the local ring. The local ring of a chart that is integrally closed in `K` is integrally closed in `K`. So the normalization of `A ⊔ B` is also in the local ring (`normalizationChart_subset_centerLocalRing_normalizationChart`). This needs no hypothesis on the fraction field of the chart.

## References

* The handbook, Volume 9, Definition 12.6.1 (`Fund_n`) and Theorem 12.7.13, Steps 5 and 6.
* [Har77] R. Hartshorne, *Algebraic geometry*, Exercise II.3.16 (the Segre embedding).
* [AM69] M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Proposition 5.12 (integral closure and localization).
-/

universe u

namespace Singularity.T8ProjectiveModels

open IsLocalRing
open T8Statements T8Models T8Join T8Reductions T8FundamentalRoute T8Completion T8Compactness
  T8RemovalModel
open scoped Pointwise

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Normalization of charts -/

/-- The normalization of a chart grows with the chart. -/
theorem normalizationChart_mono {C D : Subalgebra k K} (h : C ≤ D) :
    normalizationChart C ≤ normalizationChart D := by
  intro x hx
  let φ : C →+* D := (Subalgebra.inclusion h : C →ₐ[k] D)
  have hint : IsIntegral D (RingHom.id K x) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) (mem_normalizationChart.mp hx)
  rw [RingHom.id_apply] at hint
  exact hint

/-- The normalization of a chart is integrally closed in `K`: an element of `K` that is integral over the normalization of `C` is integral over `C`. -/
theorem mem_normalizationChart_of_isIntegral {C : Subalgebra k K} {x : K}
    (hx : IsIntegral (normalizationChart C) x) : x ∈ normalizationChart C :=
  mem_normalizationChart.mpr (isIntegral_trans (A := integralClosure C K) x hx)

/-- Let `B ⊆ V` be a chart that is integrally closed in `K`. Then the local ring of `B` at the center of `V` is integrally closed in `K`. An equation of integral dependence over the local ring becomes an equation over `B` after a product with a unit `m` of `V` in `B`. -/
theorem mem_centerLocalRing_of_isIntegral {V : ValuationSubring K} {B : Subalgebra k K}
    (h : ∀ b : B, (b : K) ∈ V) (hB : ∀ x : K, IsIntegral B x → x ∈ B) {x : K}
    (hx : IsIntegral (centerLocalSubalgebra V B) x) : x ∈ centerLocalRing V B := by
  set T := centerLocalSubalgebra V B
  set q := valuationCenter V B h
  have hmemq : ∀ a : B, a ∈ q ↔ V.valuation a < 1 := fun a =>
    V.valuation_lt_one_iff ⟨a, h a⟩
  have hunit : ∀ a : B, a ∈ q.primeCompl → ((a : K) ≠ 0 ∧ V.valuation (a : K) = 1) := by
    intro a ha
    refine ⟨fun h0 => ha (by
      rw [show a = 0 from Subtype.ext h0]
      exact q.zero_mem), ?_⟩
    exact le_antisymm ((V.valuation_le_one_iff _).mpr (h _))
      (not_lt.mp ((hmemq _).not.mp (Ideal.mem_primeCompl_iff.mp ha)))
  have hBT : ∀ a : B, (a : K) ∈ T := fun a => Monomialization.subset_centerLocalRing V B a.2
  let j : B →+* T := (B.val : B →+* K).codRestrict T hBT
  let _ : Algebra B T := j.toAlgebra
  have _ : IsScalarTower B T K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hloc : IsLocalization q.primeCompl T := by
    refine (isLocalization_iff q.primeCompl T).mpr
      ⟨fun a => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · obtain ⟨ha0, hv⟩ := hunit (a : B) a.2
      have hinv : ((a : B) : K)⁻¹ ∈ T := by
        refine ⟨1, B.one_mem, (a : B), (a : B).2, ha0, ?_, (one_div _).symm⟩
        rw [← V.valuation_le_one_iff, map_inv₀, hv, inv_one]
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      change ((a : B) : K) * ((a : B) : K)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    · obtain ⟨b, hb, c, hc, hc0, hcV, hz⟩ := z.2
      have hcu : IsUnit (⟨c, h ⟨c, hc⟩⟩ : V) :=
        IsUnit.of_mul_eq_one ⟨c⁻¹, hcV⟩ (Subtype.ext (mul_inv_cancel₀ hc0))
      have hc1 : V.valuation c = 1 := (V.valuation_eq_one_iff _).mp hcu
      have hcq : (⟨c, hc⟩ : B) ∈ q.primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hmemq]
        change ¬ V.valuation c < 1
        rw [hc1]
        exact lt_irrefl _
      refine ⟨(⟨b, hb⟩, ⟨_, hcq⟩), Subtype.ext ?_⟩
      change (z : K) * c = b
      rw [hz, div_mul_cancel₀ b hc0]
    · have hab' : (a : K) = b := congrArg (fun t : T => (t : K)) hab
      rw [Subtype.ext hab']
  obtain ⟨⟨m, hm⟩, hmx⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := T) q.primeCompl x hx
  rw [Submonoid.smul_def, Algebra.smul_def] at hmx
  have hmxB : (m : K) * x ∈ B := hB _ hmx
  obtain ⟨hm0, hmv⟩ := hunit m hm
  refine ⟨(m : K) * x, hmxB, m, m.2, hm0, ?_, ?_⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, hmv, inv_one]
  · exact (mul_div_cancel_left₀ x hm0).symm

/-- Let `ñQ ⊆ V` be the normalization of a chart `Q`. If a chart `C` lies in the local ring of `ñQ` at the center of `V`, then so does the normalization of `C`. Unlike `T8Completion.normalizationChart_subset_centerLocalRing`, this needs no hypothesis on the fraction field of `Q`. -/
theorem normalizationChart_subset_centerLocalRing_normalizationChart {V : ValuationSubring K}
    {C Q : Subalgebra k K} (hQV : ∀ c : normalizationChart Q, (c : K) ∈ V)
    (hCQ : (C : Set K) ⊆ centerLocalRing V (normalizationChart Q)) :
    (normalizationChart C : Set K) ⊆ centerLocalRing V (normalizationChart Q) := by
  intro x hx
  refine mem_centerLocalRing_of_isIntegral hQV (fun y hy => mem_normalizationChart_of_isIntegral hy) ?_
  have hle : C ≤ centerLocalSubalgebra V (normalizationChart Q) := hCQ
  let φ : C →+* centerLocalSubalgebra V (normalizationChart Q) :=
    (Subalgebra.inclusion hle : C →ₐ[k] _)
  have hint : IsIntegral (centerLocalSubalgebra V (normalizationChart Q)) (RingHom.id K x) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) (mem_normalizationChart.mp hx)
  rw [RingHom.id_apply] at hint
  exact hint

/-! ### The Segre lemma -/

/-- The charts of the projective closures multiply: for `t ∈ T` and `t' ∈ T'`, both not zero, `k[z/(t t') : z ∈ T T'] = k[x/t : x ∈ T] ⊔ k[x'/t' : x' ∈ T']`. This holds because `x/t = (x t')/(t t')` and `x'/t' = (t x')/(t t')`. -/
theorem projectiveChart_mul [DecidableEq K] {T T' : Finset K} {t t' : K} (ht : t ∈ T)
    (ht' : t' ∈ T') (ht0 : t ≠ 0) (ht0' : t' ≠ 0) :
    projectiveChart k (T * T') (t * t') = projectiveChart k T t ⊔ projectiveChart k T' t' := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, x', hx', rfl⟩ := Finset.mem_mul.mp (Finset.mem_coe.mp hz)
    change x * x' / (t * t') ∈ _
    rw [mul_div_mul_comm]
    exact Subalgebra.mul_mem _ (Algebra.mem_sup_left (div_mem_projectiveChart hx t))
      (Algebra.mem_sup_right (div_mem_projectiveChart hx' t'))
  · refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨x, hx, rfl⟩
      change x / t ∈ _
      rw [← mul_div_mul_right x t ht0']
      exact div_mem_projectiveChart (Finset.mul_mem_mul (Finset.mem_coe.mp hx) ht') _
    · rintro _ ⟨x', hx', rfl⟩
      change x' / t' ∈ _
      rw [← mul_div_mul_left x' t' ht0]
      exact div_mem_projectiveChart (Finset.mul_mem_mul ht (Finset.mem_coe.mp hx')) _

/-- **The Segre lemma for models.** The projective closure of `Spec k[T T']` is the join of the projective closures of `Spec k[T]` and `Spec k[T']`. A product `t t'` is not zero if and only if `t` and `t'` are not zero. -/
theorem projModel_mul [DecidableEq K] {T T' : Finset K} :
    projModel k (T * T') = join (projModel k T) (projModel k T') := by
  ext D
  constructor
  · rintro ⟨u, hu, hu0, rfl⟩
    obtain ⟨t, ht, t', ht', rfl⟩ := Finset.mem_mul.mp hu
    have ht0 : t ≠ 0 := left_ne_zero_of_mul hu0
    have ht0' : t' ≠ 0 := right_ne_zero_of_mul hu0
    rw [projectiveChart_mul ht ht' ht0 ht0']
    exact sup_mem_join ⟨t, ht, ht0, rfl⟩ ⟨t', ht', ht0', rfl⟩
  · rintro ⟨_, ⟨t, ht, ht0, rfl⟩, _, ⟨t', ht', ht0', rfl⟩, rfl⟩
    exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero ht0 ht0',
      (projectiveChart_mul ht ht' ht0 ht0').symm⟩

/-! ### Projective normal models -/

/-- The normalization of the projective closure of `Spec k[T]` is projective normal for `T`. -/
theorem isProjectiveNormal_normalization_projModel {T : Finset K} (h1 : (1 : K) ∈ T) :
    IsProjectiveNormal k (normalization (projModel k T)) T := by
  refine ⟨h1, fun V => ⟨?_, ?_⟩⟩
  · rintro _ ⟨C, hC, rfl⟩ -
    exact ⟨C, hC, fun x hx => Monomialization.subset_centerLocalRing V _ (le_normalizationChart C hx)⟩
  · rintro C hC -
    exact ⟨C, hC, fun x hx => Monomialization.subset_centerLocalRing V C hx⟩

/-- **The normalization of the join of two projective models is projective.** If `Y` is projective normal for `T` and `Z` is projective normal for `T'`, then the normalization of the join of `Y` and `Z` is projective normal for `T T'`. The proof uses only the two clauses of `IsProjectiveNormal`, so `Y` and `Z` need not be normal. -/
theorem isProjectiveNormal_normalization_join [DecidableEq K] {Y Z : Set (Subalgebra k K)}
    {T T' : Finset K} (hY : IsProjectiveNormal k Y T) (hZ : IsProjectiveNormal k Z T') :
    IsProjectiveNormal k (normalization (join Y Z)) (T * T') := by
  refine ⟨by simpa using Finset.mul_mem_mul hY.1 hZ.1, fun V => ⟨?_, ?_⟩⟩
  · rintro _ ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩ hV
    have hAB : ∀ c : (A ⊔ B : Subalgebra k K), (c : K) ∈ V := fun c =>
      hV ⟨c, le_normalizationChart _ c.2⟩
    have hAV : ∀ a : A, (a : K) ∈ V := fun a => hAB ⟨a, le_sup_left (a := A) (b := B) a.2⟩
    have hBV : ∀ b : B, (b : K) ∈ V := fun b => hAB ⟨b, le_sup_right (a := A) (b := B) b.2⟩
    obtain ⟨P, hP, hPA⟩ := (hY.2 V).1 A hA hAV
    obtain ⟨P', hP', hPB⟩ := (hZ.2 V).1 B hB hBV
    refine ⟨P ⊔ P', by rw [projModel_mul]; exact sup_mem_join hP hP', ?_⟩
    exact (sup_subset_centerLocalRing
      (hPA.trans (centerLocalRing_mono V (le_sup_left (a := A) (b := B))))
      (hPB.trans (centerLocalRing_mono V (le_sup_right (a := A) (b := B))))).trans
        (centerLocalRing_mono V (le_normalizationChart _))
  · rintro _ ⟨Q, hQ, rfl⟩ hV
    rw [projModel_mul] at hQ
    obtain ⟨P, hP, P', hP', rfl⟩ := hQ
    have hQV : ∀ c : (P ⊔ P' : Subalgebra k K), (c : K) ∈ V := fun c =>
      hV ⟨c, le_normalizationChart _ c.2⟩
    have hPV : ∀ c : normalizationChart P, (c : K) ∈ V :=
      normalizationChart_subset fun c => hQV ⟨c, le_sup_left (a := P) (b := P') c.2⟩
    have hP'V : ∀ c : normalizationChart P', (c : K) ∈ V :=
      normalizationChart_subset fun c => hQV ⟨c, le_sup_right (a := P) (b := P') c.2⟩
    obtain ⟨A, hA, hAP⟩ := (hY.2 V).2 _ ⟨P, hP, rfl⟩ hPV
    obtain ⟨B, hB, hBP⟩ := (hZ.2 V).2 _ ⟨P', hP', rfl⟩ hP'V
    refine ⟨normalizationChart (A ⊔ B), ⟨A ⊔ B, sup_mem_join hA hB, rfl⟩, ?_⟩
    exact normalizationChart_subset_centerLocalRing_normalizationChart hV
      (sup_subset_centerLocalRing
        (hAP.trans (centerLocalRing_mono V
          (normalizationChart_mono (le_sup_left (a := P) (b := P')))))
        (hBP.trans (centerLocalRing_mono V
          (normalizationChart_mono (le_sup_right (a := P) (b := P'))))))

/-! ### Projective completions -/

/-- Each affine model `A = k[s]` is a chart of the projective closure of `Spec k[T]` with `T = s ∪ {1}`, and this projective closure is a model. -/
theorem exists_projModel_mem {A : Subalgebra k K} (hA : IsAffineModel A) :
    ∃ T : Finset K, (1 : K) ∈ T ∧ A ∈ projModel k T ∧ IsModel k (projModel k T) := by
  classical
  obtain ⟨s, hs⟩ := hA.1
  have h1 : (1 : K) ∈ insert 1 s := Finset.mem_insert_self 1 s
  refine ⟨insert 1 s, h1, ⟨1, h1, one_ne_zero, ?_⟩, isModel_projModel h1 hA ?_⟩
  · rw [projectiveChart_insert_one, hs]
  · rw [← hs, Finset.coe_insert]
    exact Algebra.adjoin_mono (Set.subset_insert _ _)

/-- `T8Completion.exists_complete_of_finite` with a projective closure: the complete model is `projModel k T` for a finite set `T` with `1 ∈ T`. It is the projective closure of `Spec k[T]`, where `T` is the product of the sets `s ∪ {1}` for the generators `s` of `A₀` and of the members of `M`. -/
theorem exists_complete_of_finite_proj {M : Set (Subalgebra k K)} (hM : M.Finite)
    (hMa : ∀ A ∈ M, IsAffineModel A) {A₀ : Subalgebra k K} (hA₀ : IsAffineModel A₀) :
    ∃ T : Finset K, (1 : K) ∈ T ∧ IsModel k (projModel k T) ∧
      (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) →
        HasCenterOn V (projModel k T)) ∧
      ∀ A ∈ M, ∀ C ∈ projModel k T, ∀ V : ValuationSubring K, (∀ a : A, (a : K) ∈ V) →
        (∀ c : C, (c : K) ∈ V) → (A : Set K) ⊆ centerLocalRing V C := by
  classical
  revert hMa
  induction M, hM using Set.Finite.induction_on with
  | empty =>
    intro _
    obtain ⟨T, h1, -, hT⟩ := exists_projModel_mem (k := k) hA₀
    exact ⟨T, h1, hT, fun V hV => hasCenterOn_projModel h1 hV, fun A hA => by simp at hA⟩
  | @insert A M hAM hM ih =>
    intro hMa
    obtain ⟨T₁, h₁, hX₁, -, hsub₁⟩ := ih fun B hB => hMa B (Set.mem_insert_of_mem A hB)
    obtain ⟨T₂, h₂, hAX₂, hX₂⟩ := exists_projModel_mem (hMa A (Set.mem_insert A M))
    have h1 : (1 : K) ∈ T₁ * T₂ := by simpa using Finset.mul_mem_mul h₁ h₂
    refine ⟨T₁ * T₂, h1, by rw [projModel_mul]; exact isModel_join hX₁ hX₂,
      fun V hV => hasCenterOn_projModel h1 hV, ?_⟩
    rw [projModel_mul]
    rintro B hB _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩ V hBV hCV
    have hC₁V : ∀ c : C₁, (c : K) ∈ V := fun c =>
      hCV ⟨c, le_sup_left (a := C₁) (b := C₂) c.2⟩
    have hC₂V : ∀ c : C₂, (c : K) ∈ V := fun c =>
      hCV ⟨c, le_sup_right (a := C₁) (b := C₂) c.2⟩
    rcases hB with rfl | hB
    · exact (hX₂.2.2.2 _ hAX₂ C₂ hC₂ V hBV hC₂V).trans
        (centerLocalRing_mono V (le_sup_right (a := C₁) (b := C₂)))
    · exact (hsub₁ B hB C₁ hC₁ V hBV hC₁V).trans
        (centerLocalRing_mono V (le_sup_left (a := C₁) (b := C₂)))

/-- `T8Completion.exists_completion_of_isModel` with a projective normal completion. Each model `M` has a complete normal model `M̄` that is projective normal and that maps to `M` above `M`. The model `M̄` is the normalization of the projective closure of `Spec k[T]`, for `T` the product of the sets `s ∪ {1}` for the generators `s` of the charts of `M`. -/
theorem exists_completion_of_isModel_proj {M : Set (Subalgebra k K)} (hM : IsModel k M) :
    ∃ Mbar : Set (Subalgebra k K), IsCompleteNormalModel k Mbar ∧
      (∃ T : Finset K, IsProjectiveNormal k Mbar T) ∧
      ∀ C ∈ Mbar, ∀ V : ValuationSubring K, (∀ c : C, (c : K) ∈ V) → HasCenterOn V M →
        ∃ A ∈ M, (A : Set K) ⊆ centerLocalRing V C := by
  obtain ⟨A₀, hA₀⟩ := hM.1
  obtain ⟨T, h1, hX, hXc, hXM⟩ :=
    exists_complete_of_finite_proj hM.2.1 hM.2.2.1 (hM.2.2.1 A₀ hA₀)
  refine ⟨normalization (projModel k T), isCompleteNormalModel_normalization hX hXc,
    ⟨T, isProjectiveNormal_normalization_projModel h1⟩, ?_⟩
  rintro _ ⟨C, hC, rfl⟩ V hV ⟨A, hA, hAV⟩
  exact ⟨A, hA, (hXM A hA C hC V hAV fun c => hV ⟨c, le_normalizationChart C c.2⟩).trans
    (centerLocalRing_mono V (le_normalizationChart C))⟩

/-- An affine model `A` has a projective normal completion: the normalization of the projective closure of `Spec A`. This is `T8Completion.exists_isNormalCompletion_singleton` with a projective normal output. -/
theorem exists_isNormalCompletion_singleton_proj {A : Subalgebra k K} (hA : IsAffineModel A) :
    ∃ Abar : Set (Subalgebra k K), IsNormalCompletion {A} Abar ∧
      ∃ T : Finset K, IsProjectiveNormal k Abar T := by
  obtain ⟨T, h1, hAT, hX⟩ := exists_projModel_mem hA
  exact ⟨normalization (projModel k T), isNormalCompletion_normalization (isModel_singleton hA)
    (Set.singleton_subset_iff.mpr hAT) hX (fun V hV => hasCenterOn_projModel h1 hV), T,
    isProjectiveNormal_normalization_projModel h1⟩

/-! ### Quasi-projective models -/

variable (k) in
/-- The model `W` is quasi-projective: it has its local rings in a complete normal model `Y` that is projective normal. Thus `W` is an open set of a normal projective model. -/
def IsQuasiProjectiveModel (W : Set (Subalgebra k K)) : Prop :=
  ∃ (Y : Set (Subalgebra k K)) (T : Finset K), IsCompleteNormalModel k Y ∧
    IsProjectiveNormal k Y T ∧ HasLocalRingsIn W Y

/-- A complete normal model that is projective normal is quasi-projective. -/
theorem isQuasiProjectiveModel_of_isProjectiveNormal {W : Set (Subalgebra k K)} {T : Finset K}
    (hW : IsCompleteNormalModel k W) (hWT : IsProjectiveNormal k W T) :
    IsQuasiProjectiveModel k W :=
  ⟨W, T, hW, hWT, fun D hD _ hDV => ⟨D, hD, hDV, rfl⟩⟩

end Singularity.T8ProjectiveModels
