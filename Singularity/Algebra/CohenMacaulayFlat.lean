/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayRing
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Cohen-Macaulay local rings along flat maps with trivial closed fibre

Let `R → T` be a flat local homomorphism of Noetherian local rings with `m_R T = m_T`. This file proves that `dim T = dim R` and `depth T = depth R`, so that `R` is Cohen-Macaulay if and only if `T` is ([Mat, Theorem 23.3 and its corollary], in the case where the closed fibre is a field). This is the first step towards the Cohen-Macaulay part of Theorem 6.3.5(1) of Volume 10 of the handbook in characteristic `p` (item A.3.1(a) of Appendix A): it moves the property between a log regular local ring, its completion and the localization of a monoid algebra at its monomial ideal.

## The proof

* The dimension. Going down holds for flat maps, so `ht m_T = ht m_R + ht (m_T / m_R T)` (Mathlib). The second term is the height of the zero ideal of the field `T / m_T`, which is `0`.
* From `R` to `T`. A regular sequence of `R` stays regular on `T`, since `T` is flat (Mathlib). Its image lies in `m_T`, so a regular sequence of length `dim R = dim T` in `m_R` gives one in `m_T`.
* From `T` to `R`. Let `x_1, ..., x_n` be a maximal `R`-regular sequence in `m_R`, so that `n = depth R`, and put `I = (x_1, ..., x_n)`. Since the sequence is maximal, `m_R` kills a nonzero element of `R / I`: there is `a ∉ I` with `m_R a ⊆ I`. Then `m_T a ⊆ I T`. If `a` were in `I T`, the equational criterion for flatness would give `1 = Σ c_j y_j` with `c_j a ∈ I` for each `j`. Each `c_j` is in `m_R`, since `a ∉ I`, so `1 ∈ m_R T = m_T`, which is absurd. So `m_T` kills the nonzero class of `a` in `T / I T`, and the image of the sequence is a maximal `T`-regular sequence in `m_T`. Its length is `depth T = dim T = dim R`.

## Main results

* `Singularity.Algebra.exists_sum_eq_one_of_algebraMap_mem_map`: if `T` is flat over `R` and `a ∈ I T` for a finitely generated ideal `I`, then `1 = Σ c_j y_j` in `T` with `c_j a ∈ I`.
* `Singularity.Algebra.ringKrullDim_eq_of_flat_of_map_maximalIdeal`: `dim T = dim R`.
* `Singularity.Algebra.isCohenMacaulayLocalRing_of_flat`: if `R` is Cohen-Macaulay, so is `T`.
* `Singularity.Algebra.IsCohenMacaulayLocalRing.of_flat`: if `T` is Cohen-Macaulay, so is `R`.
* `Singularity.Algebra.isCohenMacaulayLocalRing_iff_of_flat`: `R` is Cohen-Macaulay if and only if `T` is.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Section 23.
-/

open IsLocalRing RingTheory.Sequence

namespace Singularity.Algebra

universe u v

/-- **Colon ideals along a flat map.** Let `T` be a flat `R`-algebra, let `I` be the ideal of `R` spanned by `r_1, ..., r_n`, and let `a ∈ R` with `a ∈ I T`. Then `1 = Σ c_j y_j` in `T` for some `c_j ∈ R` with `c_j a ∈ I` and some `y_j ∈ T`. In other words `(I : a) T = T`. The proof applies the equational criterion for flatness to the relation `a · 1 - Σ r_i t_i = 0`. -/
theorem exists_sum_eq_one_of_algebraMap_mem_map {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Module.Flat R T] {n : ℕ} (r : Fin n → R) {a : R}
    (ha : algebraMap R T a ∈ (Ideal.span (Set.range r)).map (algebraMap R T)) :
    ∃ (k : ℕ) (c : Fin k → R) (y : Fin k → T), (∀ j, c j * a ∈ Ideal.span (Set.range r)) ∧
      ∑ j, algebraMap R T (c j) * y j = 1 := by
  rw [Ideal.map_span, ← Set.range_comp, Ideal.mem_span_range_iff_exists_fun] at ha
  obtain ⟨t, ht⟩ := ha
  have hrel : ∑ i, (Fin.cons a r : Fin (n + 1) → R) i •
      (Fin.cons 1 (fun i => -t i) : Fin (n + 1) → T) i = 0 := by
    have hs : ∑ i, algebraMap R T (r i) * -t i = -algebraMap R T a := by
      rw [← ht, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Algebra.smul_def, mul_one, hs,
      add_neg_cancel]
  obtain ⟨k, A, y, hx, hA⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨k, A 0, y, fun j => ?_, ?_⟩
  · have h := hA j
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    rw [mul_comm, eq_neg_of_add_eq_zero_left h]
    exact neg_mem (Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))
  · have h := hx 0
    simp only [Fin.cons_zero, Algebra.smul_def] at h
    exact h.symm

/-- The ideal spanned by a list is the ideal spanned by the range of the list. -/
theorem ofList_eq_span_range {R : Type*} [CommRing R] (rs : List R) :
    Ideal.ofList rs = Ideal.span (Set.range rs.get) := by
  refine congrArg Ideal.span (Set.ext fun x => ?_)
  simp [List.mem_iff_get]

variable {R : Type u} {T : Type v} [CommRing R] [CommRing T] [Algebra R T]

/-- **The dimension along a flat local map with trivial closed fibre.** Let `R → T` be a flat local homomorphism of Noetherian local rings with `m_R T = m_T`. Then `dim T = dim R`. -/
theorem ringKrullDim_eq_of_flat_of_map_maximalIdeal [IsLocalRing R] [IsNoetherianRing R]
    [IsLocalRing T] [IsNoetherianRing T] [Module.Flat R T] [IsLocalHom (algebraMap R T)]
    (hm : (maximalIdeal R).map (algebraMap R T) = maximalIdeal T) :
    ringKrullDim T = ringKrullDim R := by
  rw [← maximalIdeal_height_eq_ringKrullDim (R := R),
    ← maximalIdeal_height_eq_ringKrullDim (R := T),
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal T)]
  have h : (maximalIdeal T).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R T))) =
      ⊥ := by
    rw [hm]
    exact Ideal.map_quotient_self _
  have : Nontrivial (T ⧸ (maximalIdeal R).map (algebraMap R T)) := by
    rw [hm]
    exact Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal T).ne_top
  rw [h, Ideal.height_bot, add_zero]

/-- The image of an element of `m_R` lies in `m_T` when `m_R T = m_T`. -/
theorem algebraMap_mem_maximalIdeal_of_map_maximalIdeal [IsLocalRing R] [IsLocalRing T]
    (hm : (maximalIdeal R).map (algebraMap R T) = maximalIdeal T) {x : R}
    (hx : x ∈ maximalIdeal R) : algebraMap R T x ∈ maximalIdeal T :=
  hm ▸ Ideal.mem_map_of_mem _ hx

/-- **Cohen-Macaulay goes up along a flat local map with trivial closed fibre.** Let `R → T` be a flat local homomorphism of Noetherian local rings with `m_R T = m_T`. If `R` is Cohen-Macaulay, then so is `T`. -/
theorem isCohenMacaulayLocalRing_of_flat [IsCohenMacaulayLocalRing R] [IsLocalRing T]
    [IsNoetherianRing T] [Module.Flat R T] [IsLocalHom (algebraMap R T)]
    (hm : (maximalIdeal R).map (algebraMap R T) = maximalIdeal T) : IsCohenMacaulayLocalRing T := by
  obtain ⟨rs, hreg, hmem, hlen⟩ := IsCohenMacaulayLocalRing.exists_isRegular (R := R)
  refine IsCohenMacaulayLocalRing.of_isWeaklyRegular (rs.map (algebraMap R T))
    hreg.toIsWeaklyRegular.of_flat ?_ ?_
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact algebraMap_mem_maximalIdeal_of_map_maximalIdeal hm (hmem s hs)
  · rw [List.length_map, ringKrullDim_eq_of_flat_of_map_maximalIdeal hm, ← hlen]

/-- If no element of the maximal ideal of a Noetherian local ring `R` is regular on `R / I`, then `m_R` kills the class of some `a ∉ I`. -/
theorem exists_notMem_forall_mul_mem_of_forall_not_isSMulRegular [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R)
    (h : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular (R ⧸ I) x) :
    ∃ a : R, a ∉ I ∧ ∀ x ∈ maximalIdeal R, x * a ∈ I := by
  have hsub := IsSMulRegular.subsingleton_linearMap_iff (R := R) (M := R ⧸ I)
    (N := R ⧸ maximalIdeal R)
  have hn : ¬ Subsingleton ((R ⧸ maximalIdeal R) →ₗ[R] (R ⧸ I)) := by
    rw [hsub]
    rintro ⟨x, hx, hreg⟩
    rw [Ideal.annihilator_quotient] at hx
    exact h x hx hreg
  have := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨g, hg⟩ := exists_ne (0 : (R ⧸ maximalIdeal R) →ₗ[R] (R ⧸ I))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g (Ideal.Quotient.mk _ 1))
  refine ⟨a, fun haI => hg ?_, fun x hx => ?_⟩
  · refine LinearMap.ext fun z => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    have : Ideal.Quotient.mk (maximalIdeal R) z = z • Ideal.Quotient.mk (maximalIdeal R) 1 := by
      rw [Algebra.smul_def, map_one, mul_one, Ideal.Quotient.algebraMap_eq]
    rw [this, map_smul, ← ha, (Ideal.Quotient.eq_zero_iff_mem).mpr haI, smul_zero,
      LinearMap.zero_apply]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ha]
    have hx1 : Ideal.Quotient.mk (maximalIdeal R) x = x • Ideal.Quotient.mk (maximalIdeal R) 1 := by
      rw [Algebra.smul_def, map_one, mul_one, Ideal.Quotient.algebraMap_eq]
    have h0 : Ideal.Quotient.mk (maximalIdeal R) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have h1 : Ideal.Quotient.mk I x * g (Ideal.Quotient.mk (maximalIdeal R) 1) =
        x • g (Ideal.Quotient.mk (maximalIdeal R) 1) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rw [h1, ← map_smul, ← hx1, h0, map_zero]

/-- **Cohen-Macaulay goes down along a flat local map with trivial closed fibre.** Let `R → T` be a flat local homomorphism of Noetherian local rings with `m_R T = m_T`. If `T` is Cohen-Macaulay, then so is `R`. -/
theorem IsCohenMacaulayLocalRing.of_flat [IsLocalRing R] [IsNoetherianRing R]
    [IsCohenMacaulayLocalRing T] [Module.Flat R T] [IsLocalHom (algebraMap R T)]
    (hm : (maximalIdeal R).map (algebraMap R T) = maximalIdeal T) : IsCohenMacaulayLocalRing R := by
  obtain ⟨rs, hreg, hmem, hmax⟩ := exists_isRegular_append_maximal (ModuleCat.of R R) []
    (IsRegular.nil R R) (by simp)
  rw [List.nil_append] at hreg hmem hmax
  have hdepth := depth_eq_length_of_isRegular_of_maximal (ModuleCat.of R R) rs hreg hmem hmax
  have hI : Ideal.ofList rs • (⊤ : Submodule R R) = Ideal.ofList rs := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hmax1 : ∀ x ∈ maximalIdeal R, ¬ IsSMulRegular (R ⧸ Ideal.ofList rs) x := by
    intro x hx hx'
    refine hmax x hx ?_
    change IsSMulRegular (R ⧸ Ideal.ofList rs • (⊤ : Submodule R R)) x
    rw [hI]
    exact hx'
  obtain ⟨a, ha, hma⟩ := exists_notMem_forall_mul_mem_of_forall_not_isSMulRegular _ hmax1
  set rs' := rs.map (algebraMap R T)
  have hmem' : ∀ r ∈ rs', r ∈ maximalIdeal T := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact algebraMap_mem_maximalIdeal_of_map_maximalIdeal hm (hmem s hs)
  have hreg' : IsRegular T rs' :=
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal T hmem' hreg.toIsWeaklyRegular.of_flat
  have hI' : Ideal.ofList rs' • (⊤ : Submodule T T) = Ideal.ofList rs' := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hcolon : ∀ y ∈ maximalIdeal T, y * algebraMap R T a ∈ Ideal.ofList rs' := by
    rw [← hm]
    intro y hy
    have hle : (maximalIdeal R).map (algebraMap R T) ≤
        (Ideal.ofList rs').colon {algebraMap R T a} := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul,
        ← Ideal.map_ofList]
      exact Ideal.mem_map_of_mem _ (hma x hx)
    have := hle hy
    rwa [Submodule.mem_colon_singleton, smul_eq_mul] at this
  have hnot : algebraMap R T a ∉ Ideal.ofList rs' := by
    intro hmemI
    rw [← Ideal.map_ofList, ofList_eq_span_range] at hmemI
    obtain ⟨k, c, y, hc, hsum⟩ := exists_sum_eq_one_of_algebraMap_mem_map _ hmemI
    have hcm : ∀ j, c j ∈ maximalIdeal R := by
      intro j
      by_contra hj
      have hu : IsUnit (c j) := by
        by_contra h
        exact hj h
      obtain ⟨v, hv⟩ := hu
      refine ha ?_
      have he : a = ↑v⁻¹ * (c j * a) := by rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
      rw [he, ofList_eq_span_range]
      exact Ideal.mul_mem_left _ _ (hc j)
    refine (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [← hsum]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _
      (algebraMap_mem_maximalIdeal_of_map_maximalIdeal hm (hcm j))
  have hmax' : ∀ y ∈ maximalIdeal T,
      ¬ IsSMulRegular (ModuleCat.of T T ⧸ Ideal.ofList rs' • (⊤ : Submodule T T)) y := by
    intro y hy hyreg
    change IsSMulRegular (T ⧸ Ideal.ofList rs' • (⊤ : Submodule T T)) y at hyreg
    rw [hI'] at hyreg
    refine hnot (Ideal.Quotient.eq_zero_iff_mem.mp (hyreg ?_))
    change y • Ideal.Quotient.mk _ (algebraMap R T a) = y • 0
    rw [smul_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hcolon y hy
  have hdepth' := depth_eq_length_of_isRegular_of_maximal (ModuleCat.of T T) rs' hreg' hmem'
    hmax'
  refine { depth_eq := ?_ }
  rw [hdepth, ← ringKrullDim_eq_of_flat_of_map_maximalIdeal hm,
    ← IsCohenMacaulayLocalRing.depth_eq (R := T), hdepth', List.length_map]

/-- **Cohen-Macaulay along a flat local map with trivial closed fibre** ([Mat, Corollary of Theorem 23.3]). Let `R → T` be a flat local homomorphism of Noetherian local rings with `m_R T = m_T`. Then `R` is Cohen-Macaulay if and only if `T` is. -/
theorem isCohenMacaulayLocalRing_iff_of_flat [IsLocalRing R] [IsNoetherianRing R]
    [IsLocalRing T] [IsNoetherianRing T] [Module.Flat R T] [IsLocalHom (algebraMap R T)]
    (hm : (maximalIdeal R).map (algebraMap R T) = maximalIdeal T) :
    IsCohenMacaulayLocalRing R ↔ IsCohenMacaulayLocalRing T :=
  ⟨fun _ => isCohenMacaulayLocalRing_of_flat hm, fun _ => IsCohenMacaulayLocalRing.of_flat hm⟩

end Singularity.Algebra
