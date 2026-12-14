/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicDisjoint

/-!
# Linear relations with coefficients in a set

The third file of the field theory track of the dimension theory of connected subgroups (issue #1435). It holds the linear algebra behind the canonicity axiom of the algebraic matroid.

* `Singularity.Dimension.LinIndepCoeffs`: the family `m` has no nonzero linear relation supported in `J` with coefficients in a set `S`. For a subfield it is linear independence (`linearIndepOn_iff_linIndepCoeffs`), and algebraic independence is the case of monomials (`algebraicIndependent_iff_linIndepCoeffs`).
* `Singularity.Dimension.LinIndepCoeffs.of_eRk_union_eq_add`: over an algebraically closed field, rank additivity carries the property from the base field to a larger set, by linear disjointness.
* `Singularity.Dimension.LinIndepCoeffs.of_inter`: the property passes from the intersection of two subfields to a common overfield when it passes from each of them.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Algebra Matroid

variable {K κ : Type*} [Field K] [Field κ] [Algebra K κ]

/-- The family `m` has no nonzero linear relation supported in `J` with coefficients in the set `S`. For a subfield `S` this is linear independence over `S`; the set form also makes sense for the intersection of two subfields. -/
def LinIndepCoeffs {ι : Type*} (S : Set κ) (m : ι → κ) (J : Set ι) : Prop :=
  ∀ c : ι →₀ κ, (∀ i, c i ≠ 0 → i ∈ J) → (∀ i, c i ∈ S) →
    Finsupp.linearCombination κ m c = 0 → c = 0

variable {ι : Type*}

theorem linearCombination_mapRange_algebraMap {F : Type*} [CommRing F] [Algebra F κ] (m : ι → κ)
    (l : ι →₀ F) : Finsupp.linearCombination κ m (l.mapRange (algebraMap F κ) (map_zero _)) =
      Finsupp.linearCombination F m l := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Algebra.smul_def]

theorem linearIndepOn_iff_linIndepCoeffs {F : Type*} [CommRing F] [Algebra F κ]
    (hF : Function.Injective (algebraMap F κ)) (m : ι → κ) (J : Set ι) :
    LinearIndepOn F m J ↔ LinIndepCoeffs (range (algebraMap F κ)) m J := by
  rw [linearIndepOn_iff]
  constructor
  · intro h c hJ hS hc
    choose g hg using hS
    let l : ι →₀ F := Finsupp.onFinset c.support g fun i hi => by
      rw [Finsupp.mem_support_iff, ← hg]
      exact fun h0 => hi (hF (by simpa using h0))
    have hl : c = l.mapRange (algebraMap F κ) (map_zero _) := by ext i; simp [l, hg]
    have hl0 : l = 0 := by
      refine h l (fun i hi => hJ i ?_) (by rw [← linearCombination_mapRange_algebraMap, ← hl, hc])
      have hgi : g i ≠ 0 := by simpa [l] using hi
      rw [← hg]
      exact fun h0 => hgi (hF (by simpa using h0))
    rw [hl, hl0]
    simp
  · intro h l hl h0
    have := h (l.mapRange (algebraMap F κ) (map_zero _)) (fun i hi => hl (by
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h'
      simp [h'] at hi)) (fun i => ⟨l i, by simp⟩)
      (by rw [linearCombination_mapRange_algebraMap, h0])
    ext i
    exact hF (by simpa using DFunLike.congr_fun this i)

theorem LinIndepCoeffs.mono {S T : Set κ} {m : ι → κ} {J J' : Set ι} (h : LinIndepCoeffs T m J')
    (hS : S ⊆ T) (hJ : J ⊆ J') : LinIndepCoeffs S m J :=
  fun c h1 h2 h3 => h c (fun i hi => hJ (h1 i hi)) (fun i => hS (h2 i)) h3

/-- A relation with coefficients in a subfield and support in `insert i J`, normalized at `i`. -/
theorem exists_linearCombination_eq_zero_of_not_linIndepCoeffs {A : Subfield κ} {m : ι → κ}
    {J : Set ι} {i : ι} (hJ : LinIndepCoeffs A m J) (h : ¬ LinIndepCoeffs A m (insert i J)) :
    ∃ c : ι →₀ κ, (∀ j, c j ≠ 0 → j ∈ insert i J) ∧ (∀ j, c j ∈ A) ∧
      Finsupp.linearCombination κ m c = 0 ∧ c i = 1 := by
  simp only [LinIndepCoeffs, not_forall] at h
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hi : c i ≠ 0 := fun h0 => h4 (hJ c (fun j hj => (h1 j hj).resolve_left
    fun e => hj (e ▸ h0)) h2 h3)
  refine ⟨(c i)⁻¹ • c, fun j hj => h1 j fun h0 => hj (by simp [h0]), fun j => ?_, ?_, ?_⟩
  · exact A.mul_mem (A.inv_mem (h2 i)) (h2 j)
  · rw [map_smul, h3, smul_zero]
  · simp [hi]

/-- **Canonicity step.** Let `A` and `B` be subfields of `D`, such that linear independence over `A` and over `B` imply linear independence over `D`. A family without relations over `A ∩ B` has none over `D`. -/
theorem LinIndepCoeffs.of_inter {A B D : Subfield κ} (hA : A ≤ D) (hB : B ≤ D) (m : ι → κ)
    (dA : ∀ J, LinIndepCoeffs A m J → LinIndepCoeffs D m J)
    (dB : ∀ J, LinIndepCoeffs B m J → LinIndepCoeffs D m J)
    (h : LinIndepCoeffs ((A : Set κ) ∩ B) m univ) : LinIndepCoeffs D m univ := by
  have br : ∀ J, LinearIndepOn D m J ↔ LinIndepCoeffs D m J := fun J => by
    rw [linearIndepOn_iff_linIndepCoeffs Subtype.val_injective]
    rw [show range (algebraMap D κ) = D from Subtype.range_coe]
  obtain ⟨J, hJ, hmax⟩ := exists_maximal_linearIndepOn' D m
  rw [br] at hJ
  refine hJ.mono subset_rfl fun i _ => ?_
  by_contra hi
  have hn : ¬ LinIndepCoeffs D m (insert i J) := fun h' =>
    hi (hmax _ (subset_insert _ _) ((br _).2 h') ▸ mem_insert i J)
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_linearCombination_eq_zero_of_not_linIndepCoeffs
    (hJ.mono hA subset_rfl) fun h' => hn (dA _ h')
  obtain ⟨d, d1, d2, d3, d4⟩ := exists_linearCombination_eq_zero_of_not_linIndepCoeffs
    (hJ.mono hB subset_rfl) fun h' => hn (dB _ h')
  -- The two normalized relations differ by a relation supported in `J`, so they agree.
  have hcd : c - d = 0 := by
    refine hJ _ (fun j hj => ?_) (fun j => D.sub_mem (hA (c2 j)) (hB (d2 j)))
      (by rw [map_sub, c3, d3, sub_zero])
    have hji : j ≠ i := by
      rintro rfl
      simp [c4, d4] at hj
    by_cases h0 : c j = 0
    · exact (d1 j fun h' => hj (by simp [h', h0])).resolve_left hji
    · exact (c1 j h0).resolve_left hji
  obtain rfl := sub_eq_zero.1 hcd
  have := h c (fun _ _ => mem_univ _) (fun j => ⟨c2 j, d2 j⟩) c3
  simp [this] at c4

/-- Over an algebraically closed field `K`, if the ranks of `D` and `C` add up, a family in the subalgebra generated by `C` without relations over `K` has none with coefficients in `D`. -/
theorem LinIndepCoeffs.of_eRk_union_eq_add [IsAlgClosed K] {C D : Set κ}
    (fC : (AlgebraicIndependent.matroid K κ).IsRkFinite C)
    (fD : (AlgebraicIndependent.matroid K κ).IsRkFinite D)
    (h : (AlgebraicIndependent.matroid K κ).eRk (D ∪ C) =
      (AlgebraicIndependent.matroid K κ).eRk D + (AlgebraicIndependent.matroid K κ).eRk C)
    {m : ι → κ} (hm : ∀ i, m i ∈ adjoin K C) {J : Set ι}
    (hJ : LinIndepCoeffs (range (algebraMap K κ)) m J) : LinIndepCoeffs D m J := by
  have ld := linearDisjoint_adjoin_of_eRk_union_eq_add fC fD h
  rw [← linearIndepOn_iff_linIndepCoeffs (algebraMap K κ).injective] at hJ
  have h1 : LinearIndependent K fun j : J => (⟨m j, hm j⟩ : adjoin K C) :=
    LinearIndependent.of_comp (adjoin K C).val.toLinearMap hJ
  have h2 : LinearIndepOn (adjoin K D) m J := ld.linearIndependent_right_of_flat h1
  rw [linearIndepOn_iff_linIndepCoeffs Subtype.val_injective] at h2
  exact h2.mono (fun x hx => ⟨⟨x, subset_adjoin hx⟩, rfl⟩) subset_rfl

/-- A family is algebraically independent exactly when its monomials have no relation over `K`. -/
theorem algebraicIndependent_iff_linIndepCoeffs (x : ι → κ) :
    AlgebraicIndependent K x ↔ LinIndepCoeffs (range (algebraMap K κ))
      (fun s : ι →₀ ℕ => s.prod fun i n => x i ^ n) univ := by
  rw [← linearIndepOn_iff_linIndepCoeffs (algebraMap K κ).injective, linearIndepOn_univ_iff]
  have e : (fun s : ι →₀ ℕ => s.prod fun i n => x i ^ n) =
      (MvPolynomial.aeval (R := K) x).toLinearMap ∘ MvPolynomial.basisMonomials ι K := by
    ext s
    simp [MvPolynomial.aeval_monomial]
  rw [e]
  refine ⟨fun h => (MvPolynomial.basisMonomials ι K).linearIndependent.map' _
    (LinearMap.ker_eq_bot.2 h), fun h => ?_⟩
  exact (MvPolynomial.aeval (R := K) x).toLinearMap.injective_of_linearIndependent
    (MvPolynomial.basisMonomials ι K).span_eq h


end Singularity.Dimension
