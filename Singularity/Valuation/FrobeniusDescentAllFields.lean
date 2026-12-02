/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCaseResidueAlgebraic

/-!
# The reduction to perfect fields from the Frobenius descent over every field

The main reduction `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` has the hypothesis `LocalUniformizationOfPerfectFour`: local uniformization in transcendence degree 4 over perfect fields gives it over all fields. The proof over a perfect field uses perfectness at one place only: the Frobenius descent `Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable`, which moves a regular centre from the field `L` of Temkin to a subfield `K₀` of `K` with `K/K₀` purely inseparable.

This file states the Frobenius descent for one field `k` (`Singularity.FrobeniusDescentInDim`) and proves the rest of the argument over every field of characteristic `p`. The descent keeps `k` in `K₀`, so `K/K₀` is finite for every `k`, and finite `p`-degree plays no role. Research note 130 proves the descent over every field in two ways on paper: from the full form of Theorem 1.3.2 of Temkin (with the field `l` and the smooth point), and from local uniformization over the perfect closure of `k`. The library does not prove these two facts. They are the definitions `Singularity.FrobeniusDescentFour` and `Singularity.FrobeniusDescentOfPerfectFour`, of type `Prop`, not axioms.

## Main definitions

* `Singularity.FrobeniusDescentInDim p n k`: the Frobenius descent over the field `k`, in transcendence degree `n`.
* `Singularity.FrobeniusDescentFour`: the descent in transcendence degree 4 over every field of characteristic `p`. Note 130, Claim T, proves it from Theorem 1.3.2 of Temkin.
* `Singularity.FrobeniusDescentOfPerfectFour`: local uniformization in transcendence degree 4 over perfect fields gives the descent over every field. Note 130, Claim B, proves it.

## Main results

* `Singularity.frobeniusDescentInDim_of_perfectField`: the Lean form of the theorem of Temkin gives the descent over a perfect field.
* `Singularity.hasLocalUniformization_of_frobeniusDescent`: the descent and the step of degree `p` give local uniformization over any field, for an algebraic residue field.
* `Singularity.localUniformizationInDim_four_of_frobeniusDescent`: local uniformization in transcendence degree 4 over all fields of characteristic `p`.
* `Singularity.regularCenterInseparableStepResidueAlgebraic_of_localUniformizationInDim`: the step is also necessary.
* `Singularity.localUniformizationInDim_four_iff_step`: with the descent, local uniformization in transcendence degree 4 is equivalent to the step of degree `p` over all fields.
* `Singularity.localUniformizationOfPerfectFour_of_frobeniusDescentOfPerfect` and `Singularity.localUniformizationOfPerfectFour_of_frobeniusDescentFour`: the old hypothesis `LocalUniformizationOfPerfectFour` from the parts.
* `Singularity.resolutionDimFourCharP_of_problemW_frobeniusDescent`: the main reduction without `htem` and without `hperf`.

## What is not proved

The descent over an imperfect field is not proved in Lean. The step of degree `p` over an imperfect field is not proved. It follows from Problem W, `FoliatedLogMonomializationOutsideOpenCaseAlgebraic` and `MonomialInseparableStepResidueAlgebraic` over that field, and these are open. So the step hypotheses of `Singularity.resolutionDimFourCharP_of_problemW_frobeniusDescent` are stronger than the old ones: Problem W and the other step hypotheses are now asked for all fields of characteristic `p`, not only for perfect fields, and with the descent they give the conclusion of `LocalUniformizationOfPerfectFour`. The gain is that the theorem needs no `hperf` and no `htem`. On paper (note 130), given the descent, `LocalUniformizationOfPerfectFour` is equivalent to the implication from the step over perfect fields to the step over all fields; that implication is open. This file does not prove resolution in dimension 4.

## References

* Research note 130 (the split of `hperf`).
* Volume 5, Section 4.3 of the handbook.
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013), Theorem 1.3.2 and Remark 1.3.5.
-/

namespace Singularity

open IntermediateField Module

universe u

section Statements

variable (p n : ℕ) (k : Type u) [Field k]

open scoped Classical in
/-- **The Frobenius descent over the field `k`.** For each function field `K/k` with `trdeg_k K = n`, each valuation subring `V` of `K` that contains `k`, and each finite subset `s` of `V`, there are `N` and an intermediate field `K₀` of `K/k` with `x ^ p ^ N ∈ K₀` for each `x ∈ K`, such that `V ∩ K₀` has a regular centre on an affine model of `K₀/k` that contains the elements `y ^ p ^ N` for `y ∈ s`.

This is the conclusion of `Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable`. The library proves it over a perfect field from the theorem of Temkin (`Singularity.frobeniusDescentInDim_of_perfectField`). Note 130 proves it over every field on paper, with `K₀ = k L ^ (p ^ N)` for the field `L` of Temkin. -/
def FrobeniusDescentInDim : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K = n →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (s : Finset K),
      (∀ x ∈ s, x ∈ V) →
        ∃ (N : ℕ) (K₀ : IntermediateField k K) (hK₀ : ∀ x : K, x ^ p ^ N ∈ K₀),
          HasRegularCenter k (V.comap (algebraMap K₀ K))
            ((s.image fun y => (⟨y ^ p ^ N, hK₀ y⟩ : K₀)) : Set K₀)

end Statements

/-- **The Frobenius descent in transcendence degree 4 over every field.** For each prime `p` and each field `k` of characteristic `p`, `FrobeniusDescentInDim p 4 k` holds.

This is a hypothesis. The library does not prove it. Note 130, Claim T, proves it from the full form of Theorem 1.3.2 of Temkin: the centre on the normalization in `L` is a smooth point over a finite purely inseparable extension `l` of `k`, and the Frobenius map sends it to a smooth point over `k` of the ring `k[B ^ (p ^ m)]`. The Lean form `localUniformization_inseparable` does not have `l` and does not say smooth, so it gives the descent over perfect fields only. -/
def FrobeniusDescentFour : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p], FrobeniusDescentInDim.{u} p 4 k

/-- **Local uniformization over perfect fields gives the Frobenius descent over every field.** For each prime `p`, if `LocalUniformizationPerfectInDim p 4` holds, then `FrobeniusDescentInDim p 4 k` holds for each field `k` of characteristic `p`.

This is a hypothesis. The library does not prove it. Note 130, Claim B, proves it: uniformize the extension of `V` to the compositum of `K` with the perfect closure of `k`, descend the model to `k ^ (1 / p ^ j) K` by faithful flatness, and apply the Frobenius map `x ↦ x ^ p ^ j`. -/
def FrobeniusDescentOfPerfectFour : Prop :=
  ∀ p : ℕ, p.Prime → LocalUniformizationPerfectInDim.{u} p 4 →
    ∀ (k : Type u) [Field k] [CharP k p], FrobeniusDescentInDim.{u} p 4 k

section Results

/-- **The theorem of Temkin gives the Frobenius descent over a perfect field.** This is `Singularity.exists_intermediateField_hasRegularCenter_of_isPurelyInseparable` applied to the field `L` of `localUniformization_inseparable`. -/
theorem frobeniusDescentInDim_of_perfectField (p n : ℕ) [Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] [PerfectField k] (htem : localUniformization_inseparable.{u}) :
    FrobeniusDescentInDim.{u} p n k := by
  intro K _ _ hK _ V _ _ s hs
  obtain ⟨L, _, _, _, _, hfin, hpi, W, hWV, h⟩ := htem k K hK V s hs
  obtain ⟨N, K₀, hK₀, h₀⟩ := exists_intermediateField_hasRegularCenter_of_isPurelyInseparable p h
  rw [hWV] at h₀
  exact ⟨N, K₀, hK₀, h₀⟩

/-- **The Frobenius descent and the step give local uniformization over any field, for an algebraic residue field.** Let `k` be a field of characteristic `p`, not necessarily perfect, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with a residue field that is algebraic over `k`. Assume `FrobeniusDescentInDim p n k` and `RegularCenterInseparableStepResidueAlgebraic p n k`. Then `V` has local uniformization over `k`.

The proof is the proof of `Singularity.hasLocalUniformization_of_regularCenterInseparableStepResidueAlgebraic`, with the descent as a hypothesis. The tower from `K₀` to `K` is a tower of extensions of `k`, and none of its steps uses a perfect field. -/
theorem hasLocalUniformization_of_frobeniusDescent (p n : ℕ) [hp : Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] (hFD : FrobeniusDescentInDim.{u} p n k)
    (hstep : RegularCenterInseparableStepResidueAlgebraic.{u} p n k)
    {K : Type u} [Field K] [Algebra k K] (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : IsResidueAlgebraic k V) : HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨N, K₀, hK₀, h₀⟩ := hFD K hK htr V s hs
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  have : ExpChar K₀ p := ExpChar.prime hp.out
  have hpi₀ : IsPurelyInseparable K₀ K :=
    (isPurelyInseparable_iff_pow_mem K₀ p).2 fun x => ⟨N, ⟨⟨_, hK₀ x⟩, rfl⟩⟩
  have : FiniteDimensional K₀ K := finiteDimensional_of_isFunctionField hK K₀
  have htr₀ : Algebra.trdeg k K₀ = n := by
    rw [← trdeg_eq_of_finiteDimensional (K := K₀) (M := K), htr]
  have h₁ := hasRegularCenter_of_isPurelyInseparable_residueAlgebraic p n hstep htr₀ V hV _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **Local uniformization in transcendence degree 4 over all fields of characteristic `p`.** Assume the Frobenius descent and the step of degree `p` (for an algebraic residue field) over every field of characteristic `p`, `LocalUniformizationTrdegTwo` and `localUniformization_three`. Then `LocalUniformizationInDim p 4` holds.

If the residue field of `V` is not algebraic over `k`, then local uniformization in transcendence degree at most 3 gives local uniformization of `V` (`Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero`). If it is algebraic over `k`, then `Singularity.hasLocalUniformization_of_frobeniusDescent` gives it. -/
theorem localUniformizationInDim_four_of_frobeniusDescent (p : ℕ) (hp : p.Prime)
    (hFD : ∀ (k : Type u) [Field k] [CharP k p], FrobeniusDescentInDim.{u} p 4 k)
    (hstep : ∀ (k : Type u) [Field k] [CharP k p],
      RegularCenterInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationInDim.{u} p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ hK htr V _ _
  by_cases h0 : residueTrdeg k V = 0
  · exact hasLocalUniformization_of_frobeniusDescent p 4 (hFD k) (hstep k) hK htr V
      ((isResidueAlgebraic_iff V).2 ((residueTrdeg_eq_zero_iff V).1 h0))
  · refine hasLocalUniformization_of_residueTrdeg_ne_zero (p := p) (fun m hm => ?_) hK htr V h0
    interval_cases m
    · exact localUniformizationInDim_zero p
    · exact localUniformizationInDim_one p
    · intro k K _ _ _ _ hK htr V _ _
      exact htwo k K hK htr V
    · exact hthree p hp

/-- **The step of degree `p` is necessary.** Local uniformization in transcendence degree `n` over all fields of characteristic `p` gives `RegularCenterInseparableStepResidueAlgebraic p n k` for each field `k` of characteristic `p`. The field `E` has an affine model, so `E` and `E'` are function fields over `k` with transcendence degree `n`, and `W` contains `k`. Local uniformization of `W` gives the conclusion. -/
theorem regularCenterInseparableStepResidueAlgebraic_of_localUniformizationInDim (p n : ℕ)
    [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p]
    (hLU : LocalUniformizationInDim.{u} p n) :
    RegularCenterInseparableStepResidueAlgebraic.{u} p n k := by
  classical
  intro E E' _ _ _ _ _ _ htr hfin hpi W hW s h
  have : FiniteDimensional E E' :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact hp.out.pos)
  obtain ⟨A, hAV, hmod, hsA, -⟩ := h
  have hE : IsFunctionField k E := by
    obtain ⟨⟨t, ht⟩, hA⟩ := hmod
    refine ⟨t, eq_top_iff.mpr fun x _ => ?_⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hle : ∀ c : A, (c : E) ∈ IntermediateField.adjoin k (t : Set E) := fun c =>
      IntermediateField.algebra_adjoin_le_adjoin k _ (by rw [ht]; exact c.2)
    exact div_mem (hle a) (hle b)
  have hE' : IsFunctionField k E' := by
    rw [IsFunctionField, IntermediateField.fg_top_iff] at hE ⊢
    exact Algebra.EssFiniteType.comp k E E'
  have htr' : Algebra.trdeg k E' = n := by
    rw [trdeg_eq_of_finiteDimensional (K := E) (M := E'), htr]
  have hkW : ∀ c : k, algebraMap k E' c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k E E']
    exact hAV ⟨algebraMap k E c, A.algebraMap_mem c⟩
  let : Algebra k W := ((algebraMap k E').codRestrict W hkW).toAlgebra
  have : IsScalarTower k W E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs : ∀ x ∈ s.image (algebraMap E E'), x ∈ W := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hAV ⟨y, hsA hy⟩
  have h' := hLU k E' hE' htr' W _ hs
  rwa [Finset.coe_image] at h'

/-- **With the Frobenius descent, local uniformization in transcendence degree 4 is equivalent to the step of degree `p`.** Assume the Frobenius descent over every field of characteristic `p`, `LocalUniformizationTrdegTwo` and `localUniformization_three`. Then `LocalUniformizationInDim p 4` holds if and only if `RegularCenterInseparableStepResidueAlgebraic p 4 k` holds for each field `k` of characteristic `p`. So, given the descent, the open content of local uniformization in transcendence degree 4 is exactly the step of degree `p` for an algebraic residue field. -/
theorem localUniformizationInDim_four_iff_step (p : ℕ) (hp : p.Prime)
    (hFD : ∀ (k : Type u) [Field k] [CharP k p], FrobeniusDescentInDim.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationInDim.{u} p 4 ↔ ∀ (k : Type u) [Field k] [CharP k p],
      RegularCenterInseparableStepResidueAlgebraic.{u} p 4 k := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨fun h k _ _ => regularCenterInseparableStepResidueAlgebraic_of_localUniformizationInDim
    p 4 h, fun h => localUniformizationInDim_four_of_frobeniusDescent p hp hFD h htwo hthree⟩

/-- **The reduction to perfect fields from the parts (note 130, Corollary E).** Assume that local uniformization over perfect fields gives the Frobenius descent over every field (`FrobeniusDescentOfPerfectFour`, note 130, Claim B), the step of degree `p` (for an algebraic residue field) over every field of characteristic `p`, `LocalUniformizationTrdegTwo` and `localUniformization_three`. Then `LocalUniformizationOfPerfectFour` holds. -/
theorem localUniformizationOfPerfectFour_of_frobeniusDescentOfPerfect
    (hFD : FrobeniusDescentOfPerfectFour.{u})
    (hstep : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p],
      RegularCenterInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationOfPerfectFour.{u} :=
  fun p hp hperf => localUniformizationInDim_four_of_frobeniusDescent p hp
    (fun k _ _ => hFD p hp hperf k) (hstep p hp) htwo hthree

/-- **The reduction to perfect fields from the descent over every field (note 130, Corollary E').** `FrobeniusDescentFour` (note 130, Claim T), the step of degree `p` over every field of characteristic `p`, `LocalUniformizationTrdegTwo` and `localUniformization_three` give `LocalUniformizationOfPerfectFour`. They even give its conclusion without its premise. -/
theorem localUniformizationOfPerfectFour_of_frobeniusDescentFour
    (hFD : FrobeniusDescentFour.{u})
    (hstep : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p],
      RegularCenterInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationOfPerfectFour.{u} :=
  fun p hp _ => localUniformizationInDim_four_of_frobeniusDescent p hp (hFD p hp) (hstep p hp)
    htwo hthree

/-- **Resolution in dimension 4 from Problem W, without the reduction to perfect fields.** This is `Singularity.resolutionDimFourCharP_of_problemW_residueAlgebraic` with `htem` replaced by `FrobeniusDescentFour` and with no `hperf`. Problem W, `FoliatedLogMonomializationOutsideOpenCaseAlgebraic` and `MonomialInseparableStepResidueAlgebraic` are now asked for every field of characteristic `p`, not only for perfect fields. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_frobeniusDescent
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p], ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p],
      FoliatedLogMonomializationOutsideOpenCaseAlgebraic.{u} p 4 k)
    (hFD : FrobeniusDescentFour.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine hpatch p hp fun n hn => ?_
  interval_cases n
  · exact localUniformizationInDim_zero p
  · exact localUniformizationInDim_one p
  · intro k K _ _ _ _ hK htr V _ _
    exact htwo k K hK htr V
  · exact hthree p hp
  · exact localUniformizationInDim_four_of_frobeniusDescent p hp (hFD p hp)
      (fun k _ _ => regularCenterInseparableStepResidueAlgebraic_of_foliated p 4
        (foliatedLogMonomializationResidueAlgebraic_of_problemW (hW p hp k) (hout p hp k))
        (hmono p hp k)) htwo hthree

end Results

end Singularity
