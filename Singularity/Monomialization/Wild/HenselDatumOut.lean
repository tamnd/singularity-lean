/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Singularity.Algebra.RegularUFD
import Singularity.Monomialization.Chart.AdjunctionCentre
import Singularity.Monomialization.Chart.Regular
import Singularity.Monomialization.OneVariable.Descent
import Singularity.Monomialization.Wild.ChartAscentOut

/-!
# The Hensel datum of the descent of the outside case

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. The chart of `K(θ₁)`, `K = l(U)`, comes down to `K` along
`Z = θ₁ - θ` by the descent of `Wild/ChartDescentOut.lean`. The descent needs a unit Hensel
datum `H` with root `Z` over a finitely generated ring `B ⊆ l` with `|B| ≤ 1`, of degree
`[K(Z) : K]`. Here `θ` lies in the ring `R_S` of a regular local chart `S` of `l`, and `θ₁` is a
root of a monic `G₀` with coefficients in `R_S`, with `|G₀'(θ₁)| = 1` and `|θ₁ - θ| < 1`. This is
the situation of the residue section (`exists_residueSection`), where `θ` is the étale generator
of `S`. Take `H = m(X + θ)`, with `m` the minimal polynomial of `θ₁` over `l`.

The coefficients of `m` lie in `R_S`. The ring `R_S` is a regular local ring (Lemma 13.1.8(a)),
so it is factorial by the theorem of Auslander and Buchsbaum, hence integrally closed, and `l` is
its field of fractions. Since `θ₁` is integral over `R_S`, its minimal polynomial over `l` is its
minimal polynomial over `R_S` (`minpoly.isIntegrallyClosed_eq_field_fractions'`). That one divides
`G₀` over `R_S`, so `G₀'(θ₁) = m'(θ₁) n(θ₁)` with `|n(θ₁)| ≤ 1`, and `|m'(θ₁)| = 1`. So `H` is a
unit Hensel datum over `B = k[θ, coefficients of m] ⊆ R_S` with root `θ₁ - θ`. Its degree is
`[l(θ₁) : l]`, which is `[K(θ₁) : K]` when `U` is transcendental over `l`.

## Main results

* `IsRegularLocalChart.isIntegrallyClosed`: the ring of a regular local chart is integrally
  closed.
* `IsRegularLocalChart.minpoly_map_eq`: for `a` integral over `R`, the minimal polynomial of `a`
  over the field of the chart is its minimal polynomial over `R`.
* `IsRegularLocalChart.coeff_minpoly_mem_ring`: its coefficients lie in `R`.
* `IsRegularLocalChart.exists_isUnitHenselDatumRoot_minpoly`: `m(X + θ)` is a unit Hensel datum
  with root `θ₁ - θ` over a finitely generated subring of `R`.
* `IsRegularLocalChart.natDegree_minpoly_comp_eq_relfinrank`: its degree is `[K(θ₁ - θ) : K]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A root of a monic polynomial whose coefficients come from `R` is integral over `R`. -/
theorem isIntegral_of_monic_of_coeff_mem_range {R : Type*} [CommRing R]
    [Algebra R (HahnSeries ℝ κ)] {G : (HahnSeries ℝ κ)[X]} (hGm : G.Monic)
    (hG : ∀ n, G.coeff n ∈ Set.range (algebraMap R (HahnSeries ℝ κ))) {a : HahnSeries ℝ κ}
    (ha : G.eval a = 0) : IsIntegral R a := by
  obtain ⟨GR, hmap, -, hmon⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts G).2 hG) hGm
  exact ⟨GR, hmon, by rw [← eval_map, hmap, ha]⟩

/-- The degree of the Hensel datum of the descent: for `U` transcendental over `F`, `θ ∈ F` and
`θ₁` integral over `F`, the polynomial `m(X + θ)`, with `m` the minimal polynomial of `θ₁` over
`F`, has degree `[K(θ₁ - θ) : K]` with `K = F(U)`. -/
theorem natDegree_minpoly_comp_X_add_C {F : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} (hU : Transcendental F U) {θ θ₁ : HahnSeries ℝ κ} (hθ : θ ∈ F)
    (hθ₁ : IsIntegral F θ₁) :
    (((minpoly F θ₁).map (algebraMap F (HahnSeries ℝ κ))).comp (X + C θ)).natDegree =
      (adjoinOne F U).relfinrank (adjoinOne (adjoinOne F U) (θ₁ - θ)) := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one, adjoinOne_sub_eq (le_adjoinOne F U hθ)]
  exact natDegree_minpoly_eq_relfinrank hU hθ₁

namespace IsRegularLocalChart

variable {F : IntermediateField k (HahnSeries ℝ κ)} {S : Chart k κ}
  (hC : IsRegularLocalChart F S)
include hC

/-- The ring `R` of a regular local chart is integrally closed: it is a regular local ring
(Lemma 13.1.8(a)), hence factorial by the theorem of Auslander and Buchsbaum. -/
theorem isIntegrallyClosed : IsIntegrallyClosed S.ring := by
  have := isRegularLocalRing hC
  have := Singularity.Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing S.ring
  infer_instance

/-- For `a` integral over the ring `R` of a regular local chart of `F`, the minimal polynomial of
`a` over `F` is its minimal polynomial over `R`, since `R` is integrally closed with field of
fractions `F`. -/
theorem minpoly_map_eq {a : HahnSeries ℝ κ} (ha : IsIntegral S.ring a) :
    (minpoly F a).map (algebraMap F (HahnSeries ℝ κ)) =
      (minpoly S.ring a).map (algebraMap S.ring (HahnSeries ℝ κ)) := by
  have hsub : ∀ f : S.ring, (f : HahnSeries ℝ κ) ∈ F := fun f => hC.model.localRing_subset f.2
  let i : S.ring →+* F :=
    { toFun := fun f => ⟨f, hsub f⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra S.ring F := i.toAlgebra
  have : IsScalarTower S.ring F (HahnSeries ℝ κ) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul S.ring F := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b h => Subtype.ext (congrArg (fun z : F => (z : HahnSeries ℝ κ)) h)
  have : IsFractionRing S.ring F := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hC.model.2.2.1 z z.2
    exact ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩,
      Subtype.ext (by rw [hz]; rfl)⟩
  have := isIntegrallyClosed hC
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F ha, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq]

/-- The coefficients of the minimal polynomial over `F` of an element integral over the ring `R`
of a regular local chart of `F` lie in `R`. -/
theorem coeff_minpoly_mem_ring {a : HahnSeries ℝ κ} (ha : IsIntegral S.ring a) (n : ℕ) :
    ((minpoly F a).coeff n : HahnSeries ℝ κ) ∈ S.ring := by
  have h := congrArg (fun p => p.coeff n) (minpoly_map_eq hC ha)
  simp only [coeff_map] at h
  rw [show ((minpoly F a).coeff n : HahnSeries ℝ κ) =
    algebraMap F (HahnSeries ℝ κ) ((minpoly F a).coeff n) from rfl, h]
  exact ((minpoly S.ring a).coeff n).2

/-- **The unit Hensel datum of the descent** (part of the fourth claim after Statement 16.5.6).
Let `R` be the ring of a regular local chart of `F`, let `θ₁` be a root of a monic `G` with
coefficients in `R` and `|G'(θ₁)| = 1`, and let `θ ∈ R` with `|θ₁ - θ| < 1`. With `m` the minimal
polynomial of `θ₁` over `F`, the polynomial `m(X + θ)` is a unit Hensel datum with root `θ₁ - θ`
over a finitely generated subalgebra `B` of `R`. -/
theorem exists_isUnitHenselDatumRoot_minpoly {G : (HahnSeries ℝ κ)[X]} (hGm : G.Monic)
    (hG : ∀ n, G.coeff n ∈ S.ring) {θ θ₁ : HahnSeries ℝ κ} (hGθ₁ : G.eval θ₁ = 0)
    (hG' : absVal (G.derivative.eval θ₁) = 1) (hθ : θ ∈ S.ring) (hθθ₁ : absVal (θ₁ - θ) < 1) :
    ∃ B : Subalgebra k (HahnSeries ℝ κ), B.FG ∧ B ≤ S.ring ∧
      IsUnitHenselDatumRoot B
        (((minpoly F θ₁).map (algebraMap F (HahnSeries ℝ κ))).comp (X + C θ)) (θ₁ - θ) := by
  classical
  have := isIntegrallyClosed hC
  have hR1 : ∀ a ∈ S.ring, absVal a ≤ 1 := fun _ ha =>
    absVal_le_one_of_mem_localRing hC.model.2.2.2 ha
  have hθ₁1 : absVal θ₁ ≤ 1 := by
    rw [show θ₁ = (θ₁ - θ) + θ by ring]
    exact (Valuation.map_add _ _ _).trans (max_le hθθ₁.le (hR1 _ hθ))
  have hint : IsIntegral S.ring θ₁ :=
    isIntegral_of_monic_of_coeff_mem_range hGm (fun n => ⟨⟨_, hG n⟩, rfl⟩) hGθ₁
  set m := (minpoly F θ₁).map (algebraMap F (HahnSeries ℝ κ)) with hm
  have hmR : m = (minpoly S.ring θ₁).map (algebraMap S.ring (HahnSeries ℝ κ)) :=
    minpoly_map_eq hC hint
  have hmC : ∀ n, m.coeff n ∈ S.ring := fun n => by
    rw [hm, coeff_map]
    exact coeff_minpoly_mem_ring hC hint n
  set s : Finset (HahnSeries ℝ κ) :=
    insert θ ((Finset.range (m.natDegree + 1)).image m.coeff) with hs
  have hB : Algebra.adjoin k (s : Set (HahnSeries ℝ κ)) ≤ S.ring := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
    · exact hθ
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmC n
  have hmB : ∀ n, m.coeff n ∈ Algebra.adjoin k (s : Set (HahnSeries ℝ κ)) := fun n => by
    by_cases hn : n ≤ m.natDegree
    · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), rfl⟩)))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]
      exact zero_mem _
  have hθB : θ ∈ Algebra.adjoin k (s : Set (HahnSeries ℝ κ)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hmθ₁ : m.eval θ₁ = 0 := by rw [hm, eval_map_algebraMap, minpoly.aeval]
  have hm' : absVal (m.derivative.eval θ₁) = 1 := by
    obtain ⟨GR, hGR⟩ := (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n =>
      (⟨⟨_, hG n⟩, rfl⟩ : G.coeff n ∈ Set.range (algebraMap S.ring (HahnSeries ℝ κ))))
    have hGR0 : aeval θ₁ GR = 0 := by rw [← eval_map_algebraMap, hGR, hGθ₁]
    obtain ⟨n, hn⟩ := minpoly.isIntegrallyClosed_dvd hint hGR0
    have hG2 : G = m * n.map (algebraMap S.ring (HahnSeries ℝ κ)) := by
      rw [← hGR, hn, Polynomial.map_mul, hmR]
    have hd := congrArg (fun p => (derivative p).eval θ₁) hG2
    simp only [derivative_mul, eval_add, eval_mul, hmθ₁, zero_mul, add_zero] at hd
    have hn1 : absVal ((n.map (algebraMap S.ring (HahnSeries ℝ κ))).eval θ₁) ≤ 1 := by
      rw [eval_map_algebraMap]
      exact absVal_aeval_le_one_localRing hC.model.2.2.2 hθ₁1 n
    have hm1 : absVal (m.derivative.eval θ₁) ≤ 1 := by
      rw [hmR, derivative_map, eval_map_algebraMap]
      exact absVal_aeval_le_one_localRing hC.model.2.2.2 hθ₁1 _
    refine le_antisymm hm1 ?_
    have h1 := congrArg absVal hd
    rw [hG', map_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) hn1
  exact ⟨_, ⟨s, rfl⟩, hB, isUnitHenselDatumRoot_comp_X_add_C (fun a ha => hR1 a (hB ha)) hmB
    hmθ₁ hm' hθB hθθ₁⟩

/-- The degree of the Hensel datum of `exists_isUnitHenselDatumRoot_minpoly`: for `U`
transcendental over `F`, the polynomial `m(X + θ)` has degree `[K(θ₁ - θ) : K]` with
`K = F(U)`. -/
theorem natDegree_minpoly_comp_eq_relfinrank {G : (HahnSeries ℝ κ)[X]} (hGm : G.Monic)
    (hG : ∀ n, G.coeff n ∈ S.ring) {θ θ₁ : HahnSeries ℝ κ} (hGθ₁ : G.eval θ₁ = 0)
    (hθ : θ ∈ S.ring) {U : HahnSeries ℝ κ} (hU : Transcendental F U) :
    (((minpoly F θ₁).map (algebraMap F (HahnSeries ℝ κ))).comp (X + C θ)).natDegree =
      (adjoinOne F U).relfinrank (adjoinOne (adjoinOne F U) (θ₁ - θ)) :=
  natDegree_minpoly_comp_X_add_C hU (hC.model.localRing_subset hθ)
    (isIntegral_of_monic_of_coeff_mem_range hGm
      (fun n => ⟨⟨_, hC.model.localRing_subset (hG n)⟩, rfl⟩) hGθ₁)

end IsRegularLocalChart

end Singularity.Monomialization
