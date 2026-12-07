/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5QFChartCore
import Singularity.Valuation.T1HenselizationDense

/-!
# The choices of `QFChartCore`, one by one, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It splits the named statement `T5QFChartCore.QFChartCore` (Construction 9.96.9 and Lemma 9.100.5 of the handbook) into one statement for each choice, and it proves `QFChartCore` from them. It proves the choices that need only bookkeeping, and it collects the facts on the henselization that the proof uses in one named statement, `HenselizationIn`. In rank one it proves `HenselizationIn`.

## The split

The choices depend on each other: the state `R_V` lives on the level `V`, and the Taylor data and the coefficients live in `R_V`. So `QFChartChoices` asks for the level and then, for this level, for the other choices. Each choice is one statement.

* `IsQFLevel`: Construction 9.96.9, Steps 2 and 3, and Theorem 9.85.14, Step 2. The level `b`, the monomial `π`, `ω` with `t₁ = b + π ω`, and the polynomials of Lemma 9.85.12.
* `IsQFState`: Lemma 9.100.5, parts 1 and 2, and Construction 9.96.9, Step 6. The state `(R_V, u)` with the regular system of parameters `(u, w)`, `u ⊆ F`, and `Σ_V` monomial and totally ordered by divisibility.
* `QFTaylorChoice` and `QFStepThreeChoice`: Lemma 9.100.5, Steps 1 to 4, with Lemma 9.100.3, part 2, Lemma 4.6.12 and Lemma 9.100.4 (d). The distance bound `δ` of `t₂` from `K₀`, a bound `δ'` for `d`, and for each `d ∈ K₀^×` of value below both bounds the elements `a`, `V₀`, `c`, `ℓ`, `c₀` and `Z₁`.
* `QFCoeffChoice`: Construction 9.96.9, Step 5. The coefficients of `Ψ`, `χ_v` and `χ_{1/v}` lie in `F ∩ R_V`.
* `HenselizationIn`: there is a subfield `L^h` of `Ω` that contains `F`, whose valuation ring is henselian, and that is immediate over `F`.

## What this file proves

* The data `D_V = Y_V = u` and `ξ_V = w` of `QFChartCore` come from the regular system of parameters `(u, w)`.
* The residue field of `R_V` is `k` (`exists_residue_of_isState`). This uses `HenselizationIn`: the level lies in `F^h`, which is immediate over `F`, and the residue field of `F` is `k`.
* The finite set `Ξ` is made from `u` and the coefficients (`exists_xi`).
* The element `d` of Lemma 9.100.3, part 2: an element of `K₀^×` of value below two given values (`exists_pow_valuation_lt`). It uses the surjectivity of the valuation onto its value group and the archimedean property.
* `HenselizationIn` holds if `Ω` is algebraically closed and the value group is archimedean (`henselizationIn_of_arch`), so in rank one (`henselizationIn_of_ringKrullDim`). The field `L^h` is `Singularity.henselizationOver W`, which is henselian by `Singularity.henselianLocalRing_henselizationOver`. It is immediate because `F` is dense in it (`Singularity.henselizationOver_le_valuationClosure`).

## Main definitions

* `HenselizationIn`, `IsImmediateHenselization`.
* `IsQFLevel`, `IsQFState`, `QFStepThreeChoice`, `QFTaylorChoice`, `QFCoeffChoice`, `QFChartChoices`.

## Main results

* `henselizationIn_iff`: `HenselizationIn` holds if and only if `Singularity.henselizationOver W` is immediate over `F`.
* `henselizationIn_of_arch`, `henselizationIn_of_ringKrullDim`: `HenselizationIn` in rank one.
* `exists_residue_of_mem_henselExt`, `exists_residue_of_isState`: the residue field of `R_V` is `k`.
* `exists_xi`: the set `Ξ`.
* `exists_pow_valuation_lt`: the element `d`.
* `qfChartCore_of_henselizationIn`, `qfChartCore_of_qfChartChoices`: `QFChartCore` from the choices.
* `qfChartCore_of_ringKrullDim`, `lemmaQFChoices_of_ringKrullDim`: the same in rank one, with `T5CPTwoPrime.LemmaQFChoices`.

## What is open

The statements `IsQFLevel`, `IsQFState`, `QFTaylorChoice` (through `QFStepThreeChoice`) and `QFCoeffChoice` are not proved in Lean. They need a Krasner tower of `t₁` (Theorem 9.100.12), the coordinate `V₀` of Theorem 4.6.15, the étale lifts of Lemmas 9.100.3 and 4.6.14, the distances of Kaplansky for the Taylor point of Lemma 4.6.12, and property M on the level `V`. These are not consequences of the henselization alone. `HenselizationIn` is proved in rank one, which is the case of Target T5.

## References

* The handbook, Volume 9, Section 9.96: Construction 9.96.9. Section 9.100: Lemmas 9.100.3, 9.100.4 and 9.100.5. Section 9.85: Lemma 9.85.12 and Theorem 9.85.14. Section 4.6: Lemmas 4.6.10, 4.6.12 and 4.6.14 and Theorem 4.6.15. Lemma 4.5.1 and Section 3.45, fact (b), for the density of `F` in `F^h`.
* A. J. Engler and A. Prestel, *Valued fields*, Section 5.2 (the henselization, its universal property and its immediacy).
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5QFChartSplit

open T9Rules T2MonomialTransform T5DescentStates T5PolynomialChart T5KrasnerChartParts
  T5DenseTower T5LemmaQF T5CPTwoPrime T5LemmaQFSteps T5ConstructionQF T5ChartSolves T5QFChartCore

/-! ### The henselization -/

section Henselization

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

variable (F) in
/-- **The henselization inside `Ω`** (A. J. Engler and A. Prestel, *Valued fields*, Section 5.2; the handbook, Volume 9, Section 3.50 and Lemma 3.52.1). There is a subfield `L^h` of `Ω` that contains `F` with these properties.

* The valuation ring of `L^h` for the restriction of `W` is a henselian local ring. In Mathlib this is the lift of simple roots: each monic polynomial over the valuation ring with a simple root modulo the maximal ideal has a root that lifts it. So each finite étale lift of a simple root exists in `L^h`.
* `L^h` is immediate over `F`: each nonzero element of `L^h` has the value of an element of `F`, and each element of value `1` is congruent to an element of `F` modulo the elements of value less than `1`.

This is a named statement, not an axiom. It holds when `Ω` is algebraically closed and the value group is archimedean (`henselizationIn_of_arch`). -/
def HenselizationIn (W : ValuationSubring Ω) : Prop :=
  ∃ Lh : IntermediateField F Ω, HenselianLocalRing (W.comap (algebraMap Lh Ω)) ∧
    (∀ y ∈ Lh, y ≠ 0 → ∃ x : F, W.valuation y = W.valuation (algebraMap F Ω x)) ∧
    ∀ y ∈ Lh, W.valuation y = 1 → ∃ x : F, W.valuation (y - algebraMap F Ω x) < 1

variable (F) in
/-- **The henselization `Singularity.henselizationOver W` is immediate over `F`.** Each nonzero element has the value of an element of `F`, and each element of value `1` is congruent to an element of `F` modulo the elements of value less than `1`. -/
def IsImmediateHenselization (W : ValuationSubring Ω) : Prop :=
  (∀ y ∈ henselizationOver (F := F) W, y ≠ 0 →
      ∃ x : F, W.valuation y = W.valuation (algebraMap F Ω x)) ∧
    ∀ y ∈ henselizationOver (F := F) W, W.valuation y = 1 →
      ∃ x : F, W.valuation (y - algebraMap F Ω x) < 1

variable [IsAlgClosed Ω] {W : ValuationSubring Ω}

/-- `HenselizationIn` gives the immediacy of `Singularity.henselizationOver W`, because the henselization is in each henselian intermediate field (`Singularity.henselizationOver_le`). -/
theorem isImmediateHenselization_of_henselizationIn (h : HenselizationIn F W) :
    IsImmediateHenselization F W := by
  obtain ⟨Lh, hH, hv, hr⟩ := h
  have hle : henselizationOver (F := F) W ≤ Lh := henselizationOver_le W Lh
  exact ⟨fun y hy => hv y (hle hy), fun y hy => hr y (hle hy)⟩

/-- The immediacy of `Singularity.henselizationOver W` gives `HenselizationIn`, because the henselization is henselian (`Singularity.henselianLocalRing_henselizationOver`). -/
theorem henselizationIn_of_isImmediateHenselization (h : IsImmediateHenselization F W) :
    HenselizationIn F W :=
  ⟨henselizationOver (F := F) W, henselianLocalRing_henselizationOver W, h.1, h.2⟩

/-- **`HenselizationIn` is the immediacy of the henselization.** If `Ω` is algebraically closed, then `HenselizationIn` holds if and only if `Singularity.henselizationOver W` is immediate over `F`. -/
theorem henselizationIn_iff : HenselizationIn F W ↔ IsImmediateHenselization F W :=
  ⟨isImmediateHenselization_of_henselizationIn, henselizationIn_of_isImmediateHenselization⟩

/-- **The henselization is immediate in rank one** (Volume 9, Lemma 4.5.1 of the handbook). Let `Ω` be algebraically closed, and let the value group be archimedean. Then `F` is dense in `Singularity.henselizationOver W` (`Singularity.henselizationOver_le_valuationClosure`), so the henselization is immediate over `F`. -/
theorem isImmediateHenselization_of_arch
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    IsImmediateHenselization F W := by
  have hlim : ∀ y ∈ henselizationOver (F := F) W, IsValuationLimit F W y := fun y hy =>
    mem_valuationClosure.1 (henselizationOver_le_valuationClosure (F := F) W harch hy)
  refine ⟨fun y hy hy0 => ?_, fun y hy _ => ?_⟩
  · obtain ⟨c, hc⟩ := hlim y hy y hy0
    exact ⟨c, (valuation_algebraMap_eq_of_lt hc).symm⟩
  · obtain ⟨c, hc⟩ := hlim y hy 1 one_ne_zero
    rw [map_one] at hc
    exact ⟨c, hc⟩

/-- **`HenselizationIn` in rank one.** If `Ω` is algebraically closed and the value group is archimedean, then `HenselizationIn` holds with `L^h = Singularity.henselizationOver W`. -/
theorem henselizationIn_of_arch
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    HenselizationIn F W :=
  henselizationIn_of_isImmediateHenselization (isImmediateHenselization_of_arch harch)

/-- **`HenselizationIn` for a valuation ring of dimension 1.** Let `Ω` be algebraically closed and algebraic over `F`, and let the restriction of `W` to `F` be a valuation ring of dimension 1. Then `HenselizationIn` holds. -/
theorem henselizationIn_of_ringKrullDim [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F}
    (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1) : HenselizationIn F W :=
  henselizationIn_of_arch fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy

end Henselization

/-! ### The residue field of `R_V` -/

section Residue

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

omit [Algebra k F] [IsScalarTower k F Ω] in
/-- **The residue field of a field `G ∈ Ext(F)` is `k`.** Let `Ω` be algebraically closed, let `HenselizationIn` hold, and let the residue field of `F` be `k`. Let `G ∈ Ext(F)`, and let `y ∈ G` have value `1`. Then there is `c ∈ k` with `w(y - c) < 1`. The field `G` lies in `F^h`, and `F^h` is immediate over `F`. -/
theorem exists_residue_of_mem_henselExt [IsAlgClosed Ω] (hH : HenselizationIn F W)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    {G : IntermediateField F Ω} (hG : G ∈ henselExt F W) {y : Ω} (hy : y ∈ G)
    (hy1 : W.valuation y = 1) : ∃ c : k, W.valuation (y - algebraMap k Ω c) < 1 := by
  obtain ⟨-, hr⟩ := isImmediateHenselization_of_henselizationIn hH
  obtain ⟨x, hx⟩ := hr y (hG.2 hy) hy1
  have hx1 : W.valuation (algebraMap F Ω x) = 1 := by
    rw [valuation_algebraMap_eq_of_lt (hy1 ▸ hx), hy1]
  obtain ⟨c, hc⟩ := hres x hx1
  refine ⟨c, ?_⟩
  have e : y - algebraMap k Ω c = (y - algebraMap F Ω x) + (algebraMap F Ω x - algebraMap k Ω c) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ hx hc

/-- **The residue field of `R_V` is `k`** (Lemma 9.100.5, part 1). Let `(R_V, D_V)` be a state of the field `V`, and let each element of `V` of value `1` be congruent to an element of `k` modulo the elements of value less than `1`. Then each element of `R_V` is congruent to an element of `k` modulo the maximal ideal. The state is dominated by the valuation, so the units of `R_V` have value `1`, and the elements of value less than `1` are not units. -/
theorem exists_residue_of_isState {G : IntermediateField F Ω} {V : IntermediateField k G}
    {RV : Subalgebra k V} [IsLocalRing RV] {DV : Finset RV}
    (hst : IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV)
    (hres : ∀ y : V, W.valuation ((y : G) : Ω) = 1 →
      ∃ c : k, W.valuation (((y : G) : Ω) - algebraMap k Ω c) < 1) :
    ∀ x : RV, ∃ c : k, x - algebraMap k RV c ∈ maximalIdeal RV := by
  obtain ⟨-, -, -, hmem, -, -⟩ := hst
  set Vv := (W.comap (algebraMap G Ω)).comap (algebraMap V G) with hVv
  have hnu : ∀ z : RV, Vv.valuation (z : V) < 1 → ¬ IsUnit z := by
    rintro z hz ⟨u, rfl⟩
    have h1 : ((u : RV) : V) * (((u⁻¹ : RVˣ) : RV) : V) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    have h2 : Vv.valuation (((u⁻¹ : RVˣ) : RV) : V) ≤ 1 :=
      (Vv.valuation_le_one_iff _).2 (hmem _)
    have h3 : Vv.valuation (((u : RV) : V) * (((u⁻¹ : RVˣ) : RV) : V)) < 1 := by
      rw [map_mul]
      calc _ ≤ Vv.valuation ((u : RV) : V) * 1 := by gcongr
        _ = Vv.valuation ((u : RV) : V) := mul_one _
        _ < 1 := hz
    rw [h1, map_one] at h3
    exact lt_irrefl _ h3
  intro x
  have hx : Vv.valuation (x : V) ≤ 1 := (Vv.valuation_le_one_iff _).2 (hmem x)
  rcases hx.lt_or_eq with hlt | heq
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero, mem_maximalIdeal, mem_nonunits_iff]
    exact hnu x hlt
  · have hW1 : W.valuation (((x : V) : G) : Ω) = 1 := by
      rw [hVv, Singularity.valuation_comap_eq_one_iff, Singularity.valuation_comap_eq_one_iff]
        at heq
      exact heq
    obtain ⟨c, hc⟩ := hres x hW1
    refine ⟨c, ?_⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    refine hnu _ ?_
    rw [hVv, Singularity.valuation_comap_lt_one_iff, Singularity.valuation_comap_lt_one_iff]
    have e : algebraMap G Ω (algebraMap V G ((x - algebraMap k RV c : RV) : V)) =
        (((x : V) : G) : Ω) - algebraMap k Ω c := by
      simp only [Subalgebra.coe_sub, map_sub, Subalgebra.coe_algebraMap]
      rfl
    rw [e]
    exact hc

end Residue

/-! ### The set `Ξ` and the element `d` -/

section Bookkeeping

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

/-- **The coefficients of one polynomial lie in the image of a finite set `Ξ ⊆ F ∩ R_V`.** If each coefficient of `p` is the image of an element of `F` that lies in `R_V`, then a finite set of such elements has all coefficients of `p` in its image. The coefficients above the degree are `0`. -/
theorem exists_finset_coeff {G : IntermediateField F Ω} {V : IntermediateField k G}
    {RV : Subalgebra k V} (p : Polynomial Ω)
    (hp : ∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = p.coeff n) :
    ∃ Ξ : Finset F, (∀ x ∈ Ξ, ∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      ∀ n, p.coeff n ∈ algebraMap F Ω '' (Ξ : Set F) := by
  classical
  choose x hxR hx using hp
  refine ⟨insert 0 ((Finset.range (p.natDegree + 1)).image x), fun z hz => ?_, fun n => ?_⟩
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨0, by rw [map_zero]; rfl⟩
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
      exact hxR n
  · by_cases hn : n ≤ p.natDegree
    · exact ⟨x n, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))), hx n⟩
    · refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
      rw [map_zero, coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]

/-- **The set `Ξ` of Construction 9.96.9, Step 5** (Volume 9 of the handbook). Let the elements of `u` come from `F`, and let the coefficients of three polynomials `p₁`, `p₂` and `p₃` come from elements of `F` that lie in `R_V`. Then there is a finite set `Ξ ⊆ F ∩ R_V` that contains the elements of `u` and whose image contains all coefficients of `p₁`, `p₂` and `p₃`. -/
theorem exists_xi {G : IntermediateField F Ω} {V : IntermediateField k G}
    {RV : Subalgebra k V} (u : Finset RV)
    (hu : ∀ y ∈ u, ∃ f : F, algebraMap F G f = ((y : V) : G)) (p₁ p₂ p₃ : Polynomial Ω)
    (h₁ : ∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = p₁.coeff n)
    (h₂ : ∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = p₂.coeff n)
    (h₃ : ∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = p₃.coeff n) :
    ∃ Ξ : Finset F, (∀ x ∈ Ξ, ∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      (∀ y ∈ u, ∃ x ∈ Ξ, algebraMap F G x = ((y : V) : G)) ∧
      (∀ n, p₁.coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
      (∀ n, p₂.coeff n ∈ algebraMap F Ω '' (Ξ : Set F)) ∧
      ∀ n, p₃.coeff n ∈ algebraMap F Ω '' (Ξ : Set F) := by
  classical
  choose! f hf using hu
  obtain ⟨Ξ₁, hΞ₁, hc₁⟩ := exists_finset_coeff p₁ h₁
  obtain ⟨Ξ₂, hΞ₂, hc₂⟩ := exists_finset_coeff p₂ h₂
  obtain ⟨Ξ₃, hΞ₃, hc₃⟩ := exists_finset_coeff p₃ h₃
  have himage : ∀ {Ξ Ξ' : Finset F}, Ξ ⊆ Ξ' → ∀ z ∈ algebraMap F Ω '' (Ξ : Set F),
      z ∈ algebraMap F Ω '' (Ξ' : Set F) := fun h z hz =>
    Set.image_mono (Finset.coe_subset.2 h) hz
  refine ⟨u.image f ∪ Ξ₁ ∪ Ξ₂ ∪ Ξ₃, fun x hx => ?_, fun y hy => ?_, fun n => ?_, fun n => ?_,
    fun n => ?_⟩
  · simp only [Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨y, (hf y hy).symm⟩
    · exact hΞ₁ x hx
    · exact hΞ₂ x hx
    · exact hΞ₃ x hx
  · exact ⟨f y, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem f hy))), hf y hy⟩
  · exact himage (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hx))) _ (hc₁ n)
  · exact himage (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)) _ (hc₂ n)
  · exact himage (fun x hx => Finset.mem_union_right _ hx) _ (hc₃ n)

/-- **An element of `K₀^×` of small value** (Volume 9, Lemma 9.100.3, part 2, of the handbook). Let the value group be archimedean, and let `x ∈ F` have `0 < w(x) < 1`. For each two nonzero values `δ` and `δ'` there is `n` with `w(x ^ n) < δ` and `w(x ^ n) < δ'`. The values are values of elements of `Ω`, because the valuation is onto its value group. -/
theorem exists_pow_valuation_lt
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {x : F} (hx : W.valuation (algebraMap F Ω x) < 1) {δ δ' : W.ValueGroup} (hδ : δ ≠ 0)
    (hδ' : δ' ≠ 0) :
    ∃ n : ℕ, W.valuation (algebraMap F Ω (x ^ n)) < δ ∧
      W.valuation (algebraMap F Ω (x ^ n)) < δ' := by
  obtain ⟨y, hy⟩ := W.valuation_surjective (min δ δ')
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    rcases min_choice δ δ' with h | h
    · exact hδ (by rw [← h, ← hy])
    · exact hδ' (by rw [← h, ← hy])
  obtain ⟨n, hn⟩ := harch _ y hx hy0
  rw [hy, ← map_pow, ← map_pow] at hn
  exact ⟨n, hn.trans_le (min_le_left _ _), hn.trans_le (min_le_right _ _)⟩

end Bookkeeping

/-! ### The choices -/

section Choices

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- **The level** (Volume 9 of the handbook: Construction 9.96.9, Steps 2 and 3, and Theorem 9.85.14, Step 2). A monic irreducible `Φ` over `F` with the roots `roots` in `Ω`, a root `b ∈ V` such that each element of `V` is a polynomial in `b` over `F`, and `t₁, π ≠ 0 ∈ F` and `ω ∈ G` with `t₁ = b + π ω`, `ω` transcendental over `V`, `G = V(ω)` and `w(ω) < 1`. The element `π` lies in `V` (as `πV`). Each `s ∈ Σ'` is `P_s(t₁)/Q_s(t₁)` with polynomials over `V` that satisfy the hypotheses of Lemma 9.85.12 for `b` and `π` (`T5DenseTower.IsApprox`). This is a named statement, not an axiom. -/
def IsQFLevel (W : ValuationSubring Ω) (S : Finset F) {G : IntermediateField F Ω}
    (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V) (t₁ π : F) (ω : G)
    (πV : V) (num den : F → V[X]) : Prop :=
  Φ.Monic ∧ Irreducible Φ ∧ Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β) ∧
    ((b : G) : Ω) ∈ roots ∧ π ≠ 0 ∧ algebraMap F G t₁ = (b : G) + algebraMap F G π * ω ∧
    Transcendental V ω ∧ (∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q) ∧
    (W.comap (algebraMap G Ω)).valuation ω < 1 ∧
    (∀ y : V, ∃ H : F[X], (y : G) = aeval (b : G) H) ∧ (πV : G) = algebraMap F G π ∧
    (∀ s ∈ S, algebraMap F G s =
      aeval (algebraMap F G t₁) (num s) / aeval (algebraMap F G t₁) (den s)) ∧
    (∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (num s) b πV) ∧
    ∀ s ∈ S, IsApprox (W.comap (algebraMap G Ω)) (den s) b πV

/-- **The state `R_V` of Lemma 9.100.5, parts 1 and 2** (Volume 9 of the handbook, with Construction 9.96.9, Step 6). `(R_V, u)` is a state of `V`, `(u, w)` is a regular system of parameters of `R_V` with `w ∉ u`, the elements of `u` come from `F`, and each element of `Σ_V` is a monomial of the state and `Σ_V` is totally ordered by divisibility in `R_V`. This is a named statement, not an axiom. -/
def IsQFState (W : ValuationSubring Ω) {G : IntermediateField F Ω} {V : IntermediateField k G}
    (RV : Subalgebra k V) [IsLocalRing RV] (u : Finset RV) (wV : RV) (sigV : Finset V) : Prop :=
  IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV u ∧
    IsRegularSystemOfParameters (insert wV u) ∧ wV ∉ u ∧
    (∀ y ∈ u, ∃ f : F, algebraMap F G f = ((y : V) : G)) ∧
    (∀ x ∈ sigV, IsMonomial RV u x) ∧ IsTotallyOrderedByDivisibility RV sigV

/-- **Lemma 9.100.5, Steps 1, 3 and 4, for one element `d`** (Volume 9 of the handbook, with Lemma 4.6.12 and Lemma 9.100.4 (d)). For the element `t₂ ∈ F`, the subfield `K₀` and the element `d`: `V₀ = c + ℓ (c₀ + w)` with `ℓ ≠ 0` and `c₀ ∈ k^×`, `t₂ = a + d Z₁` with `Z₁ ∈ R_V`, `a = P(V₀)/Q(V₀)` with `P`, `Q` and `c` over `K₀`, `w(t₂ - a) < w(d)`, `c` is a Taylor point of `Q` for `V₀`, and each element of `Σ₊` of value at most `1` lies in `R₀ = k[u]_{(u)}`. This is a named statement, not an axiom. -/
def QFStepThreeChoice (W : ValuationSubring Ω) {G : IntermediateField F Ω}
    {V : IntermediateField k G} (RV : Subalgebra k V) (u : Finset RV) (wV : RV) (t₂ : F)
    (K₀ : Subfield F) (d : F) : Prop :=
  ∃ (c₀ : k) (Pa Qa : F[X]) (c ℓ : F) (a V₀ : Ω) (Z₁ : RV),
    ℓ ≠ 0 ∧ c₀ ≠ 0 ∧
    algebraMap F Ω t₂ = a + algebraMap F Ω d * (((Z₁ : V) : G) : Ω) ∧
    V₀ = algebraMap F Ω c + algebraMap F Ω ℓ * (((algebraMap k RV c₀ + wV : RV) : V) : G) ∧
    a * (Qa.map (algebraMap F Ω)).eval V₀ = (Pa.map (algebraMap F Ω)).eval V₀ ∧
    c ∈ K₀ ∧ (∀ n, Pa.coeff n ∈ K₀) ∧ (∀ n, Qa.coeff n ∈ K₀) ∧
    W.valuation (algebraMap F Ω t₂ - a) < W.valuation (algebraMap F Ω d) ∧
    (∀ j, 1 ≤ j → W.valuation (algebraMap F Ω ((taylor c Qa).coeff j) *
      (V₀ - algebraMap F Ω c) ^ j) < W.valuation ((Qa.map (algebraMap F Ω)).eval V₀)) ∧
    ∀ x ∈ qfSigmaPlus Pa Qa c ℓ d, W.valuation (algebraMap F Ω x) ≤ 1 →
      ∃ r : RV, ((r : V) : G) = algebraMap F G x ∧ InChartRing k u r

/-- **Lemma 9.100.5, Steps 1 to 4** (Volume 9 of the handbook, with Lemma 9.100.3, part 2). An element `t₂ ∈ F` and a subfield `K₀` with a nonzero lower bound `δ` for the values `w(t₂ - α)`, `α ∈ K₀` (the distance of `t₂` from `K₀`), an element of `K₀` of value in `(0, 1)`, and a nonzero bound `δ'` (the bounds (D) of Lemma 9.100.3) such that `QFStepThreeChoice` holds for each `d ∈ K₀^×` of value below `δ` and `δ'`. This is a named statement, not an axiom. -/
def QFTaylorChoice (W : ValuationSubring Ω) {G : IntermediateField F Ω}
    {V : IntermediateField k G} (RV : Subalgebra k V) (u : Finset RV) (wV : RV) : Prop :=
  ∃ (t₂ : F) (K₀ : Subfield F) (δ δ' : W.ValueGroup), δ ≠ 0 ∧ δ' ≠ 0 ∧
    (∀ α ∈ K₀, δ ≤ W.valuation (algebraMap F Ω (t₂ - α))) ∧
    (∃ x ∈ K₀, x ≠ 0 ∧ W.valuation (algebraMap F Ω x) < 1) ∧
    ∀ d ∈ K₀, d ≠ 0 → W.valuation (algebraMap F Ω d) < δ →
      W.valuation (algebraMap F Ω d) < δ' → QFStepThreeChoice W RV u wV t₂ K₀ d

/-- **The coefficients of Construction 9.96.9, Step 5** (Volume 9 of the handbook). There is `ϖ ∈ F^×` such that the coefficients of `Ψ_π`, `χ_v` and `χ_{1/v}` are images of elements of `F` that lie in `R_V`. This is a named statement, not an axiom. -/
def QFCoeffChoice {G : IntermediateField F Ω}
    {V : IntermediateField k G} (RV : Subalgebra k V) (roots : Finset Ω) (π : F) : Prop :=
  ∃ ϖ : F, ϖ ≠ 0 ∧
    (∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = (psiPoly roots (algebraMap F Ω π)).coeff n) ∧
    (∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = (chiPoly roots (algebraMap F Ω ϖ)).coeff n) ∧
    ∀ n, ∃ x : F, (∃ r : RV, ((r : V) : G) = algebraMap F G x) ∧
      algebraMap F Ω x = (chiInvPoly roots (algebraMap F Ω ϖ)).coeff n

variable (k F) in
/-- **The choices of `QFChartCore`, one by one** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). For each finite set `Σ' ⊆ F^×` there are a field `G ∈ Ext(F)` and a level (`IsQFLevel`), and for this level a state `R_V` (`IsQFState`) with the Taylor data (`QFTaylorChoice`) and the coefficients (`QFCoeffChoice`). This is a named statement, not an axiom.

This statement is false as stated: it fails if `F` is algebraic over `k` (`Singularity.T5QFLevelState.not_qfChartChoices_of_isAlgebraic`), because it has no data of Setting (H). No theorem of the library uses it as a hypothesis outside this file. Use its Setting (H) form, `Singularity.T5RSplit.qfChartChoices_of_settingH` and `Singularity.T5RSplit.lemmaQFChoices_of_settingH`. -/
def QFChartChoices (W : ValuationSubring Ω) : Prop :=
  ∀ S : Finset F, (∀ s ∈ S, s ≠ 0) →
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (t₁ π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevel W S V Φ roots b t₁ π ω πV num den ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ QFTaylorChoice W RV u wV ∧
        QFCoeffChoice RV roots π

variable {W : ValuationSubring Ω}

/-- **The element `d` and the data of Steps 1 to 4** (Volume 9, Lemma 9.100.5, Step 3, of the handbook). If the value group is archimedean, `QFTaylorChoice` gives `t₂`, `K₀`, the bound `δ` and an element `d` with `w(d) < δ` and `QFStepThreeChoice`. The element `d` is a power of the element of `K₀` of value in `(0, 1)` (`exists_pow_valuation_lt`). -/
theorem exists_stepThree_of_qfTaylorChoice
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {G : IntermediateField F Ω} {V : IntermediateField k G} {RV : Subalgebra k V}
    {u : Finset RV} {wV : RV} (h : QFTaylorChoice W RV u wV) :
    ∃ (t₂ : F) (K₀ : Subfield F) (δ : W.ValueGroup) (d : F),
      (∀ α ∈ K₀, δ ≤ W.valuation (algebraMap F Ω (t₂ - α))) ∧
      W.valuation (algebraMap F Ω d) < δ ∧ QFStepThreeChoice W RV u wV t₂ K₀ d := by
  obtain ⟨t₂, K₀, δ, δ', hδ, hδ', hdist, ⟨x, hxK, hx0, hx⟩, hstep⟩ := h
  obtain ⟨n, hn, hn'⟩ := exists_pow_valuation_lt harch hx hδ hδ'
  exact ⟨t₂, K₀, δ, x ^ n, hdist, hn, hstep _ (pow_mem hxK n) (pow_ne_zero n hx0) hn hn'⟩

/-- **`QFChartCore` from the choices and `HenselizationIn`** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Let `Ω` be algebraically closed, let the value group be archimedean, let `HenselizationIn` hold and let the residue field of `F` be `k`. Then `QFChartChoices` gives `QFChartCore`.

* `D_V = Y_V = u` and `ξ_V = w`, from the regular system of parameters `(u, w)`.
* The residue field of `R_V` is `k` (`exists_residue_of_isState` with `exists_residue_of_mem_henselExt`).
* The set `Ξ` comes from `exists_xi`, and the element `d` from `exists_stepThree_of_qfTaylorChoice`. -/
theorem qfChartCore_of_henselizationIn [IsAlgClosed Ω] (hH : HenselizationIn F W)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoices k F W) : QFChartCore k F W := by
  intro S hS
  obtain ⟨G, hG, V, Φ, roots, b, t₁, π, ω, πV, num, den, hlev, RV, hloc, u, wV, hstate, htay,
    hcoef⟩ := h S hS
  obtain ⟨hmonic, hirr, hmap, hb, hπ, ht₁, htr, hgen, hωv, hbV, hπV, hnd, hnum, hden⟩ := hlev
  obtain ⟨hst, hrsop, hwu, hu, hmono, hord⟩ := hstate
  obtain ⟨ϖ, hϖ, hΨ, hχ, hχi⟩ := hcoef
  obtain ⟨Ξ, hΞ, huΞ, hΨΞ, hχΞ, hχiΞ⟩ := exists_xi u hu _ _ _ hΨ hχ hχi
  obtain ⟨t₂, K₀, δ, d, hdist, hdδ, c₀, Pa, Qa, c, ℓ, a, V₀, Z₁, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK,
    hQK, hta, hT, hR₀⟩ := exists_stepThree_of_qfTaylorChoice harch htay
  have hresV := exists_residue_of_isState hst fun y hy =>
    exists_residue_of_mem_henselExt hH hres hG (y : G).2 hy
  have hspan : Ideal.span (insert wV (u : Set RV)) = maximalIdeal RV := by
    rw [← Finset.coe_insert]
    exact hrsop.1
  exact ⟨G, hG, V, RV, hloc, u, wV, u, Ξ, Φ, roots, b, t₁, π, ϖ, ω, u, wV, c₀, Pa, Qa, t₂, c, ℓ,
    d, a, V₀, Z₁, K₀, δ, πV, num, den, hmonic, hirr, hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV,
    hst, hresV, hrsop, hwu, subset_refl _, hu, hΞ, hspan, huΞ, hℓ, hc₀, ht₂, hV₀, ha, hcK, hPK,
    hQK, hdist, hta, hdδ, hT, hR₀, hΨΞ, hχΞ, hχiΞ, hπV, hnd, hnum, hden, hmono, hord⟩

/-- **`QFChartCore` from the choices in rank one** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Let `Ω` be algebraically closed, let the value group be archimedean, and let the residue field of `F` be `k`. Then `QFChartChoices` gives `QFChartCore`. Here `HenselizationIn` is `henselizationIn_of_arch`. -/
theorem qfChartCore_of_qfChartChoices [IsAlgClosed Ω]
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoices k F W) : QFChartCore k F W :=
  qfChartCore_of_henselizationIn (henselizationIn_of_arch harch) harch hres h

/-- **`QFChartCore` for a valuation ring of dimension 1** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Let `Ω` be algebraically closed and algebraic over `F`, let the restriction of `W` to `F` be a valuation ring of dimension 1, and let the residue field of `F` be `k`. Then `QFChartChoices` gives `QFChartCore`. The value group of `Ω` is archimedean by `Singularity.exists_valuation_pow_lt_of_comap_eq`. -/
theorem qfChartCore_of_ringKrullDim [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    {V : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoices k F W) : QFChartCore k F W :=
  qfChartCore_of_qfChartChoices (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy)
    hres h

/-- **Lemma 9.100.5, Steps 1 to 7, with Construction 9.96.9 and Theorem 9.85.14, in rank one** (Volume 9 of the handbook). Under the hypotheses of `qfChartCore_of_ringKrullDim`, `QFChartChoices` gives `T5CPTwoPrime.LemmaQFChoices`. Since `QFChartChoices` is false if `F` is algebraic over `k`, the Setting (H) form `Singularity.T5RSplit.lemmaQFChoices_of_settingH` is the form to use. -/
theorem lemmaQFChoices_of_ringKrullDim [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    {V : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoices k F W) : T5CPTwoPrime.LemmaQFChoices k F W :=
  lemmaQFChoices_of_qfChartCore (qfChartCore_of_ringKrullDim hW hV hres h)

end Choices

end T5QFChartSplit

end Singularity
