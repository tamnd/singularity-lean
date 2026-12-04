/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3DenseGenerator
import Singularity.Valuation.T3HenselComplete
import Singularity.Valuation.T3PDegreeAtMostM

/-!
# The Krasner step for henselizations in `Ω`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It gives Lemma 3.45.11 of Volume 9 of the handbook (the Krasner step) and Lemma 3.52.1, parts 0, 2 and 4, in the form for henselizations inside an algebraically closed valued field `Ω`. The proof of Proposition 7.4.18 (Proposition 6.9.8 in Chapter 6) uses this form in Step 2, to put `l₀` in the henselization `H` of `F_n`, and in Step 6, to get `h(M') = h(M)`.

## Main results

* `Singularity.T3KrasnerStep.mem_range_of_isApprox`: the Krasner step over a henselian field. Let the valuation ring of `E` be a henselian local ring, and let `y ∈ Ω` be separable over `E` and approximated by `E`. Then `y ∈ E`.
* `Singularity.T3KrasnerStep.mem_of_isHenselianIn_of_isApprox`: the same for a henselian intermediate field `H`, with `y` separable over a smaller field `E ≤ H`.
* `Singularity.T3KrasnerStep.mem_henselization_of_isApprox`: Lemma 3.45.11. If `y` is separable over `F` and approximated by `F`, then `y` lies in the henselization `h(F)` of `F` in `Ω`.
* `Singularity.T3KrasnerStep.henselization_eq_self`: Lemma 3.52.1, part 0. A henselian field is its own henselization.
* `Singularity.T3KrasnerStep.henselization_eq_of_le_of_le`: Lemma 3.52.1, part 2. If `E₁ ≤ E₂ ≤ h(E₁)`, then `h(E₂) = h(E₁)`.
* `Singularity.T3KrasnerStep.le_henselization_of_isApprox` and `Singularity.T3KrasnerStep.henselization_eq_of_isApprox`: Lemma 3.52.1, part 4, with Lemma 3.45.11. Let `E₁ ≤ E₂`, and let each element of `E₂` be separable over `E₁` and approximated by `E₁`. Then `E₂ ≤ h(E₁)` and `h(E₂) = h(E₁)`.
* `Singularity.T3KrasnerStep.le_henselization_of_subset_closure` and `Singularity.T3KrasnerStep.henselization_eq_of_subset_closure`: the same results for `Valued Ω ℝ≥0`, with the closure in place of the approximation. The first one is the form of Step 2 of Proposition 7.4.18.

## The proof

Let `L` be the algebraic closure of `E` in `Ω`. The valuation ring of `E` is henselian, so each automorphism of `L` over `E` keeps the valuation (`T3DenseGenerator.valuation_algEquiv_apply`, Step C of Theorem 7.3.4). The element `y` is separable over `E`, and some `c ∈ E` is nearer to `y` than each conjugate of `y` that is not `y`. Krasner's lemma in the form `mem_range_of_valuation_invariant` then gives `y ∈ E`. For Lemma 3.45.11, apply this to the henselization `h(F)`, which is henselian and contains `F`. The parts of Lemma 3.52.1 follow from the universal property of the henselization in `Ω` (`Singularity.IsHenselizationIn`).

## The scope

* In the handbook, Lemma 3.45.11 gives an embedding of a dense finite separable extension `F` of `K` in `K^h` over `K`. Here all the fields are subfields of `Ω`, and the henselization `h(K)` is a subfield of `Ω`. So the embedding is the inclusion `F ≤ h(K)`. In the same way part 4 of Lemma 3.52.1 has the inclusion `E₂ ≤ h(E₁)` in place of the embedding `τ`.
* The approximation `IsApprox v E y` asks that for each real `γ > 0` some `e ∈ E` has `v (y - e) < γ`. For `Valued Ω ℝ≥0` with a valuation that is not trivial, this is `y ∈ closure E` (`isApprox_iff_mem_closure`).
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 3.45: Lemma 3.45.11 (the Krasner step).
* The handbook, Volume 9, Section 3.52: Lemma 3.52.1, parts 0, 2 and 4.
* The handbook, Volume 9, Section 7.4: Proposition 7.4.18, Steps 2 and 6.
* The handbook, Volume 9, Section 6.9: Proposition 6.9.8.
-/

open scoped NNReal

open IntermediateField

namespace Singularity

namespace T3KrasnerStep

open T3ActionClosure

section Krasner

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0)

/-- **The Krasner step over a henselian field.** Let `E` be a field in the algebraically closed field `Ω`, with a valuation ring that is a henselian local ring. Let `y ∈ Ω` be separable over `E` and approximated by the image of `E`. Then `y` lies in the image of `E`. -/
theorem mem_range_of_isApprox {E : Type*} [Field E] [Algebra E Ω]
    [HenselianLocalRing (v.valuationSubring.comap (algebraMap E Ω))] {y : Ω}
    (hsep : IsSeparable E y) (hy : IsApprox v (Set.range (algebraMap E Ω)) y) :
    y ∈ Set.range (algebraMap E Ω) := by
  set L := algebraicClosure E Ω
  have hyL : y ∈ L := mem_algebraicClosure_iff'.2 hsep.isIntegral
  have hx : IsSeparable E (⟨y, hyL⟩ : L) := by
    unfold IsSeparable
    rw [← minpoly.algHom_eq L.val L.val.injective ⟨y, hyL⟩]
    exact hsep
  have hdense : ∀ w : L, w ≠ 0 → ∃ c : E,
      v.comap (algebraMap L Ω) (⟨y, hyL⟩ - algebraMap E L c) < v.comap (algebraMap L Ω) w := by
    intro w hw
    have hw' : 0 < v (algebraMap L Ω w) :=
      pos_iff_ne_zero.2 ((v.ne_zero_iff).2 ((map_ne_zero (algebraMap L Ω)).2 hw))
    obtain ⟨e, ⟨c, rfl⟩, hev⟩ := hy _ hw'
    exact ⟨c, hev⟩
  obtain ⟨c, hc⟩ := mem_range_of_valuation_invariant (K := E) (v.comap (algebraMap L Ω))
    (fun σ z => T3DenseGenerator.valuation_algEquiv_apply v σ z) hx hdense
  exact ⟨c, congrArg Subtype.val hc⟩

variable {K : Type*} [Field K] [Algebra K Ω]

omit [IsAlgClosed Ω] in
/-- **Separability goes up.** Let `E ≤ F` be intermediate fields of `Ω | K`. If `y` is separable over `E`, then `y` is separable over `F`. -/
theorem isSeparable_of_le {E F : IntermediateField K Ω} (hEF : E ≤ F) {y : Ω}
    (hy : IsSeparable E y) : IsSeparable F y := by
  let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hy.tower_top F

omit [IsAlgClosed Ω] in
/-- **The approximation goes up.** If `s ⊆ t` and `s` approximates `y`, then `t` approximates `y`. -/
theorem isApprox_mono {s t : Set Ω} (hst : s ⊆ t) {y : Ω} (hy : IsApprox v s y) :
    IsApprox v t y := fun γ hγ => by
  obtain ⟨e, he, h⟩ := hy γ hγ
  exact ⟨e, hst he, h⟩

/-- **The Krasner step over a henselian intermediate field.** Let `E ≤ H` be intermediate fields of `Ω | K`, and let `H` be henselian. Let `y ∈ Ω` be separable over `E` and approximated by `H`. Then `y ∈ H`. This is the form of Step 2 of Proposition 7.4.18 (Proposition 6.9.8) of Volume 9 of the handbook: a separable limit of the henselian field `H` lies in `H`. -/
theorem mem_of_isHenselianIn_of_isApprox {E H : IntermediateField K Ω} (hH : IsHenselianIn v H)
    (hEH : E ≤ H) {y : Ω} (hsep : IsSeparable E y) (hy : IsApprox v (H : Set Ω) y) : y ∈ H := by
  have : HenselianLocalRing (v.valuationSubring.comap (algebraMap H Ω)) := hH
  have hy' : IsApprox v (Set.range (algebraMap H Ω)) y := fun γ hγ => by
    obtain ⟨e, he, h⟩ := hy γ hγ
    exact ⟨e, ⟨⟨e, he⟩, rfl⟩, h⟩
  obtain ⟨c, hc⟩ := mem_range_of_isApprox v (isSeparable_of_le hEH hsep) hy'
  rw [← hc]
  exact c.2

/-- **The Krasner step** (Volume 9, Lemma 3.45.11 of the handbook, in the form for henselizations in `Ω`). Let `F` be an intermediate field of `Ω | K`, and let `y ∈ Ω` be separable over `F` and approximated by `F`. Then `y` lies in the henselization `h(F)` of `F` in `Ω`. -/
theorem mem_henselization_of_isApprox {F : IntermediateField K Ω} {y : Ω} (hsep : IsSeparable F y)
    (hy : IsApprox v (F : Set Ω) y) : y ∈ henselization v F :=
  mem_of_isHenselianIn_of_isApprox v (isHenselizationIn_henselization v F).isHenselianIn
    (isHenselizationIn_henselization v F).le hsep
    (isApprox_mono v (isHenselizationIn_henselization v F).le hy)

/-- **A henselian field is its own henselization** (Volume 9, Lemma 3.52.1, part 0, of the handbook). -/
theorem henselization_eq_self {H : IntermediateField K Ω} (hH : IsHenselianIn v H) :
    henselization v H = H :=
  (henselization_eq_iff v H H).2 ⟨le_rfl, hH, fun _ _ h => h⟩

/-- **The henselization of a field between `E₁` and `h(E₁)`** (Volume 9, Lemma 3.52.1, part 2, of the handbook). If `E₁ ≤ E₂ ≤ h(E₁)`, then `h(E₂) = h(E₁)`. -/
theorem henselization_eq_of_le_of_le {E₁ E₂ : IntermediateField K Ω} (h₁ : E₁ ≤ E₂)
    (h₂ : E₂ ≤ henselization v E₁) : henselization v E₂ = henselization v E₁ :=
  le_antisymm
    ((isHenselizationIn_henselization v E₂).le_of_isHenselianIn _
      (isHenselizationIn_henselization v E₁).isHenselianIn h₂)
    ((isHenselizationIn_henselization v E₁).le_of_isHenselianIn _
      (isHenselizationIn_henselization v E₂).isHenselianIn
      (h₁.trans (isHenselizationIn_henselization v E₂).le))

/-- **A dense separable extension lies in the henselization** (Volume 9, Lemma 3.52.1, part 4, with Lemma 3.45.11, of the handbook). Let `E₁ ≤ E₂` be intermediate fields of `Ω | K`, and let each element of `E₂` be separable over `E₁` and approximated by `E₁`. Then `E₂ ≤ h(E₁)`. -/
theorem le_henselization_of_isApprox {E₁ E₂ : IntermediateField K Ω}
    (hsep : ∀ y ∈ E₂, IsSeparable E₁ y) (happrox : ∀ y ∈ E₂, IsApprox v (E₁ : Set Ω) y) :
    E₂ ≤ henselization v E₁ := fun y hy =>
  mem_henselization_of_isApprox v (hsep y hy) (happrox y hy)

/-- **The henselization of a dense separable extension** (Volume 9, Lemma 3.52.1, part 4, with Lemma 3.45.11, of the handbook). Let `E₁ ≤ E₂` be intermediate fields of `Ω | K`, and let each element of `E₂` be separable over `E₁` and approximated by `E₁`. Then `h(E₂) = h(E₁)`. This is the form of Step 6 of Proposition 7.4.18 (Proposition 6.9.8). -/
theorem henselization_eq_of_isApprox {E₁ E₂ : IntermediateField K Ω} (h₁ : E₁ ≤ E₂)
    (hsep : ∀ y ∈ E₂, IsSeparable E₁ y) (happrox : ∀ y ∈ E₂, IsApprox v (E₁ : Set Ω) y) :
    henselization v E₂ = henselization v E₁ :=
  henselization_eq_of_le_of_le v h₁ (le_henselization_of_isApprox v hsep happrox)

end Krasner

/-! ### The form with the closure -/

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The approximation is the closure.** For a valuation with values in `ℝ≥0` that is not trivial, a set `s` approximates `y` if and only if `y` lies in the closure of `s`. -/
theorem isApprox_iff_mem_closure {s : Set Ω} {y : Ω} :
    IsApprox (Valued.v : Valuation Ω ℝ≥0) s y ↔ y ∈ closure s :=
  T3PDegreeAtMostM.mem_closure_iff_valuation.symm

variable [IsAlgClosed Ω] {K : Type*} [Field K] [Algebra K Ω]

/-- **The Krasner step over a henselian field, with the closure.** Let `E ≤ H` be intermediate fields of `Ω | K`, and let `H` be henselian. If `y` is separable over `E` and `y` lies in the closure of `H`, then `y ∈ H`. -/
theorem mem_of_isHenselianIn_of_mem_closure {E H : IntermediateField K Ω}
    (hH : IsHenselianIn (Valued.v : Valuation Ω ℝ≥0) H) (hEH : E ≤ H) {y : Ω}
    (hsep : IsSeparable E y) (hy : y ∈ closure (H : Set Ω)) : y ∈ H :=
  mem_of_isHenselianIn_of_isApprox _ hH hEH hsep (isApprox_iff_mem_closure.2 hy)

/-- **The Krasner step, with the closure** (Volume 9, Lemma 3.45.11 of the handbook). If `y` is separable over `F` and lies in the closure of `F`, then `y ∈ h(F)`. -/
theorem mem_henselization_of_mem_closure {F : IntermediateField K Ω} {y : Ω}
    (hsep : IsSeparable F y) (hy : y ∈ closure (F : Set Ω)) :
    y ∈ henselization (Valued.v : Valuation Ω ℝ≥0) F :=
  mem_henselization_of_isApprox _ hsep (isApprox_iff_mem_closure.2 hy)

/-- **Step 2 of Proposition 7.4.18** (Volume 9 of the handbook, Proposition 6.9.8 in Chapter 6, with Lemma 3.45.11). Let `E ≤ F` and `L` be intermediate fields of `Ω | K`. Let each element of `L` be separable over `E`, and let `L` lie in the closure of `F`. Then `L` lies in the henselization `h(F)` of `F` in `Ω`. In the proof of Proposition 7.4.18, `E = K_n`, `F = F_n` and `L = l₀`. -/
theorem le_henselization_of_subset_closure {E F L : IntermediateField K Ω} (hEF : E ≤ F)
    (hsep : ∀ y ∈ L, IsSeparable E y) (hL : (L : Set Ω) ⊆ closure (F : Set Ω)) :
    L ≤ henselization (Valued.v : Valuation Ω ℝ≥0) F := fun y hy =>
  mem_henselization_of_mem_closure (isSeparable_of_le hEF (hsep y hy)) (hL hy)

/-- **The henselization of a dense separable extension, with the closure** (Volume 9, Lemma 3.52.1, part 4, with Lemma 3.45.11, of the handbook). Let `E₁ ≤ E₂` be intermediate fields of `Ω | K`. Let each element of `E₂` be separable over `E₁`, and let `E₂` lie in the closure of `E₁`. Then `E₂ ≤ h(E₁)` and `h(E₂) = h(E₁)`. This is the form of Step 6 of Proposition 7.4.18 (Proposition 6.9.8). -/
theorem henselization_eq_of_subset_closure {E₁ E₂ : IntermediateField K Ω} (h₁ : E₁ ≤ E₂)
    (hsep : ∀ y ∈ E₂, IsSeparable E₁ y) (hdense : (E₂ : Set Ω) ⊆ closure (E₁ : Set Ω)) :
    E₂ ≤ henselization (Valued.v : Valuation Ω ℝ≥0) E₁ ∧
      henselization (Valued.v : Valuation Ω ℝ≥0) E₂ =
        henselization (Valued.v : Valuation Ω ℝ≥0) E₁ :=
  ⟨le_henselization_of_isApprox _ hsep fun _ hy => isApprox_iff_mem_closure.2 (hdense hy),
    henselization_eq_of_isApprox _ h₁ hsep fun _ hy => isApprox_iff_mem_closure.2 (hdense hy)⟩

end Closure

end T3KrasnerStep

end Singularity
