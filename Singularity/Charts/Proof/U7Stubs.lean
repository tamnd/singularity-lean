/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.Henselization
import Singularity.Charts.Proof.GaussExtend
import Singularity.Charts.Tower.CentredExtend
import Singularity.Charts.Tower.TowerData

/-!
# Risk stubs for the U7 core, blocks I5 and I7

Statements only, with `sorry` bodies, to check that they type-check against main. This file is on
a review branch and is not meant for main.

* I5 (R1): nearness of an extension `P₁'` on `K(a)`, and the Gauss property of `τ` over
  `P₁'(K(a))` in the form `IsLarge.exists_isIsometric_of_isGaussTuple` consumes.
* I7 (R2): the values of `extendToHensel π` on `H(C, a)` lie in the henselization of any field
  containing the values of `π`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### I5 (R1) -/

/-- **Nearness on `K(a)`.** Let `a` be a Gauss tuple of radius `1` over `K` and `φ` a
`k`-embedding of `K(a)` fixing `a` with `|φ f - f| ≤ θ |f|` on `K`, `θ < 1`; then
`|φ x - x| ≤ θ |x|` on `K(a)`. -/
theorem absVal_sub_le_of_near_adjoinTuple {K : IntermediateField k Ω} {ι : Type*}
    {a : ι → Ω} (ha : IsGaussTuple K a fun _ => 1) (φ : adjoinTuple K a →ₐ[k] Ω)
    {θ : ℝ≥0} (hθ : θ < 1)
    (hK : ∀ f : K, absVal (φ (IntermediateField.inclusion (le_adjoinTuple K a) f) - (f : Ω)) ≤
      θ * absVal (f : Ω))
    (ha' : ∀ i, φ ⟨a i, mem_adjoinTuple K a i⟩ = a i) (x : adjoinTuple K a) :
    absVal (φ x - (x : Ω)) ≤ θ * absVal (x : Ω) := by
  sorry

/-- **Gauss tuples over a near image, evaluated.** If `τ` is a Gauss tuple of radii `c` over `F`
and `φ` is a `k`-embedding of `F` with `|φ x - x| ≤ θ |x|`, `θ < 1`, then
`|P^φ(τ)| = ‖P‖_c` for every polynomial `P` over `F`. -/
theorem absVal_eval₂_eq_gaussNorm_of_near {F : IntermediateField k Ω} {ι : Type*}
    {τ : ι → Ω} {c : ι → ℝ≥0} (hτ : IsGaussTuple F τ c) (φ : F →ₐ[k] Ω) {θ : ℝ≥0}
    (hθ : θ < 1) (hn : ∀ x : F, absVal (φ x - (x : Ω)) ≤ θ * absVal (x : Ω))
    (P : MvPolynomial ι F) :
    absVal (MvPolynomial.eval₂ (φ : F →+* Ω) τ P) = gaussNorm P c := by
  sorry

/-! ### I7 (R2) -/

/-- **Values of a local contraction of a Hensel closure.** A local contraction `σ` of `Hens(D)`
that maps `D` into a Hensel closed ring `S` maps all of `Hens(D)` into `S`. -/
theorem IsLocalContraction.apply_mem_of_isHenselClosed {D : Subring Ω}
    {σ : hensClosure D →+* Ω} (hσ : IsLocalContraction σ) {S : Subring Ω}
    (hS : IsHenselClosed S) (hD : ∀ x (hx : x ∈ D), σ ⟨x, le_hensClosure D hx⟩ ∈ S)
    (x : hensClosure D) : σ x ∈ S := by
  sorry

namespace Tower

/-- **Values of `extendToHensel` at a centred point.** If `π` is centred and its values lie in
`F`, then the values of `extendToHensel π` on `H(C, a)` lie in the henselization of `F`. -/
theorem IsCentredPt.extendToHensel_mem_henselizationField {L : IntermediateField k Ω}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (ha1 : ∀ i, absVal (a i) ≤ 1) {ι : Type*}
    {x : ι → (Monomialization.productChart C a).ring} {π : ChartPt C a} (hπ : IsCentredPt x π)
    {F : IntermediateField k Ω} (hF : ∀ f : (Monomialization.productChart C a).ring, π f ∈ F)
    (f : chartHenselSubring C a) :
    extendToHensel π f ∈ henselizationField F := by
  sorry

end Tower

end Singularity.Charts
