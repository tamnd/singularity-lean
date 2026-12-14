/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SolutionRefine
import Singularity.Charts.Proof.TightFlat

/-!
# A toric refinement of the chart of a tight-flat solution

Statement P (issue #1432), items PC.7f and PC.7g, step FG-1. The monomial blow up of Lemma M for a tight-flat solution of `C♭` (`Charts.Datum.Solution.IsTightFlatSolution`). Let `S` be a tight-flat solution with chart `C`, and `Φ` a finite set of monomials of `C`. A toric refinement `C'` of `C` makes every `φ ∈ Φ` an adapted monomial, and `S` with `C` replaced by `C'` is still a tight-flat solution, for the same marking.

* The clauses of `C♭` pass by `Charts.Datum.Solution.IsFlatSolution.exists_toricRefine`.
* The radii do not change, since only the chart changes: `c_{ℓ(l)} = ρ_l` still holds.
* Visibility passes as in `Charts.Datum.Solution.IsSolution.exists_toricRefine`: the first case because `R ⊆ R'`, and the second by the ultrametric inequality (`Charts.IsToricRefinement.exists_absVal_eq_one`), with the bound `|·| ≤ 1` from clause (3b) on the new chart.

## Main results

* `Charts.Datum.Solution.IsTightFlatSolution.exists_toricRefine`: the refinement for a tight-flat solution.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

variable {D : Datum k κ}

/-- **The monomial blow up of Lemma M for a tight-flat solution** (step FG-1 of items PC.7f and PC.7g of Statement P). Let `S` be a tight-flat solution of `C♭` for a marking `M` and a class `G` of isometric automorphisms, for a datum whose translations `α_l` have constant coefficient the identity, and let `Φ` be a finite set of monomials of the chart `C` of `S`. There is a toric refinement `C' = toricChart C b` of `C` such that `S` with chart `C'` is a tight-flat solution for `M`, with the same radii, `R ⊆ R'`, `z_i = ∏_j z'_j^(M_ij)` with all `M_ij ≥ 1`, and every `φ ∈ Φ` is an adapted monomial of `C'`. -/
theorem Solution.IsTightFlatSolution.exists_toricRefine
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hGiso : ∀ g, G g → IsIsometric g)
    (hα0 : ∀ l (f : D.field), PowerSeries.constantCoeff (D.α l f) = f)
    {M : D.Marking} {S : D.Solution} (hS : S.IsTightFlatSolution G M)
    (Φ : Finset (HahnSeries ℝ κ)) (hΦ : ∀ φ ∈ Φ, IsMonomial S.C φ) :
    ∃ b : Module.Basis (Fin S.C.r) ℤ (Fin S.C.r → ℤ),
      ({ S with C := toricChart S.C b } : D.Solution).IsTightFlatSolution G M ∧
      S.C.ring ≤ (toricChart S.C b).ring ∧
      (∀ i, S.C.z i = ∏ j, zMonomial S.C (b j) ^ b.repr (Pi.single i 1) j) ∧
      (∀ i j, 1 ≤ b.repr (Pi.single i 1) j) ∧
      ∀ φ ∈ Φ, IsAdapted (toricChart S.C b) φ := by
  obtain ⟨b, h₁, hle, hx, hα, hΦ'⟩ := hS.flat.exists_toricRefine hGiso hα0 Φ hΦ
  have hTR := isToricRefinement_toricChart b h₁.chart hx hα
  refine ⟨b, ?_, hle, hx, hα, hΦ'⟩
  exact
    { flat := h₁
      radius_eq := hS.radius_eq
      visible := fun l hl hc => by
        obtain ⟨e, he1, ⟨f, hf, hf1⟩ | ⟨i, hi⟩⟩ := hS.visible l hl hc
        · exact ⟨e, he1, Or.inl ⟨f, hle hf, hf1⟩⟩
        · obtain ⟨e', he'1, -, j, hj⟩ := hTR.exists_absVal_eq_one (S.α' l)
            (Solution.constantCoeff_α' hα0 hS.flat.extension hS.flat.extension_fix l)
            ⟨S.u (S.ℓ l), mem_adjoinTuple _ _ _⟩ hS.flat.chart.z_ne_zero
            (fun j e => h₁.chart.model.absVal_le_one (h₁.integral_z l j e)) he1 hi
          exact ⟨e', he'1, Or.inr ⟨j, hj⟩⟩ }

end Datum

end Singularity.Charts
