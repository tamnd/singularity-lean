/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TinyRadius
import Singularity.Charts.Proof.CorankZeroTight
import Singularity.Charts.Proof.DatumPolynomialModel

/-!
# The marked corank `0` base `(I_0)`

The marked induction statement `(I_c)` (`Charts.MarkedFlatUpToCorank`) holds for `c = 0` over a perfect field of characteristic `p`, for flows that fix the ground field.

## Main results

* `Charts.Datum.IsFlatDatum.isDatum`: a datum of `C♭` whose translations are coordinate translations of regular local charts is a datum of Statement C.
* `Charts.markedFlatUpToCorank_zero`: the marked corank `0` base `(I_0)`.

## The proof

Let `D` be a marked datum of `C♭` with marking `M` and `cork(K(a)) = 0`. Its unmarked translations are put at one new variable of tiny radius (`Charts.Datum.exists_isMarkedFlatSolution_of_dropUnmarked`), so it is enough to solve the datum `D'` that keeps only the marked translations, all of them marked with their floors (`Charts.Datum.keepTranslations`, `Charts.Datum.Marking.keep`). The marked translations are coordinate translations of regular local charts, so `D'` is a datum of Statement C. Its translations are norm-nonincreasing at their floors, which are positive, so its configuration (`Charts.Datum.toConfiguration`) is a configuration. It has polynomial models (`Charts.Datum.hasPolynomialModels_toConfiguration`) and corank `0`, so it has a conclusion (`Charts.polynomialConclusionsUpToCorank_zero`). That conclusion is a full solution of `D'` (`Charts.Configuration.Conclusion.IsConclusion.toSolution`), hence a marked solution by visibility (`Charts.Datum.Solution.IsSolution.isMarkedFlatSolution`).
-/

universe u

namespace Singularity.Charts

open scoped Classical

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Datum

/-- A datum of `C♭` whose translations are coordinate translations of regular local charts is a datum of Statement C: (H5) is given, and the other hypotheses are those of `C♭`. -/
theorem IsFlatDatum.isDatum {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    {D : Datum k κ} (hD : D.IsFlatDatum G n) (hc : ∀ l, IsRegularLocalChart D.field (D.σ l))
    (ht : ∀ l, IsCoordinateTranslation D.field (D.σ l) (D.dir l) (D.α l)) : D.IsDatum G n where
  fg := hD.fg
  trdeg_le := hD.trdeg_le
  lm := hD.lm
  algebraicIndependent := hD.algebraicIndependent
  full := hD.full
  N_pos := hD.N_pos
  gauss := hD.gauss
  flow := hD.flow
  groupLaw := hD.groupLaw
  torus := hD.torus
  chart := hc
  translation := ht
  cap_pos := hD.cap_pos
  cap_lt_one := hD.cap_lt_one
  one_lt_γ := hD.one_lt_γ
  model := hD.model
  Ψ_mem := hD.Ψ_mem

end Datum

open Datum

/-- **The marked corank `0` base `(I_0)`.** Over a perfect field `k` of characteristic `p`, for flows that fix `k`, every marked datum of `C♭` of corank `0` whose marked translations are coordinate translations of regular local charts has a marked solution. The datum that keeps only the marked translations is a datum of Statement C, whose configuration has a conclusion in corank `0`; the unmarked translations are added back at tiny radius. -/
theorem markedFlatUpToCorank_zero {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] (n : ℕ) :
    MarkedFlatUpToCorank k n (groundFixingFlows k) 0 := by
  intro κ _ _ _ h₀ h₁ D M hD hc ht hcor
  choose _ d hd hd0 hdα using fun l => hD.flat.integralModel l
  have hΨ : ∀ ψ ∈ M.Λᶜ.image d, ψ ∈ D.field ∧ ψ ≠ 0 := by
    intro ψ hψ
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨a, ha, s, hs, -, he⟩ := hd l
    exact ⟨he ▸ div_mem (hD.flat.model.2.1 ha) (hD.flat.model.2.1 hs), hd0 l⟩
  have hD' := hD.keepTranslations hΨ
  have hDat := hD'.flat.isDatum (fun l => hc _ (M.Λ.orderEmbOfFin_mem rfl l))
    (fun l => ht _ (M.Λ.orderEmbOfFin_mem rfl l))
  have hk := isFFiniteField_of_perfectRing k p
  obtain ⟨S, hS⟩ := polynomialConclusionsUpToCorank_zero (k := k) (p := p) n κ h₀ h₁
    (Datum.toConfiguration hk _ hDat)
    (Datum.isConfiguration_toConfiguration hk hDat fun l =>
      ⟨_, hD'.floor_pos l (Finset.mem_univ _), hD'.floor_norm l (Finset.mem_univ _)⟩)
    (Datum.hasPolynomialModels_toConfiguration hk hDat) hcor
  exact exists_isMarkedFlatSolution_of_dropUnmarked h₀ h₁ (fun _ hg => hg.1)
    (fun _ _ hg hτ hτk => groundFixingFlows_trans hg hτ hτk) groundFixingFlows_refl hD d
    (fun l _ => hd l) (fun l _ => hd0 l) (fun l _ => hdα l) _
    (hS.toSolution.isMarkedFlatSolution hD')

end Singularity.Charts
