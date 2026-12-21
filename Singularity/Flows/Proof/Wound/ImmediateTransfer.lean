/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Flows.Proof.Wound.MaximalImmediate

/-!
# Orthonormal `p`-bases on residues and on immediate extensions

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step ET
(the frame over an étale extension). It proves two of the four parts of the input
`Singularity.Wound.OrthonormalPBasisTransfer`: part 1, `Singularity.Wound.OrthonormalTransferResidue`,
and part 4, `Singularity.Wound.OrthonormalTransferImmediate`.

* Residues. If `zb s` is the residue of some `a` with `a = z s`, then `zb s` is the residue of
  `z s`. The residues of an orthonormal `p`-basis form a `p`-basis of the residue field
  (`Singularity.IsOrthonormalPBasis.isAbsolutePBasis_residue`).
* Immediate extensions. Let `f : C → M` be isometric, `M` spherically complete and immediate over
  `f(C)`. The map `f` is an isometric isomorphism of `C` onto the subfield `f(C)` of `M`, so `f ∘ z`
  is an orthonormal `p`-basis of `f(C)`. The whole field `M`, as its top subfield, is spherically
  complete and immediate over `f(C)`, so `f ∘ z` is an orthonormal `p`-basis of `M`
  (`Singularity.IsOrthonormalPBasis.of_isImmediateSubfield`).

With the input ET3 (`Singularity.Wound.exists_maximalImmediateExtension`), every orthonormal
`p`-basis of a valued field of characteristic `p` stays one in a spherically complete isometric
immediate extension.

## Main results

* `Singularity.IsOrthonormalPBasis.map_ringEquiv`: an isometric isomorphism keeps orthonormal
  `p`-bases.
* `Singularity.isSphericallyComplete_comap_top`: a spherically complete field is spherically
  complete as its top subfield.
* `Singularity.Wound.orthonormalTransferResidue`: the input
  `Singularity.Wound.OrthonormalTransferResidue`.
* `Singularity.Wound.orthonormalTransferImmediate`: the input
  `Singularity.Wound.OrthonormalTransferImmediate`.
* `Singularity.Wound.exists_immediateHull_isOrthonormalPBasis`: a spherically complete isometric
  immediate extension in which a given orthonormal `p`-basis stays orthonormal.
-/

open NNReal IsLocalRing

universe u

namespace Singularity

section Transport

variable {K K' : Type*} [Field K] [Field K'] {v : Valuation K ℝ≥0} {v' : Valuation K' ℝ≥0}
  {p : ℕ} [ExpChar K p] [ExpChar K' p] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- An isometric isomorphism `e` of valued fields carries an orthonormal `p`-basis `τ` to the
orthonormal `p`-basis `e ∘ τ`. -/
theorem IsOrthonormalPBasis.map_ringEquiv (e : K ≃+* K') (he : ∀ x, v' (e x) = v x)
    {τ : σ → K} (h : IsOrthonormalPBasis p v τ) :
    IsOrthonormalPBasis p v' fun i => e (τ i) := by
  refine ⟨⟨h.1.1.map e, fun a => ?_⟩, fun i => by rw [he]; exact h.2 i⟩
  have hs : ∀ α : σ → Fin p, a α ^ p * ∏ i, e (τ i) ^ (α i : ℕ) =
      e (e.symm (a α) ^ p * ∏ i, τ i ^ (α i : ℕ)) := fun α => by
    simp only [map_mul, map_pow, map_prod, RingEquiv.apply_symm_apply]
  simp only [hs, ← map_sum, he]
  exact h.1.2 _

end Transport

/-- A spherically complete valued field is spherically complete as its top subfield. -/
theorem isSphericallyComplete_comap_top {M : Type*} [Field M] {w : Valuation M ℝ≥0}
    (h : IsSphericallyComplete w) : IsSphericallyComplete (w.comap (⊤ : Subfield M).subtype) := by
  intro B hB
  obtain ⟨x, hx⟩ := h ((fun b : (⊤ : Subfield M) × ℝ≥0 => ((b.1 : M), b.2)) '' B) (by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
    exact hB b hb b' hb')
  exact ⟨⟨x, Subfield.mem_top x⟩, fun b hb => hx _ ⟨b, hb, rfl⟩⟩

namespace Wound

variable (p : ℕ) [Fact p.Prime]

/-- **Transfer, part 1: residues** (the input `Singularity.Wound.OrthonormalTransferResidue`).
The residues of an orthonormal `p`-basis form a `p`-basis of the residue field. -/
theorem orthonormalTransferResidue : OrthonormalTransferResidue.{u} p := by
  intro E _ _ v _ σ _ _ z hz zb hzb
  have h : zb = fun s => residue v.valuationSubring ⟨z s, (hz.2 s).le⟩ := by
    funext s
    obtain ⟨a, ha, hres⟩ := hzb s
    rw [← hres]
    exact congrArg _ (Subtype.ext ha)
  subst h
  exact hz.isAbsolutePBasis_residue

/-- **Transfer, part 4: immediate extensions** (the input
`Singularity.Wound.OrthonormalTransferImmediate`). An isometric map of `C` into a spherically
complete field `M` that is immediate over the image keeps orthonormal `p`-bases. -/
theorem orthonormalTransferImmediate : OrthonormalTransferImmediate.{u} p := by
  intro C M _ _ _ _ vC vM f σ _ _ z hf hz hsc himm
  have hu : IsOrthonormalPBasis p (vM.comap f.fieldRange.subtype)
      fun s => f.rangeRestrictFieldEquiv (z s) :=
    hz.map_ringEquiv f.rangeRestrictFieldEquiv fun x => by
      show vM (f.rangeRestrictFieldEquiv x : M) = vC x
      rw [RingHom.rangeRestrictFieldEquiv_apply_coe]
      exact hf x
  have himm' : IsImmediateSubfield vM f.fieldRange ⊤ := fun x _ hx => by
    obtain ⟨c, hc⟩ := himm x hx
    exact ⟨f c, ⟨c, rfl⟩, hc⟩
  have h := (IsOrthonormalPBasis.of_isImmediateSubfield le_top
    (isSphericallyComplete_comap_top hsc) himm' hu).map_ringEquiv Subfield.topEquiv
    fun _ => rfl
  convert h using 2 with s
  rfl

/-- **The immediate hull keeps an orthonormal `p`-basis.** A valued field `(C, v)` of
characteristic `p` with an orthonormal `p`-basis `z` has a spherically complete isometric
immediate extension `M` in which `z` is an orthonormal `p`-basis. -/
theorem exists_immediateHull_isOrthonormalPBasis {C : Type u} [Field C] [CharP C p]
    (v : Valuation C ℝ≥0) {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → C}
    (hz : IsOrthonormalPBasis p v z) :
    ∃ (M : Type u) (_ : Field M) (_ : CharP M p) (w : Valuation M ℝ≥0) (f : C →+* M),
      (∀ x, w (f x) = v x) ∧ IsSphericallyComplete w ∧
      (∀ x : M, x ≠ 0 → ∃ c, w (x - f c) < w x) ∧ IsOrthonormalPBasis p w fun s => f (z s) := by
  obtain ⟨M, _, w, f, hf, hsc, himm⟩ := exists_maximalImmediateExtension p C v
  have : CharP M p := charP_of_injective_ringHom f.injective p
  exact ⟨M, _, this, w, f, hf, hsc, himm,
    orthonormalTransferImmediate p C M v w f σ z hf hz hsc himm⟩

end Wound

end Singularity
