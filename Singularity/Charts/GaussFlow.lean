/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Stable

/-!
# Generic flows and stability

Lemma 21.1.7 of Volume 10 relates Gauss tuples, generic flows and stability. Part (a) is in `Singularity.Charts.GaussTower`. This file proves part (d), a criterion for stability on generators.

Lemma 21.1.7(d): let `C` be a chart whose ring `R` is the localization of a subring `D ⊆ R` at `D ∩ 𝔪_R`, and let `g` be an isometric automorphism of `Ω` that fixes every `a_i`, with `g(D) ⊆ H(C, a)` and `g⁻¹(D) ⊆ H(C, a)`. Then `g(H(C, a)) = H(C, a)` (`Charts.image_chartHensel_eq_of_le_localRing`).

## The proof

For `h ∈ D` with `|h| = 1`, the element `g(h)` of the Hensel closed ring `H = H(C, a)` has absolute value `1`, so `g(h)⁻¹ ∈ H`. Hence `g(R) ⊆ H`, and `g(R[a]) ⊆ H` since `g` fixes `a`. By Lemma 20.2.6, `g(H) = Hens(g(R[a])) ⊆ H`, and the same argument for `g⁻¹` gives the other inclusion.

## The choices

The book asks that `C` is a monomial chart and that `a` is a Gauss tuple of radius `1` over `L`. The proof uses neither, so they are not hypotheses here. That `R` is the localization of `D` is stated as `R ⊆ R_D`, the local ring of `D` at its centre (`Charts.localRing`), which is all the proof uses.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {C : Chart k κ} {D : Subalgebra k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- One inclusion of Lemma 21.1.7(d): if `R ⊆ R_D` and the isometric automorphism `g` fixes every `a_i` and maps `D` into `H(C, a)`, then `g(H(C, a)) ⊆ H(C, a)`. -/
theorem image_chartHensel_subset_of_le_localRing (hD : C.ring ≤ localRing D) (hg : IsIsometric g)
    (ha : ∀ i, g (a i) = a i) (hgD : ∀ x ∈ D, g x ∈ chartHensel C a) :
    g '' chartHensel C a ⊆ chartHensel C a := by
  have hH := isHenselClosed_hensClosure
    (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hcl : Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤
      (hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))).map
        (g.symm : HahnSeries ℝ κ →+* HahnSeries ℝ κ) := by
    refine Subring.closure_le.2 fun f hf => ?_
    rw [SetLike.mem_coe, Subring.mem_map_equiv, RingEquiv.symm_symm]
    rcases hf with hf | ⟨i, rfl⟩
    · exact map_mem_of_mem_localRing hg hH hgD (hD hf)
    · rw [ha i]
      exact le_hensClosure _ (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  have hle := hensClosure_le hcl (hH.map hg.symm)
  rintro _ ⟨x, hx, rfl⟩
  have := hle hx
  rwa [Subring.mem_map_equiv, RingEquiv.symm_symm] at this

/-- **Lemma 21.1.7(d)** (Volume 10). Let `C` be a chart whose ring `R` is contained in the local ring `R_D` of a subring `D` at its centre, and let `g` be an isometric automorphism of `Ω` that fixes every `a_i`, with `g(D) ⊆ H(C, a)` and `g⁻¹(D) ⊆ H(C, a)`. Then `g(H(C, a)) = H(C, a)`. -/
theorem image_chartHensel_eq_of_le_localRing (hD : C.ring ≤ localRing D) (hg : IsIsometric g)
    (ha : ∀ i, g (a i) = a i) (hgD : ∀ x ∈ D, g x ∈ chartHensel C a)
    (hgD' : ∀ x ∈ D, g.symm x ∈ chartHensel C a) :
    g '' chartHensel C a = chartHensel C a := by
  refine subset_antisymm (image_chartHensel_subset_of_le_localRing hD hg ha hgD) fun x hx => ?_
  refine ⟨g.symm x, image_chartHensel_subset_of_le_localRing hD hg.symm
    (fun i => (RingEquiv.symm_apply_eq g).2 (ha i).symm) hgD' ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩

end Charts

end Singularity
