/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeGaussCover
import Singularity.Frames.GaussExtTorusFixed

/-!
# Homogeneous centres of graded valuations

This file is part of item PC.9 of Statement P on issue #1432, for Step 4 of the proof of Theorem 7.12 (the cell decomposition) of Volume 10. Step 4 chooses the coordinates of a cell homogeneous, which needs the maximal ideal of the ring of the cell to be spanned by homogeneous elements (`CubeFrame.IsHomogeneousRing`). The ring of a cell is the local ring at the centre of a Gauss point fixed by the torus. This file proves the algebra behind that fact.

Let `K` be a field with additive subgroups `K_μ`, `B` a subring of `K` that is the sum of its intersections with the `K_μ`, and `R` a local subring of `K` that contains `B` and in which every element is `b / s` with `b, s ∈ B` and `s` a unit of `R`. Let `v` be a valuation of `K` that is at most `1` on `R` and less than `1` on its maximal ideal, and that is graded on `B`: every homogeneous component of an element `b` of `B` has valuation at most that of `b`. Then the maximal ideal of `R` is spanned by its homogeneous elements (`LocalSubring.maximalIdeal_le_span_homogeneous`). Indeed a unit of `R` has valuation `1`, so an element `b` of `B` in the maximal ideal has valuation less than `1`, and so do its components, which therefore lie in the maximal ideal too.

The valuation of a valuative point of the link fixed by the torus is graded (`LinkFrame.functionFieldValuation_sum_of_torusLink_eq`, from Lemma 8.4.4(4)), and the Gauss extensions of a point fixed by the torus are fixed by the torus of the cube frame (`LinkFrame.CubeFrame.torusLink_gaussExtOf`).

## Main results

* `Singularity.LocalSubring.maximalIdeal_le_span_homogeneous`: the maximal ideal at the centre of a graded valuation is spanned by homogeneous elements.
* `Singularity.LinkFrame.functionFieldValuation_sum_of_torusLink_eq`: at a valuative point fixed by the torus, the valuation of a sum of elements of distinct weights is the largest valuation of its terms.
* `Singularity.LinkFrame.CubeFrame.torusLink_gaussExtOf`: the Gauss extension of a point fixed by the torus is fixed by the torus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry
open scoped NNReal

universe u

namespace Singularity

/-- **The maximal ideal at the centre of a graded valuation is spanned by homogeneous elements.** Let `B ⊆ R` be a subring of `K` graded by the `K_μ`, with every element of the local subring `R` of the form `b / s` for `b, s ∈ B` and `s` a unit of `R`. Let `v` be a valuation of `K` with `v ≤ 1` on `R`, `v < 1` on the non-units of `R`, and `v(g_μ) ≤ v(b)` for every decomposition `b = Σ_μ g_μ` of an element of `B` into elements `g_μ ∈ B ∩ K_μ`. Then the maximal ideal of `R` is spanned by the elements of the maximal ideal that lie in some `K_μ`. -/
theorem LocalSubring.maximalIdeal_le_span_homogeneous {K Λ : Type*} [Field K]
    {W : Λ → AddSubgroup K} {B : Subring K} (hB : IsGradedBy W B.toAddSubgroup)
    {R : LocalSubring K} (hBR : B ≤ R.toSubring)
    (hloc : ∀ r ∈ R.toSubring, ∃ b ∈ B, ∃ s : R.toSubring, IsUnit s ∧ (s : K) ∈ B ∧ r * s = b)
    (v : Valuation K ℝ≥0) (hle : ∀ r ∈ R.toSubring, v r ≤ 1)
    (hlt : ∀ r (hr : r ∈ R.toSubring), ¬ IsUnit (⟨r, hr⟩ : R.toSubring) → v r < 1)
    (hgr : ∀ b ∈ B, ∀ (s : Finset Λ) (g : Λ → K), (∀ μ ∈ s, g μ ∈ B ∧ g μ ∈ W μ) →
      b = ∑ μ ∈ s, g μ → ∀ μ ∈ s, v (g μ) ≤ v b) :
    IsLocalRing.maximalIdeal R.toSubring ≤ Ideal.span {q : R.toSubring |
      q ∈ IsLocalRing.maximalIdeal R.toSubring ∧ ∃ μ, (q : K) ∈ W μ} := by
  classical
  -- A unit of `R` has valuation at least `1`.
  have hunit : ∀ x (hx : x ∈ R.toSubring), IsUnit (⟨x, hx⟩ : R.toSubring) → 1 ≤ v x := by
    intro x hx hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 : x * (y : K) = 1 := congrArg Subtype.val hy
    calc (1 : ℝ≥0) = v x * v y := by rw [← map_mul, h1, map_one]
      _ ≤ v x := mul_le_of_le_one_right (by positivity) (hle _ y.2)
  intro q hq
  obtain ⟨b, hb, s, hs, -, hqs⟩ := hloc q q.2
  have hbR : b ∈ R.toSubring := hBR hb
  have hbq : (⟨b, hbR⟩ : R.toSubring) = q * s := Subtype.ext hqs.symm
  have hvb : v b < 1 := hlt b hbR fun h => (IsLocalRing.mem_maximalIdeal q).1 hq
    (isUnit_of_mul_isUnit_left (hbq ▸ h))
  -- It suffices to treat `b = q s`, since `s` is a unit.
  suffices hspan : (⟨b, hbR⟩ : R.toSubring) ∈ Ideal.span {q : R.toSubring |
      q ∈ IsLocalRing.maximalIdeal R.toSubring ∧ ∃ μ, (q : K) ∈ W μ} by
    have : q = ⟨b, hbR⟩ * ↑hs.unit⁻¹ := by rw [hbq, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ hspan
  -- Decompose `b` into homogeneous components in `B`.
  have hb' : b ∈ ⨆ μ, B.toAddSubgroup ⊓ W μ := by rw [← hB]; exact hb
  obtain ⟨g, hg, hgb⟩ : ∃ g : Λ →₀ K, (∀ μ, g μ ∈ B.toAddSubgroup ⊓ W μ) ∧
      b = g.sum fun _ a => a := by
    refine AddSubgroup.iSup_induction (C := fun x => ∃ g : Λ →₀ K,
      (∀ μ, g μ ∈ B.toAddSubgroup ⊓ W μ) ∧ x = g.sum fun _ a => a) _ hb'
      (fun μ x hx => ⟨Finsupp.single μ x, fun ν => ?_, by simp⟩) ⟨0, fun _ => by simp, by simp⟩ ?_
    · rw [Finsupp.single_apply]
      split_ifs with h
      · exact h ▸ hx
      · exact zero_mem _
    · rintro x y ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
      exact ⟨g₁ + g₂, fun μ => by rw [Finsupp.add_apply]; exact add_mem (hg₁ μ) (hg₂ μ),
        (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  have hgR : ∀ μ, g μ ∈ R.toSubring := fun μ => hBR (AddSubgroup.mem_inf.1 (hg μ)).1
  have hsum : (⟨b, hbR⟩ : R.toSubring) = ∑ μ ∈ g.support, (⟨g μ, hgR μ⟩ : R.toSubring) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hgb)
  rw [hsum]
  refine Ideal.sum_mem _ fun μ hμ => Ideal.subset_span ⟨(IsLocalRing.mem_maximalIdeal _).2
    fun hu => ?_, μ, (AddSubgroup.mem_inf.1 (hg μ)).2⟩
  have h := hgr b hb g.support g (fun ν _ => AddSubgroup.mem_inf.1 (hg ν)) hgb μ hμ
  exact absurd (hunit _ _ hu) (not_le.2 (h.trans_lt hvb))

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **The valuation at a point fixed by the torus is graded** (Lemma 8.4.4(4)). Let `w` be a valuative point of the link fixed by the torus, and `g_i ∈ K_{ℓ_i}` for distinct weights `ℓ_i`. Then the valuation of `w` at `Σ_i g_i` is the largest of the valuations of the `g_i`. -/
theorem functionFieldValuation_sum_of_torusLink_eq {w : A.Link} (hfix : torusLink w = w)
    (hw : w.IsValuative) {ι : Type*} {s : Finset ι} {ℓ : ι → Fin A.rank → ℤ}
    (hℓ : Set.InjOn ℓ s) {g : ι → A.X.functionField} (hg : ∀ i ∈ s, g i ∈ A.weight (ℓ i)) :
    w.functionFieldValuation hw (∑ i ∈ s, g i) =
      s.sup fun i => w.functionFieldValuation hw (g i) := by
  have key : ∀ (u : A.Link) (hu : u.IsValuative), u = w →
      u.functionFieldValuation hu (∑ i ∈ s, g i) = w.functionFieldValuation hw (∑ i ∈ s, g i) := by
    rintro u hu rfl
    rfl
  rw [← key _ (isValuative_torusLink hw) hfix]
  exact torusValuation_sum hw hℓ hg

namespace CubeFrame

variable {S : Finset Patching.Var}

/-- **The Gauss extension of a point fixed by the torus is fixed by the torus.** If `w` is fixed by the torus `T` of `A`, then `ζ_ρ = γ(w, ρ)` is fixed by the torus `T × 𝔾_m^S` of the cube frame. -/
theorem torusLink_gaussExtOf (C : A.CubeFrame S) {w : A.Link} (hw : torusLink w = w)
    (ρ : Patching.Var → ℝ) (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) :
    torusLink (C.gaussExtOf w ρ hρ) = C.gaussExtOf w ρ hρ :=
  C.torusLink_gaussExt hw _ _

end CubeFrame

end LinkFrame

end Singularity
