/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Flows.Proof.Wound.Cramer
import Singularity.Flows.Proof.Wound.OrbitLift

/-!
# Finite orbits over a field with a finite `p`-basis

This file completes item D3-a of the split of item F33 of the plan for the proof of Statement F
(issue #1434). Let `κ ⊆ k₁ ⊆ L` be fields with `κ` algebraically closed and `k₁` of
characteristic `p` with a finite absolute `p`-basis. Let `x` be a point of `L^m`, linearly
independent over `k₁`, whose relations over `k₁` of degree at most `D` are wound, and `e` a
point of `L^N`, linearly independent over `κ`, that generates the `x_a` over `k₁` and whose
coordinates satisfy equations over the polynomials in `x` with a leading coefficient nonzero at
`x`. Then `Singularity.Wound.finite_orbit_of_isWound_pBasis`: every set of `k₁`-algebra maps of
`L` acting on `x` by lower unitriangular matrices over `k₁` and on `e` by matrices over `κ` has
finite orbits on the `e_i`.

## The proof

If an orbit is infinite, one entry `B_{i l₀}` of the matrices on `e` takes infinitely many
values. By the Cramer step the matrix on `x` is a rational function of the matrix on `e`, and
one denominator serves infinitely many values. The generic transporter gives a generic point `z`
of these matrices with `z_{i l₀} = t^{-1}` and a lower unitriangular matrix `A(y)` with entries
of absolute value at most `1`. The relations of `(x, e)` hold at `(A(y) x, z e)`. The residue
`Ā` of `A(y)` preserves the relations of `x`, so the leading coefficient of the equation of
`e_i` stays a unit at `A(y) x`, and the coordinate `∑_l z_{il} e_l` has absolute value at most
`1`. Its coefficient of `t^{-1}` vanishes, so the coefficient of `t^{-1}` in `z_{i l₀}`, which is
`1`, vanishes as well.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

namespace Wound

section PBasis

variable {p : ℕ} [Fact p.Prime] {κ k₁ L : Type*} [Field κ] [IsAlgClosed κ] [Field k₁]
  [CharP k₁ p] [Field L] [Algebra κ k₁] [Algebra k₁ L] [Algebra κ L] [IsScalarTower κ k₁ L]
  {j m N D : ℕ}

/-- **Finite orbits over a field with a finite `p`-basis** (item D3-a). Let `u` be a finite
absolute `p`-basis of `k₁ ⊇ κ`, `x` a point of `L^m` linearly independent over `k₁` whose
relations of degree at most `D` are wound, and `e` a point of `L^N` linearly independent over
`κ`, with every `x_a` in `k₁(e)` and every `e_i` a root of a polynomial over `k₁[x]` whose
leading coefficient does not vanish at `x`. If every `g ∈ G` acts on `x` by a lower
unitriangular matrix over `k₁` and on `e` by a matrix over `κ`, then each orbit `G e_i` is
finite. -/
theorem finite_orbit_of_isWound_pBasis {u : Fin j → k₁} (hu : IsAbsolutePBasis p u)
    {x : Fin m → L} (hW : IsWound (relationsLE (κ := k₁) x D)) (hx : LinearIndependent k₁ x)
    {e : Fin N → L} (he : LinearIndependent κ e)
    (hxe : ∀ a, x a ∈ IntermediateField.adjoin k₁ (Set.range e))
    (hint : ∀ i, ∃ F : Polynomial (MvPolynomial (Fin m) k₁), aeval x F.leadingCoeff ≠ 0 ∧
      F.eval₂ (aeval x).toRingHom (e i) = 0)
    {G : Set (L →ₐ[k₁] L)}
    (hG : ∀ g ∈ G, ∃ (A : Matrix (Fin m) (Fin m) k₁) (B : Matrix (Fin N) (Fin N) κ),
      IsLowerUnitriangular A ∧ (∀ a, g (x a) = ∑ l, A a l • x l) ∧
        ∀ i, g (e i) = ∑ l, B i l • e l)
    (i : Fin N) : ((fun g => g (e i)) '' G).Finite := by
  classical
  choose! A B hA hAx hBe using hG
  by_contra hinf
  -- Some entry of the row `i` of `B` takes infinitely many values.
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ((fun g => B g i l₀) '' G).Infinite := by
    by_contra h
    simp only [not_exists, Set.not_infinite] at h
    refine hinf (((Set.Finite.pi' h).image fun r : Fin N → κ => ∑ l, r l • e l).subset ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨fun l => B g i l, fun l => ⟨g, hg, rfl⟩, (hBe g hg i).symm⟩
  -- The Cramer step, and one denominator for infinitely many values.
  obtain ⟨ι, _, μ, aR, hc⟩ := exists_cramer (κ := κ) hx hxe
    (G := (fun g => (g, A g, B g)) '' G) (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨hAx g hg, hBe g hg⟩)
  obtain ⟨_, g₀, hg₀, -⟩ := hl₀.nonempty
  have : Nonempty ι := ⟨(hc (g₀, A g₀, B g₀) ⟨g₀, hg₀, rfl⟩).choose⟩
  choose! c hcμ hca using fun g (hg : g ∈ G) => hc (g, A g, B g) ⟨g, hg, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ((fun g => B g i l₀) '' {g | g ∈ G ∧ c g = c₀}).Infinite := by
    by_contra h
    simp only [not_exists, Set.not_infinite] at h
    refine hl₀ ((Set.finite_iUnion h).subset ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact Set.mem_iUnion.2 ⟨c g, g, ⟨hg, rfl⟩, rfl⟩
  set G₀ := {g | g ∈ G ∧ c g = c₀} with hG₀
  set S : Set (Fin N × Fin N → κ) := (fun g q => B g q.1 q.2) '' G₀ with hS_def
  have hS : ((fun s => s (i, l₀)) '' S).Infinite := by
    rw [hS_def, Set.image_image]
    exact hc₀
  have hratMat : ∀ g ∈ G₀,
      ratMat (μ c₀) (aR c₀) (fun q => algebraMap κ k₁ (B g q.1 q.2)) = A g := by
    rintro g ⟨hg, hcg⟩
    ext b l
    have h1 := hcμ g hg
    have h2 := hca g hg b l
    rw [hcg] at h1 h2
    show aeval _ (aR c₀ b l) / aeval _ (μ c₀) = A g b l
    exact (div_eq_iff h1).2 (by rw [mul_comm]; exact h2.symm)
  -- The point `g x` is `A_g x`.
  have hsub : ∀ g ∈ G, ∀ F : MvPolynomial (Fin m) k₁,
      aeval x (linearSubst (A g) F) = g (aeval x F) := by
    intro g hg F
    rw [aeval_linearSubst, comp_aeval_apply]
    refine congrArg (fun f => aeval f F) (funext fun a => ?_)
    rw [hAx g hg a]
    simp only [Algebra.smul_def]
  have hstabA : ∀ g ∈ G, ∀ D', Stabilizes (RingHom.id k₁) (relationsLE (κ := k₁) x D') (A g) := by
    intro g hg D'
    refine stabilizes_iff.2 fun F hF => ?_
    rw [map_id]
    refine Submodule.subset_span ⟨linearSubst (A g) F,
      ⟨(totalDegree_linearSubst_le _ _).trans hF.1, ?_⟩, map_id _⟩
    rw [hsub g hg, hF.2, map_zero]
  -- The generic transporter.
  obtain ⟨S', hS'S, z, hzt, hz, hμz, hAzU, hAzle⟩ := exists_generic_transporter hu
    ⟨D, fun F hF => hF.1⟩ hW hS (μ := μ c₀) (a := aR c₀)
    (fun s hs => by
      obtain ⟨g, ⟨hg, hcg⟩, rfl⟩ := hs
      rw [← hcg]
      exact hcμ g hg)
    (fun s hs => by
      obtain ⟨g, hg0, rfl⟩ := hs
      rw [hratMat g hg0]
      exact ⟨hA g hg0.1, hstabA g hg0.1 D⟩)
  set Az := ratMat (μ c₀) (aR c₀) fun q => hahnMap (algebraMap κ k₁) (z q) with hAz_def
  set xt : Fin m → HahnSeries ℝ L :=
    fun b => ∑ l, hahnMap (algebraMap k₁ L) (Az b l) * HahnSeries.C (x l) with hxt
  set et : Fin N → HahnSeries ℝ L :=
    fun i' => ∑ l, hahnMap (algebraMap κ L) (z (i', l)) * HahnSeries.C (e l) with het
  -- The relations of `(x, e)` hold at `(xt, et)`.
  have hrel : ∀ Φ : MvPolynomial (Fin m ⊕ Fin N) k₁, aeval (Sum.elim x e) Φ = 0 →
      aeval (Sum.elim xt et) Φ = 0 := by
    intro Φ hΦ
    refine aeval_lift_eq_zero hz (fun s hs => ?_) hμz Φ fun s hs => ?_
    · obtain ⟨g, ⟨hg, hcg⟩, rfl⟩ := hS'S hs
      rw [← hcg]
      exact hcμ g hg
    · obtain ⟨g, hg0, rfl⟩ := hS'S hs
      have h : aeval (Sum.elim (fun b => ∑ l, algebraMap k₁ L (A g b l) * x l)
          (fun i' => ∑ l, algebraMap κ L (B g i' l) * e l)) Φ = 0 := by
        have hfun : Sum.elim (fun b => ∑ l, algebraMap k₁ L (A g b l) * x l)
            (fun i' => ∑ l, algebraMap κ L (B g i' l) * e l) = fun v => g (Sum.elim x e v) := by
          funext v
          rcases v with b | i'
          · simp only [Sum.elim_inl, hAx g hg0.1 b, Algebra.smul_def]
          · simp only [Sum.elim_inr, hBe g hg0.1 i', Algebra.smul_def]
        have hg := congrArg g hΦ
        rw [map_zero, comp_aeval_apply] at hg
        rw [hfun]
        exact hg
      rw [← hratMat g hg0] at h
      exact h
  -- The residue `Ā` of `A(y)` preserves the relations of `x`.
  have hxtle : ∀ b, Charts.absVal (xt b) ≤ 1 := fun b =>
    absVal_sum_hahnMap_mul_C_le_one (hAzle b) x
  set Ab : Matrix (Fin m) (Fin m) k₁ := fun b l => Charts.residue (Az b l) with hAb
  have hxtres : ∀ b, Charts.residue (xt b) = ∑ l, algebraMap k₁ L (Ab b l) * x l := fun b =>
    residue_sum_hahnMap_mul_C (hAzle b) x
  have hAbrel : ∀ F : MvPolynomial (Fin m) k₁, aeval x F = 0 →
      aeval (fun b => ∑ l, algebraMap k₁ L (Ab b l) * x l) F = 0 := by
    intro F hF
    have h := hrel (rename Sum.inl F) (by rw [aeval_rename, Sum.elim_comp_inl]; exact hF)
    rw [aeval_rename, Sum.elim_comp_inl] at h
    have h2 := residue_aeval hxtle F
    rw [h, funext hxtres] at h2
    exact h2.symm.trans HahnSeries.coeff_zero
  have hAbU : IsLowerUnitriangular Ab := by
    refine ⟨fun b l h => ?_, fun b => ?_⟩
    · show Charts.residue (Az b l) = 0
      rw [hAzU.1 h]
      exact HahnSeries.coeff_zero
    · show Charts.residue (Az b b) = 1
      rw [hAzU.2 b]
      simp [Charts.residue]
  have hAbstab : ∀ D', Stabilizes (RingHom.id k₁) (relationsLE (κ := k₁) x D') Ab := by
    intro D'
    refine stabilizes_iff.2 fun F hF => ?_
    rw [map_id]
    refine Submodule.subset_span ⟨linearSubst Ab F,
      ⟨(totalDegree_linearSubst_le _ _).trans hF.1, ?_⟩, map_id _⟩
    rw [aeval_linearSubst]
    exact hAbrel F hF.2
  -- The equation of `e_i` at the lifted point: `et i` is integral.
  obtain ⟨F, hFlc, hFe⟩ := hint i
  have hΦ := hrel (F.eval₂ (rename (Sum.inl : Fin m → Fin m ⊕ Fin N)).toRingHom
    (X (Sum.inr i))) (by
    rw [aeval_eval₂_rename, Sum.elim_comp_inl, Sum.elim_inr]
    exact hFe)
  rw [aeval_eval₂_rename, Sum.elim_comp_inl, Sum.elim_inr] at hΦ
  have hle : Charts.absVal (aeval xt F.leadingCoeff) ≤ 1 := absVal_aeval_le_one hxtle _
  have hres : Charts.residue (aeval xt F.leadingCoeff) ≠ 0 := by
    rw [residue_aeval hxtle, funext hxtres]
    exact aeval_mulVec_ne_zero hAbU (hAbstab F.leadingCoeff.totalDegree) le_rfl hFlc
  have hlc1 : Charts.absVal (aeval xt F.leadingCoeff) = 1 :=
    le_antisymm hle (not_lt.1 fun hlt => hres ((Charts.residue_eq_zero_iff hle).2 hlt))
  have hne : aeval xt F.leadingCoeff ≠ 0 := fun h => by
    rw [h, map_zero] at hlc1
    exact zero_ne_one hlc1
  have het_le : Charts.absVal (et i) ≤ 1 := by
    refine absVal_le_one_of_eval_eq_zero_of_absVal_leadingCoeff
      (G := F.map (aeval xt).toRingHom) (fun n => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]
      exact absVal_aeval_le_one hxtle _
    · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hne]
      exact hlc1
    · rw [Polynomial.eval_map]
      exact hΦ
  -- The coefficient of `t^{-1}` gives the contradiction.
  have h1 := coeff_neg_one_eq_zero het_le
  have h2 : (∑ l, HahnSeries.C (e l) * hahnMap (algebraMap κ L) (z (i, l))).coeff (-1) = 0 := by
    have hsum : (∑ l, HahnSeries.C (e l) * hahnMap (algebraMap κ L) (z (i, l))) = et i :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hsum]
    exact h1
  have h3 := coeff_eq_zero_of_coeff_sum_C_mul_hahnMap (K₁ := L) he
    (v := fun l => z (i, l)) h2 l₀
  rw [hzt, HahnSeries.coeff_single_same] at h3
  exact one_ne_zero h3

end PBasis

end Wound

end Singularity
