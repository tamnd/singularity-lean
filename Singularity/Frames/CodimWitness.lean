/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Singularity.Algebra.HomResidueIndepMap
import Singularity.Frames.ChainConditions
import Singularity.Frames.GradedPair

/-!
# Witnesses for the codimension at a point

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. The codimension of a link frame at a point `w` of its link (`Singularity.LinkFrame.CodimLEAt`) only looks at the centre `z` of `w`. This file gives the condition a name at any scheme point `z` (`Singularity.LinkFrame.CodimLEAtPoint`), and proves the basic facts that the witnesses of item PC.9 use.

* The level of a flow that is integral of level `N` is `N` (`Singularity.LinkFrame.level_eq_of_isIntegralFlow`), so under the chain conditions every flow is integral after scaling by its level.
* A torus expansion has constant term the identity and is unique (`Singularity.LinkFrame.IsTorusExpansion.constantCoeff_eq`, `Singularity.LinkFrame.IsTorusExpansion.unique`). On a homogeneous `f` of weight `ℓ` this is read off from `τ(f) ∏ (1 + X_i)^(ℓ_i⁻) = f ∏ (1 + X_i)^(ℓ_i⁺)`, since the product on the left is a unit. Every `y` in the function field has `y s` in the sum of the weight spaces for a nonzero `s` there, which carries both facts to the whole field.
* Residue independence at `z` (`Singularity.LinkFrame.ResidueIndep`) of series with coefficients in `𝒪_{X,z}` is residue independence over the local ring `𝒪_{X,z}` (`Singularity.MvPowerSeries.HomResidueIndep`), since `𝒪_{X,z} → K` is injective (`Singularity.LinkFrame.residueIndep_iff`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The codimension of the frame `A` at the scheme point `z` is at most `m`: the condition of `LinkFrame.CodimLEAt` with the centre of the link point replaced by `z`. There are a torus expansion `τ`, a generator `a` of `π` at `z`, `ρ` with `trdeg_k K ≤ ρ + m`, boundary monomials `n_i`, `n'_i` and germs `u_i`, `u'_i` at `z` such that the normalized scaled expansions `n_i⁻¹ Θ♮(n_i u_i)` and `n'_i⁻¹ Θ♮(n'_i u'_i)` have all coefficients in `𝒪_{X,z}`, one of them a unit, and the reductions of their quotients are algebraically independent over the residue field of `z`. -/
def CodimLEAtPoint (z : A.X) (m : ℕ) : Prop :=
  letI := A.algebraFunctionField
  ∃ (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField)
    (a : A.X.presheaf.stalk z) (ρ : ℕ) (n n' u u' : Fin ρ → A.X.presheaf.stalk z),
    A.IsTorusExpansion τ ∧ stalkIdeal A.boundary z = Ideal.span {a} ∧
    (Algebra.trdeg k A.X.functionField).toNat ≤ ρ + m ∧
    (∀ i, A.IsBoundaryMonomialAt z (n i) ∧ A.IsBoundaryMonomialAt z (n' i)) ∧
    (∀ i, A.IsUnitSeriesAt z (A.normalizedExpansion τ a (n i) (u i)) ∧
      A.IsUnitSeriesAt z (A.normalizedExpansion τ a (n' i) (u' i))) ∧
    A.ResidueIndep z (fun i => A.normalizedExpansion τ a (n i) (u i))
      (fun i => A.normalizedExpansion τ a (n' i) (u' i))

/-- The codimension at a point of the link is the codimension at its centre. -/
theorem codimLEAt_iff_point (w : A.Link) (m : ℕ) :
    A.CodimLEAt w m ↔ A.CodimLEAtPoint w.centre m :=
  Iff.rfl

variable {A}

/-- A bound on the codimension at a point holds for every larger number. -/
theorem CodimLEAtPoint.mono {z : A.X} {m m' : ℕ} (h : A.CodimLEAtPoint z m) (hm : m ≤ m') :
    A.CodimLEAtPoint z m' := by
  obtain ⟨τ, a, ρ, n, n', u, u', hτ, ha, htr, hn, hu, hind⟩ := h
  exact ⟨τ, a, ρ, n, n', u, u', hτ, ha, htr.trans (Nat.add_le_add_left hm ρ), hn, hu, hind⟩

/-- A bound on the codimension at a point of the link holds for every larger number. -/
theorem CodimLEAt.mono {w : A.Link} {m m' : ℕ} (h : A.CodimLEAt w m) (hm : m ≤ m') :
    A.CodimLEAt w m' :=
  CodimLEAtPoint.mono h hm

/-- The level of a flow that is integral of level `N` is `N`: `⌈-log e^(-N)⌉ = N`. -/
theorem level_eq_of_isIntegralFlow {i : Fin A.chainLength} {N : ℕ} (h : A.IsIntegralFlow i N) :
    A.level i = N := by
  rw [level, h.1, Real.log_exp, neg_neg, Nat.ceil_natCast]

/-- Under the chain conditions every flow of the chain read at `x` is integral at `x` after scaling by `π` to the power of its level. -/
theorem ChainConditions.isScaledIntegralAt_level (hA : A.ChainConditions)
    (i : Fin A.chainLength) (x : A.X) : A.IsScaledIntegralAt (A.chainAt x i) (A.level i) x := by
  obtain ⟨N, hN⟩ := hA.integral i
  rw [level_eq_of_isIntegralFlow hN]
  exact hN.chainAt x

variable {τ τ' : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- The product `∏ (1 + X_i)^(e_i)` is a unit. -/
private theorem isUnit_prod_one_add_X (e : Fin A.rank → ℕ) :
    IsUnit (∏ i, (1 + MvPowerSeries.X i : MvPowerSeries (Fin A.rank) A.X.functionField) ^ e i) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

/-- **The constant term of a torus expansion** is the identity: `τ(q)` has constant term `q`. -/
theorem IsTorusExpansion.constantCoeff_eq (hτ : A.IsTorusExpansion τ) (q : A.X.functionField) :
    MvPowerSeries.constantCoeff (τ q) = q := by
  have hB : ∀ f ∈ ⨆ ℓ, A.weight ℓ, MvPowerSeries.constantCoeff (τ f) = f := by
    intro f hf
    refine AddSubgroup.iSup_induction _ hf
      (C := fun f => MvPowerSeries.constantCoeff (τ f) = f) (fun ℓ g hg => ?_) (by simp)
      fun g g' h h' => by simp only [map_add, h, h']
    simpa using congrArg MvPowerSeries.constantCoeff (hτ ℓ g hg)
  obtain ⟨s, hs, hs0, hys⟩ := A.exists_mul_mem_iSup_weight q
  have h := hB _ hys
  rw [map_mul, map_mul, hB s hs] at h
  exact mul_right_cancel₀ hs0 h

/-- **Uniqueness of the torus expansion.** Two torus expansions agree on every weight space, since `∏ (1 + X_i)^(ℓ_i⁻)` is a unit, and so on the whole function field. -/
theorem IsTorusExpansion.unique (hτ : A.IsTorusExpansion τ) (hτ' : A.IsTorusExpansion τ') :
    τ = τ' := by
  have hB : ∀ f ∈ ⨆ ℓ, A.weight ℓ, τ f = τ' f := by
    intro f hf
    refine AddSubgroup.iSup_induction _ hf (C := fun f => τ f = τ' f) (fun ℓ g hg => ?_)
      (by simp) fun g g' h h' => by simp only [map_add, h, h']
    exact (isUnit_prod_one_add_X fun i => (-ℓ i).toNat).mul_left_injective
      ((hτ ℓ g hg).trans (hτ' ℓ g hg).symm)
  refine RingHom.ext fun q => ?_
  obtain ⟨s, hs, hs0, hys⟩ := A.exists_mul_mem_iSup_weight q
  have h := hB _ hys
  rw [map_mul, map_mul, hB s hs] at h
  have hu : IsUnit (τ' s) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hτ'.constantCoeff_eq]
    exact hs0.isUnit
  exact hu.mul_left_injective h

/-- **Residue independence at a point is residue independence over the local ring.** If the series `F_i`, `G_i` are the images of series `F'_i`, `G'_i` over `𝒪_{X,z}`, then `A.ResidueIndep z F G` holds exactly when `F'`, `G'` are residue independent over `𝒪_{X,z}`. -/
theorem residueIndep_iff {z : A.X} {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField}
    {F' G' : Fin ρ → MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) (A.X.presheaf.stalk z)}
    (hF : ∀ i, MvPowerSeries.map (algebraMap _ A.X.functionField) (F' i) = F i)
    (hG : ∀ i, MvPowerSeries.map (algebraMap _ A.X.functionField) (G' i) = G i) :
    A.ResidueIndep z F G ↔ MvPowerSeries.HomResidueIndep F' G' := by
  have hinj := IsFractionRing.injective (A.X.presheaf.stalk z) A.X.functionField
  have key : ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) (A.X.presheaf.stalk z)) d,
      algebraMap _ A.X.functionField
          (MvPowerSeries.coeff d (MvPowerSeries.residueForm F' G' D q)) =
        MvPowerSeries.coeff d (∑ α ∈ q.support,
          MvPowerSeries.C (algebraMap _ A.X.functionField (q.coeff α)) *
            ∏ i, F i ^ α i * G i ^ (D - α i)) := by
    intro D q d
    rw [← MvPowerSeries.coeff_map, MvPowerSeries.map_residueForm]
    simp only [hF, hG]
  constructor
  · intro h D q hq hdeg
    obtain ⟨d, g, hg, e⟩ := h D q hq hdeg
    rw [← key] at e
    exact ⟨d, hinj e ▸ hg⟩
  · intro h D q hq hdeg
    obtain ⟨d, hd⟩ := h D q hq hdeg
    exact ⟨d, _, hd, key D q d⟩

/-- A check of the definition: the codimension at a point of the link unfolds to the codimension at its centre, and grows with `m`. -/
example (w : A.Link) (h : A.CodimLEAtPoint w.centre 0) : A.CodimLEAt w 1 :=
  (codimLEAt_iff_point A w 1).2 (h.mono zero_le_one)

end LinkFrame

end Singularity
