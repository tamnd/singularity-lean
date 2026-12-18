/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallBoundary
import Singularity.Frames.BallTubeChain
import Singularity.Frames.FlowRatio
import Singularity.Frames.CubeRegionResidue
import Singularity.Frames.TriangularResidue
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Monomialization.PBasis.Kunz
import Singularity.Scheme.StalkFiniteType

/-!
# A ball tube where the amount of the ball is a unit

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`). At a point `z` of `C` where the amount `T` of the ball is a unit, the codimension of `C` is `0`: the cube coordinates `t_w` and the coordinates `x_j` of the ball give `q + 1 + r` residue independent quotients, and `r ≥ trdeg_k K_A` by the rank count of Theorem 3.2.4(c).

## Main results

* `Singularity.LinkFrame.BallTube.ball_witness`: if `T` is a unit, the normalized expansion of the germ of `x_j` has the unit `T` at the ball variable of `j` and no monomial in the other ball variables.
* `Singularity.LinkFrame.BallTube.trdeg_le_r`: `trdeg_k K_A ≤ r`, by the rank count of Theorem 3.2.4(c).
* `Singularity.LinkFrame.BallTube.codimLEAtPoint_of_isUnit`: the codimension of `C` at a point where `T` is a unit is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

attribute [local instance] LinkFrame.algebraFunctionField

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The ball of amount `1` moves only its own coordinate: the iterated coefficient of `x_j` is `0` at every index with a positive entry off `j`. -/
theorem iterCoeff_baseBall_xA (j : Fin Tb.r) {β : Fin Tb.r → ℕ} (hβ : ∃ i, i ≠ j ∧ β i ≠ 0) :
    iterCoeff Tb.baseBall β (Tb.xA j) = 0 := by
  refine (iterCoeff_mem_of_fixed (S := {Tb.xA j, 1, 0}) (by simp) Tb.baseBall j
    (fun i hi v hv => ?_) (by simp) (fun m => ?_) β).2 hβ
  · rcases hv with rfl | rfl | rfl
    · exact pBasisBall_coord_of_ne Tb.hxA _ _ (Ne.symm hi)
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]
  · show PowerSeries.coeff m (pBasisBall Tb.hxA 1 (Tb.isLog j) j (Tb.xA j)) ∈ _
    rw [pBasisBall_coord_self]
    rcases m with _ | _ | m <;> cases Tb.isLog j <;> simp [PowerSeries.coeff_X]

/-- **The ball witnesses.** If `n u` is a germ of `x_j`, the normalized expansion of `n` and `u` has coefficient `n⁻¹ θ_(j, 1)(x_j)` at the ball variable of `j`, and `0` at every index with a positive entry at another ball variable. -/
theorem coeff_normalizedExpansion_ball
    {τ : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτ : C.IsTorusExpansion τ) {z : C.X} (a n u : C.X.presheaf.stalk z) (j : Fin Tb.r)
    (hnu : algebraMap _ C.X.functionField (n * u) = Tb.ι (Tb.xA j)) :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr (ballIdx Tb.hlen j)) 1)
        (C.normalizedExpansion τ a n u) = (algebraMap _ C.X.functionField n)⁻¹ *
          PowerSeries.coeff 1 (C.flow (ballIdx Tb.hlen j) (Tb.ι (Tb.xA j))) ∧
      ∀ (j' : Fin Tb.r) (d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ), j' ≠ j →
        d (Sum.inr (ballIdx Tb.hlen j')) ≠ 0 →
          MvPowerSeries.coeff d (C.normalizedExpansion τ a n u) = 0 := by
  classical
  refine ⟨?_, fun j' d hj' hd => ?_⟩
  · have h1 : (Finsupp.sumFinsuppEquivProdFinsupp
        (Finsupp.single (Sum.inr (ballIdx Tb.hlen j)) 1 : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ)).1 =
          0 := by
      ext i
      simp
    have h2 : (Finsupp.sumFinsuppEquivProdFinsupp
        (Finsupp.single (Sum.inr (ballIdx Tb.hlen j)) 1 : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ)).2 =
          Finsupp.single (ballIdx Tb.hlen j) 1 := by
      ext i
      simp [Finsupp.single_apply]
    have hdom : ∀ i, ¬InDom C.flowDomain i z →
        (Pi.single (ballIdx Tb.hlen j) 1 : Fin C.chainLength → ℕ) i = 0 :=
      fun i hi => Pi.single_eq_of_ne
        (fun h : i = ballIdx Tb.hlen j => hi (by rw [h]; exact Tb.ball_dom j z)) 1
    rw [coeff_normalizedExpansion, h1, h2, hnu, Finsupp.single_eq_pi_single, iterCoeff_chainAt,
      ite_eq_left hdom, iterCoeff_pi_single C.flow C.constantCoeff_flow]
    simp [Pi.single_apply, Tb.level_ballIdx, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hτ.constantCoeff_eq]
  · have hz : iterCoeff Tb.baseBall
        (fun i => (Finsupp.sumFinsuppEquivProdFinsupp d).2 (ballIdx Tb.hlen i)) (Tb.xA j) = 0 :=
      Tb.iterCoeff_baseBall_xA j ⟨j', hj', by simpa using hd⟩
    simp only [coeff_normalizedExpansion, iterCoeff_chainAt, hnu, Tb.iterCoeff_ι, hz,
      iterCoeff_zero, map_zero, mul_zero, ite_self]

/-- **The ball witness.** If `T` is a unit at `z`, the germ `x_j` gives boundary monomials `n`, `u` (`n = x_j`, `u = 1` for a logarithmic ball, `n = 1`, `u = x_j` otherwise) whose normalized expansion has coefficients in `𝒪_{C,z}`, the unit `T` at the ball variable of `j`, and coefficient `0` at every index with a positive entry at another ball variable. -/
theorem ball_witness (hC : C.ChainConditions)
    {τ : C.X.functionField →+* MvPowerSeries (Fin C.rank) C.X.functionField}
    (hτ : C.IsTorusExpansion τ) {z : C.X} {a : C.X.presheaf.stalk z}
    (ha : stalkIdeal C.boundary z = Ideal.span {a}) (hT : IsUnit (Tb.TGerm z)) (j : Fin Tb.r) :
    ∃ n u : C.X.presheaf.stalk z, C.IsBoundaryMonomialAt z n ∧
      C.IsUnitSeriesAt z (C.normalizedExpansion τ a n u) ∧
      (∃ g : C.X.presheaf.stalk z, IsUnit g ∧ algebraMap _ _ g =
        MvPowerSeries.coeff (Finsupp.single (Sum.inr (ballIdx Tb.hlen j)) 1)
          (C.normalizedExpansion τ a n u)) ∧
      ∀ (j' : Fin Tb.r) (d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ), j' ≠ j →
        d (Sum.inr (ballIdx Tb.hlen j')) ≠ 0 →
          MvPowerSeries.coeff d (C.normalizedExpansion τ a n u) = 0 := by
  obtain ⟨y, hy, -⟩ := Tb.locA z
  have hyC : algebraMap _ C.X.functionField ((Tb.base.stalkMap z).hom (y j)) = Tb.ι (Tb.xA j) := by
    rw [← hy j]
    exact (RingHom.congr_fun (Tb.hι z) (y j)).symm
  have hx0 : Tb.ι (Tb.xA j) ≠ 0 := Tb.hxC.ne_zero (Sum.inr j)
  have hc : PowerSeries.coeff 1 (C.flow (ballIdx Tb.hlen j) (Tb.ι (Tb.xA j))) =
      if Tb.isLog j then Tb.ι (Tb.xA j) * Tb.t Tb.iT else Tb.t Tb.iT := by
    rw [Tb.ball]
    refine (congrArg (PowerSeries.coeff 1)
      (pBasisBall_coord_self Tb.hxC (Tb.t Tb.iT) (Tb.isLog j) (Sum.inr j))).trans ?_
    cases Tb.isLog j <;> simp [PowerSeries.coeff_C]
  have key : ∀ n u : C.X.presheaf.stalk z, C.IsBoundaryMonomialAt z n →
      algebraMap _ C.X.functionField (n * u) = Tb.ι (Tb.xA j) →
      (algebraMap _ C.X.functionField n)⁻¹ *
        PowerSeries.coeff 1 (C.flow (ballIdx Tb.hlen j) (Tb.ι (Tb.xA j))) = Tb.t Tb.iT →
      ∃ n u : C.X.presheaf.stalk z, C.IsBoundaryMonomialAt z n ∧
        C.IsUnitSeriesAt z (C.normalizedExpansion τ a n u) ∧
        (∃ g : C.X.presheaf.stalk z, IsUnit g ∧ algebraMap _ _ g =
          MvPowerSeries.coeff (Finsupp.single (Sum.inr (ballIdx Tb.hlen j)) 1)
            (C.normalizedExpansion τ a n u)) ∧
        ∀ (j' : Fin Tb.r) (d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ), j' ≠ j →
          d (Sum.inr (ballIdx Tb.hlen j')) ≠ 0 →
            MvPowerSeries.coeff d (C.normalizedExpansion τ a n u) = 0 := by
    intro n u hn hnu h1
    obtain ⟨h1', h0⟩ := Tb.coeff_normalizedExpansion_ball hτ a n u j hnu
    rw [h1] at h1'
    have hg : algebraMap _ C.X.functionField (Tb.TGerm z) = _ := (Tb.algebraMap_tGerm z Tb.iT).trans h1'.symm
    exact ⟨n, u, hn, ⟨fun d => hC.coeffsIn_normalizedExpansion hτ ha hn u d, _, _, hT, hg⟩,
      ⟨_, hT, hg⟩, h0⟩
  cases hb : Tb.isLog j
  · exact key 1 ((Tb.base.stalkMap z).hom (y j)) (isBoundaryMonomialAt_one z)
      (by rw [one_mul, hyC]) (by simp [hc, hb])
  · exact key ((Tb.base.stalkMap z).hom (y j)) 1
      (Tb.monomial z (y j) (Tb.ball_log j hb _ (y j) (hy j))) (by rw [mul_one, hyC])
      (by simp [hc, hb, hyC, inv_mul_cancel_left₀ hx0])

/-- **The count.** A `p`-basis of `K_A` with `r` members gives `trdeg_k K_A ≤ r`: by Theorem 3.2.4(c), `r = pdeg K_A = trdeg_k K_A + pdeg k`. -/
theorem trdeg_le_r [CharP k p] (hk : IsFFiniteField k p) :
    (Algebra.trdeg k A.X.functionField).toNat ≤ Tb.r := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : Algebra.EssFiniteType k A.X.functionField :=
    essFiniteType_stalk k A.toBase (genericPoint A.X)
  have h1 := pDegree_eq_of_isAbsolutePBasis (Tb.hxA.isAbsolutePBasis_algebraMap A.X.functionField)
  rw [pDegree_eq_trdeg_add hk, Fintype.card_fin] at h1
  have h2 : ((Algebra.trdeg k A.X.functionField).toNat : ℕ∞) ≤ Tb.r := by
    rw [← h1]
    exact le_self_add
  exact_mod_cast h2

/-- **UNIT.** At a point `z` of a ball tube where the amount `T` of the ball is a unit, the codimension of `C` is `0`. The ball coordinates `x_j` and the cube coordinates `t_w` give `r + q + 1` residue independent quotients, with a triangular pattern of unit coefficients, and `trdeg_k K_C = trdeg_k K_A + q + 1 ≤ r + q + 1`. -/
theorem codimLEAtPoint_of_isUnit (hC : C.ChainConditions) [CharP k p] (hk : IsFFiniteField k p)
    {z : C.X} (hT : IsUnit (Tb.TGerm z)) : C.CodimLEAtPoint z 0 := by
  classical
  obtain ⟨τ, hτ⟩ := C.exists_isTorusExpansion
  obtain ⟨a, -, ha⟩ := C.boundary_invertible z
  choose nB uB hB using Tb.ball_witness hC hτ ha hT
  have hcube := Tb.cube_witness hC hτ ha
  refine ⟨τ, a, Tb.r + (Tb.q + 1), Fin.append nB (Tb.tGerm z), fun _ => 1, Fin.append uB 1,
    fun _ => 1, hτ, ha, ?_, fun i => ⟨?_, isBoundaryMonomialAt_one z⟩,
    fun i => ⟨?_, by rw [normalizedExpansion_one_one]; exact isUnitSeriesAt_one z⟩, ?_⟩
  · have := Tb.trdeg_le_r hk
    rw [Tb.trdeg]
    omega
  · induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using (hB j).1
    | right w => simpa only [Fin.append_right] using Tb.t_monomial z _ w (Tb.algebraMap_tGerm z w)
  · induction i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using (hB j).2.1
    | right w => simpa only [Fin.append_right, Pi.one_apply] using (hcube w).1
  simp only [normalizedExpansion_one_one]
  refine residueIndep_of_triangular _
    (Fin.append (fun j => Sum.inr (ballIdx Tb.hlen j)) fun w => Sum.inl (Tb.eT w))
    (fun l d => ?_) (fun l => ?_) fun l l' hl d hd => ?_
  · induction l using Fin.addCases with
    | left j => simpa only [Fin.append_left] using (hB j).2.1.1 d
    | right w => simpa only [Fin.append_right, Pi.one_apply] using (hcube w).1.1 d
  · induction l using Fin.addCases with
    | left j => simpa only [Fin.append_left] using (hB j).2.2.1
    | right w =>
      simpa only [Fin.append_right, Pi.one_apply] using
        (⟨1, isUnit_one, by rw [map_one, (hcube w).2.1]⟩ : ∃ g : C.X.presheaf.stalk z, IsUnit g ∧
          algebraMap _ _ g = MvPowerSeries.coeff (Finsupp.single (Sum.inl (Tb.eT w)) 1)
            (C.normalizedExpansion τ a (Tb.tGerm z w) 1))
  · induction l using Fin.addCases with
    | left j =>
      induction l' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left] at hd ⊢
        exact (hB j').2.2.2 j d (fun h => by subst h; exact lt_irrefl _ hl) hd
      | right w' =>
        simp only [Fin.append_left, Fin.append_right, Pi.one_apply] at hd ⊢
        exact (hcube w').2.2 d (Or.inr ⟨j, hd⟩)
    | right w =>
      induction l' using Fin.addCases with
      | left j' =>
        have h' : Tb.r + (w : ℕ) < j' := hl
        have := j'.isLt
        omega
      | right w' =>
        simp only [Fin.append_right, Pi.one_apply] at hd ⊢
        refine (hcube w').2.2 d (Or.inl ⟨Tb.eT w, fun h => ?_, hd⟩)
        have h' : Tb.r + (w : ℕ) < Tb.r + w' := hl
        rw [Tb.eT.injective h] at h'
        omega

end BallTube

end LinkFrame

end Singularity
