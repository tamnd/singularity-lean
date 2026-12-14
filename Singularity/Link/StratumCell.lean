/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.StratumPoint

/-!
# The cells of an snc pair are closed embeddings

This file proves the first claim of Theorem 7.5.3(1) of Volume 10. Let `(X, π)` be an snc pair over a field `k`, `η` the generic point of a stratum `S` and `z_i`, `i ∈ T(S)`, local equations at `η` of the components through `η`. Then the map `Φ_S : Δ_S → L(X, π)` sending `α` to the monomial point with weights `α` in the `z_i` is a homeomorphism onto a closed subset of the link.

The proof is the one of the book.
* The point `Φ_S(α)` exists (`LinkPoint.exists_isMonomialAt_of_isStratumPoint`) and is unique: the norm of every ideal sheaf `J` at a monomial point is `|J_η|_α` (`BethPoint.IsMonomialAt.idealNorm_eq`), and the norms of ideal sheaves separate the points of `X^beth` (Theorem 7.3.7).
* The map is continuous: `|J_η|_α` is the maximum of `|g|_α` over finitely many generators `g` of `J_η`, and `|g|_α = e^{-m(α)}` with `m(α)` the least weight of a monomial in the expansion of `g`. By Dickson's lemma the expansion has finitely many minimal exponents, so `m(α)` is a minimum of finitely many linear functions of `α ≥ 0` (`continuousOn_monomialNorm`).
* The map is injective, since `|z_i|_α = e^{-α_i}` (`monomialNorm_apply_self`).
* The simplex `Δ_S` is compact, since every multiplicity `m_i` is at least `1` (`IsLocalEquations.one_le_boundaryMultiplicity`), and the link is Hausdorff.

## Main results

* `Singularity.continuousOn_monomialNorm`, `Singularity.continuousOn_iSup_monomialNorm`: `|f|_α` and `|I|_α` are continuous in `α ≥ 0`.
* `Singularity.BethPoint.IsMonomialAt.eq`, `Singularity.LinkPoint.eq_of_isMonomialAt`: uniqueness of the monomial point.
* `Singularity.IsLocalEquations.one_le_boundaryMultiplicity`, `Singularity.IsLocalEquations.isCompact_stratumSimplex`.
* `Singularity.LinkPoint.exists_isClosedEmbedding_stratumSimplex`: Theorem 7.5.3(1), `Φ_S` is a closed embedding.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries Topology

universe u

namespace Singularity

section Ring

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*} [Fintype ι]
  {z : ι → R}

/-- The norm of a parameter: `|z_i|_α = e^{-α_i}`. -/
theorem monomialNorm_apply_self {α : ι → ℝ} (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    (i : ι) : monomialNorm z α (z i) = Real.exp (-α i) := by
  classical
  have h := monomialNorm_prod_pow hα hexp (Finsupp.single i 1)
  have hprod : ∏ j, z j ^ (Finsupp.single i 1 : ι →₀ ℕ) j = z i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, pow_zero])
      (by simp)]
    simp
  rwa [hprod, exponentWeight_single] at h

/-- For a fixed `f`, the monomial norm `|f|_α` is continuous in `α ≥ 0`. If `f ≠ 0`, then `|f|_α = e^{-m(α)}` with `m(α)` the least weight of a monomial in the expansion of `f`. By Dickson's lemma the expansion has finitely many minimal exponents, and every exponent lies above one of them, so `m(α)` is the minimum of the finitely many linear functions `⟨α, β⟩`, `β` minimal. -/
theorem continuousOn_monomialNorm (hexp : HasPowerSeriesExpansion z) (f : R) :
    ContinuousOn (fun α => monomialNorm z α f) {α | 0 ≤ α} := by
  classical
  obtain ⟨φ, hφ⟩ := hexp
  by_cases hf : f = 0
  · subst hf
    simp only [monomialNorm_zero]
    exact continuousOn_const
  set F := φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) f)
  set s : Set (ι →₀ ℕ) := {β | coeff β F ≠ 0}
  have hs : s.Nonempty := by
    obtain ⟨m, ⟨β, hβ, -⟩, -⟩ := exists_isMinWeight_of_ne_zero (le_refl (0 : ι → ℝ)) φ hf
    exact ⟨β, hβ⟩
  have hfin : {β | Minimal (· ∈ s) β}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  set M := hfin.toFinset
  have hmin : ∀ β ∈ s, ∃ γ ∈ M, γ ≤ β := fun β hβ => by
    obtain ⟨γ, hγβ, hγ⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ s) β hβ
    exact ⟨γ, hfin.mem_toFinset.mpr hγ, hγβ⟩
  have hM : M.Nonempty := by
    obtain ⟨β, hβ⟩ := hs
    obtain ⟨γ, hγ, -⟩ := hmin β hβ
    exact ⟨γ, hγ⟩
  have heq : ∀ α ∈ {α : ι → ℝ | 0 ≤ α},
      monomialNorm z α f = Real.exp (-M.inf' hM fun β => exponentWeight α β) := by
    intro α hα
    have hα : 0 ≤ α := hα
    have hm : IsMinWeight α F (M.inf' hM fun β => exponentWeight α β) := by
      refine ⟨?_, fun β hβ => ?_⟩
      · obtain ⟨β, hβ, hβeq⟩ := M.exists_mem_eq_inf' hM fun β => exponentWeight α β
        exact ⟨β, (hfin.mem_toFinset.mp hβ).prop, hβeq.symm⟩
      · obtain ⟨γ, hγ, hγβ⟩ := hmin β hβ
        exact (M.inf'_le _ hγ).trans (exponentWeight_mono hα fun i => Finsupp.le_def.1 hγβ i)
    exact monomialNorm_eq_exp (hm.nonneg hα) (mem_monomialIdeal_iff_le hα φ hφ hm)
  have hcw : ∀ β : ι →₀ ℕ, Continuous fun α : ι → ℝ => exponentWeight α β := fun β => by
    unfold exponentWeight
    fun_prop
  exact (Real.continuous_exp.comp
    (Continuous.finset_inf'_apply hM fun β _ => hcw β).neg).continuousOn.congr heq

/-- For an ideal `I`, the norm `|I|_α = sup_{f ∈ I} |f|_α` is continuous in `α ≥ 0`: it is the maximum of `|g|_α` over finitely many generators `g` of `I`. -/
theorem continuousOn_iSup_monomialNorm (hexp : HasPowerSeriesExpansion z) (I : Ideal R) :
    ContinuousOn (fun α => ⨆ f : I, monomialNorm z α f) {α | 0 ≤ α} := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hne : (insert 0 s).Nonempty := Finset.insert_nonempty 0 s
  have hspan : Ideal.span ((insert 0 s : Finset R) : Set R) = I := by
    rw [Finset.coe_insert, Ideal.span_insert_zero]
    exact hs
  have heq : ∀ α ∈ {α : ι → ℝ | 0 ≤ α}, (⨆ f : I, monomialNorm z α f) =
      (insert 0 s).sup' hne fun g => monomialNorm z α g := by
    intro α hα
    have h := seminormIdeal_span (v := monomialRingSeminorm z α hα hexp)
      (fun g => monomialNorm_le_one z α g) (insert 0 s) hne
    rw [hspan] at h
    exact h
  exact (ContinuousOn.finset_sup'_apply hne fun g _ => continuousOn_monomialNorm hexp g).congr heq

end Ring

namespace BethPoint

variable {X : Scheme.{u}}

/-- The norm of an ideal sheaf `J` at a point `w` of `X^beth` whose centre is a generization of `x` is the norm of `J_x` for the seminorm of `w` read on `𝒪_{X,x}`. -/
theorem idealNorm_eq_seminormIdeal_comapSeminorm (w : BethPoint X) {x : X} (h : w.centre ⤳ x)
    (J : X.IdealSheafData) :
    w.idealNorm J = seminormIdeal (comapSeminorm w.seminorm (X.presheaf.stalkSpecializes h).hom)
      (stalkIdeal J x) := by
  rw [idealNorm, norm, stalkIdeal_eq_map_stalkSpecializes J h]
  exact seminormIdeal_map_eq w.le_one (fun _ => rfl) _

variable {ι : Type*} [Fintype ι] {x : X} {z : ι → X.presheaf.stalk x} {α : ι → ℝ}

/-- The norm of an ideal sheaf `J` at the monomial point with weights `α` in the `z_i` is `|J_x|_α`. -/
theorem IsMonomialAt.idealNorm_eq {w : BethPoint X} (hw : w.IsMonomialAt x z α)
    (J : X.IdealSheafData) : w.idealNorm J = ⨆ f : stalkIdeal J x, monomialNorm z α f := by
  obtain ⟨h, hw⟩ := hw
  rw [idealNorm_eq_seminormIdeal_comapSeminorm w h, seminormIdeal]
  exact iSup_congr fun f => hw f

/-- If `w` is the monomial point with weights `α` and with weights `β` in the same `z_i`, then `|·|_α = |·|_β`. -/
theorem IsMonomialAt.monomialNorm_eq {w : BethPoint X} {β : ι → ℝ} (hα : w.IsMonomialAt x z α)
    (hβ : w.IsMonomialAt x z β) (f : X.presheaf.stalk x) :
    monomialNorm z α f = monomialNorm z β f := by
  obtain ⟨h, hα⟩ := hα
  obtain ⟨h', hβ⟩ := hβ
  exact (hα f).symm.trans (hβ f)

/-- Uniqueness of the monomial point: two points of `X^beth` that are the monomial point with weights `α` in the `z_i` are equal, since they give the same norm `|J_x|_α` to every ideal sheaf `J`. -/
theorem IsMonomialAt.eq [IsLocallyNoetherian X] {w w' : BethPoint X} (hw : w.IsMonomialAt x z α)
    (hw' : w'.IsMonomialAt x z α) : w = w' :=
  eq_of_idealNorm_eq fun J => by rw [hw.idealNorm_eq, hw'.idealNorm_eq]

end BethPoint

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData} {ι : Type*} [Fintype ι] {x : X}
  {z : ι → X.presheaf.stalk x} {α : ι → ℝ}

/-- Uniqueness of `Φ_S(α)`: two points of the link that are the monomial point with weights `α` in the `z_i` are equal. -/
theorem eq_of_isMonomialAt [IsLocallyNoetherian X] {u u' : LinkPoint X π}
    (hu : u.IsMonomialAt x z α) (hu' : u'.IsMonomialAt x z α) : u = u' := by
  have hb : u.toBethPoint = u'.toBethPoint := BethPoint.IsMonomialAt.eq hu hu'
  obtain ⟨w, hw⟩ := u
  obtain ⟨w', hw'⟩ := u'
  dsimp only at hb
  subst hb
  rfl

end LinkPoint

namespace IsLocalEquations

variable {X : Scheme.{u}} {π : X.IdealSheafData} [IsLocallyNoetherian X] {x : X}
  {T : Finset (Set X)} {z : T → X.presheaf.stalk x}

/-- The multiplicity of `π` along a component `D_i` of the boundary through `x` is at least `1`. The component lies in `V(π)`, so `π_x ⊆ (z_i)`. And `π_x` is generated by a nonzerodivisor, so it does not lie in every power of `(z_i)`, by Krull's intersection theorem. -/
theorem one_le_boundaryMultiplicity (hπ : IsSncPair π) (hz : IsLocalEquations π x T z) (i : T) :
    1 ≤ boundaryMultiplicity π x i.1 := by
  obtain ⟨s, hs, σ, -, hσs, hassoc, -⟩ := hz.exists_isRegularSystemOfParameters hπ
  have := isRegularLocalRing_of_isRegularSystemOfParameters hs
  have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
  have hzi : ¬ IsUnit (z i) := fun h =>
    (hs.prime (hσs i)).not_isUnit ((hassoc i).isUnit_iff.mp h)
  have hmax : Maximal (fun Z : Set X => IsIrreducible Z ∧ Z ⊆ π.support) i.1 :=
    (hz.mem_componentsThrough i).1
  have h1 : stalkIdeal π x ≤ stalkIdeal (componentIdeal i.1) x ^ 1 := by
    rw [pow_one]
    refine stalkIdeal_mono ?_ x
    rw [componentIdeal, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact closure_minimal hmax.prop.2 π.support.isClosed
  have hbdd : BddAbove {n | stalkIdeal π x ≤ stalkIdeal (componentIdeal i.1) x ^ n} := by
    by_contra hb
    obtain ⟨a, ha, hπa⟩ : OneBlowup.IsPrincipalRegular (stalkIdeal π x) := by
      obtain ⟨a, ha, h⟩ := hπ.invertible x
      refine ⟨a, ha, ?_⟩
      rw [Scheme.Hom.stalkMap_id] at h
      erw [CommRingCat.hom_id, Ideal.map_id] at h
      exact h
    have hbot : stalkIdeal π x ≤ ⨅ n : ℕ, Ideal.span {z i} ^ n := by
      refine le_iInf fun n => ?_
      obtain ⟨m, hm, hnm⟩ := not_bddAbove_iff.mp hb n
      rw [← hz.2 i]
      exact hm.trans (Ideal.pow_le_pow_right hnm.le)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.span_singleton_ne_top hzi), hπa,
      le_bot_iff, Ideal.span_singleton_eq_bot] at hbot
    exact zero_notMem_nonZeroDivisors (hbot ▸ ha)
  exact le_csSup hbdd h1

/-- The simplex `Δ_S = {α ≥ 0 : ∑ m_i α_i = 1}` is compact: it is closed, and contained in `[0, 1]^T` since every `m_i ≥ 1`. -/
theorem isCompact_stratumSimplex (hπ : IsSncPair π) (hz : IsLocalEquations π x T z) :
    IsCompact (stratumSimplex π x T) := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · have h1 : IsClosed {α : T → ℝ | ∀ i, 0 ≤ α i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {α : T → ℝ | ∑ i, (boundaryMultiplicity π x i.1 : ℝ) * α i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
        continuous_const
    exact h1.inter h2
  · rintro α ⟨h0, hsum⟩ i -
    refine ⟨h0 i, ?_⟩
    rw [← hsum]
    calc α i ≤ (boundaryMultiplicity π x i.1 : ℝ) * α i :=
          le_mul_of_one_le_left (h0 i) (by exact_mod_cast hz.one_le_boundaryMultiplicity hπ i)
      _ ≤ ∑ j, (boundaryMultiplicity π x j.1 : ℝ) * α j :=
          Finset.single_le_sum (f := fun j => (boundaryMultiplicity π x j.1 : ℝ) * α j)
            (fun j _ => mul_nonneg (Nat.cast_nonneg _) (h0 j)) (Finset.mem_univ i)

end IsLocalEquations

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- Theorem 7.5.3(1), the cells: let `(X, π)` be an snc pair over a field `k`, `η` the generic point of a stratum `S` and `z_i`, `i ∈ T(S)`, local equations at `η` of the components through `η`. Then there is a map `Φ_S : Δ_S → L(X, π)` with `Φ_S(α)` the monomial point with weights `α` in the `z_i`, and it is a closed embedding.

The point `Φ_S(α)` exists by `exists_isMonomialAt_of_isStratumPoint`. The norm of an ideal sheaf `J` at `Φ_S(α)` is `|J_η|_α`, which is continuous in `α`, so `Φ_S` is continuous. It is injective since `|z_i|_α = e^{-α_i}`. A continuous injection of the compact simplex into the Hausdorff link is a closed embedding. -/
theorem exists_isClosedEmbedding_stratumSimplex [IsLocallyNoetherian X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) (hπ : IsSncPair π) {x : X} (hη : IsStratumPoint π x)
    {T : Finset (Set X)} {z : T → X.presheaf.stalk x} (hz : IsLocalEquations π x T z) :
    ∃ Φ : stratumSimplex π x T → LinkPoint X π,
      (∀ α, (Φ α).IsMonomialAt x z α.1) ∧ IsClosedEmbedding Φ := by
  let : Algebra k (X.presheaf.stalk x) := RingHom.toAlgebra ((X.presheaf.germ ⊤ x trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  obtain ⟨hzm, hd⟩ := hz.isRegularSystemOfParameters_of_isStratumPoint hπ hη
  have := hπ.isRegularScheme x
  have hexp := exists_hasPowerSeriesExpansion (k := k) hzm hd
  choose Φ hΦ using fun α : stratumSimplex π x T =>
    exists_isMonomialAt_of_isStratumPoint (k := k) hπ hη hz α.2
  refine ⟨Φ, hΦ, ?_⟩
  have hcont : Continuous Φ := by
    refine continuous_induced_rng.mpr (continuous_pi fun J => ?_)
    refine ((continuousOn_iSup_monomialNorm hexp (stalkIdeal J x)).comp_continuous
      continuous_subtype_val fun α => show 0 ≤ α.1 from α.2.1).congr fun α => ?_
    exact ((hΦ α).idealNorm_eq J).symm
  have hinj : Function.Injective Φ := fun α β h => by
    refine Subtype.ext (funext fun i => ?_)
    have hβ : (Φ α).IsMonomialAt x z β.1 := by
      rw [h]
      exact hΦ β
    have h1 := (hΦ α).monomialNorm_eq hβ (z i)
    rwa [monomialNorm_apply_self (show 0 ≤ α.1 from α.2.1) hexp,
      monomialNorm_apply_self (show 0 ≤ β.1 from β.2.1) hexp, Real.exp_eq_exp, neg_inj] at h1
  have := isCompact_iff_compactSpace.mp (hz.isCompact_stratumSimplex hπ)
  exact hcont.isClosedEmbedding hinj

end LinkPoint

end Singularity
