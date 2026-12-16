/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GenericFrame
import Singularity.Flows.Proof.Action.Rename

/-!
# The generic frame setting of a tangent setting

This file is step 5b of item F41 of the plan for Statement F (issue #1434). A tangent setting of
a level (`Singularity.Hull.TangentSetting`) carries a Taylor map in the variables
`Fin n ⊕ Fin n'`, its base series, their sup norm identity, the orthonormality hypothesis
`OrthonormalPreserved` and the automorphisms induced by isometries of every big isometric
extension. When the curve setting `S` has the field `K'` of the tangent setting, its ring is the
closure of `K'[η(K)]` and its `p`-basis is that of the tangent setting, these data form a generic
frame setting of `S` in the `n + n'` variables `Fin (n + n')`. The variables are matched by
renaming along `finSumFinEquiv` (`Action/Rename.lean`), and the big extension used is `P` itself.

## Main results

* `Singularity.Polydisc.rename_subst_equiv`: renaming along a bijection commutes with
  substitution.
* `Singularity.Hull.TangentSetting.adjoinClosure_subset_KK`: the closure of `K'[η(K)]` lies in
  the field `KK` of the tangent polydisc.
* `Singularity.Arc.GenericFrameSetting.ofTangentSetting`: the generic frame setting of `S` given
  by a tangent setting, with its Taylor map and base series
  (`ofTangentSetting_taylor`, `ofTangentSetting_base`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {σ τ ι : Type*} (e : σ ≃ τ)

/-- Renaming the variables along a bijection commutes with substitution: renaming the result of
substituting `a` is substituting the renamed series `a`. -/
theorem rename_subst_equiv {a : ι → MvPowerSeries σ P} (ha : HasSubst a)
    (g : MvPowerSeries ι P) :
    MvPowerSeries.rename e (subst a g) = subst (fun i => MvPowerSeries.rename e (a i)) g := by
  rw [rename_eq_subst, subst_comp_subst_apply ha (HasSubst.X_comp _)]
  congr 1
  funext i
  rw [rename_eq_subst]

end Polydisc

namespace Hull.TangentSetting

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- The closure of `K'[η(K)]` lies in the field `KK` of the tangent polydisc: `KK` contains `K'`
and `η(K)` and is closed. -/
theorem adjoinClosure_subset_KK : T.adjoinClosure ⊆ (T.KK : Set P) := by
  refine fun x hx => T.isValuedClosed fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  refine ⟨y, (Subring.closure_le (t := T.KK.toSubring)).2 (Set.union_subset
    (fun z hz => T.K'_le hz) ?_) hy, hxy⟩
  rintro _ ⟨h, rfl⟩
  exact T.map_mem_KK h

end Hull.TangentSetting

namespace Arc.GenericFrameSetting

open Polydisc Hull

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v) {n n' : ℕ}
  (T : TangentSetting p S.w S.η n n' S.j)

variable {S T}

/-- An element of the ring of the curve lies in the field of the tangent polydisc, when the ring
is the closure of `K'[η(K)]`. -/
theorem mem_KK_of_mem_A (hA : (S.A : Set S.P) = T.adjoinClosure) (y : S.A) :
    (y : S.P) ∈ T.KK :=
  T.adjoinClosure_subset_KK (by rw [← hA]; exact y.2)

variable (S T) (hK' : T.K' = S.K') (hA : (S.A : Set S.P) = T.adjoinClosure)
  (hu : ∀ i, (T.u i : S.P) = S.u i) (hT : T.OrthonormalPreserved)

/-- **The generic frame setting of a tangent setting.** The curve setting `S` has the field `K'`
of the tangent setting `T`, the closure of `K'[η(K)]` as its ring and the `p`-basis of `T`, and
`T` preserves orthonormality. Then the Taylor map and base series of `T`, with their variables
renamed along `finSumFinEquiv`, form a generic frame setting of `S` in `n + n'` variables. The
orthonormality and the induced pairs come from `T` at the big extension `P` itself. -/
def ofTangentSetting : GenericFrameSetting S where
  n := n + n'
  taylor := (MvPowerSeries.rename (R := S.P) finSumFinEquiv).toRingHom.comp
    (T.taylor.comp (S.A.subtype.codRestrict T.KK (mem_KK_of_mem_A hA)))
  constantCoeff_taylor y := by
    change constantCoeff (MvPowerSeries.rename finSumFinEquiv
      (T.taylor ⟨(y : S.P), mem_KK_of_mem_A hA y⟩)) = y
    rw [constantCoeff_rename, T.constantCoeff_taylor]
  valuation_coeff_taylor_le y I := by
    change S.w (coeff I (MvPowerSeries.rename finSumFinEquiv
      (T.taylor ⟨(y : S.P), mem_KK_of_mem_A hA y⟩))) ≤ S.w y
    rw [coeff_rename_equiv]
    exact T.valuation_coeff_taylor_le _ _
  base i := MvPowerSeries.rename finSumFinEquiv (T.base i)
  constantCoeff_base i := by rw [constantCoeff_rename, T.constantCoeff_base]
  taylor_u i := by
    have h : ∀ hx, T.taylor ⟨(S.u i : S.P), hx⟩ = T.taylor ⟨T.u i, T.K'_le (T.u i).2⟩ :=
      fun _ => congrArg T.taylor (Subtype.ext (hu i).symm)
    change MvPowerSeries.rename finSumFinEquiv (T.taylor ⟨(S.u i : S.P), _⟩) = _
    rw [h, T.base_eq, map_sub, rename_C, ← hu i]
    abel
  unitNorm_subst_base g hg := by
    rw [← rename_subst_equiv _ (hasSubst_of_constantCoeff_zero T.constantCoeff_base),
      unitNorm_rename_equiv, T.unitNorm_subst_base g hg]
  le_closure y := by
    have hy : (y : S.P) ∈ T.adjoinClosure := by rw [← hA]; exact y.2
    rwa [TangentSetting.adjoinClosure, hK'] at hy
  bestApprox_K' := bestApprox_of_isSphericallyComplete S (hK' ▸ T.isSphericallyComplete)
  orthonormal r y hy hyo c hc s := by
    have h : unitNorm S.w (c s) ≤ unitNorm S.w (∑ b, subst T.base (c b) *
        T.taylor ⟨y b, mem_KK_of_mem_A hA (y b)⟩) :=
      hT r (fun s => ⟨y s, mem_KK_of_mem_A hA (y s)⟩)
        (fun s => ⟨by rw [← hA]; exact (y s).2, hy s⟩)
        (fun c' hc' => hyo c' fun s => hK' ▸ hc' s) (BigIsometricExtension.self S.isLarge) c hc s
    refine h.trans_eq ?_
    change _ = unitNorm S.w (∑ b, subst (fun i => MvPowerSeries.rename finSumFinEquiv (T.base i))
      (c b) * MvPowerSeries.rename finSumFinEquiv (T.taylor ⟨y b, mem_KK_of_mem_A hA (y b)⟩))
    simp_rw [← rename_subst_equiv finSumFinEquiv
      (hasSubst_of_constantCoeff_zero T.constantCoeff_base), ← map_mul, ← map_sum,
      unitNorm_rename_equiv]
  induced h hh := by
    obtain ⟨τ, σ, hτ, hτ0, hσ, hσ0, htay, hbase⟩ :
        ∃ (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') S.P)
          (σ : Fin S.j → MvPowerSeries (Fin S.j) S.P),
          IsUnitPolydiscAutomorphism S.w τ ∧ (∀ m, constantCoeff (τ m) = 0) ∧
          IsUnitPolydiscAutomorphism S.w σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
          (∀ g, subst τ (MvPowerSeries.map (h : S.P →+* S.P)
            (T.taylor ⟨S.η g, T.map_mem_KK g⟩)) = T.taylor ⟨S.η g, T.map_mem_KK g⟩) ∧
          ∀ i, subst τ (MvPowerSeries.map (h : S.P →+* S.P) (T.base i)) = subst T.base (σ i) :=
      T.exists_automorphism (BigIsometricExtension.self S.isLarge) h hh
    have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
    have hRτ : HasSubst fun t => MvPowerSeries.rename finSumFinEquiv (τ t) :=
      hasSubst_of_constantCoeff_zero fun t => by simp only [constantCoeff_rename, hτ0]
    have hB : HasSubst T.base := hasSubst_of_constantCoeff_zero T.constantCoeff_base
    refine ⟨fun m => MvPowerSeries.rename finSumFinEquiv (τ (finSumFinEquiv.symm m)), σ,
      hτ.rename_equiv finSumFinEquiv, fun m => by simp only [constantCoeff_rename, hτ0], hσ, hσ0,
      fun g => ?_, fun i => ?_⟩
    · change subst ((fun t => MvPowerSeries.rename finSumFinEquiv (τ t)) ∘ finSumFinEquiv.symm)
          (MvPowerSeries.map (h : S.P →+* S.P) (MvPowerSeries.rename finSumFinEquiv
            (T.taylor ⟨S.η g, T.map_mem_KK g⟩))) =
        MvPowerSeries.rename finSumFinEquiv (T.taylor ⟨S.η g, T.map_mem_KK g⟩)
      rw [← rename_map, subst_rename_equiv _ hRτ, ← rename_subst_equiv _ hτs, htay g]
    · change subst ((fun t => MvPowerSeries.rename finSumFinEquiv (τ t)) ∘ finSumFinEquiv.symm)
          (MvPowerSeries.map (h : S.P →+* S.P) (MvPowerSeries.rename finSumFinEquiv (T.base i))) =
        subst (fun i' => MvPowerSeries.rename finSumFinEquiv (T.base i')) (σ i)
      rw [← rename_map, subst_rename_equiv _ hRτ, ← rename_subst_equiv _ hτs, hbase i,
        rename_subst_equiv _ hB]

/-- The generic frame setting of a tangent setting has `n + n'` variables. -/
theorem ofTangentSetting_n : (ofTangentSetting S T hK' hA hu hT).n = n + n' :=
  rfl

/-- The Taylor map of the generic frame setting of a tangent setting is the Taylor map of the
tangent setting with its variables renamed along `finSumFinEquiv`. -/
theorem ofTangentSetting_taylor (y : S.A) : (ofTangentSetting S T hK' hA hu hT).taylor y =
    MvPowerSeries.rename finSumFinEquiv (T.taylor ⟨y, mem_KK_of_mem_A hA y⟩) :=
  rfl

/-- The base series of the generic frame setting of a tangent setting are those of the tangent
setting with their variables renamed along `finSumFinEquiv`. -/
theorem ofTangentSetting_base (i : Fin S.j) : (ofTangentSetting S T hK' hA hu hT).base i =
    MvPowerSeries.rename finSumFinEquiv (T.base i) :=
  rfl

end Arc.GenericFrameSetting

end Singularity
