/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GenericFrame

/-!
# Series identities for transports

This file is part 1 of the proof of the existence of transports, an open step of the re-cut of
item F41 of the plan for Statement F (issue #1434, Section 19.3, subsection "The descent on
levels"). It works with the Taylor map `T` of `K'` in the orthonormal `p`-basis `u`, and with
the twist `σ(h(F))` of series in the base variables for an isometry `h` of `P` and a pair
`(τ, σ)` induced by `h`.

* Taylor series on `K'`. The Taylor map of the ring of the curve is `T` with the base series
  substituted on `K'` (`Singularity.Arc.GenericFrameSetting.taylor_K'`), so moving by `h` and
  substituting `τ` takes the Taylor series of `κ ∈ K'` to the twist of `T(κ)` with the base
  series substituted (`Singularity.Arc.GenericFrameSetting.subst_map_taylor_K'`).
* Cancellation and integrality. Over a family `y` of `A` orthonormal over `K'`, a sum
  `∑_b base(c_b) taylor(y_b)` with bounded coefficients `c_b` vanishes only when every `c_b`
  does, and the sup norm of the sum bounds the sup norm of every `c_b`. Twisting keeps sup
  norms.

## Main definitions

* `Singularity.Arc.CurveSetting.taylorK'`: the Taylor map of `K'` in the base variables.

## Main results

* `Singularity.Arc.GenericFrameSetting.taylor_K'`: the Taylor map of the curve on `K'`.
* `Singularity.Arc.GenericFrameSetting.eq_zero_of_sum_subst_base_mul_taylor`: cancellation.
* `Singularity.Arc.GenericFrameSetting.unitNorm_le_of_eq_sum`: integrality of coefficients.
* `Singularity.Arc.GenericFrameSetting.subst_map_subst_base`: the induced pair on base
  substitutions.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Twist

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Twisting by an isometry and an automorphism.** Moving the coefficients of a bounded series by
an isometry `h` and substituting an automorphism `V` of the closed unit polydisc without constant
terms keeps the series bounded and keeps its sup norm. -/
theorem unitNorm_subst_map_of_isUnitPolydiscAutomorphism {V : Fin j → MvPowerSeries (Fin j) P}
    (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0) (h : P →+* P)
    (hh : ∀ x, w (h x) = w x) {F : MvPowerSeries (Fin j) P} (hF : IsUnitBounded w F) :
    IsUnitBounded w (subst V (MvPowerSeries.map h F)) ∧
      unitNorm w (subst V (MvPowerSeries.map h F)) = unitNorm w F := by
  have hb := hF.map_of_isometry h hh
  exact ⟨(unitNorm_subst_le (fun m => ⟨fun u => hV.1 m u, hV0 m⟩) hb).1, by
    rw [unitNorm_subst_of_isUnitPolydiscAutomorphism hV hV0 hb, unitNorm_map h hh]⟩

/-- Differences of bounded series are bounded. -/
theorem IsUnitBounded.sub {σ : Type*} {f g : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) : IsUnitBounded w (f - g) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨C', hC'⟩ := hg.exists_le
  exact isUnitBounded_of_le fun u => by
    rw [map_sub]
    exact (w.map_sub _ _).trans (max_le_max (hC u) (hC' u))

end Twist

end Polydisc

namespace Arc

open Polydisc Hull Model

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- The Taylor map of `K'` in the orthonormal `p`-basis `u`, with values in power series over `P`
in the base variables. -/
def taylorK' : S.K' →+* MvPowerSeries (Fin S.j) S.P :=
  S.isOrthonormalPBasis_u.isRingPBasis.taylorMap S.K'.subtype

/-- The Taylor map of `K'` has constant terms the identity. -/
theorem constantCoeff_taylorK' (κ : S.K') : constantCoeff (S.taylorK' κ) = κ :=
  S.isOrthonormalPBasis_u.isRingPBasis.constantCoeff_taylorMap S.K'.subtype κ

/-- The coefficients of the Taylor map of `K'` are at most the absolute value. -/
theorem valuation_coeff_taylorK'_le (κ : S.K') (I : Fin S.j →₀ ℕ) :
    S.w (coeff I (S.taylorK' κ)) ≤ S.w κ :=
  S.isOrthonormalPBasis_u.isRingPBasis.valuation_coeff_taylorMap_le S.K'.subtype
    S.isOrthonormalPBasis_u κ I

/-- The Taylor series of an element of `K'` are bounded. -/
theorem isUnitBounded_taylorK' (κ : S.K') : IsUnitBounded S.w (S.taylorK' κ) :=
  isUnitBounded_of_le fun I => S.valuation_coeff_taylorK'_le κ I

/-- The absolute value of `K'` takes all values, since the field `P₀ ≤ K'` does. -/
theorem surjective_comap_K' : Function.Surjective (S.w.comap S.K'.subtype) := fun t => by
  obtain ⟨x, hx, hxt⟩ := S.scal.2 t
  exact ⟨⟨x, S.P₀_le hx⟩, hxt⟩

end CurveSetting

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)

/-- **The Taylor map on `K'`.** On `K'`, the Taylor map of the ring of the curve is the Taylor map
of `K'` in the orthonormal `p`-basis `u` with the base series substituted. -/
theorem taylor_K' (κ : S.K') :
    G.taylor ⟨κ, S.mem_A_of_mem_K' κ.2⟩ = subst G.base (S.taylorK' κ) := by
  let ι : S.K' →+* S.A :=
    { toFun := fun κ => ⟨κ, S.mem_A_of_mem_K' κ.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact S.isOrthonormalPBasis_u.isRingPBasis.eq_subst_taylorMap S.K'.subtype
    (θ := G.taylor.comp ι) G.constantCoeff_base (fun g => G.constantCoeff_taylor (ι g))
    (fun i => G.taylor_u i) κ

/-- The Taylor series of an element `y` of the ring of the curve are bounded with sup norm at most
`|y|`. -/
theorem isUnitBounded_taylor (y : S.A) :
    IsUnitBounded S.w (G.taylor y) ∧ unitNorm S.w (G.taylor y) ≤ S.w y := by
  exact ⟨isUnitBounded_of_le fun I => G.valuation_coeff_taylor_le y I,
    unitNorm_le_of_forall (NNReal.coe_nonneg _) fun t => by
      exact_mod_cast G.valuation_coeff_taylor_le y t⟩

/-- **Cancellation over an orthonormal family.** If `y_1, ..., y_r` have absolute value at most
`1` and are orthonormal over `K'`, then `∑_b base(c_b) taylor(y_b) = 0` with bounded series `c_b`
forces every `c_b` to vanish. -/
theorem eq_zero_of_sum_subst_base_mul_taylor {r : ℕ} {y : Fin r → S.A} (hy1 : ∀ s, S.w (y s) ≤ 1)
    (hy : ∀ c : Fin r → S.P, (∀ s, c s ∈ S.K') → ∀ s, S.w (c s) ≤ S.w (∑ b, c b * y b))
    {c : Fin r → MvPowerSeries (Fin S.j) S.P} (hc : ∀ s, IsUnitBounded S.w (c s))
    (h0 : ∑ b, subst G.base (c b) * G.taylor (y b) = 0) (s : Fin r) : c s = 0 := by
  have h1 := G.orthonormal r y hy1 hy c hc s
  rw [h0] at h1
  have h2 : unitNorm S.w (0 : MvPowerSeries (Fin G.n) S.P) ≤ 0 :=
    unitNorm_le_of_forall le_rfl fun t => by simp
  ext t
  have h4 : (S.w (coeff t (c s)) : ℝ) ≤ 0 := ((hc s).coeff_le t).trans (h1.trans h2)
  have h5 : S.w (coeff t (c s)) = 0 := le_antisymm (by exact_mod_cast h4) zero_le
  rw [map_zero]
  exact (map_eq_zero S.w).1 h5

/-- **Integrality of coefficients.** If `y_1, ..., y_r` have absolute value at most `1` and are
orthonormal over `K'`, then the coefficients `Ψ_b` of a series `F = ∑_b base(Ψ_b) taylor(y_b)` have
sup norm at most the sup norm of `F`. -/
theorem unitNorm_le_of_eq_sum {r : ℕ} {y : Fin r → S.A} (hy1 : ∀ s, S.w (y s) ≤ 1)
    (hy : ∀ c : Fin r → S.P, (∀ s, c s ∈ S.K') → ∀ s, S.w (c s) ≤ S.w (∑ b, c b * y b))
    {Ψ : Fin r → MvPowerSeries (Fin S.j) S.P} (hΨ : ∀ s, IsUnitBounded S.w (Ψ s))
    {F : MvPowerSeries (Fin G.n) S.P} (hF : F = ∑ b, subst G.base (Ψ b) * G.taylor (y b))
    (s : Fin r) : unitNorm S.w (Ψ s) ≤ unitNorm S.w F := by
  subst hF
  exact G.orthonormal r y hy1 hy Ψ hΨ s

section Induced

variable {G} {h : S.P ≃ₐ[k] S.P} {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
  {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}

/-- **The induced pair on base substitutions.** Moving by `h` and substituting `τ` takes a series
in the base series to the series twisted by `h` and `σ`, in the base series. -/
theorem subst_map_subst_base (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (F : MvPowerSeries (Fin S.j) S.P) :
    subst τ (MvPowerSeries.map (h : S.P →+* S.P) (subst G.base F)) =
      subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) F)) := by
  obtain ⟨-, hτ0, -, hσ0, -, hbase⟩ := hτσ
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hmb : HasSubst fun i => MvPowerSeries.map (h : S.P →+* S.P) (G.base i) :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, G.constantCoeff_base, map_zero]
  rw [map_subst hb, subst_comp_subst_apply hmb hτs, subst_comp_subst_apply hσs hb]
  simp only [hbase]

/-- Moving by `h` and substituting `τ` takes the Taylor series of an element `κ` of `K'` to the
twisted Taylor series of `κ` in the base series. -/
theorem subst_map_taylor_K' (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ)
    (κ : S.K') :
    subst τ (MvPowerSeries.map (h : S.P →+* S.P) (G.taylor ⟨κ, S.mem_A_of_mem_K' κ.2⟩)) =
      subst G.base (subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' κ))) := by
  rw [G.taylor_K', subst_map_subst_base hτσ]

end Induced

end GenericFrameSetting

end Arc

end Singularity
