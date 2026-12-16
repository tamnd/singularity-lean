/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Transport
import Singularity.Flows.Proof.Wound.EndSplit

/-!
# Isometries fixing `η(K)` preserve tangent norms

This file is part of item F33 of the plan for Statement F (issue #1434). It is an ingredient of
the tangent-norm adapter of that item: an isometric automorphism `g` of `P` over `k` that fixes
`η(K)` pointwise preserves tangent norms.

Let `T` be a tangent setting with expansion `Φ : K → P[[X]]` in the variables `Fin n`, and let
`ι` send `X_m` to `X_(inl m)` in the variables `Fin n ⊕ Fin n'`, so that the Taylor series of
`η(h)` is `Φ(h)` with `ι` substituted. The setting gives an automorphism `τ` of the closed unit
polydisc without constant terms with `τ(g(T(η h))) = T(η h)` for every `h ∈ K`. Since `g` and
the substitutions are additive and `g(c X) = g(c) g(X)`, this gives
`τ(g(ι(∑_a c_a Φ(h_a)))) = ι(∑_a g(c_a) Φ(h_a))`. Applying `g` to the coefficients and then
substituting `τ` keeps sup norms, and so does substituting `ι`.

## Main results

* `Singularity.Polydisc.unitNorm_subst_X_inl`: substituting `X_m ↦ X_(inl m)` keeps the sup norm
  of a bounded series.
* `Singularity.Hull.TangentSetting.preservesTangentNorm_of_isIsometryFixing`: an isometric
  automorphism fixing `η(K)` pointwise preserves tangent norms.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Substituting `X_m ↦ X_(inl m)`, which views a series in the variables `σ` as a series in the
variables `σ ⊕ τ`, keeps the sup norm of a bounded series. -/
theorem unitNorm_subst_X_inl {σ τ : Type*} [Finite σ] [Finite τ] {F : MvPowerSeries σ P}
    (hF : IsUnitBounded w F) :
    unitNorm w (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) F) =
      unitNorm w F := by
  have h1 := unitNorm_subst_le (w := w) (τ := σ ⊕ τ)
    (fun m => ⟨hasIntegralCoeffs_X w (Sum.inl m), constantCoeff_X _⟩) hF
  refine le_antisymm h1.2 ?_
  set W : σ ⊕ τ → MvPowerSeries σ P := Sum.elim X 0
  have hW : ∀ l, HasIntegralCoeffs w (W l) ∧ constantCoeff (W l) = 0 := by
    rintro (l | l)
    · exact ⟨hasIntegralCoeffs_X w l, constantCoeff_X _⟩
    · exact ⟨fun u => by simp [W], by simp [W]⟩
  have h2 := (unitNorm_subst_le hW h1.1).2
  have hs : HasSubst W := hasSubst_of_constantCoeff_zero fun l => (hW l).2
  rwa [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hs,
    show (fun m => subst W (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) = X from
      funext fun m => subst_X hs (Sum.inl m), subst_self, id_eq] at h2

end Polydisc

namespace Hull

namespace TangentSetting

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- **Isometries fixing `η(K)` preserve tangent norms.** Over a large valued field, an
automorphism `g` of `P` over `k` that keeps absolute values and fixes `η(K)` pointwise preserves
tangent norms: the sup norm of `∑_a g(c_a) Φ(h_a)` is that of `∑_a c_a Φ(h_a)`. -/
theorem preservesTangentNorm_of_isIsometryFixing (hP : IsLargeValuedField k w) {g : P ≃ₐ[k] P}
    (hg : IsIsometryFixing w (Set.range η) g) : T.PreservesTangentNorm g := by
  intro r c h
  obtain ⟨τ, -, hτ, hτ0, -, -, hτh, -⟩ :
      ∃ (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P)
        (σ : Fin j → MvPowerSeries (Fin j) P),
        IsUnitPolydiscAutomorphism w τ ∧ (∀ m, constantCoeff (τ m) = 0) ∧
        IsUnitPolydiscAutomorphism w σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ a, subst τ (MvPowerSeries.map (g : P →+* P) (T.taylor ⟨η a, T.map_mem_KK a⟩)) =
          T.taylor ⟨η a, T.map_mem_KK a⟩) ∧
        ∀ i, subst τ (MvPowerSeries.map (g : P →+* P) (T.base i)) = subst T.base (σ i) :=
    T.exists_automorphism (BigIsometricExtension.self hP) g
      ⟨hg.1, by rintro _ ⟨a, rfl⟩; exact hg.2 _ ⟨a, rfl⟩⟩
  set ι : Fin n → MvPowerSeries (Fin n ⊕ Fin n') P := fun m => X (Sum.inl m)
  have hι : HasSubst ι := hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hfix : ∀ a, subst τ (MvPowerSeries.map (g : P →+* P) (subst ι (T.Φ a))) =
      subst ι (T.Φ a) := fun a => by
    have := hτh a
    rwa [T.taylor_map] at this
  have hsum : ∀ c' : Fin r → P, subst ι (∑ a, c' a • T.Φ (h a)) =
      ∑ a, c' a • subst ι (T.Φ (h a)) := fun c' => by
    rw [← substAlgHom_apply hι, map_sum]
    simp only [map_smul, substAlgHom_apply]
  have hmove : subst ι (∑ a, g (c a) • T.Φ (h a)) =
      subst τ (MvPowerSeries.map (g : P →+* P) (subst ι (∑ a, c a • T.Φ (h a)))) := by
    rw [hsum, hsum, map_sum, ← substAlgHom_apply hτs, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show c a • subst ι (T.Φ (h a)) = C (c a) * subst ι (T.Φ (h a)) from smul_eq_C_mul _ _,
      map_mul, map_C, ← smul_eq_C_mul, map_smul, substAlgHom_apply, hfix]
    rfl
  have hb : ∀ c' : Fin r → P, IsUnitBounded w (∑ a, c' a • T.Φ (h a)) := fun c' => by
    refine isUnitBounded_of_le (C := ∑ a, w (c' a) * w (η (h a))) fun u => ?_
    rw [map_sum]
    refine Valuation.map_sum_le w fun a _ => ?_
    rw [coeff_smul, map_mul]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => w (c' a) * w (η (h a)))
      (fun _ _ => bot_le) (Finset.mem_univ a))
    exact mul_le_mul_of_nonneg_left (T.valuation_coeff_Φ_le _ u) zero_le
  rw [← unitNorm_subst_X_inl (τ := Fin n') (hb fun a => g (c a)),
    ← unitNorm_subst_X_inl (τ := Fin n') (hb c)]
  change unitNorm w (subst ι _) = unitNorm w (subst ι _)
  rw [hmove]
  have hX : ∀ m, HasIntegralCoeffs w (ι m) ∧ constantCoeff (ι m) = 0 := fun m =>
    ⟨hasIntegralCoeffs_X w (Sum.inl m), constantCoeff_X _⟩
  exact (unitNorm_subst_map_of_isUnitPolydiscAutomorphism hτ hτ0 (g : P →+* P) hg.1
    (unitNorm_subst_le hX (hb c)).1).2

end TangentSetting

end Hull

end Singularity
