/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Hartogs.Defs
import Singularity.Frames.Hartogs.Substitution

/-!
# The commutation substitution

This file starts step (G19d) of item PC.7f of the plan for Statement P (issue #1432). Let `φ : K → K[[X]]` and `α : K → K[[Y]]` be flows with `φ(x_i) = x_i + w_i X_i` and `w_i ≠ 0`, and let `g_i` be the series of step (G19c). When the double expansion of `α` then `φ` agrees with that of `φ` then `α` up to the swap of the two blocks of variables, `g_i = X_i` (`Singularity.Hartogs.commuteSubst_eq_X_of_commute`).

The helper `Singularity.Hartogs.sumFlatten_map_C_eq_rename` reads a series in `Y` with constant coefficients in `K[[X]]` as the same series in `K[[Y, X]]`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σX σY : Type*}

/-- A series in `Y` read in `K[[Y, X]]` through its coefficients in `K[[X]]` is the same series renamed. -/
theorem sumFlatten_map_C_eq_rename (F : MvPowerSeries σY K) :
    sumFlatten (map (C : K →+* MvPowerSeries σX K) F) =
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) F := by
  classical
  ext n
  obtain ⟨⟨a, b⟩, rfl⟩ := (sumSplit σY σX).symm.surjective n
  rw [coeff_sumFlatten, AddEquiv.apply_symm_apply, coeff_rename_inl, coeff_map, coeff_C]

variable {φ : K →ₐ[k] MvPowerSeries σX K} {α : K →ₐ[k] MvPowerSeries σY K}

/-- If the double expansion of `α` then `φ` is that of `φ` then `α` with the two blocks of variables swapped, then `g_i = X_i`. -/
theorem commuteSubst_eq_X_of_commute (hα0 : ∀ f, constantCoeff (α f) = f) (x w : σX → K)
    (hw : ∀ i, w i ≠ 0) (hφx : ∀ i, φ (x i) = C (x i) + C (w i) * X i)
    (hcomm : ∀ f, doubleExpand α φ f =
      rename (Equiv.sumComm σX σY).toEmbedding (doubleExpand φ α f)) (i : σX) :
    commuteSubst φ α x w i = X (Sum.inr i) := by
  have hr : ∀ F : MvPowerSeries σY K, rename (Equiv.sumComm σX σY).toEmbedding
      (rename (Function.Embedding.inr : σY ↪ σX ⊕ σY) F) =
        rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) F := fun F => by
    rw [rename_rename]
    rfl
  have hV : rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i)) *
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) (α (w i))⁻¹ = 1 := by
    rw [← map_mul, MvPowerSeries.mul_inv_cancel _ (by rw [hα0]; exact hw i), map_one]
  rw [commuteSubst, hcomm, doubleExpand_apply, hφx, map_add, map_mul, extendCoeffwise_C_eq_rename,
    extendCoeffwise_C_eq_rename, extendCoeffwise_X, map_add, map_mul, RingHom.coe_coe, hr, hr,
    rename_X]
  change (_ + _ * X (Sum.inr i) - _) * _ = _
  linear_combination X (Sum.inr i) * hV

end Hartogs

end Singularity
