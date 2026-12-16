/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.GenericBase
import Singularity.Flows.Proof.Wound.ArcExpansion

/-!
# Fibre points under isometric embeddings

Part of item F25 of Statement F (issue #1434). Let `H` be an intermediate field of `P / F` and
`τ : H → P` an isometric embedding over `F`. A series with coefficients in `F` that has a value
`c ∈ F` at a point `z` of `H` has the value `c` at `τ(z)`. So the conjugates of a point of the
fibre through `0` of a family with coefficients in `F` are again points of that fibre. The
coefficients of the base map `β` lie in `K'`.

## Main results

* `Singularity.Polydisc.hasValueAt_algHom`: values in `F` move along isometric embeddings.
* `Singularity.Polydisc.algHom_mem_fibre`: conjugates of fibre points are fibre points.
* `Singularity.Model.LevelData.coeff_β_mem`: the coefficients of `β` lie in `K'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {F : Subfield P}
  {H : IntermediateField F P} {σ : Type*}

/-- **Values along isometric embeddings.** If a series `f` with coefficients in `F` has the value
`c ∈ F` at a point `z` of `H`, it has the value `c` at `τ(z)` for every isometric embedding `τ`
of `H` over `F`. -/
theorem hasValueAt_algHom (τ : H →ₐ[F] P) (hτ : ∀ x, w (τ x) = w (x : P))
    {f : MvPowerSeries σ P} (hfF : ∀ u, coeff u f ∈ F) {z : σ → H} {c : F}
    (h : HasValueAt w (fun i => (z i : P)) f c) : HasValueAt w (fun i => τ (z i)) f c :=
  fun ε hε => by
    obtain ⟨S, hS⟩ := h ε hε
    refine ⟨S, fun T hT => ?_⟩
    have key : ∀ φ : H →ₐ[F] P, φ (algebraMap F H c - ∑ u ∈ T,
        algebraMap F H ⟨coeff u f, hfF u⟩ * u.prod fun i e => z i ^ e) =
          c - ∑ u ∈ T, coeff u f * u.prod fun i e => φ (z i) ^ e := fun φ => by
      simp only [map_sub, map_sum, map_mul, AlgHom.commutes, Finsupp.prod, map_prod, map_pow]
      rfl
    exact (congrArg w (key τ)).symm.trans_lt
      ((hτ _).trans_lt ((congrArg w (key H.val)).trans_lt (hS T hT)))

/-- **Conjugates of fibre points.** Let `f` be a family with coefficients in `F` and `z` a point of
`H` in the open unit polydisc at which each `f_m` has the value `f_m(0)`. Then the same holds at
`τ(z)` for every isometric embedding `τ` of `H` over `F`. -/
theorem algHom_mem_fibre (τ : H →ₐ[F] P) (hτ : ∀ x, w (τ x) = w (x : P)) {ι : Type*}
    {f : ι → MvPowerSeries σ P} (hfF : ∀ m u, coeff u (f m) ∈ F) {z : σ → H}
    (hz : InOpenUnitPolydisc w fun i => (z i : P))
    (hf : ∀ m, HasValueAt w (fun i => (z i : P)) (f m) (constantCoeff (f m))) :
    InOpenUnitPolydisc w (fun i => τ (z i)) ∧
      ∀ m, HasValueAt w (fun i => τ (z i)) (f m) (constantCoeff (f m)) :=
  ⟨fun i => (hτ (z i)).trans_lt (hz i), fun m => hasValueAt_algHom τ hτ (hfF m)
    (c := ⟨_, coeff_zero_eq_constantCoeff_apply (f m) ▸ hfF m 0⟩) (hf m)⟩

end Singularity.Polydisc

namespace Singularity.Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

/-- **The coefficients of the base map lie in `K'`**: `β_m` is the Taylor series `tay'(η(t_m))`
of a member of `K'`. -/
theorem LevelData.coeff_β_mem [Fact p.Prime] [CharP P p] (Y : LevelData p w η t j hj κ) (m : Fin j)
    (u : Fin j →₀ ℕ) :
    coeff u (Y.β m) ∈ Y.T.K' := by
  rw [Y.β_eq m (Y.map_t_mem_K' m)]
  exact Y.coeff_tay'_mem _ u

end Singularity.Model
