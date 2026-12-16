/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.MvPowerSeriesSum
import Singularity.Charts.GaussTuple
import Singularity.Charts.Proof.CoordinateBall
import Singularity.Flows.Proof.Polydisc.AlgHomExt

/-!
# The law of a coordinate ball

A coordinate ball `q` of a chart (item PC.9 of #1432, `Charts.IsCoordinateBall`) moves the coordinate `ξ_i` to `ξ_i + λ_i X_i`. Moving twice, first by `X′` and then by `X`, moves `ξ_i` to `ξ_i + λ_i (X_i + X′_i + [ε_i] X_i X′_i)`, since `λ_i = ξ_i` exactly on the monomial coordinates. This is the law `Charts.ballLaw`. On a separable chart the law holds for every element of `L`, not only on the coordinates, because an algebra map out of `L` into a power series ring over a field is fixed by its constant coefficients and its values on a separating transcendence basis (`Polydisc.algHom_ext_of_isSeparable`).

The law is stated for the flat series in the doubled variables `X ⊕ X′`. Applying `q` to the coefficients of `q(f)` gives a nested series, which is flattened by `Algebra.joinAlgHom`.

## Main definitions and results

* `Charts.ballLaw`: the law `X_i + X′_i + [ε_i] X_i X′_i`. It keeps a Gauss tuple of small radius a Gauss tuple (`Charts.isGaussTuple_ballLaw`).
* `Charts.ballCompose`, `Charts.ballLawSubst`: `q` applied twice, flattened, and `q` followed by the substitution of the law.
* `Charts.IsCoordinateBall.ballCompose_eq`: the two agree on a separable chart, and `Charts.IsCoordinateBall.coeff_coeff_eq` is the same law in coefficients.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Finsupp

universe u

namespace Singularity.Charts

/-- The law of a coordinate ball: `X_i + X′_i + X_i X′_i` on a monomial coordinate and `X_i + X′_i` otherwise. -/
def ballLaw {A : Type*} [CommRing A] {d : ℕ} (ε : Fin d → Bool) (X X' : Fin d → A) : Fin d → A :=
  fun i => X i + X' i + if ε i then X i * X' i else 0

theorem ballLaw_eq {A : Type*} [CommRing A] {d : ℕ} (ε : Fin d → Bool) (X X' : Fin d → A)
    (i : Fin d) : ballLaw ε X X' i = (1 + if ε i then X i else 0) * X' i + X i := by
  unfold ballLaw
  split_ifs <;> ring

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {d : ℕ}

/-- The law keeps a Gauss tuple `X′` of radius `m′ < 1` a Gauss tuple when `X` lies in `F` and has absolute values at most `m′`. -/
theorem isGaussTuple_ballLaw {F : IntermediateField k (HahnSeries ℝ κ)} (ε : Fin d → Bool)
    {X X' : Fin d → HahnSeries ℝ κ} {m' : ℝ≥0} (hm' : m' < 1)
    (hX : ∀ i, X i ∈ F ∧ absVal (X i) ≤ m') (hX' : IsGaussTuple F X' fun _ => m') :
    IsGaussTuple F (ballLaw ε X X') fun _ => m' := by
  have hmem : ∀ i, (1 + if ε i then X i else 0 : HahnSeries ℝ κ) ∈ F := fun i => by
    split_ifs
    · exact F.add_mem F.one_mem (hX i).1
    · simp
  have hu : ∀ i, absVal (1 + if ε i then X i else 0 : HahnSeries ℝ κ) = 1 := fun i => by
    split_ifs
    · have hlt : absVal (X i) < absVal (1 : HahnSeries ℝ κ) := by
        rw [map_one]
        exact (hX i).2.trans_lt hm'
      rw [absVal.map_add_eq_of_lt_left hlt, map_one]
    · simp
  have h := hX'.mul_add (ε := fun i => ⟨_, hmem i⟩) (e := fun i => ⟨X i, (hX i).1⟩) hu
    fun i => (hX i).2
  convert h using 1
  funext i
  exact ballLaw_eq ε X X' i

section Law
variable {L : IntermediateField k (HahnSeries ℝ κ)} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L}

variable (L ε) in
/-- The law of the ball in the variables `X = X_inl` and `X′ = X_inr`. -/
noncomputable def lawVars : Fin d → MvPowerSeries (Fin d ⊕ Fin d) L :=
  ballLaw ε (fun i => X (Sum.inl i)) fun i => X (Sum.inr i)

theorem hasSubst_lawVars : HasSubst (lawVars L ε) :=
  hasSubst_of_constantCoeff_zero fun i => by
    simp only [lawVars, ballLaw]
    split_ifs <;> simp

variable (q) in
/-- `q` applied to the coefficients of `q(f)`, as a series in `X` and `X′`. -/
noncomputable def ballCompose : L →ₐ[k] MvPowerSeries (Fin d ⊕ Fin d) L :=
  ((Algebra.joinAlgHom (Fin d) (Fin d) L).restrictScalars k).comp
    ((MvPowerSeries.mapAlgHom q).comp q)

variable (q ε) in
/-- `q(f)` with the law `X_i + X′_i + [ε_i] X_i X′_i` substituted for `X_i`. -/
noncomputable def ballLawSubst : L →ₐ[k] MvPowerSeries (Fin d ⊕ Fin d) L :=
  ((substAlgHom (hasSubst_lawVars (L := L) (ε := ε))).restrictScalars k).comp q

theorem coeff_ballCompose (f : L) (x y : Fin d →₀ ℕ) :
    coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) (ballCompose q f) =
      coeff x (q (coeff y (q f))) := by
  rw [ballCompose, AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.coeff_joinAlgHom,
    AlgHom.comp_apply, mapAlgHom_apply, coeff_map, AlgHom.coe_toRingHom]

theorem IsCoordinateBall.constantCoeff_ballCompose (hq : IsCoordinateBall ξ ε q) (f : L) :
    constantCoeff (ballCompose q f) = f := by
  have h0 : (0 : Fin d ⊕ Fin d →₀ ℕ) = sumFinsuppEquivProdFinsupp.symm (0, 0) := by
    ext (j | j) <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_ballCompose, coeff_zero_eq_constantCoeff_apply,
    hq.constantCoeff_eq, coeff_zero_eq_constantCoeff_apply, hq.constantCoeff_eq]

theorem IsCoordinateBall.constantCoeff_ballLawSubst (hq : IsCoordinateBall ξ ε q) (f : L) :
    constantCoeff (ballLawSubst ε q f) = f := by
  have hsplit : q f = C f + (q f - C f) := by ring
  have hz : constantCoeff (q f - C f) = 0 := by
    rw [map_sub, hq.constantCoeff_eq, constantCoeff_C, sub_self]
  rw [ballLawSubst, AlgHom.comp_apply, AlgHom.restrictScalars_apply, hsplit, map_add,
    coe_substAlgHom, subst_C, map_add, constantCoeff_C,
    constantCoeff_subst_eq_zero hasSubst_lawVars (fun i => by
      simp only [lawVars, ballLaw]
      split_ifs <;> simp) hz, add_zero]

/-- `q(λ_i) = λ_i (1 + X_i)` on a monomial coordinate and `1` otherwise. -/
theorem IsCoordinateBall.map_coordScale (hq : IsCoordinateBall ξ ε q) (i : Fin d) :
    q (coordScale ξ ε i) = C (coordScale ξ ε i) * (1 + if ε i then X i else 0) := by
  have h := hq.map_coord i
  unfold coordScale
  split_ifs with hi
  · rw [h, ite_eq_left hi]
  · simp

theorem IsCoordinateBall.ballCompose_coord (hq : IsCoordinateBall ξ ε q) (i : Fin d) :
    ballCompose q (ξ i) = ballLawSubst ε q (ξ i) := by
  have hs := hq.map_coordScale i
  rw [ballCompose, ballLawSubst, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, hq.map_coord_eq i]
  simp only [map_add, map_mul, mapAlgHom_apply, map_C, map_X, AlgHom.coe_toRingHom,
    hq.map_coord_eq i, hs, Algebra.joinAlgHom_C, Algebra.joinAlgHom_C_X, Algebra.joinAlgHom_X,
    coe_substAlgHom, subst_C, subst_X hasSubst_lawVars, map_one]
  simp only [lawVars, ballLaw]
  split_ifs <;> (try simp only [Algebra.joinAlgHom_C_X]) <;> (try simp) <;> ring

/-- **The law of the ball.** On a separable chart, `q` applied twice and flattened is `q` followed by the substitution `X_i ↦ X_i + X′_i + [ε_i] X_i X′_i`. -/
theorem IsCoordinateBall.ballCompose_eq (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L] :
    ballCompose q = ballLawSubst ε q :=
  Polydisc.algHom_ext_of_isSeparable ξ _ _
    (fun f => by rw [hq.constantCoeff_ballCompose, hq.constantCoeff_ballLawSubst])
    hq.ballCompose_coord

/-- The law of the ball in coefficients: the coefficient of `X^x` in `q` of the coefficient of `X^y` in `q(f)` is the coefficient of `X^x X′^y` in `q(f)` at the law. -/
theorem IsCoordinateBall.coeff_coeff_eq (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L] (f : L)
    (x y : Fin d →₀ ℕ) :
    coeff x (q (coeff y (q f))) =
      coeff (sumFinsuppEquivProdFinsupp.symm (x, y)) (subst (lawVars L ε) (q f)) := by
  rw [← coeff_ballCompose, hq.ballCompose_eq, ballLawSubst, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, coe_substAlgHom]

end Law

end Singularity.Charts
