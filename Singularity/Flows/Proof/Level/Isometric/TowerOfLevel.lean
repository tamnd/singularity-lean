/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Finite
import Singularity.Flows.Proof.Level.IsometricDefs

/-!
# The level tower and Taylor data of level data

This file is part of item R-W of the plan for Statement F (issue #1434). It rebuilds a level tower
and its Taylor data from level data `Y`, so that results stated for Taylor data apply to every
level data.

The level field `P` of `Y`, with the embedding `i₀` of the second large field `P₀`, is a big
isometric extension of `P₀`, since the hull setting `T` of `Y` asks `P` to be large. Over it the
fields `K'`, `KK`, `Kj`, `KKj`, the generic point `ξ`, the map `ζ` and the bases of `Y` are the
data of a level tower over the model `S₀` with quotient coordinates `W₀`, and the Taylor map of `T`
with the model `S`, the Taylor maps `tayj`, `tay'` and the coordinate change `c` of `Y` are its
Taylor data. The only field of the tower not stored in `Y` is the orthonormal basis of `Kj` over
`K'`. It comes from the first stage of the tower (`Singularity.Model.LevelBase`) made of the
fields of `Y`, since `W₀` is a quotient polydisc. The projection, automorphism and Hensel
properties of the rebuilt data are fields of `T`.

The tangent setting of the rebuilt Taylor data is the tangent setting of `T`: the two agree in
every field, the constants and the perfect field included, because `Y` records that the constants
of `T` are the base field and that the perfect field of `T` is the image of `i₀`.

## Main results

* `Singularity.Model.LevelData.toBigIsometricExtension`: the level field as a big isometric
  extension of the second large field.
* `Singularity.Model.LevelData.toLevelBase`: the first stage of the tower.
* `Singularity.Model.LevelData.exists_basis_Kj`: the orthonormal basis of `Kj` over `K'`.
* `Singularity.Model.LevelData.toLevelTower`: the level tower of level data.
* `Singularity.Model.LevelData.toTaylorData`: its Taylor data.
* `Singularity.Model.LevelData.toTangentSetting_toTaylorData`: the tangent setting of the Taylor
  data is that of `T`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

namespace LevelData

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} (Y : LevelData p w η t j hj κ)

/-- A tangent setting is unchanged when its constants and its perfect field are replaced by equal
ones, together with the properties that mention them. -/
private theorem tangentSetting_with_eq {n' : ℕ} (T : TangentSetting p w η n n' j)
    {B : IntermediateField k K} {Q : Subfield P} (hB : T.B₀ = B) (hQ : T.P₀ = Q)
    (h₁ : ∀ c : k, algebraMap k P c ∈ Q) (h₂ : ∀ x ∈ Q, ∃ y ∈ Q, y ^ p = x)
    (h₃ : ∀ r : ℝ≥0, ∃ x ∈ Q, w x = r) (h₄ : Q ≤ T.K') (h₅ : ∀ h ∈ B, η h ∈ T.K')
    (h₆ : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ B) ∧
      (∀ s, w (η (b s * a s ^ p ^ N)) ≤ w (η h)) ∧ w (η (h - ∑ s, b s * a s ^ p ^ N)) < w (η h)) :
    ({ T with
        B₀ := B, P₀ := Q, algebraMap_mem := h₁, exists_pow_eq := h₂, exists_valuation_eq := h₃,
        P₀_le := h₄, map_mem_K' := h₅, exists_approx := h₆ } : TangentSetting p w η n n' j) =
      T := by
  subst hB hQ
  rfl

/-- The level field `P` with the embedding `i₀`, a big isometric extension of the second large
field `P₀`. It is large because the hull setting of `Y` asks it to be. -/
def toBigIsometricExtension : BigIsometricExtension k Y.w₀ where
  Q := P
  val := w
  isLarge := Y.T.isLarge
  i := Y.i₀
  val_i := Y.valuation_i₀

/-- The exponential characteristic of the level field, read on the big isometric extension. -/
instance : ExpChar Y.toBigIsometricExtension.Q p :=
  inferInstanceAs (ExpChar P p)

/-- The first stage of the tower of `Y`: the field `K'` of `T` with its orthonormal `p`-basis, and
the generic point `ξ` with the quotient coordinates `W₀`. -/
def toLevelBase : LevelBase Y.w₀ w p hj Y.W₀ where
  K' := Y.T.K'
  isSphericallyComplete := Y.T.isSphericallyComplete
  u := Y.T.u
  isOrthonormalPBasis_u := Y.T.isOrthonormalPBasis_u
  ξ := Y.ξ
  ξ_add := Y.ξ_add
  ξ_mul := Y.ξ_mul
  valuation_ξ := Y.valuation_ξ
  ξ_mem_K' := Y.ξ_mem_K'
  exists_div_K' := Y.exists_div_K'
  u_eq := Y.u_eq

/-- The field of the base variables of the first stage is the field `Kj` of `Y`. -/
theorem toLevelBase_Kj : Y.toLevelBase.Kj = Y.Kj :=
  Y.Kj_eq.symm

/-- **The orthonormal basis of `Kj` over `K'`.** Finitely many elements of `Kj` of value at most
`1`, with `p^e`-th powers within less than `1` of `K'`, span `Kj` over `K'` and are orthonormal
over `K'`, since the quotient coordinates `W₀` are a quotient polydisc. -/
theorem exists_basis_Kj : ∃ (d e : ℕ) (b : Fin d → P),
    (∀ i, b i ∈ Y.Kj ∧ w (b i) ≤ 1 ∧ ∃ c ∈ Y.T.K', w (b i ^ p ^ e - c) < 1) ∧
    (∀ x ∈ Y.Kj, ∃ c : Fin d → P, (∀ i, c i ∈ Y.T.K') ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → P, (∀ i, c i ∈ Y.T.K') → ∀ i, w (c i) ≤ w (∑ i', c i' * b i') := by
  rw [← Y.toLevelBase_Kj]
  exact Y.toLevelBase.exists_basis Y.isQuotientCoordinates₀.isQuotientPolydisc

/-- The images under `i₀` lie in the field `K'` of `T`. -/
theorem i₀_mem_K' (c : Y.P₀) : Y.i₀ c ∈ Y.T.K' := by
  refine Y.T.P₀_le ?_
  rw [← SetLike.mem_coe, Y.coe_P₀]
  exact ⟨c, rfl⟩

/-- **The level tower of level data**, over the model `S₀` with quotient coordinates `W₀`, in the
level field as a big isometric extension of `P₀`, with generic embedding `η`. -/
def toLevelTower : LevelTower Y.S₀ hj Y.W₀ Y.toBigIsometricExtension where
  η' := η
  valuation_η' h := (Y.valuation_η₀ h).symm
  K' := Y.T.K'
  KK := Y.T.KK
  i_mem_K' := Y.i₀_mem_K'
  K'_le := Y.T.K'_le
  map_mem_K' h hh := Y.T.map_mem_K' h (by rw [Y.B₀_eq]; exact hh)
  map_mem_KK := Y.T.map_mem_KK
  isSphericallyComplete := Y.T.isSphericallyComplete
  isValuedClosed := Y.T.isValuedClosed
  isSmallSet := Y.T.isSmallSet
  u := Y.T.u
  isOrthonormalPBasis_u := Y.T.isOrthonormalPBasis_u
  ξ := Y.ξ
  ξ_add := Y.ξ_add
  ξ_mul := Y.ξ_mul
  valuation_ξ := Y.valuation_ξ
  ξ_C := Y.ξ_C
  ξ_Φ := Y.ξ_Φ
  ξ_mem_K' := Y.ξ_mem_K'
  exists_div_K' := Y.exists_div_K'
  u_eq := Y.u_eq
  Kj := Y.Kj
  KKj := Y.KKj
  Kj_eq := Y.Kj_eq
  isSphericallyComplete_Kj := Y.isSphericallyComplete_Kj
  uj := Y.uj
  uj_eq := Y.uj_eq
  isOrthonormalPBasis_uj := Y.isOrthonormalPBasis_uj
  isValuedClosed_KKj := Y.isValuedClosed_KKj
  Kj_le_KKj := Y.Kj_le_KKj
  ξ_mem_KKj := Y.ξ_mem_KKj
  KK_eq := Y.KK_eq
  εj := Y.εj
  εj_eq := Y.εj_eq
  isOrthonormalPBasis_εj := Y.isOrthonormalPBasis_εj
  ζ := Y.ζ
  ζ_add := Y.ζ_add
  ζ_mul := Y.ζ_mul
  valuation_ζ := Y.valuation_ζ
  ζ_C := Y.ζ_C
  ζ_eq_ξ := Y.ζ_eq_ξ
  exists_div_ζ := Y.exists_div_ζ
  exists_basis := Y.exists_basis_Kj

/-- **The Taylor data of level data**: the Taylor map, the expansion `Φ` and the base series of
`T`, the model `S` with quotient coordinates `W` and factorisation `β`, and the Taylor maps `tayj`,
`tay'` and the coordinate change `c` of `Y`. -/
def toTaylorData : Y.toLevelTower.TaylorData where
  ε := Y.T.ε
  isOrthonormalPBasis_ε := Y.T.isOrthonormalPBasis_ε
  taylor := Y.T.taylor
  constantCoeff_taylor := Y.T.constantCoeff_taylor
  taylor_ε := Y.T.taylor_ε
  valuation_coeff_taylor_le := Y.T.valuation_coeff_taylor_le
  Φ := Y.T.Φ
  constantCoeff_Φ := Y.T.constantCoeff_Φ
  valuation_coeff_Φ_le := Y.T.valuation_coeff_Φ_le
  taylor_map := Y.T.taylor_map
  base := Y.T.base
  base_eq := Y.T.base_eq
  S' := Y.S
  M_eq := Y.M_eq
  coeff_Φ := Y.coeff_Φ
  tayj := Y.tayj
  constantCoeff_tayj := Y.constantCoeff_tayj
  tayj_εj := Y.tayj_εj
  valuation_coeff_tayj_le := Y.valuation_coeff_tayj_le
  c := Y.c
  valuation_coeff_c_le := Y.valuation_coeff_c_le
  constantCoeff_c := Y.constantCoeff_c
  taylor_eq := Y.taylor_eq
  W' := Y.W
  β' := Y.β
  baseMap_eq := Y.isQuotientCoordinates.baseMap_eq
  base_eq_subst := Y.base_eq
  tay' := Y.tay'
  constantCoeff_tay' := Y.constantCoeff_tay'
  tay'_u := Y.tay'_u
  valuation_coeff_tay'_le := Y.valuation_coeff_tay'_le
  taylor_eq_subst_base := Y.taylor_eq_subst_base
  β'_eq := Y.β_eq

/-- The base series of the Taylor data of `Y` keep sup norms and reach the open unit polydisc,
as the base series of `T` do. -/
theorem projectionSurjective_toTaylorData : Y.toTaylorData.ProjectionSurjective :=
  ⟨Y.T.unitNorm_subst_base, Y.T.exists_hasValueAt_base⟩

/-- The automorphism lifts of the Taylor data of `Y` are those of `T`. -/
theorem automorphismLift_toTaylorData : Y.toTaylorData.AutomorphismLift :=
  ⟨Y.T.exists_automorphism⟩

/-- The Hensel approximation of the level tower of `Y` is that of `T`, whose constants are the
base field. -/
theorem henselApproximation_toLevelTower : Y.toLevelTower.HenselApproximation :=
  ⟨by rw [← Y.B₀_eq]; exact Y.T.exists_approx, Y.T.exists_sub_lt_one⟩

/-- **The tangent setting of the rebuilt Taylor data is that of `T`.** The constants of `T` are the
base field and its perfect field is the image of `i₀`. -/
theorem toTangentSetting_toTaylorData :
    Y.toTaylorData.toTangentSetting Y.isLarge₀ Y.projectionSurjective_toTaylorData
      Y.automorphismLift_toTaylorData Y.henselApproximation_toLevelTower = Y.T.toTangentSetting := by
  have hQ : Y.T.P₀ = (Y.i₀ : Y.P₀ →+* P).fieldRange := by
    ext x
    rw [← SetLike.mem_coe, Y.coe_P₀, RingHom.mem_fieldRange]
    rfl
  exact tangentSetting_with_eq Y.T.toTangentSetting Y.B₀_eq hQ _ _ _ _ _ _

end LevelData

end Model

end Singularity
