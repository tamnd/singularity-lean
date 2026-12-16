/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.DerivationBasis
import Singularity.Flows.NearOrthogonal
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor
import Singularity.Flows.Proof.Model.VirtualBase
import Singularity.Flows.Proof.Wound.PthRootChart
import Singularity.Monomialization.PBasis.Differentials
import Singularity.Monomialization.PBasis.JacobianSeparableBaseChange

/-!
# The base members at a level form a `p`-basis of the base field

This file is part of item F36 (LF) of the plan for Statement F (issue #1434), following the
handbook, Section 19.3, subsection "The descent on levels". Let `Y` be level data at level `j`.
The images `v_m = η(t_m)`, `m < j`, of the base members lie in the base field `K'`, and we show
that they form a `p`-basis of `K'`, like the orthonormal `p`-basis `u` of `K'`.

* A `p`-basis criterion. If `x` is a finite `p`-basis of a field `K` and the matrix of the linear
  Taylor coefficients `∂_i y_m` of a family `y` with as many members is invertible, then `y` is a
  `p`-basis of `K`. The differentials `dy_m` then form a basis of `Ω_K`.
* The Taylor formula at the generic point of `Y`: the coefficients of the Taylor map `tayj` of
  `KKj` at `ξ(f)` are the values `ξ(D^(I) f)` of the divided derivatives.
* The linear Taylor coefficients of the `v_m` in `KKj` are the values under `ξ` of the divided
  derivatives of `Φ₀(t_m)`. The constant terms of these form the base Jacobian of `S₀`, which is
  invertible over a state frame. Since `ξ` is isometric, the determinant of the matrix of the
  linear Taylor coefficients of the `v_m` in `KKj` is nonzero.
* The Taylor map of `KKj` on `K'` is the Taylor map `tay'` of `K'` followed by a substitution, so
  the matrix of the linear Taylor coefficients of the `v_m` in `K'` is invertible too.

## Main results

* `Singularity.IsRingPBasis.of_det_ne_zero`: the `p`-basis criterion.
* `Singularity.Model.LevelData.coeff_tayj_ξ`: the Taylor formula at the generic point.
* `Singularity.Model.LevelData.det_coeff_tay'_base_ne_zero`: the matrix of the linear Taylor
  coefficients of the `v_m` in `K'` is invertible.
* `Singularity.Model.LevelData.det_coeff_taylor_base_ne_zero`: the same for the Taylor map of
  the `p`-basis `u` of `K'`, with values in `K'`.
* `Singularity.Model.LevelData.isRingPBasis_baseK'`: the `v_m` form a `p`-basis of `K'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Algebra

universe u

namespace Singularity

section Criterion

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {x : ι → K}

/-- The coordinates of `dg` in the basis `(dx_i)` of `Ω_K` are the linear Taylor coefficients
`∂_i g`. -/
theorem IsRingPBasis.kaehlerBasis_repr_D (hx : IsRingPBasis p x) (g : K) (i : ι) :
    hx.kaehlerBasis.repr (KaehlerDifferential.D ℤ K g) i =
      coeff (Finsupp.single i 1) (hx.taylor g) := by
  rw [hx.coeff_single_taylor_eq_derivationBasis, IsRingPBasis.derivationBasis,
    Module.Basis.map_apply]
  change _ = hx.kaehlerBasis.dualBasis i (KaehlerDifferential.D ℤ K g)
  rw [Module.Basis.dualBasis_apply]

/-- A finite `p`-basis is injective. -/
theorem IsRingPBasis.injective (hx : IsRingPBasis p x) : Function.Injective x := fun i i' h =>
  hx.kaehlerBasis.injective (by rw [kaehlerBasis_apply, kaehlerBasis_apply, h])

omit [DecidableEq ι] in
/-- An injective finite family is a `p`-basis exactly when its image is one. -/
theorem isAbsolutePBasis_iff_isPBasis_image [DecidableEq K] {τ : ι → K}
    (hτ : Function.Injective τ) :
    IsAbsolutePBasis p τ ↔ IsPBasis (⊥ : Subfield K) p (Finset.univ.image τ) := by
  rw [isAbsolutePBasis_iff_isPBasisSet_range hτ, ← isPBasisSet_coe_iff, Finset.coe_image,
    Finset.coe_univ, Set.image_univ]

/-- **The `p`-basis criterion.** Let `x` be a finite `p`-basis of `K` and `y` a family with as
many members. If the matrix of the linear Taylor coefficients `∂_i y_m` is invertible, then `y` is
a `p`-basis of `K`. -/
theorem IsRingPBasis.of_det_ne_zero (hx : IsRingPBasis p x) {y : ι → K}
    (hy : (Matrix.of fun m i => coeff (Finsupp.single i 1) (hx.taylor (y m))).det ≠ 0) :
    IsRingPBasis p y := by
  classical
  have hdet : IsUnit (hx.kaehlerBasis.det fun m => KaehlerDifferential.D ℤ K (y m)) := by
    have e : hx.kaehlerBasis.toMatrix (fun m => KaehlerDifferential.D ℤ K (y m)) =
        Matrix.transpose (Matrix.of fun m i => coeff (Finsupp.single i 1) (hx.taylor (y m))) := by
      ext i m
      rw [Module.Basis.toMatrix_apply, hx.kaehlerBasis_repr_D, Matrix.transpose_apply,
        Matrix.of_apply]
    rw [Module.Basis.det_apply, e, Matrix.det_transpose]
    exact hy.isUnit
  obtain ⟨hli, hsp⟩ := hx.kaehlerBasis.is_basis_iff_det.mpr hdet
  have hyi : Function.Injective y := fun m m' h => hli.injective (by simp only [h])
  refine IsAbsolutePBasis.isRingPBasis ((isAbsolutePBasis_iff_isPBasis_image hyi).mpr ?_)
  have hB := (isAbsolutePBasis_iff_isPBasis_image hx.injective).mp hx.isAbsolutePBasis
  set S : Finset K := Finset.univ.image y
  let e : ι ≃ S := Equiv.ofBijective
    (fun i => ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩)
    ⟨fun i i' h => hyi (congrArg Subtype.val h), fun z => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp z.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hcomp : (fun s : S => KaehlerDifferential.D ℤ K (s : K)) ∘ e =
      fun m => KaehlerDifferential.D ℤ K (y m) := rfl
  refine (isPBasis_iff_kaehlerD hB _).mpr ⟨?_, ?_⟩
  · exact (linearIndependent_equiv e).mp (hcomp ▸ hli)
  · rw [← EquivLike.range_comp _ e, hcomp, hsp]

end Criterion

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ)

/-- At level `j`, the image `η(t_m)` of a base member, `m < j`, lies in the base field `K'`. -/
theorem map_t_mem_K' (m : Fin j) : η (t (Fin.castLE hj m)) ∈ Y.T.K' :=
  Y.T.map_mem_K' _ (by
    rw [Y.B₀_eq]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.isLt, rfl⟩)

/-- The images `v_m = η(t_m)`, `m < j`, of the base members as elements of `K'`. -/
def baseK' (m : Fin j) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj m)), Y.map_t_mem_K' m⟩

/-- The base field `K'` lies in `KKj`. -/
theorem K'_le_KKj : Y.T.K' ≤ Y.KKj :=
  Y.K'_le_Kj.trans Y.Kj_le_KKj

/-- The evaluation `ξ` at the generic point as a ring map on the bounded series. -/
noncomputable def ξHom : unitBoundedSubring (Fin n) Y.w₀ →+* P where
  toFun f := Y.ξ ⟨f.1, f.2⟩
  map_one' := (Y.ξ_C 1 ⟨1, (unitBoundedSubring (Fin n) Y.w₀).one_mem⟩ (map_one C).symm).trans
    (map_one Y.i₀)
  map_mul' f g := Y.ξ_mul ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f * g).1, (f * g).2⟩ rfl
  map_zero' := (Y.ξ_C 0 ⟨0, (unitBoundedSubring (Fin n) Y.w₀).zero_mem⟩ (map_zero C).symm).trans
    (map_zero Y.i₀)
  map_add' f g := Y.ξ_add ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f + g).1, (f + g).2⟩ rfl

/-- The evaluation `ξ` as a ring map to `KKj`. -/
noncomputable def ξHomKKj : unitBoundedSubring (Fin n) Y.w₀ →+* Y.KKj :=
  Y.ξHom.codRestrict Y.KKj fun _ => Y.ξ_mem_KKj _

/-- `ξ` sends the variable `X_i` to the member `εj_i` of the `p`-basis of `KKj`. -/
theorem ξHom_X (i : Fin n) : Y.ξHom ⟨X i, isUnitBounded_X i⟩ = Y.εj i :=
  (Y.εj_eq i _ rfl).symm

variable [hp : Fact p.Prime]

/-- The Taylor map of `KKj` after `ξ` is the expansion `f ↦ ∑_I ξ(D^(I) f) X^I`. -/
theorem tayj_comp_ξHomKKj [CharP Y.P₀ p] [PerfectRing Y.P₀ p] :
    Y.tayj.comp Y.ξHomKKj = (MvPowerSeries.map Y.ξHom).comp hasseUnitBounded := by
  have : CharP P p := (expChar_prime_iff (R := P) hp.out).mp inferInstance
  have : CharP (unitBoundedSubring (Fin n) Y.w₀) p := charP_unitBoundedSubring
  refine ringHom_mvPowerSeries_ext_of_mem mem_frobeniusAdjoin_unitBoundedSubring (fun f => ?_)
    fun i => ?_
  · change constantCoeff (Y.tayj (Y.ξHomKKj f)) =
      constantCoeff (MvPowerSeries.map Y.ξHom (hasseUnitBounded f))
    rw [Y.constantCoeff_tayj, constantCoeff_map, constantCoeff_hasseUnitBounded]
    rfl
  · change Y.tayj (Y.ξHomKKj ⟨X i, isUnitBounded_X i⟩) =
      MvPowerSeries.map Y.ξHom (hasseUnitBounded ⟨X i, isUnitBounded_X i⟩)
    have hε : Y.ξHomKKj ⟨X i, isUnitBounded_X i⟩ = Y.εj i := Subtype.ext (Y.ξHom_X i)
    rw [hε, Y.tayj_εj, hasseUnitBounded_X, map_add, map_C, map_X, Y.ξHom_X]

/-- **The Taylor formula at the generic point.** The coefficient of `X^I` in `tayj(ξ(f))` is the
value `ξ(D^(I) f)` of the divided derivative of order `I`. -/
theorem coeff_tayj_ξ [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    (f g : {f : MvPowerSeries (Fin n) Y.P₀ // IsUnitBounded Y.w₀ f}) (I : Fin n →₀ ℕ)
    (hg : g.1 = hasseDeriv I f.1) (x : Y.KKj) (hx : (x : P) = Y.ξ f) :
    coeff I (Y.tayj x) = Y.ξ g := by
  obtain rfl : x = Y.ξHomKKj ⟨f.1, f.2⟩ := Subtype.ext hx
  have h := congrArg (coeff I) (DFunLike.congr_fun Y.tayj_comp_ξHomKKj ⟨f.1, f.2⟩)
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_map, coeff_hasseUnitBounded] at h
  exact h.trans (congrArg Y.ξ (Subtype.ext hg.symm))

/-- Over a state frame, the linear parts of the `Φ₀(t_m)`, `m < j`, in the base variables form an
invertible matrix: it is the transpose of the base Jacobian of `S₀`. -/
theorem det_coeff_Φ₀_base_ne_zero [CharP K p] [CharP Y.P₀ p] {v : Valuation K ℝ≥0} {s : ℕ}
    (hS : StateFrame k p v t s) :
    (Matrix.of fun m i : Fin j => coeff (Finsupp.single (Fin.castLE hj i) 1)
      (Y.S₀.Φ ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩)).det ≠ 0 := by
  obtain ⟨C, hC⟩ := exists_mul_baseJacobian_eq_one hS Y.S₀
  let e : Fin j ≃ BaseIndex n j :=
    { toFun m := ⟨Fin.castLE hj m, m.2⟩
      invFun b := ⟨b.1, b.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have he : (Matrix.of fun m i : Fin j => coeff (Finsupp.single (Fin.castLE hj i) 1)
      (Y.S₀.Φ ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩)) =
      Matrix.submatrix (Matrix.transpose Y.S₀.baseJacobian) e e := by
    ext m i
    rfl
  rw [he, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  exact (Matrix.isUnit_det_of_left_inverse hC).ne_zero

/-- Over a state frame, the matrix of the linear Taylor coefficients in `KKj` of the images
`η(t_m)`, `m < j`, in the base variables is invertible. -/
theorem det_coeff_tayj_base_ne_zero [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) :
    (Matrix.of fun m i : Fin j => coeff (Finsupp.single (Fin.castLE hj i) 1)
      (Y.tayj (Subfield.inclusion Y.K'_le_KKj (Y.baseK' m)))).det ≠ 0 := by
  classical
  let h₀ : Fin j → Y.S₀.M := fun m =>
    ⟨t (Fin.castLE hj m), Y.S₀.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  let f : Fin j → {f : MvPowerSeries (Fin n) Y.P₀ // IsUnitBounded Y.w₀ f} := fun m =>
    ⟨Y.S₀.Φ (h₀ m), Y.S₀.isVirtualCoordinates.isGaussBounded (h₀ m)⟩
  let g : Matrix (Fin j) (Fin j) (unitBoundedSubring (Fin n) Y.w₀) := Matrix.of fun m i =>
    ⟨hasseDeriv (Finsupp.single (Fin.castLE hj i) 1) (f m).1,
      isUnitBounded_hasseDeriv (f m).2 _⟩
  have hG : (Matrix.of fun m i : Fin j => coeff (Finsupp.single (Fin.castLE hj i) 1)
      (Y.tayj (Subfield.inclusion Y.K'_le_KKj (Y.baseK' m)))) = Y.ξHom.mapMatrix g := by
    ext m i
    exact Y.coeff_tayj_ξ (f m) ⟨(g m i).1, (g m i).2⟩ _ rfl _ (Y.ξ_Φ (h₀ m) (f m) rfl).symm
  let φ : unitBoundedSubring (Fin n) Y.w₀ →+* Y.P₀ :=
    constantCoeff.comp (unitBoundedSubring (Fin n) Y.w₀).subtype
  have hφ : φ.mapMatrix g = Matrix.of fun m i : Fin j =>
      coeff (Finsupp.single (Fin.castLE hj i) 1) (Y.S₀.Φ (h₀ m)) := by
    ext m i
    change constantCoeff (hasseDeriv _ _) = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_hasseDeriv]
    simp [f]
  have h0 : φ g.det ≠ 0 := by
    rw [RingHom.map_det, hφ]
    exact Y.det_coeff_Φ₀_base_ne_zero hS
  rw [hG, ← RingHom.map_det]
  intro h
  have hle := Polydisc.IsUnitBounded.valuation_coeff_le (w := Y.w₀) g.det.2 0
  rw [coeff_zero_eq_constantCoeff_apply, ← Y.valuation_ξ ⟨g.det.1, g.det.2⟩] at hle
  have h' : Y.ξ ⟨g.det.1, g.det.2⟩ = 0 := h
  rw [h', map_zero, NNReal.coe_zero] at hle
  exact h0 ((Valuation.zero_iff _).mp (le_antisymm (by exact_mod_cast hle) zero_le))

variable [CharP P p] [CharP Y.T.K' p]

/-- The Taylor map `tay'` of `K'` is the Taylor map of the `p`-basis `u` of `K'`. -/
theorem tay'_eq_taylorMap_u :
    Y.tay' = (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis).taylorMap Y.T.K'.subtype :=
  (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis).eq_taylorMap Y.T.K'.subtype Y.constantCoeff_tay'
    Y.tay'_u

/-- Over a state frame, the matrix of the linear Taylor coefficients in `K'` of the images
`v_m = η(t_m)`, `m < j`, is invertible. -/
theorem det_coeff_tay'_base_ne_zero [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) :
    (Matrix.of fun m i : Fin j => coeff (Finsupp.single i 1) (Y.tay' (Y.baseK' m))).det ≠ 0 := by
  intro hA
  apply Y.det_coeff_tayj_base_ne_zero hS
  have hx := Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis
  let θ : Y.T.K' →+* MvPowerSeries (Fin n) P := Y.tayj.comp (Subfield.inclusion Y.K'_le_KKj)
  let c : Fin j → MvPowerSeries (Fin n) P := fun i => θ (Y.T.u i) - C (Y.T.u i : P)
  have h0 : ∀ g, constantCoeff (θ g) = Y.T.K'.subtype g := fun g => Y.constantCoeff_tayj _
  have hc : ∀ i, constantCoeff (c i) = 0 := fun i => by
    simp only [c, map_sub, h0, constantCoeff_C, Subfield.coe_subtype, sub_self]
  have h1 : ∀ i, θ (Y.T.u i) = C (Y.T.K'.subtype (Y.T.u i)) + c i := fun i => by
    simp only [c, Subfield.coe_subtype, add_sub_cancel]
  have hθ := hx.eq_subst_taylorMap Y.T.K'.subtype hc h0 h1
  rw [← Y.tay'_eq_taylorMap_u] at hθ
  have hG : (Matrix.of fun m i : Fin j => coeff (Finsupp.single (Fin.castLE hj i) 1)
      (Y.tayj (Subfield.inclusion Y.K'_le_KKj (Y.baseK' m)))) =
      (Matrix.of fun m i : Fin j => coeff (Finsupp.single i 1) (Y.tay' (Y.baseK' m))) *
        Matrix.of fun i a : Fin j => coeff (Finsupp.single (Fin.castLE hj a) 1) (c i) := by
    ext m a
    rw [Matrix.of_apply, Matrix.mul_apply]
    change coeff _ (θ (Y.baseK' m)) = _
    rw [hθ, coeff_single_subst hc]
    rfl
  rw [hG, Matrix.det_mul, hA, zero_mul]

/-- Over a state frame, the matrix of the linear coefficients of the images `v_m = η(t_m)`,
`m < j`, in the Taylor map of the `p`-basis `u` of `K'` is invertible. -/
theorem det_coeff_taylor_base_ne_zero [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) :
    (Matrix.of fun m i : Fin j => coeff (Finsupp.single i 1)
      ((Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis).taylor (Y.baseK' m))).det ≠ 0 := by
  intro h
  apply Y.det_coeff_tay'_base_ne_zero hS
  have h' := congrArg Y.T.K'.subtype h
  rw [RingHom.map_det, map_zero] at h'
  convert h' using 2
  ext m i
  rw [Y.tay'_eq_taylorMap_u, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply]
  exact IsRingPBasis.coeff_taylorMap _ _ _ _

/-- **The base members form a `p`-basis.** Over a state frame, the images `v_m = η(t_m)`,
`m < j`, of the base members form a `p`-basis of the base field `K'`. -/
theorem isRingPBasis_baseK' [CharP K p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) : IsRingPBasis p Y.baseK' :=
  (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis).of_det_ne_zero (Y.det_coeff_taylor_base_ne_zero hS)

end LevelData

end Model

end Singularity
