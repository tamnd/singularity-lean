/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Expand
import Singularity.Flows.Proof.Level.Isometric.BoundedEval
import Singularity.Flows.Proof.Level.Isometric.CoordinateChange
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Level.Isometric.TaylorVirtual

/-!
# The orthonormality over the base reduced to the Taylor map of `KKj`

This file is item F26-7d-1 of the plan for Statement F (issue #1434), following Section 19.3,
subsection "The descent on levels". It reduces the orthonormality step over the base
(`Singularity.Hull.TangentSetting.OrthonormalPreserved`) for the tangent setting of Taylor data to
a statement `OrthonormalStar` about the Taylor map `tayj` of the smaller field `KKj`, in the `n`
variables of `tayj` instead of the `n + 0` variables of `taylor`.

Let `q = p^a` with `a = S.a`, so that `KK^q ⊆ KKj` (`Singularity.Model.LevelTower.pow_mem_KKj`).
Write `baseTay_i = tayj(u_i) - u_i`, so that `base_i = baseTay_i(c)`, and `Ω_i = baseTay_i^q`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.unitNorm_subst_c`: substituting the coordinate change
  `c` keeps the sup norm of every bounded series (part (III) of the plan).
* `Singularity.Model.LevelTower.TaylorData.hasIntegralCoeffs_map_baseTay`: the series `baseTay_i`
  have integral coefficients and constant terms `0` over every big extension.
* `Singularity.Model.LevelTower.TaylorData.base_eq_subst_baseTay`: `base_i = baseTay_i(c)`.
* `Singularity.Model.LevelTower.TaylorData.sum_pow_eq_subst_c`: the Frobenius reduction,
  `(∑_b g_b(base) T(y_b))^q = (∑_b g_b^(Fr)(Ω) tayj(y_b^q))(c)`.
* `Singularity.Model.LevelTower.TaylorData.OrthonormalStar`: the orthonormality step for `tayj`.
* `Singularity.Model.LevelTower.TaylorData.orthonormalPreserved_of_star`: `OrthonormalStar` gives
  `OrthonormalPreserved` for the tangent setting of the Taylor data.

## Proof

In characteristic `p` the `q`-th power of `∑_b g_b(base) T(y_b)` is
`∑_b g_b^(Fr)(base^q) T(y_b^q)`, where `g^(Fr)` raises each coefficient to the power `q`. Since
`y_b^q` lies in `KK ∩ KKj`, `T(y_b^q) = tayj(y_b^q)(c)`, and `base_i^q = Ω_i(c)`. If `y_b` is
orthonormal over `K'`, then `y_b^q` is orthonormal over `K'^q`, since
`∑_b x_b^q y_b^q = (∑_b x_b y_b)^q`. The sup norm is multiplicative, so `|g^(Fr)| = |g|^q`, and the
substitution of `c` keeps sup norms because `c` maps the open unit polydisc onto itself. Taking
`q`-th roots of `|c_s|^q ≤ |∑_b c_b^(Fr)(Ω) tayj(y_b^q)| = |∑_b c_b(base) T(y_b)|^q` gives the
step.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

/-- **The Frobenius map on a substitution.** In exponential characteristic `p`,
`g(a)^(p^e) = g^(Fr)(a^(p^e))`, where `g^(Fr)` raises each coefficient of `g` to the power
`p^e`. -/
theorem subst_pow_char_pow {σ τ R : Type*} [CommRing R] {p : ℕ} [ExpChar R p]
    {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (f : MvPowerSeries σ R) (e : ℕ) :
    subst a f ^ p ^ e =
      subst (fun i => a i ^ p ^ e) (MvPowerSeries.map (iterateFrobenius R p e) f) := by
  have hp : p ≠ 0 := expChar_ne_zero R p
  rw [← map_iterateFrobenius_expand p hp (subst a f) e, expand_subst _ _ ha,
    map_subst (HasSubst.expand _ _ ha)]
  simp only [map_iterateFrobenius_expand p hp]

section Norm

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Finite sums of bounded series are bounded. -/
theorem isUnitBounded_finsetSum {ι : Type*} (s : Finset ι) {G : ι → MvPowerSeries σ P}
    (hG : ∀ i, IsUnitBounded w (G i)) : IsUnitBounded w (∑ i ∈ s, G i) := by
  choose C hC using fun i => (hG i).exists_le
  refine isUnitBounded_of_le (C := ∑ i ∈ s, C i) fun u => ?_
  rw [map_sum]
  exact w.map_sum_le fun i hi =>
    (hC i u).trans (Finset.single_le_sum (f := C) (fun _ _ => bot_le) hi)

/-- **The sup norm of a power.** With finitely many variables, the power of a bounded series is
bounded, with sup norm the power of the sup norm. -/
theorem IsUnitBounded.unitNorm_pow [Finite σ] {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (m : ℕ) : IsUnitBounded w (f ^ m) ∧ unitNorm w (f ^ m) = unitNorm w f ^ m := by
  induction m with
  | zero =>
    have h1 : (1 : MvPowerSeries σ P) = C 1 := (map_one _).symm
    rw [pow_zero, pow_zero, h1]
    exact ⟨isUnitBounded_C 1, by rw [Hull.unitNorm_C, map_one, NNReal.coe_one]⟩
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ⟨ih.1.mul hf, by rw [ih.1.unitNorm_mul hf, ih.2]⟩

/-- **The sup norm of the Frobenius image.** With finitely many variables, raising each
coefficient of a bounded series to the power `p^e` raises its sup norm to the power `p^e`. -/
theorem IsUnitBounded.unitNorm_map_iterateFrobenius [Finite σ] {p : ℕ} [ExpChar P p]
    {g : MvPowerSeries σ P} (hg : IsUnitBounded w g) (e : ℕ) :
    IsUnitBounded w (MvPowerSeries.map (iterateFrobenius P p e) g) ∧
      unitNorm w (MvPowerSeries.map (iterateFrobenius P p e) g) = unitNorm w g ^ p ^ e := by
  have hp : p ≠ 0 := expChar_ne_zero P p
  have hle : ∀ t, (w (coeff t (MvPowerSeries.map (iterateFrobenius P p e) g)) : ℝ) ≤
      unitNorm w g ^ p ^ e := fun t => by
    rw [coeff_map, iterateFrobenius_def, map_pow, NNReal.coe_pow]
    exact pow_le_pow_left₀ (by positivity) (hg.coeff_le t) _
  have hb := isUnitBounded_of_forall hle
  refine ⟨hb, le_antisymm (unitNorm_le_of_forall (pow_nonneg hg.unitNorm_nonneg _) hle) ?_⟩
  have hX : ∀ i : σ, HasIntegralCoeffs w ((X i : MvPowerSeries σ P) ^ p ^ e) ∧
      constantCoeff ((X i : MvPowerSeries σ P) ^ p ^ e) = 0 := fun i => by
    refine ⟨HasIntegralCoeffs.pow (fun u => ?_) _, by
      rw [map_pow, constantCoeff_X, zero_pow (pow_ne_zero e hp)]⟩
    classical
    rw [coeff_X]
    split_ifs <;> simp
  rw [← (hg.unitNorm_pow (p ^ e)).2, ← map_iterateFrobenius_expand p hp g e, map_expand, expand,
    substAlgHom_apply]
  exact (unitNorm_subst_le hX hb).2

end Norm

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace LevelTower.TaylorData

variable (Y : L.TaylorData) (E' : BigIsometricExtension k E.val)

/-- **Part (III): the coordinate change keeps sup norms** (item F26-7d-1). Over every big
extension, substituting the coordinate change `c` of the Taylor data keeps the sup norm of a bounded
series in the `n` variables of `tayj`. -/
theorem unitNorm_subst_c [Fact p.Prime] {G : MvPowerSeries (Fin n) E'.Q}
    (hG : IsUnitBounded E'.val G) :
    unitNorm E'.val (subst (fun m => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m)) G) =
      unitNorm E'.val G :=
  unitNorm_subst_of_isOpenSurjective E'.isLarge (Y.isOpenSurjective_c E')
    (fun m => HasIntegralCoeffs.map_of_isometry _ (fun x => E'.val_i x) (Y.valuation_coeff_c_le m))
    (fun m => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]) hG

/-- The series `tayj(u_i) - u_i` of the Taylor map of `KKj` at the orthonormal `p`-basis `u` of
`K'`, which lies in `KKj` by `Singularity.Model.LevelTower.K'_le_KKj`. -/
def baseTay (i : Fin j) : MvPowerSeries (Fin n) E.Q :=
  Y.tayj ⟨L.u i, L.K'_le_KKj (L.u i).2⟩ - C (L.u i : E.Q)

/-- **The series `baseTay` are integral** (item F26-7d-1). Over every big extension, the image of
`tayj(u_i) - u_i` has integral coefficients and constant term `0`. -/
theorem hasIntegralCoeffs_map_baseTay (i : Fin j) :
    HasIntegralCoeffs E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i)) ∧
      constantCoeff (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i)) = 0 := by
  have hu1 : ∀ i, E.val (L.u i : E.Q) = 1 := L.isOrthonormalPBasis_u.2
  have hφ : ∀ x, E'.val ((E'.i : E.Q →+* E'.Q) x) = E.val x := fun x => E'.val_i x
  refine ⟨fun m => ?_, by simp [baseTay, Y.constantCoeff_tayj]⟩
  rw [coeff_map, hφ, baseTay, map_sub]
  refine E.val.map_sub_le ((Y.valuation_coeff_tayj_le _ m).trans_eq (hu1 i)) ?_
  rw [coeff_C]
  split_ifs
  · exact (hu1 i).le
  · rw [map_zero]
    exact zero_le

/-- **The base series through `tayj`** (item F26-7d-1). The base series are the series
`tayj(u_i) - u_i` with the coordinate change `c` substituted. -/
theorem base_eq_subst_baseTay (i : Fin j) : Y.base i = subst Y.c (Y.baseTay i) := by
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  rw [Y.base_eq i, baseTay, subst_sub hc, subst_C,
    ← Y.taylor_eq ⟨L.u i, L.K'_le_KKj (L.u i).2⟩ (L.K'_le (L.u i).2)]

/-- **The Frobenius reduction** (item F26-7d-1). Let `q = p^a` with `a = S.a`, so that
`KK^q ⊆ KKj` (`Singularity.Model.LevelTower.pow_mem_KKj`, through
`Singularity.Model.LevelTower.powKK`). Over every big extension,
`(∑_b g_b(base) T(y_b))^q = (∑_b g_b^(Fr)(Ω) tayj(y_b^q))(c)`, where `Ω_i = (tayj(u_i) - u_i)^q`
and `g^(Fr)` raises each coefficient of `g` to the power `q`. -/
theorem sum_pow_eq_subst_c [ExpChar E'.Q p] {r : ℕ} (y : Fin r → L.KK)
    (g : Fin r → MvPowerSeries (Fin j) E'.Q) :
    (∑ b, subst (fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i)) (g b) *
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b))) ^ p ^ S.a =
      subst (fun m => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m))
        (∑ b, subst (fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i) ^ p ^ S.a)
          (MvPowerSeries.map (iterateFrobenius E'.Q p S.a) (g b)) *
            MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.tayj (L.powKK (y b)))) := by
  classical
  have hq0 : p ^ S.a ≠ 0 := pow_ne_zero _ (expChar_ne_zero E.Q p)
  have : ExpChar (MvPowerSeries (Fin n ⊕ Fin 0) E'.Q) p :=
    expChar_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin n ⊕ Fin 0) (R := E'.Q)) p
  have hcE : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  have hc : HasSubst fun m => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have hΩ : HasSubst fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i) ^ p ^ S.a :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [map_pow, (Y.hasIntegralCoeffs_map_baseTay E' i).2, zero_pow hq0]
  have hB : HasSubst fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i) :=
    hasSubst_of_constantCoeff_zero fun i => by
      simp [Y.base_eq i, Y.constantCoeff_taylor]
  have hb : ∀ i, MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i) =
      subst (fun m => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m))
        (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i)) := fun i => by
    rw [Y.base_eq_subst_baseTay i, map_subst hcE]
  have hT : ∀ b, MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b)) ^ p ^ S.a =
      subst (fun m => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m))
        (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.tayj (L.powKK (y b)))) :=
    fun b => by
      rw [← map_pow, ← map_pow, ← map_subst hcE,
        ← Y.taylor_eq (L.powKK (y b)) (L.KKj_le_KK (L.powKK (y b)).2)]
      congr 2
  have hA : (fun i => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i) ^ p ^ S.a) =
      fun i => subst (fun m => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c m))
        (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i) ^ p ^ S.a) :=
    funext fun i => by rw [subst_pow hc, hb i]
  rw [sum_pow_char_pow, ← substAlgHom_apply hc, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, substAlgHom_apply, substAlgHom_apply, mul_pow, hT b, subst_pow_char_pow hB, hA,
    subst_comp_subst_apply hΩ hc]

/-- **The orthonormality step for the Taylor map of `KKj`** (item F26-7d-1). Let `q = p^a` with
`a = S.a`. For every big extension and members `y_b` of `KKj` with absolute value at most `1`
which are orthonormal over the field `K'^q` of `q`-th powers of `K'`, and every family of bounded
series `g_b` in the `j` base variables, the sup norm of `∑_b g_b(Ω) tayj(y_b)` is at least the sup
norm of each `g_s`, where `Ω_i = (tayj(u_i) - u_i)^q`. -/
def OrthonormalStar : Prop :=
  ∀ (E' : BigIsometricExtension k E.val) (r : ℕ) (y : Fin r → L.KKj),
    (∀ b, E.val (y b : E.Q) ≤ 1) →
    (∀ d : Fin r → E.Q, (∀ b, ∃ x ∈ L.K', d b = x ^ p ^ S.a) →
      ∀ s, E.val (d s) ≤ E.val (∑ b, d b * y b)) →
    ∀ g : Fin r → MvPowerSeries (Fin j) E'.Q, (∀ b, IsUnitBounded E'.val (g b)) →
      ∀ s, unitNorm E'.val (g s) ≤ unitNorm E'.val (∑ b, subst (fun i =>
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i) ^ p ^ S.a) (g b) *
          MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.tayj (y b)))

/-- **The reduction to `tayj`** (item F26-7d-1). The orthonormality step for the Taylor map of
`KKj` (`OrthonormalStar`) gives the orthonormality step over the base
(`Singularity.Hull.TangentSetting.OrthonormalPreserved`) for the tangent setting of the Taylor
data. -/
theorem orthonormalPreserved_of_star [Fact p.Prime] (hP : IsLargeValuedField k w)
    (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift) (hg : L.HenselApproximation)
    (h : Y.OrthonormalStar) : (toTangentSetting hP hs ha hg).OrthonormalPreserved := by
  classical
  intro r y hy horth E' c hc s
  show unitNorm E'.val (c s) ≤ unitNorm E'.val (∑ b, subst (fun i => MvPowerSeries.map
    (E'.i : E.Q →+* E'.Q) (Y.base i)) (c b) * MvPowerSeries.map (E'.i : E.Q →+* E'.Q)
      (Y.taylor (y b)))
  have hφ : ∀ x, E'.val ((E'.i : E.Q →+* E'.Q) x) = E.val x := fun x => E'.val_i x
  have : ExpChar E'.Q p := expChar_of_injective_ringHom (E'.i : E.Q →+* E'.Q).injective p
  have hq0 : p ^ S.a ≠ 0 := pow_ne_zero _ (expChar_ne_zero E.Q p)
  have hu1 : ∀ i, E.val (L.u i : E.Q) = 1 := L.isOrthonormalPBasis_u.2
  -- the members `y_b^q` of `KKj`
  have hy' : ∀ b, E.val (L.powKK (y b) : E.Q) ≤ 1 := fun b => by
    have h1 := pow_le_one₀ (n := p ^ S.a) zero_le (hy b).2
    rw [← map_pow] at h1
    exact h1
  have horth' : ∀ d : Fin r → E.Q, (∀ b, ∃ x ∈ L.K', d b = x ^ p ^ S.a) →
      ∀ s, E.val (d s) ≤ E.val (∑ b, d b * (L.powKK (y b) : E.Q)) := by
    intro d hd s
    choose x hx hdx using hd
    have hsum : ∑ b, d b * (L.powKK (y b) : E.Q) = (∑ b, x b * (y b : E.Q)) ^ p ^ S.a := by
      rw [sum_pow_char_pow]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hdx b, mul_pow]
      exact congrArg (x b ^ p ^ S.a * ·) (L.coe_powKK (y b))
    rw [hsum, hdx s, map_pow, map_pow]
    exact pow_le_pow_left₀ zero_le (horth x hx s) _
  -- the Frobenius images of the `c_b`
  have hFr := fun b => (hc b).unitNorm_map_iterateFrobenius (p := p) S.a
  have hstar := h E' r (fun b => L.powKK (y b)) hy' horth'
    (fun b => MvPowerSeries.map (iterateFrobenius E'.Q p S.a) (c b)) (fun b => (hFr b).1) s
  -- boundedness of both sums
  have hΩ : ∀ i,
      HasIntegralCoeffs E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i) ^ p ^ S.a) ∧
        constantCoeff (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.baseTay i) ^ p ^ S.a) = 0 :=
    fun i => ⟨(Y.hasIntegralCoeffs_map_baseTay E' i).1.pow _, by
      rw [map_pow, (Y.hasIntegralCoeffs_map_baseTay E' i).2, zero_pow hq0]⟩
  have hG := isUnitBounded_finsetSum Finset.univ fun b =>
    (unitNorm_subst_le hΩ (hFr b).1).1.mul
      ((isUnitBounded_of_le (Y.valuation_coeff_tayj_le (L.powKK (y b)))).map_of_isometry _ hφ)
  have hbase : ∀ i, HasIntegralCoeffs E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i)) ∧
      constantCoeff (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i)) = 0 := fun i => by
    refine ⟨fun m => ?_, by simp [Y.base_eq i, Y.constantCoeff_taylor]⟩
    rw [coeff_map, hφ, Y.base_eq i, map_sub]
    refine E.val.map_sub_le ((Y.valuation_coeff_taylor_le _ m).trans_eq (hu1 i)) ?_
    rw [coeff_C]
    split_ifs
    · exact (hu1 i).le
    · rw [map_zero]
      exact zero_le
  have hF := isUnitBounded_finsetSum Finset.univ fun b =>
    (unitNorm_subst_le hbase (hc b)).1.mul
      ((isUnitBounded_of_le (Y.valuation_coeff_taylor_le (y b))).map_of_isometry _ hφ)
  -- `|c_s|^q ≤ |G| = |G(c)| = |F^q| = |F|^q`
  have key : unitNorm E'.val (c s) ^ p ^ S.a ≤ unitNorm E'.val (∑ b, subst (fun i =>
      MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i)) (c b) *
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor (y b))) ^ p ^ S.a := by
    rw [← (hFr s).2, ← (hF.unitNorm_pow _).2, Y.sum_pow_eq_subst_c E' y c, Y.unitNorm_subst_c E' hG]
    exact hstar
  exact (pow_le_pow_iff_left₀ (unitNorm_nonneg _) (unitNorm_nonneg _) hq0).1 key

end LevelTower.TaylorData

end Model

end Singularity
