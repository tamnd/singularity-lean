/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Isometric.GenericTranslate
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.Wound.PthRootChart

/-!
# Families that map the open unit polydisc onto itself

This file is part d of step F26-9 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.TaylorDataProjectionSurjective`. A family `F` of series is open surjective
when every point of the open unit polydisc is the value of `F` at a point of the open unit
polydisc. Over a large valued field, substitution of such a family keeps sup norms. The translates
of an Artin-Schreier tower at a contractive point are open surjective.

## Main definitions

* `Singularity.Polydisc.IsOpenSurjective`: every point of the open unit polydisc is a value of the
  family at a point of the open unit polydisc.

## Main results

* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_inverse`: an automorphism of the closed
  unit polydisc fixing the origin has a compositional inverse with integral coefficients.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.isOpenSurjective`: over a spherically complete
  field, an automorphism of the closed unit polydisc fixing the origin is open surjective.
* `Singularity.Polydisc.isOpenSurjective_artinSchreierSubst`: over a spherically complete
  algebraically closed field, an Artin-Schreier substitution with `|π| < 1` is open surjective.
* `Singularity.Polydisc.IsOpenSurjective.subst`: substitutions of open surjective families are
  open surjective.
* `Singularity.Polydisc.unitNorm_subst_of_isOpenSurjective`: over a large valued field,
  substitution of an open surjective family with integral coefficients and constant terms `0`
  keeps sup norms.
* `Singularity.Polydisc.IsArtinSchreierTower.isOpenSurjective`: over a spherically complete
  algebraically closed field, the members of an Artin-Schreier tower are open surjective.
* `Singularity.Polydisc.IsArtinSchreierTower.isOpenSurjective_translateFamily`: the translates of
  an Artin-Schreier tower at a contractive point with values in a spherically complete
  algebraically closed field are open surjective.

## Proof

An automorphism `F` of the closed unit polydisc fixing the origin has a linear part `M` with
`|det M| = 1`, so `M⁻¹` has integral entries, and the formal inverse `h` of `F`
(`Singularity.Polydisc.inverseLinear`) has integral coefficients by the Gauss norm bound of the
inverse. The value of `F` at the value `h(z)` is `z`, because the value of `X = h(F)` at `z` is
`z`. For an Artin-Schreier substitution the point is a root `T` of `T^p - π^(p-1) T - z_a`, and
`|T| < 1` because `|T^p|` would otherwise exceed the other two terms. For the sup norm, a value of
`g` at a point `z` is a value of `g(F)` at a point `a` with `F(a) = z`, and the sup norm of `g` is
the supremum of its values (`Singularity.Polydisc.unitNorm_le_of_forall_hasValueAt`). A member
`V(AS(W))` of a tower is open surjective as a composition of open surjective families. For the
translates of a tower, the chain rule (`Singularity.Polydisc.translateFamily_substBounded`) writes the translates
of `V(AS(W))` as the translates of `W`, followed by an Artin-Schreier substitution and the
translates of the automorphism `V` at contractive points, whose linear part has a unit
determinant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Surjective

variable {P σ τ υ : Type*} [Field P] {w : Valuation P ℝ≥0}

variable (w) in
/-- The family `F` maps the open unit polydisc onto itself: every point `z` of the open unit
polydisc is the value of `F` at a point of the open unit polydisc. -/
def IsOpenSurjective (F : σ → MvPowerSeries τ P) : Prop :=
  ∀ z : σ → P, InOpenUnitPolydisc w z →
    ∃ a : τ → P, InOpenUnitPolydisc w a ∧ ∀ m, HasValueAt w a (F m) (z m)

/-- **Composition.** Substituting an open surjective family `G` with integral coefficients and
constant terms `0` into an open surjective family of bounded series gives an open surjective
family. -/
theorem IsOpenSurjective.subst [Fintype τ] [Fintype υ] (hsc : IsSphericallyComplete w)
    {F : σ → MvPowerSeries τ P} {G : τ → MvPowerSeries υ P} (hF : IsOpenSurjective w F)
    (hFb : ∀ m, IsUnitBounded w (F m)) (hG : IsOpenSurjective w G)
    (hGi : ∀ m, HasIntegralCoeffs w (G m)) (hG0 : ∀ m, constantCoeff (G m) = 0) :
    IsOpenSurjective w fun m => MvPowerSeries.subst G (F m) := by
  intro z hz
  obtain ⟨b, hb, hFz⟩ := hF z hz
  obtain ⟨a, ha, hGb⟩ := hG b hb
  exact ⟨a, ha, fun m => HasValueAt.subst hsc hGi hG0 (hFb m) ha hGb (hFz m)⟩

/-- **Sup norms.** Over a large valued field, substitution of an open surjective family with
integral coefficients and constant terms `0` keeps the sup norm of a bounded series. -/
theorem unitNorm_subst_of_isOpenSurjective [Fintype σ] [Fintype τ] {k : Type*} [Field k]
    [Algebra k P] (hP : IsLargeValuedField k w) {F : σ → MvPowerSeries τ P}
    (hF : IsOpenSurjective w F) (hFi : ∀ m, HasIntegralCoeffs w (F m))
    (hF0 : ∀ m, constantCoeff (F m) = 0) {g : MvPowerSeries σ P} (hg : IsUnitBounded w g) :
    unitNorm w (MvPowerSeries.subst F g) = unitNorm w g := by
  have hs := unitNorm_subst_le (fun m => ⟨hFi m, hF0 m⟩) hg
  refine le_antisymm hs.2 (unitNorm_le_of_forall_hasValueAt hP hg fun z hz y hy => ?_)
  obtain ⟨a, ha, hFz⟩ := hF z hz
  exact (HasValueAt.subst hP.isSphericallyComplete hFi hF0 hg ha hFz hy).valuation_le_unitNorm
    hs.1 fun i => (ha i).le

end Surjective

section Automorphism

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} [Fintype σ] [DecidableEq σ]

/-- A square matrix with integral entries and determinant of absolute value `1` has an inverse
with integral entries. -/
theorem valuation_inv_apply_le_one {M : Matrix σ σ P} (hM : ∀ l k, w (M l k) ≤ 1)
    (hdet : w M.det = 1) (l k : σ) : w (M⁻¹ l k) ≤ 1 := by
  let O := w.valuationSubring
  let M' : Matrix σ σ O := Matrix.of fun l k =>
    ⟨M l k, (Valuation.mem_valuationSubring_iff w _).2 (hM l k)⟩
  have hMM : O.subtype.mapMatrix M' = M := by
    ext l k
    rfl
  have hadj : M.adjugate l k = ((M'.adjugate l k : O) : P) := by
    rw [← hMM, ← RingHom.map_adjugate]
    rfl
  have hdet0 : M.det ≠ 0 := fun h => by simp [h] at hdet
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', map_mul, map_inv₀,
    hdet, inv_one, one_mul, hadj]
  exact (Valuation.mem_valuationSubring_iff w _).1 (M'.adjugate l k).2

/-- **The inverse of an automorphism.** An automorphism of the closed unit polydisc fixing the
origin has a two-sided compositional inverse with integral coefficients fixing the origin. -/
theorem IsUnitPolydiscAutomorphism.exists_inverse {F : σ → MvPowerSeries σ P}
    (hF : IsUnitPolydiscAutomorphism w F) (hF0 : ∀ m, constantCoeff (F m) = 0) :
    ∃ c : σ → MvPowerSeries σ P, (∀ m, HasIntegralCoeffs w (c m)) ∧
      (∀ m, constantCoeff (c m) = 0) ∧ (∀ m, subst c (F m) = X m) ∧
      ∀ m, subst F (c m) = X m := by
  obtain ⟨hFi, -, hdet⟩ := hF
  set M : Matrix σ σ P := Matrix.of fun l k => coeff (Finsupp.single k 1) (F l) with hM_def
  have hdet' : w M.det = 1 := hdet
  have hdet0 : IsUnit M.det := isUnit_iff_ne_zero.2 fun h => by
    rw [h, map_zero] at hdet'
    exact zero_ne_one hdet'
  set N : Matrix σ σ P := M⁻¹ with hN_def
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hdet0
  have hNM : N * M = 1 := Matrix.nonsing_inv_mul M hdet0
  have hNb : ∀ l k, w (N l k) ≤ 1 :=
    valuation_inv_apply_le_one (fun l k => hFi l _) hdet'
  have hg : ∀ l, 2 ≤ (F l - linearSubst M l).order := fun l => by
    have h2 := two_le_order_sub_linear (F l)
    rwa [hF0, map_zero, sub_zero] at h2
  -- the inverse `c` of `F`
  set c := inverseLinear N F with hc_def
  obtain ⟨hc0, hcF, hFc⟩ := inverseLinear_spec hMN hNM hg
  have hlin : ∀ l u, w (coeff u (linearSubst N l)) ≤ 1 := fun l u => by
    rw [linearSubst, map_sum]
    refine w.map_sum_le fun j _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    exact mul_le_one' (hNb l j) (LineFlows.valuation_coeff_X_le_one w j u)
  set e : σ → MvPowerSeries σ P := fun j => MvPowerSeries.subst (linearSubst N) (F j) - X j
    with he_def
  have he : ∀ j, 2 ≤ (e j).order := fun j => by
    have h2 := two_le_order_subst (constantCoeff_linearSubst N) (hg j)
    rwa [subst_sub (hasSubst_linearSubst N), subst_linearSubst_linearSubst, hMN,
      linearSubst_one] at h2
  have heb : ∀ j u, w (coeff u (e j)) ≤ 1 := fun j u => by
    show w (coeff u (MvPowerSeries.subst (linearSubst N) (F j) - X j)) ≤ 1
    rw [map_sub]
    exact w.map_sub_le
      (LineFlows.coeff_subst_le w (constantCoeff_linearSubst N) hlin (hFi j) u)
      (LineFlows.valuation_coeff_X_le_one w j u)
  have hinv : ∀ j u, w (coeff u (inverse e j)) ≤ 1 := fun j u => by
    have hb := fun k => LineFlows.isGaussBounded_of_coeff_le w (heb k)
    have h := gaussNorm_inverse_le (r := 1) (isNonarchimedean_seminormOfValuation w)
      (fun _ => one_pos) he (fun k => (hb k).1) (fun k => by simpa using (hb k).2) j
    have h2 : (w (coeff u (inverse e j)) : ℝ) ≤ 1 :=
      (LineFlows.coeff_le_gaussNorm w h.1 u).trans h.2
    exact_mod_cast h2
  exact ⟨c, fun m u => LineFlows.coeff_subst_le w (constantCoeff_inverse he) hinv (hlin m) u,
    hc0, hcF, hFc⟩

/-- **Automorphisms are open surjective.** Over a spherically complete field, an automorphism of
the closed unit polydisc fixing the origin maps the open unit polydisc onto itself. -/
theorem IsUnitPolydiscAutomorphism.isOpenSurjective (hsc : IsSphericallyComplete w)
    {F : σ → MvPowerSeries σ P} (hF : IsUnitPolydiscAutomorphism w F)
    (hF0 : ∀ m, constantCoeff (F m) = 0) : IsOpenSurjective w F := by
  obtain ⟨c, hci, hc0, hcF, -⟩ := hF.exists_inverse hF0
  have hFi := hF.1
  -- the point `c(z)`
  intro z hz
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  have hb : ∀ m, ∃ y, HasValueAt w z (c m) y := fun m =>
    exists_hasValueAt hsc (hci m).isUnitBounded hz
  choose b hb using hb
  have hbo : InOpenUnitPolydisc w b := fun m =>
    (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hci m) (hc0 m) hr.le hzr (hb m)).trans_lt hr
  refine ⟨b, hbo, fun m => ?_⟩
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc (HasIntegralCoeffs.isUnitBounded (hFi m)) hbo
  have h := HasValueAt.subst hsc hci hc0 (HasIntegralCoeffs.isUnitBounded (hFi m)) hz hb hy
  rw [hcF m] at h
  rwa [h.unique (hasValueAt_X z m)] at hy

end Automorphism

section ArtinSchreier

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

/-- An Artin-Schreier substitution with `|π| ≤ 1` has integral coefficients. -/
theorem hasIntegralCoeffs_artinSchreierSubst (a : Fin j) {π : P} (hπ : w π ≤ 1) (m : Fin j) :
    HasIntegralCoeffs w (artinSchreierSubst p a π m) := by
  have hX : ∀ l, HasIntegralCoeffs w (X l : MvPowerSeries (Fin j) P) := fun l u =>
    LineFlows.valuation_coeff_X_le_one w l u
  unfold artinSchreierSubst
  split_ifs
  · have hC : HasIntegralCoeffs w (C (π ^ (p - 1)) : MvPowerSeries (Fin j) P) := fun u => by
      rw [coeff_C]
      split_ifs
      · rw [map_pow]
        exact pow_le_one₀ zero_le hπ
      · simp
    exact (integralSubring (σ := Fin j) w).sub_mem ((hX m).pow _) (hC.mul (hX m))
  · exact hX m

/-- The value of the Artin-Schreier substitution `X_a ↦ X_a^p - π^(p-1) X_a` at a point `x` of the
open unit polydisc: `x_a^p - π^(p-1) x_a` in the variable `X_a`, and `x_m` in the others. -/
theorem hasValueAt_artinSchreierSubst (hsc : IsSphericallyComplete w) (a : Fin j) (π : P)
    {x : Fin j → P} (hx : InOpenUnitPolydisc w x) (m : Fin j) :
    HasValueAt w x (artinSchreierSubst p a π m)
      (if m = a then x a ^ p - π ^ (p - 1) * x a else x m) := by
  classical
  unfold artinSchreierSubst
  split_ifs with hm
  · subst hm
    have h1 := (hasValueAt_X (w := w) x m).pow hsc
      (fun u => LineFlows.valuation_coeff_X_le_one w m u) hx p
    have h2 := (hasValueAt_X (w := w) x m).C_mul (-(π ^ (p - 1)))
    simpa [sub_eq_add_neg] using h1.add h2
  · exact hasValueAt_X x m

/-- **Artin-Schreier substitutions are open surjective.** Over a spherically complete
algebraically closed field of characteristic exponent `p` prime, the substitution
`X_a ↦ X_a^p - π^(p-1) X_a` with `|π| < 1` maps the open unit polydisc onto itself. -/
theorem isOpenSurjective_artinSchreierSubst [IsAlgClosed P] (hp : p.Prime)
    (hsc : IsSphericallyComplete w) (a : Fin j) {π : P} (hπ : w π < 1) :
    IsOpenSurjective w (artinSchreierSubst p a π) := by
  intro z hz
  set c := π ^ (p - 1) with hc_def
  have hc : w c < 1 := by
    rw [hc_def, map_pow]
    exact pow_lt_one₀ zero_le hπ (by have := hp.two_le; omega)
  -- a root `T` of `T^p - c T - z_a`
  set f : Polynomial P := Polynomial.X ^ p - Polynomial.C c * Polynomial.X - Polynomial.C (z a)
  have h1 : (Polynomial.C c * Polynomial.X : Polynomial P).degree < (Polynomial.X ^ p : Polynomial P).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_C_mul_X_le c).trans_lt ?_
    exact_mod_cast hp.one_lt
  have hfdeg : f.degree = p := by
    have h2 : (Polynomial.X ^ p - Polynomial.C c * Polynomial.X : Polynomial P).degree = p := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
    rw [Polynomial.degree_sub_eq_left_of_degree_lt, h2]
    rw [h2]
    exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast hp.pos)
  obtain ⟨T, hT⟩ := IsAlgClosed.exists_root f (by rw [hfdeg]; exact_mod_cast hp.ne_zero)
  have hTeq : T ^ p - c * T = z a := by
    have h := hT
    simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C] at h
    exact sub_eq_zero.1 h
  have hT1 : w T < 1 := by
    by_contra hge
    have hge : 1 ≤ w T := not_lt.1 hge
    have hTp : w T ≤ w (T ^ p) := by
      rw [map_pow]
      exact le_self_pow₀ hge hp.ne_zero
    have hcT : w (c * T) < w T := by
      rw [map_mul]
      exact mul_lt_of_lt_one_left (lt_of_lt_of_le zero_lt_one hge) hc
    have heq : T ^ p = c * T + z a := by rw [← hTeq]; ring
    have hle := w.map_add (c * T) (z a)
    rw [← heq] at hle
    exact absurd (hTp.trans hle) (not_le.2 (max_lt hcT ((hz a).trans_le hge)))
  -- the point `b`, which is `z` with `z_a` replaced by `T`
  refine ⟨Function.update z a T, fun m => ?_, fun m => ?_⟩
  · by_cases hm : m = a
    · subst hm
      rw [Function.update_self]
      exact hT1
    · rw [Function.update_of_ne hm]
      exact hz m
  · have hbo : InOpenUnitPolydisc w (Function.update z a T) := fun l => by
      by_cases hl : l = a
      · subst hl
        rw [Function.update_self]
        exact hT1
      · rw [Function.update_of_ne hl]
        exact hz l
    convert hasValueAt_artinSchreierSubst (p := p) hsc a π hbo m using 1
    by_cases hm : m = a
    · simp [hm, ← hTeq, hc_def]
    · simp [hm]

end ArtinSchreier

section Tower

variable {P Q : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

/-- The members of an Artin-Schreier tower have integral coefficients. -/
theorem IsArtinSchreierTower.hasIntegralCoeffs (hp : p ≠ 0) {r : ℕ}
    {W : Fin j → MvPowerSeries (Fin j) P} (h : IsArtinSchreierTower w p r W) :
    ∀ m, HasIntegralCoeffs w (W m) := by
  induction h with
  | base V hV _ => exact hV.1
  | step r W a π V hW _ hπ hV hV0 ih =>
    intro m u
    exact LineFlows.coeff_subst_le w (hW.constantCoeff_eq_zero hp) ih
      (LineFlows.coeff_subst_le w (constantCoeff_artinSchreierSubst hp a π)
        (hasIntegralCoeffs_artinSchreierSubst a hπ.le) (hV.1 m)) u

/-- **Artin-Schreier towers are open surjective.** Over a spherically complete algebraically
closed field, the members of an Artin-Schreier tower map the open unit polydisc onto itself. -/
theorem IsArtinSchreierTower.isOpenSurjective [hp : Fact p.Prime] [IsAlgClosed P]
    (hsc : IsSphericallyComplete w) {r : ℕ} {W : Fin j → MvPowerSeries (Fin j) P}
    (h : IsArtinSchreierTower w p r W) : IsOpenSurjective w W := by
  induction h with
  | base V hV hV0 => exact hV.isOpenSurjective hsc hV0
  | step r W a π V hW _ hπ hV hV0 ih =>
    have hp0 := hp.out.ne_zero
    have hAS := (hV.isOpenSurjective hsc hV0).subst hsc
      (fun m => HasIntegralCoeffs.isUnitBounded (hV.1 m))
      (isOpenSurjective_artinSchreierSubst hp.out hsc a hπ)
      (hasIntegralCoeffs_artinSchreierSubst a hπ.le) (constantCoeff_artinSchreierSubst hp0 a π)
    exact hAS.subst hsc (fun m => HasIntegralCoeffs.isUnitBounded fun u =>
        LineFlows.coeff_subst_le w (constantCoeff_artinSchreierSubst hp0 a π)
          (hasIntegralCoeffs_artinSchreierSubst a hπ.le) (hV.1 m) u)
      ih (hW.hasIntegralCoeffs hp0) (hW.constantCoeff_eq_zero hp0)

variable [Field Q] {v : Valuation Q ℝ≥0}

/-- The translates of an automorphism of the closed unit polydisc fixing the origin at a
contractive point form an automorphism of the closed unit polydisc fixing the origin. -/
theorem IsContractiveEval.isUnitPolydiscAutomorphism_translateFamily
    {ψ : unitBoundedSubring (Fin j) w →+* Q} (hψ : IsContractiveEval v ψ)
    (g : Fin j → unitBoundedSubring (Fin j) w)
    (hg : IsUnitPolydiscAutomorphism w fun m => (g m : MvPowerSeries (Fin j) P)) :
    IsUnitPolydiscAutomorphism v (translateFamily ψ g) :=
  ⟨fun a u => hψ.hasIntegralCoeffs_translateFamily g hg.1 a u,
    fun a => by rw [constantCoeff_translateFamily, map_zero]; exact zero_lt_one,
    hψ.valuation_det_translateFamily g hg.1 hg.2.2⟩

variable [Fact p.Prime] [CharP P p] [PerfectRing P p] [CharP Q p] [IsAlgClosed Q]

/-- **Translates of towers.** The translates of an Artin-Schreier tower at a contractive point
with values in a spherically complete algebraically closed field of characteristic `p` map the
open unit polydisc onto itself. -/
theorem IsArtinSchreierTower.isOpenSurjective_translateFamily (hsc : IsSphericallyComplete v)
    {r : ℕ} {W : Fin j → MvPowerSeries (Fin j) P} (h : IsArtinSchreierTower w p r W)
    (hW : ∀ m, IsUnitBounded w (W m)) {ψ : unitBoundedSubring (Fin j) w →+* Q}
    (hψ : IsContractiveEval v ψ) :
    IsOpenSurjective v (translateFamily ψ fun m => ⟨W m, hW m⟩) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction h generalizing ψ with
  | base V hV hV0 =>
    exact (hψ.isUnitPolydiscAutomorphism_translateFamily _ hV).isOpenSurjective hsc
      (constantCoeff_translateFamily ψ _)
  | step r W a π V hWt _ hπ hV hV0 ih =>
    have hWi := hWt.hasIntegralCoeffs hp
    have hW0 := hWt.constantCoeff_eq_zero hp
    have hG1 : ∀ m, HasIntegralCoeffs w (W m) ∧ constantCoeff (W m) = 0 := fun m =>
      ⟨hWi m, hW0 m⟩
    have hG2 : ∀ m, HasIntegralCoeffs w (artinSchreierSubst p a π m) ∧
        constantCoeff (artinSchreierSubst p a π m) = 0 := fun m =>
      ⟨hasIntegralCoeffs_artinSchreierSubst a hπ.le m, constantCoeff_artinSchreierSubst hp a π m⟩
    set G1 := substBounded W hG1
    set G2 := substBounded (artinSchreierSubst p a π) hG2
    set ψ1 := ψ.comp G1
    set ψ2 := ψ1.comp G2
    have hψ1 : IsContractiveEval v ψ1 := hψ.comp_substBounded W hG1
    have hψ2 : IsContractiveEval v ψ2 := hψ1.comp_substBounded _ hG2
    set Vg : Fin j → unitBoundedSubring (Fin j) w := fun m =>
      ⟨V m, HasIntegralCoeffs.isUnitBounded (hV.1 m)⟩
    set π' := ψ1 ⟨C π, isUnitBounded_C π⟩
    have hπ' : v π' < 1 := by
      have h1 := hψ1.valuation_le ⟨C π, isUnitBounded_C π⟩
      have h2 : unitNorm w (C π : MvPowerSeries (Fin j) P) ≤ w π :=
        unitNorm_le_of_forall (w π).coe_nonneg fun t => by
          rw [coeff_C]
          split_ifs
          · exact le_rfl
          · simp
      exact_mod_cast h1.trans_lt (h2.trans_lt (by exact_mod_cast hπ))
    -- the three translates
    set TW := translateFamily ψ fun m => (⟨W m, hWi m |>.isUnitBounded⟩ :
      unitBoundedSubring (Fin j) w)
    set TV := translateFamily ψ2 Vg
    have hTW : IsOpenSurjective v TW := ih _ hψ
    have hTV : IsOpenSurjective v TV :=
      (hψ2.isUnitPolydiscAutomorphism_translateFamily Vg hV).isOpenSurjective hsc
        (constantCoeff_translateFamily ψ2 Vg)
    have hAS : IsOpenSurjective v (artinSchreierSubst p a π') :=
      isOpenSurjective_artinSchreierSubst Fact.out hsc a hπ'
    -- the chain rule
    have hX1 : (fun m => G1 ⟨X m, Singularity.isUnitBounded_X m⟩) =
        fun m => (⟨W m, hWi m |>.isUnitBounded⟩ : unitBoundedSubring (Fin j) w) := by
      funext m
      exact Subtype.ext (substBounded_X W hG1 m)
    have hX2 : ∀ m, ((G2 ⟨X m, Singularity.isUnitBounded_X m⟩ : unitBoundedSubring (Fin j) w) :
        MvPowerSeries (Fin j) P) = artinSchreierSubst p a π m := fun m =>
      substBounded_X _ hG2 m
    have hfam : (fun m => (⟨_, hW m⟩ : unitBoundedSubring (Fin j) w)) =
        fun m => G1 (G2 (Vg m)) := by
      funext m
      refine Subtype.ext ?_
      rw [coe_substBounded, coe_substBounded]
    have hAS' : translateFamily ψ1
        (fun m => substBounded _ hG2 ⟨X m, Singularity.isUnitBounded_X m⟩) =
        artinSchreierSubst p a π' :=
      funext (translateFamily_artinSchreierSubst ψ1 a π _ hX2)
    have heq : ∀ m, translateFamily ψ (fun m => (⟨_, hW m⟩ : unitBoundedSubring (Fin j) w)) m =
        MvPowerSeries.subst TW (MvPowerSeries.subst (artinSchreierSubst p a π') (TV m)) := by
      intro m
      rw [hfam, translateFamily_substBounded (p := p) ψ W hG1 (fun m => G2 (Vg m)), hX1,
        translateFamily_substBounded (p := p) ψ1 _ hG2 Vg, hAS']
    have hTVi : ∀ m, HasIntegralCoeffs v (TV m) :=
      hψ2.hasIntegralCoeffs_translateFamily Vg hV.1
    have hASi : ∀ m, HasIntegralCoeffs v (artinSchreierSubst p a π' m) :=
      hasIntegralCoeffs_artinSchreierSubst a hπ'.le
    have hAS0 : ∀ m, constantCoeff (artinSchreierSubst p a π' m) = 0 :=
      constantCoeff_artinSchreierSubst hp a π'
    have hS : IsOpenSurjective v fun m =>
        MvPowerSeries.subst (artinSchreierSubst p a π') (TV m) :=
      hTV.subst hsc (fun m => (hTVi m).isUnitBounded) hAS hASi hAS0
    have hSb : ∀ m, IsUnitBounded v
        (MvPowerSeries.subst (artinSchreierSubst p a π') (TV m)) := fun m =>
      (unitNorm_subst_le (fun l => ⟨hASi l, hAS0 l⟩) (hTVi m).isUnitBounded).1
    have hT := hS.subst hsc hSb hTW
      (hψ.hasIntegralCoeffs_translateFamily _ hWi) (constantCoeff_translateFamily ψ _)
    have hfun : translateFamily ψ (fun m => (⟨_, hW m⟩ : unitBoundedSubring (Fin j) w)) =
        fun m => MvPowerSeries.subst TW
          (MvPowerSeries.subst (artinSchreierSubst p a π') (TV m)) := funext heq
    rw [hfun]
    exact hT

end Tower

end Polydisc

end Singularity
