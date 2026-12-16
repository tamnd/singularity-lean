/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OrderCongruence
import Singularity.Flows.Proof.Level.Isometric.TaylorModel

/-!
# Automorphism lifts on the Taylor series of `η'(K)`

This file is the second half of part (a) of step F26-8 of item F26 of the plan for Statement F
(issue #1434), the step `Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one
level.* of the subsection "The descent on levels" of Section 19.3). Let `g` be an automorphism of a
big extension `E'` fixing `η'(K)`. The automorphism is undone on the Taylor series of `η'(K)` by the
substitution of explicit series `τ` without constant terms.

Write `δ_m = Φ(t_m) - η'(t_m)` for the Taylor series of the state frame `t`, without their constant
terms. The series `τ = g(δ)^(-1) ∘ δ` are built with the formal inverse function theorem. This
needs the linear part of `δ` to be invertible, which is the main point of this part.

## Main results

* `Singularity.Model.LevelTower.TaylorData.det_linδ_ne_zero`: the linear part of `δ` is invertible.
* `Singularity.Model.LevelTower.TaylorData.subst_lift_taylorK`: the substitution of
  `τ = φ(δ)^(-1) ∘ ψ(δ)` turns `φ(taylor(η'(h)))` into `ψ(taylor(η'(h)))` when `φ` and `ψ` agree on
  `η'(K)`.
* `Singularity.Model.LevelTower.TaylorData.eq_lift`: the series `τ` are the only ones with this
  property on the `δ_m`.
* `Singularity.Model.LevelTower.TaylorData.exists_subst_taylor`: an automorphism fixing `η'(K)` is
  undone on the Taylor series of `η'(K)` by a substitution without constant terms.

## Proof

Suppose a vector `d ≠ 0` is killed by the linear part of `δ`. Put
`D(x) = ∑_b d_b coeff_(e_b) (taylor x)` for `x ∈ KK`. It is a derivation, so it vanishes on a
subfield, and it kills all `p`-th powers. On `K` it kills `k` (the expansion `Φ` is a `k`-algebra
map) and the `t_m` (the choice of `d`), hence all of `K`, since `K = k K^p[t]` for the separating
transcendence basis `t`. Here the derivation is encoded as the agreement of the ring maps
`x ↦ taylor(x)(d T)` and `x ↦ x` modulo `T^2`, and the subfield is
`Singularity.congrSubfield` of `Singularity.Flows.Proof.Level.Isometric.OrderCongruence`.

Next `D` kills the `p`-basis `εj` of `KKj`. Indeed `taylor = c ∘ tayj` on `KKj`, so
`D(εj_l) = ∑_b d_b coeff_(e_b)(c_l) =: d'_l`. For `h ∈ M`, `tayj(η'(h))` is the expansion `Φ'(h)` of
the model `S'`, and `D(η'(h)) = 0` gives `∑_l coeff_(e_l)(Φ'(h)) d'_l = 0`. The virtual coordinates
of `S'` at `N = 1` write each `X_l` as a combination of the `Φ'(h)` up to degree `p - 1`, so
`d' = 0`. Hence `D` kills `KKj`, and `KK = KKj ⊔ η'(K)`. Then `d_b = D(ε_b) = 0` for the `p`-basis
`ε` of `KK` with `taylor(ε_b) = ε_b + X_b`, a contradiction.

The argument uses only exact identities and no norm bounds. When `s < j` the linear parts of the
rows of `c` may be dependent, but they enter only through `D(εj_l)`, which vanishes for the reason
above.

For the lift, `τ` has constant terms `0` and turns `φ(δ)` into `ψ(δ)`. The two ring maps
`h ↦ φ(taylor(η'(h)))(τ)` and `h ↦ ψ(taylor(η'(h)))` have the same constant terms and agree on `k`
and on the `t_m`, so they are equal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Algebra

open scoped Matrix

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData)

/-- The Taylor series of `η'(K)`, as a ring map of `K`. -/
def taylorK : K →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  Y.taylor.comp ((L.η' : K →+* E.Q).codRestrict L.KK L.map_mem_KK)

theorem taylorK_apply (h : K) : Y.taylorK h = Y.taylor ⟨L.η' h, L.map_mem_KK h⟩ :=
  rfl

theorem constantCoeff_taylorK (h : K) : constantCoeff (Y.taylorK h) = L.η' h :=
  Y.constantCoeff_taylor _

/-- The Taylor series of the image of `k` are constant, since `Φ` is a `k`-algebra map. -/
theorem taylorK_algebraMap (c : k) :
    Y.taylorK (algebraMap k K c) = C (L.η' (algebraMap k K c)) := by
  rw [taylorK_apply, Y.taylor_map, Y.Φ.commutes, MvPowerSeries.algebraMap_apply, subst_C,
    L.η'.commutes]

/-- The series `δ_m = Φ(t_m) - η'(t_m)` in the tangent variables. -/
def δ (a : Fin n ⊕ Fin 0) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q :=
  Y.taylorK (t (Equiv.sumEmpty (Fin n) (Fin 0) a)) -
    C (L.η' (t (Equiv.sumEmpty (Fin n) (Fin 0) a)))

theorem constantCoeff_δ (a : Fin n ⊕ Fin 0) : constantCoeff (Y.δ a) = 0 := by
  rw [δ, map_sub, constantCoeff_taylorK, constantCoeff_C, sub_self]

theorem taylorK_t (m : Fin n) :
    Y.taylorK (t m) = C (L.η' (t m)) + Y.δ ((Equiv.sumEmpty (Fin n) (Fin 0)).symm m) := by
  rw [δ, Equiv.apply_symm_apply]
  ring

/-- The linear part of `δ`. -/
def linδ : Matrix (Fin n ⊕ Fin 0) (Fin n ⊕ Fin 0) E.Q :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (Y.δ a)

section Lift

variable {F : Type*} [Field F] (φ ψ : E.Q →+* F)

/-- The inverse of `φ(δ)` for substitution. -/
def δInv (a : Fin n ⊕ Fin 0) : MvPowerSeries (Fin n ⊕ Fin 0) F :=
  Polydisc.inverseLinear (Y.linδ.map φ)⁻¹ (fun b => MvPowerSeries.map φ (Y.δ b)) a

theorem δInv_spec (hδ : Y.linδ.det ≠ 0) :
    (∀ a, constantCoeff (Y.δInv φ a) = 0) ∧
      (∀ a, subst (Y.δInv φ) (MvPowerSeries.map φ (Y.δ a)) = X a) ∧
      ∀ a, subst (fun b => MvPowerSeries.map φ (Y.δ b)) (Y.δInv φ a) = X a := by
  classical
  have hdet : IsUnit (Y.linδ.map φ).det := by
    rw [isUnit_iff_ne_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero φ).2 hδ
  refine Polydisc.inverseLinear_spec (Matrix.mul_nonsing_inv _ hdet)
    (Matrix.nonsing_inv_mul _ hdet) fun a => ?_
  have h := Polydisc.two_le_order_sub_linear (MvPowerSeries.map φ (Y.δ a))
  rw [constantCoeff_map, constantCoeff_δ, map_zero, map_zero, sub_zero] at h
  convert h using 3
  simp [Polydisc.linearSubst, linδ, coeff_map]

/-- The lift `τ = φ(δ)^(-1) ∘ ψ(δ)`. -/
def lift (a : Fin n ⊕ Fin 0) : MvPowerSeries (Fin n ⊕ Fin 0) F :=
  subst (fun b => MvPowerSeries.map ψ (Y.δ b)) (Y.δInv φ a)

theorem hasSubst_map_δ : HasSubst fun b => MvPowerSeries.map ψ (Y.δ b) :=
  hasSubst_of_constantCoeff_zero fun b => by rw [constantCoeff_map, constantCoeff_δ, map_zero]

theorem constantCoeff_lift (hδ : Y.linδ.det ≠ 0) (a : Fin n ⊕ Fin 0) :
    constantCoeff (Y.lift φ ψ a) = 0 :=
  constantCoeff_subst_eq_zero (Y.hasSubst_map_δ ψ)
    (fun b => by rw [constantCoeff_map, constantCoeff_δ, map_zero]) ((Y.δInv_spec φ hδ).1 a)

/-- The lift turns `φ(δ)` into `ψ(δ)`. -/
theorem subst_lift_δ (hδ : Y.linδ.det ≠ 0) (a : Fin n ⊕ Fin 0) :
    subst (Y.lift φ ψ) (MvPowerSeries.map φ (Y.δ a)) = MvPowerSeries.map ψ (Y.δ a) := by
  have hI := hasSubst_of_constantCoeff_zero (Y.δInv_spec φ hδ).1
  have hl : Y.lift φ ψ = fun a =>
      subst (fun b => MvPowerSeries.map ψ (Y.δ b)) (Y.δInv φ a) := rfl
  rw [hl, ← subst_comp_subst_apply hI (Y.hasSubst_map_δ ψ), (Y.δInv_spec φ hδ).2.1 a,
    subst_X (Y.hasSubst_map_δ ψ)]

/-- **Uniqueness of the lift.** Series without constant terms turning `φ(δ)` into `ψ(δ)` are the
lift. -/
theorem eq_lift (hδ : Y.linδ.det ≠ 0) {τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) F}
    (hτ0 : ∀ a, constantCoeff (τ a) = 0)
    (hτ : ∀ a, subst τ (MvPowerSeries.map φ (Y.δ a)) = MvPowerSeries.map ψ (Y.δ a)) :
    τ = Y.lift φ ψ := by
  have hs := hasSubst_of_constantCoeff_zero hτ0
  have hφ := Y.hasSubst_map_δ φ
  funext a
  have h := subst_comp_subst_apply hφ hs (Y.δInv φ a)
  rw [(Y.δInv_spec φ hδ).2.2 a, subst_X hs] at h
  rw [h]
  simp only [hτ]
  rfl

end Lift

variable [hp : Fact p.Prime]

/-- The Taylor map of `KKj` in the Taylor data is the one of the level tower. -/
theorem tayj_eq : Y.tayj = L.tayj := by
  have := L.charP_KKj
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  exact L.isOrthonormalPBasis_εj.1.1.isRingPBasis.ringHom_mvPowerSeries_ext
    (fun x => by rw [Y.constantCoeff_tayj, L.constantCoeff_tayj])
    fun m => by rw [Y.tayj_εj, L.tayj_εj]

/-- On `M` the Taylor map of `KKj` is the expansion `Φ'` of the model `S'`. -/
theorem coeff_tayj_η' [CharP P p] [PerfectRing P p] (h : S.M) (h' : Y.S'.M) (hh : (h' : K) = h)
    (I : Fin n →₀ ℕ) :
    coeff I (Y.tayj ⟨L.η' h, L.η'_mem_KKj h⟩) = coeff I (Y.S'.Φ h') := by
  let f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} :=
    ⟨_, isUnitBounded_hasseDeriv (S.isVirtualCoordinates.isGaussBounded h) I⟩
  rw [Y.tayj_eq, ← L.ΦM_apply, L.coeff_ΦM h I f rfl, Y.coeff_Φ h h' I f hh rfl]

variable [CharP K p] {v : Valuation K ℝ≥0} {s : ℕ}

/-- A vector killed by the linear part of `δ` gives a derivative along it that vanishes on `K`. -/
theorem sum_coeff_taylorK_mul_eq_zero (hS : StateFrame k p v t s)
    {d : Fin n ⊕ Fin 0 → E.Q} (hd : Y.linδ *ᵥ d = 0) (h : K) :
    ∑ b, coeff (Finsupp.single b 1) (Y.taylorK h) * d b = 0 := by
  classical
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have := hS.isSeparable
  have hB := isPBasis_of_algebraicIndependent (p := p) hS.isTranscendenceBasis.1
  have hmem := sub_mem_orderIdeal_of_isPBasis hB (N := 2)
    (α := (directionHom d).comp Y.taylorK)
    (β := (C : E.Q →+* MvPowerSeries Unit E.Q).comp (L.η' : K →+* E.Q))
    (fun x => by
      simp only [RingHom.comp_apply, constantCoeff_directionHom, constantCoeff_taylorK,
        constantCoeff_C, RingHom.coe_coe])
    (fun c => by
      simp only [RingHom.comp_apply, taylorK_algebraMap, directionHom_apply, subst_C,
        RingHom.coe_coe, sub_self]
      exact zero_mem _)
    (fun m => by
      refine (directionHom_sub_C_mem_iff d (Y.constantCoeff_taylorK (t m))).2 ?_
      have h1 := congrFun hd ((Equiv.sumEmpty (Fin n) (Fin 0)).symm m)
      simp only [Matrix.mulVec, dotProduct, linδ, Matrix.of_apply, Pi.zero_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [taylorK_t, map_add, coeff_C, ite_eq_right (by simp), zero_add]) h
  exact (directionHom_sub_C_mem_iff d (Y.constantCoeff_taylorK h)).1 hmem

/-- The derivative along a vector killed by the linear part of `δ` vanishes on the rows of the
coordinate change `c`, by the virtual coordinates of `S'` at `N = 1`. -/
theorem sum_coeff_c_mul_eq_zero [CharP P p] [PerfectRing P p] (hS : StateFrame k p v t s)
    {d : Fin n ⊕ Fin 0 → E.Q} (hd : Y.linδ *ᵥ d = 0) (l : Fin n) :
    ∑ b, coeff (Finsupp.single b 1) (Y.c l) * d b = 0 := by
  classical
  obtain ⟨d', hd'⟩ : ∃ d' : Fin n → E.Q,
      ∀ l, d' l = ∑ b, coeff (Finsupp.single b 1) (Y.c l) * d b := ⟨_, fun _ => rfl⟩
  have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  -- the derivative of `Φ'(h)` along `d'` vanishes
  have hM : ∀ h' : Y.S'.M, ∑ l, coeff (Finsupp.single l 1) (Y.S'.Φ h') * d' l = 0 := by
    intro h'
    have hh : (h' : K) ∈ S.M := Y.M_eq ▸ h'.2
    have h0 := Y.sum_coeff_taylorK_mul_eq_zero hS hd h'
    rw [taylorK_apply, Y.taylor_eq ⟨L.η' h', L.η'_mem_KKj ⟨h', hh⟩⟩ (L.map_mem_KK h')] at h0
    simp only [Polydisc.coeff_single_subst Y.constantCoeff_c, Finset.sum_mul] at h0
    rw [Finset.sum_comm] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Y.coeff_tayj_η' ⟨h', hh⟩ h' rfl, hd' l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  obtain ⟨r, hs, a, -, hsum⟩ := Y.S'.isVirtualCoordinates.exists_sum 1 l 2 one_lt_two
  have hlin : ∀ l', ∑ i, a i * coeff (Finsupp.single l' 1) (Y.S'.Φ (hs i)) =
      if l' = l then 1 else 0 := by
    intro l'
    have h := hsum (Finsupp.single l' 1) fun i => by
      rw [pow_one]
      exact lt_of_le_of_lt (by simp [Finsupp.single_apply]; split_ifs <;> omega) hp.out.one_lt
    rw [map_sum, coeff_X] at h
    simp only [coeff_smul, Finsupp.single_left_inj one_ne_zero] at h
    exact h
  have key : d' l = ∑ i, a i * ∑ l', coeff (Finsupp.single l' 1) (Y.S'.Φ (hs i)) * d' l' := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hlin, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [← hd' l, key]
  exact Finset.sum_eq_zero fun i _ => by rw [hM, mul_zero]

/-- **The linear part of `δ` is invertible.** -/
theorem det_linδ_ne_zero [CharP P p] [PerfectRing P p] (hS : StateFrame k p v t s) :
    Y.linδ.det ≠ 0 := by
  classical
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have := L.charP_KKj
  intro hdet
  obtain ⟨d, hd0, hd⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set α : L.KK →+* MvPowerSeries Unit E.Q := (directionHom d).comp Y.taylor
  set β : L.KK →+* MvPowerSeries Unit E.Q := (C : E.Q →+* MvPowerSeries Unit E.Q).comp L.KK.subtype
  set A := congrSubfield α β (orderIdeal Unit E.Q 2)
  have hA : ∀ x : L.KK, x ∈ A ↔ ∑ b, coeff (Finsupp.single b 1) (Y.taylor x) * d b = 0 :=
    fun x => directionHom_sub_C_mem_iff d (Y.constantCoeff_taylor x)
  -- `A` contains `KKj`
  have hKKj : ∀ y : L.KKj, (⟨y, L.KKj_le_KK y.2⟩ : L.KK) ∈ A := by
    have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
    refine mem_of_mem_frobeniusAdjoin (p := p) L.isOrthonormalPBasis_εj.1.1.isRingPBasis.mem
      ((congrSubfield (α.comp (Subfield.inclusion L.KKj_le_KK))
        (β.comp (Subfield.inclusion L.KKj_le_KK)) (orderIdeal Unit E.Q 2)).toSubring)
      (fun l => ?_) (fun y => pow_mem_congrSubfield le_rfl ?_)
    · refine (hA _).2 ?_
      change ∑ b, coeff (Finsupp.single b 1)
        (Y.taylor ⟨(L.εj l : E.Q), L.KKj_le_KK (L.εj l).2⟩) * d b = 0
      rw [Y.taylor_eq (L.εj l) (L.KKj_le_KK (L.εj l).2), Y.tayj_εj, subst_add hc, subst_C,
        subst_X hc]
      simp only [map_add, coeff_C, ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero), zero_add]
      exact Y.sum_coeff_c_mul_eq_zero hS hd l
    · rw [mem_congrSubfield, mem_orderIdeal_one, map_sub, sub_eq_zero]
      simp only [α, β, RingHom.comp_apply, constantCoeff_directionHom, constantCoeff_taylor,
        constantCoeff_C]
      rfl
  -- `A` contains `η'(K)`
  have hK : ∀ h : K, (⟨L.η' h, L.map_mem_KK h⟩ : L.KK) ∈ A := fun h =>
    (hA _).2 (Y.sum_coeff_taylorK_mul_eq_zero hS hd h)
  -- hence `A` is everything
  have hle : L.KKj ⊔ L.η'.fieldRange.toSubfield ≤ A.map L.KK.subtype := by
    refine sup_le (fun y hy => ⟨⟨y, L.KKj_le_KK hy⟩, hKKj ⟨y, hy⟩, rfl⟩) fun y hy => ?_
    obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    exact ⟨_, hK h, rfl⟩
  have hall : ∀ x : L.KK, x ∈ A := fun x => by
    have hx : (x : E.Q) ∈ L.KKj ⊔ L.η'.fieldRange.toSubfield := L.KK_eq ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hle hx
    exact (Subtype.ext hyx : y = x) ▸ hy
  refine hd0 (funext fun b => ?_)
  have h := (hA _).1 (hall (Y.ε b))
  rw [Y.taylor_ε] at h
  simpa [coeff_C, coeff_X, Finsupp.single_left_inj one_ne_zero] using h


section LiftTaylor

variable {F : Type*} [Field F] (φ ψ : E.Q →+* F)

/-- **The lift on the Taylor series of `η'(K)`.** If `φ` and `ψ` agree on `η'(K)`, the lift turns
`φ(taylor(η'(h)))` into `ψ(taylor(η'(h)))` for every `h ∈ K`. -/
theorem subst_lift_taylorK [CharP F p] (hS : StateFrame k p v t s) (hδ : Y.linδ.det ≠ 0)
    (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) (h : K) :
    subst (Y.lift φ ψ) (MvPowerSeries.map φ (Y.taylorK h)) =
      MvPowerSeries.map ψ (Y.taylorK h) := by
  classical
  have := hS.isSeparable
  have hB := isPBasis_of_algebraicIndependent (p := p) hS.isTranscendenceBasis.1
  have hs : HasSubst (Y.lift φ ψ) := hasSubst_of_constantCoeff_zero (Y.constantCoeff_lift φ ψ hδ)
  have hαβ : (substAlgHom hs).toRingHom.comp ((MvPowerSeries.map φ).comp Y.taylorK) =
      (MvPowerSeries.map ψ).comp Y.taylorK := by
    refine ringHom_ext_of_isPBasis hB (fun x => ?_) (fun c => ?_) fun m => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        constantCoeff_subst_of_constantCoeff_zero hs (Y.constantCoeff_lift φ ψ hδ),
        constantCoeff_map, constantCoeff_taylorK, hφψ]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        taylorK_algebraMap, map_C, subst_C, hφψ]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        taylorK_t, map_add, map_C, subst_C, Y.subst_lift_δ φ ψ hδ, hφψ]
  have h' := congrArg (fun f => f h) hαβ
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substAlgHom_apply] using h'

end LiftTaylor

/-- **Automorphisms fixing `η'(K)` on its Taylor series** (part (a) of step F26-8). An automorphism
`g` of a big extension `E'` fixing `η'(K)` is undone on the Taylor series of `η'(K)` by the
substitution of series without constant terms. -/
theorem exists_subst_taylor [CharP P p] [PerfectRing P p] (hS : StateFrame k p v t s)
    (E' : BigIsometricExtension k E.val) (g : E'.Q ≃ₐ[k] E'.Q)
    (hg : IsIsometryFixing E'.val (Set.range fun h => E'.i (L.η' h)) g) :
    ∃ τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q, (∀ m, constantCoeff (τ m) = 0) ∧
      ∀ h, subst τ (MvPowerSeries.map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q))
          (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩)) =
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩) := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p :=
    charP_of_injective_ringHom (E'.i : E.Q →+* E'.Q).injective p
  have hδ := Y.det_linδ_ne_zero hS
  set φ : E.Q →+* E'.Q := (g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q)
  exact ⟨Y.lift φ E'.i, Y.constantCoeff_lift φ _ hδ,
    Y.subst_lift_taylorK φ _ hS hδ fun h => hg.2 _ ⟨h, rfl⟩⟩

end TaylorData

end LevelTower

end Model

end Singularity