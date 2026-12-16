/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Automorphism
import Singularity.Flows.Proof.Model.VirtualUnique

/-!
# Integrality of the automorphism lifts

This file is part (b) of step F26-8 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one level.* of the
subsection "The descent on levels" of Section 19.3). Let `φ` and `ψ` be isometric embeddings of the
big extension `E` into a big extension `E'` which agree on `η'(K)`. The lift `τ = φ(δ)^(-1) ∘ ψ(δ)`
of `Singularity.Flows.Proof.Level.Isometric.Automorphism` turns `φ(taylor(η'(h)))` into
`ψ(taylor(η'(h)))`. Here we show that `τ` is a unit polydisc automorphism.

## Main results

* `Singularity.Model.IsVirtualCoordinates.subst_injective`: substitutions without constant terms
  are determined by their values on virtual coordinates.
* `Singularity.Model.valuation_coeff_le_one_of_pow`: in characteristic `p`, a series whose
  `p^a`-th power has integral coefficients has integral coefficients.
* `Singularity.Model.LevelTower.TaylorData.valuation_coeff_lift_le`: the lift has integral
  coefficients.
* `Singularity.Model.LevelTower.TaylorData.isUnitPolydiscAutomorphism_lift`: the lift is a unit
  polydisc automorphism.
* `Singularity.Model.LevelTower.TaylorData.exists_isUnitPolydiscAutomorphism`: an automorphism of
  `E'` fixing `η'(K)` is undone on the Taylor series of `η'(K)` by a unit polydisc automorphism
  fixing the origin.

## Proof

Write `Φ'` for the expansion of the model `S'` of the Taylor data. Its images `φ(Φ')` are virtual
coordinates over `φ ∘ η'`, and `ψ(Φ')` has the same constant terms, so the uniqueness of virtual
coordinates gives integral series `ρ` without constant terms with `φ(Φ'(h)) ∘ ρ = ψ(Φ'(h))`. On
`M` the Taylor series are `taylor(η'(h)) = c ∘ Φ'(h)`, so the two families `φ(c) ∘ τ` and
`ψ(c) ∘ ρ` agree on the virtual coordinates `φ(Φ')`, hence are equal. This uses that agreement of
substitutions in every box `p^N` is detected on the approximations of the variables by the virtual
coordinates.

Let `ε_m` be the orthonormal `p`-basis of `KK`. Its power `y = ε_m^(p^a)` lies in `KKj`, where
`taylor(y) = c ∘ tayj(y)`. Substituting `τ` gives
`(φ(ε_m) + τ_m)^(p^a) = (ψ(c) ∘ ρ) ∘ φ(tayj(y))`, which has integral coefficients. In
characteristic `p` the coefficient of `f^p` at `p u` is the `p`-th power of the coefficient of `f`
at `u`, so `τ_m` is integral.

Exchanging `φ` and `ψ` gives an integral lift `τ'` with `ψ(δ) ∘ τ' = φ(δ)`. The linear parts
satisfy `L(ψ(δ)) = L(φ(δ)) L(τ)` and `L(φ(δ)) = L(ψ(δ)) L(τ')`, and `L(φ(δ))` is invertible, so
`det L(τ') det L(τ) = 1`. Both determinants have absolute value at most `1`, so both have absolute
value `1`.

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

section Generic

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {σ τ : Type*}

/-- **Substitutions are determined on virtual coordinates.** Two families of series without
constant terms that agree after substitution into every member of a system of virtual coordinates
are equal. -/
theorem IsVirtualCoordinates.subst_injective [Fact p.Prime] [CharP P p] [Finite σ] [Finite τ]
    {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P} (hΦ : IsVirtualCoordinates p w η Φ)
    {A B : σ → MvPowerSeries τ P} (hA : ∀ i, constantCoeff (A i) = 0)
    (hB : ∀ i, constantCoeff (B i) = 0) (h : ∀ x, subst A (Φ x) = subst B (Φ x)) : A = B := by
  classical
  have hp : p.Prime := Fact.out
  have hsA := hasSubst_of_constantCoeff_zero hA
  have hsB := hasSubst_of_constantCoeff_zero hB
  funext i
  ext u
  obtain ⟨r, x, a, -, hy⟩ := hΦ.exists_boxEq_X u.degree i one_lt_two
  have hu : ∀ l, u l < p ^ u.degree := fun l =>
    lt_of_le_of_lt (Finsupp.le_degree l u) (Nat.lt_pow_self hp.one_lt)
  have hsum : subst A (∑ s, a s • Φ (x s)) = subst B (∑ s, a s • Φ (x s)) := by
    rw [← substAlgHom_apply hsA, ← substAlgHom_apply hsB, map_sum, map_sum]
    simp only [map_smul, substAlgHom_apply, h]
  rw [linExt_sum_single] at hy
  have hA' := boxEq_subst hsA hA hy
  have hB' := boxEq_subst hsB hB hy
  rw [subst_X hsA] at hA'
  rw [subst_X hsB] at hB'
  rw [← hA' u hu, ← hB' u hu, hsum]

/-- In characteristic `p`, a series whose `p^a`-th power has integral coefficients has integral
coefficients: the coefficient of `f^p` at `p u` is the `p`-th power of the coefficient of `f` at
`u`. -/
theorem valuation_coeff_le_one_of_pow [Fact p.Prime] [CharP P p] {f : MvPowerSeries σ P} (a : ℕ)
    (h : ∀ u, w (coeff u (f ^ p ^ a)) ≤ 1) (u : σ →₀ ℕ) : w (coeff u f) ≤ 1 := by
  have hp : p.Prime := Fact.out
  induction a generalizing f with
  | zero => simpa using h u
  | succ a ih =>
    refine ih fun v => ?_
    have hv := h (p • v)
    rw [pow_succ, pow_mul, ← map_frobenius_expand p hp.ne_zero, coeff_map, coeff_expand_smul,
      frobenius_def, map_pow] at hv
    exact (pow_le_one_iff_of_nonneg zero_le hp.ne_zero).1 hv

end Generic

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData) [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p]
  {v : Valuation K ℝ≥0} {s : ℕ} {E' : BigIsometricExtension k E.val} [CharP E'.Q p]
  (φ ψ : E.Q →ₐ[k] E'.Q)

omit [CharP K p] [CharP E'.Q p] in
/-- On the Taylor series of `M`, the Taylor series of `η'(h)` is the substitution of `c` into the
expansion `Φ'(h)` of the model `S'`. -/
theorem taylorK_eq_subst_c (h : Y.S'.M) : Y.taylorK h = subst Y.c (Y.S'.Φ h) := by
  refine (Y.taylor_eq ⟨_, L.η'_mem_KKj ⟨h, Y.M_eq ▸ h.2⟩⟩ (L.map_mem_KK h)).trans ?_
  congr 1
  ext I
  exact Y.coeff_tayj_η' _ h rfl I

/-- **The automorphism of the model `S'`.** Integral series `ρ` without constant terms turn
`φ(Φ'(h))` into `ψ(Φ'(h))`, and substituting the lift into `φ(c)` is substituting `ψ(c)` into `ρ`. -/
theorem exists_subst_lift_rho (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) :
    ∃ ρ : Fin n → MvPowerSeries (Fin n) E'.Q, (∀ l, constantCoeff (ρ l) = 0) ∧
      (∀ l u, E'.val (coeff u (ρ l)) ≤ 1) ∧
      (∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
        MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) ∧ ∀ f : MvPowerSeries (Fin n) E.Q,
        subst (Y.lift (φ : E.Q →+* E'.Q) ψ) (MvPowerSeries.map (φ : E.Q →+* E'.Q) (subst Y.c f)) =
          subst (fun l => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.c l))
            (subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) f)) := by
  have hδ := Y.det_linδ_ne_zero hS
  have hψ' : ∀ x, E'.val ((ψ : E.Q →+* E'.Q) x) = E.val x := hψ
  have hsτ := hasSubst_of_constantCoeff_zero (Y.constantCoeff_lift (φ : E.Q →+* E'.Q) ψ hδ)
  have hsc := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  have hc0 : ∀ (χ : E.Q →ₐ[k] E'.Q) l, constantCoeff (MvPowerSeries.map (χ : E.Q →+* E'.Q) (Y.c l)) = 0 :=
    fun χ l => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have hsφc := hasSubst_of_constantCoeff_zero (hc0 φ)
  have hsψc := hasSubst_of_constantCoeff_zero (hc0 ψ)
  have hV := Y.S'.isVirtualCoordinates
  have hΦ := hV.map φ hφ
  obtain ⟨ρ, hρ0, hρ, hρΦ⟩ := hΦ.exists_subst_eq (Y.S'.pDegreeLE hS)
    ((mapAlgHom ψ).comp Y.S'.Φ) (fun h => by
      rw [AlgHom.comp_apply, mapAlgHom_apply, constantCoeff_map, hV.constantCoeff_eq]
      exact (hφψ _).symm) (ρ := 1) (fun h u _ => by
      rw [one_mul, AlgHom.comp_apply, mapAlgHom_apply, coeff_map, hψ', AlgHom.comp_apply, hφ]
      exact hV.valuation_coeff_le h u)
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hρΦ' : ∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
      MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h) := hρΦ
  refine ⟨ρ, hρ0, hρ, hρΦ', fun f => ?_⟩
  have hAB := hΦ.subst_injective
    (A := fun l => subst (Y.lift (φ : E.Q →+* E'.Q) ψ) (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.c l)))
    (fun l => constantCoeff_subst_eq_zero hsτ (Y.constantCoeff_lift (φ : E.Q →+* E'.Q) ψ hδ) (hc0 φ l))
    (fun l => constantCoeff_subst_eq_zero hsψc (hc0 ψ) (hρ0 l)) fun h => by
      rw [AlgHom.comp_apply, mapAlgHom_apply, ← subst_comp_subst_apply hsφc hsτ, ← map_subst hsc,
        ← Y.taylorK_eq_subst_c h, Y.subst_lift_taylorK (φ : E.Q →+* E'.Q) ψ hS hδ hφψ, Y.taylorK_eq_subst_c h,
        ← subst_comp_subst_apply hsρ hsψc, hρΦ', map_subst hsc]
  rw [map_subst hsc, subst_comp_subst_apply hsφc hsτ, subst_comp_subst_apply hsρ hsψc]
  exact congrArg (fun A => subst A (MvPowerSeries.map (φ : E.Q →+* E'.Q) f)) hAB

/-- **The lift on the coordinate change `c`.** Substituting the lift into `φ(c)` is the
substitution into `φ(c)` of integral series without constant terms. -/
theorem exists_subst_lift_c (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) :
    ∃ B : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q, (∀ l, constantCoeff (B l) = 0) ∧
      (∀ l u, E'.val (coeff u (B l)) ≤ 1) ∧ ∀ f : MvPowerSeries (Fin n) E.Q,
        subst (Y.lift (φ : E.Q →+* E'.Q) ψ) (MvPowerSeries.map (φ : E.Q →+* E'.Q) (subst Y.c f)) =
          subst B (MvPowerSeries.map (φ : E.Q →+* E'.Q) f) := by
  have hψ' : ∀ x, E'.val ((ψ : E.Q →+* E'.Q) x) = E.val x := hψ
  have hc0 : ∀ l, constantCoeff (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.c l)) = 0 :=
    fun l => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have hsψc := hasSubst_of_constantCoeff_zero hc0
  obtain ⟨ρ, hρ0, hρ, -, hρc⟩ := Y.exists_subst_lift_rho φ ψ hS hφ hψ hφψ
  refine ⟨fun l => subst (fun l' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.c l')) (ρ l),
    fun l => constantCoeff_subst_eq_zero hsψc hc0 (hρ0 l),
    fun l u => LineFlows.coeff_subst_le E'.val hc0
      (fun l' u' => by rw [coeff_map, hψ']; exact Y.valuation_coeff_c_le l' u') (hρ l) u,
    fun f => ?_⟩
  rw [hρc, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hρ0) hsψc]

/-- **The lift is integral.** The lift `τ = φ(δ)^(-1) ∘ ψ(δ)` has coefficients of absolute value at
most `1`. -/
theorem valuation_coeff_lift_le (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h))
    (a : Fin n ⊕ Fin 0) (u : Fin n ⊕ Fin 0 →₀ ℕ) :
    E'.val (coeff u (Y.lift (φ : E.Q →+* E'.Q) ψ a)) ≤ 1 := by
  obtain ⟨B, hB0, hB, hτB⟩ := Y.exists_subst_lift_c φ ψ hS hφ hψ hφψ
  have hsτ := hasSubst_of_constantCoeff_zero (Y.constantCoeff_lift (φ : E.Q →+* E'.Q) ψ (Y.det_linδ_ne_zero hS))
  have hε : E.val (Y.ε a : E.Q) = 1 := Y.isOrthonormalPBasis_ε.2 a
  have hφ' : ∀ x, E'.val ((φ : E.Q →+* E'.Q) x) = E.val x := hφ
  let y : L.KKj := ⟨(Y.ε a : E.Q) ^ p ^ S.a, L.pow_mem_KKj (Y.ε a).2⟩
  have hy : Y.taylor (Y.ε a ^ p ^ S.a) = subst Y.c (Y.tayj y) := by
    rw [← Y.taylor_eq y (L.KKj_le_KK y.2)]
    congr 1
  have key : (C ((φ : E.Q →+* E'.Q) (Y.ε a : E.Q)) + Y.lift (φ : E.Q →+* E'.Q) ψ a) ^ p ^ S.a =
      subst B (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.tayj y)) := by
    rw [← hτB, ← hy]
    simp only [map_pow, Y.taylor_ε, map_add, map_C, map_X, subst_pow hsτ, subst_add hsτ,
      subst_C, subst_X hsτ]
  have hint : ∀ u, E'.val (coeff u ((C ((φ : E.Q →+* E'.Q) (Y.ε a : E.Q)) + Y.lift (φ : E.Q →+* E'.Q) ψ a) ^ p ^ S.a)) ≤ 1 :=
    fun u => by
      rw [key]
      refine LineFlows.coeff_subst_le E'.val hB0 hB (fun u => ?_) u
      rw [coeff_map, hφ']
      refine (Y.valuation_coeff_tayj_le y u).trans (le_of_eq ?_)
      change E.val ((Y.ε a : E.Q) ^ p ^ S.a) = 1
      rw [map_pow, hε, one_pow]
  have h1 := valuation_coeff_le_one_of_pow S.a hint u
  have hsub : Y.lift (φ : E.Q →+* E'.Q) ψ a = (C ((φ : E.Q →+* E'.Q) (Y.ε a : E.Q)) + Y.lift (φ : E.Q →+* E'.Q) ψ a) - C ((φ : E.Q →+* E'.Q) (Y.ε a : E.Q)) := by
    ring
  rw [hsub, map_sub]
  refine (Valuation.map_sub _ _ _).trans (max_le h1 ?_)
  rw [coeff_C]
  split_ifs
  · rw [hφ', hε]
  · rw [map_zero]
    exact zero_le

/-- The linear part of a family of series. -/
abbrev linPart {F : Type*} [Field F] (τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) F) :
    Matrix (Fin n ⊕ Fin 0) (Fin n ⊕ Fin 0) F :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)

omit hp [CharP K p] [CharP P p] [PerfectRing P p] [CharP E'.Q p] in
/-- The linear part of `ψ(δ)` is the linear part of `φ(δ)` times the linear part of the lift. -/
theorem linδ_map_eq_mul (hδ : Y.linδ.det ≠ 0) (φ ψ : E.Q →+* E'.Q) :
    Y.linδ.map ψ = Y.linδ.map φ * linPart (Y.lift (φ : E.Q →+* E'.Q) ψ) := by
  ext a b
  rw [Matrix.map_apply, linδ, Matrix.of_apply, ← coeff_map, ← Y.subst_lift_δ φ ψ hδ a,
    Polydisc.coeff_single_subst (Y.constantCoeff_lift (φ : E.Q →+* E'.Q) ψ hδ), Matrix.mul_apply]
  simp [coeff_map]

/-- **The determinant of the lift.** The linear part of the lift has a determinant of absolute
value `1`. -/
theorem valuation_det_lift (hS : StateFrame k p v t s) (hφ : ∀ x, E'.val (φ x) = E.val x)
    (hψ : ∀ x, E'.val (ψ x) = E.val x) (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) :
    E'.val (linPart (Y.lift (φ : E.Q →+* E'.Q) ψ)).det = 1 := by
  have hδ := Y.det_linδ_ne_zero hS
  have h2 := Y.linδ_map_eq_mul hδ (ψ : E.Q →+* E'.Q) φ
  rw [Y.linδ_map_eq_mul hδ (φ : E.Q →+* E'.Q) ψ, Matrix.mul_assoc] at h2
  have hdet := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hD : (Y.linδ.map (φ : E.Q →+* E'.Q)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 hδ
  have hprod := mul_left_cancel₀ hD (hdet.symm.trans (mul_one _).symm)
  have hle : ∀ (φ ψ : E.Q →ₐ[k] E'.Q), (∀ x, E'.val (φ x) = E.val x) →
      (∀ x, E'.val (ψ x) = E.val x) → (∀ h, φ (L.η' h) = ψ (L.η' h)) →
      E'.val (linPart (Y.lift (φ : E.Q →+* E'.Q) ψ)).det ≤ 1 := fun φ ψ hφ hψ hφψ =>
    LineFlows.valuation_det_le_one E'.val fun a b => Y.valuation_coeff_lift_le φ ψ hS hφ hψ hφψ a _
  refine le_antisymm (hle φ ψ hφ hψ hφψ) ?_
  calc (1 : ℝ≥0) = E'.val (linPart (Y.lift (φ : E.Q →+* E'.Q) ψ)).det * E'.val (linPart (Y.lift (ψ : E.Q →+* E'.Q) φ)).det := by
        rw [← map_mul, hprod, map_one]
    _ ≤ E'.val (linPart (Y.lift (φ : E.Q →+* E'.Q) ψ)).det * 1 :=
        mul_le_mul_of_nonneg_left (hle ψ φ hψ hφ fun h => (hφψ h).symm) zero_le
    _ = _ := mul_one _

/-- **The lift is a unit polydisc automorphism.** -/
theorem isUnitPolydiscAutomorphism_lift (hS : StateFrame k p v t s)
    (hφ : ∀ x, E'.val (φ x) = E.val x) (hψ : ∀ x, E'.val (ψ x) = E.val x)
    (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) :
    IsUnitPolydiscAutomorphism E'.val (Y.lift (φ : E.Q →+* E'.Q) ψ) :=
  ⟨Y.valuation_coeff_lift_le φ ψ hS hφ hψ hφψ, fun a => by
    rw [Y.constantCoeff_lift (φ : E.Q →+* E'.Q) ψ (Y.det_linδ_ne_zero hS), map_zero]
    exact zero_lt_one, Y.valuation_det_lift φ ψ hS hφ hψ hφψ⟩

omit [CharP E'.Q p] in
/-- **Automorphisms fixing `η'(K)` on its Taylor series** (part (b) of step F26-8). An isometric
automorphism `g` of a big extension `E'` fixing `η'(K)` is undone on the Taylor series of `η'(K)`
by a unit polydisc automorphism fixing the origin. -/
theorem exists_isUnitPolydiscAutomorphism (hS : StateFrame k p v t s)
    (E' : BigIsometricExtension k E.val) (g : E'.Q ≃ₐ[k] E'.Q)
    (hg : IsIsometryFixing E'.val (Set.range fun h => E'.i (L.η' h)) g) :
    ∃ τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q,
      IsUnitPolydiscAutomorphism E'.val τ ∧ (∀ m, constantCoeff (τ m) = 0) ∧
      ∀ h, subst τ (MvPowerSeries.map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q))
          (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩)) =
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩) := by
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p := charP_of_injective_ringHom (E'.i : E.Q →+* E'.Q).injective p
  have hδ := Y.det_linδ_ne_zero hS
  let φ : E.Q →ₐ[k] E'.Q := (g : E'.Q →ₐ[k] E'.Q).comp E'.i
  have hφψ : ∀ h, φ (L.η' h) = E'.i (L.η' h) := fun h => hg.2 _ ⟨h, rfl⟩
  have hφ : ∀ x, E'.val (φ x) = E.val x := fun x => (hg.1 _).trans (E'.val_i x)
  have hφg : ((φ : E.Q →ₐ[k] E'.Q) : E.Q →+* E'.Q) =
      (g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q) := RingHom.ext fun _ => rfl
  rw [← hφg]
  exact ⟨Y.lift (φ : E.Q →+* E'.Q) E'.i,
    Y.isUnitPolydiscAutomorphism_lift φ E'.i hS hφ E'.val_i hφψ,
    Y.constantCoeff_lift (φ : E.Q →+* E'.Q) _ hδ,
    Y.subst_lift_taylorK (φ : E.Q →+* E'.Q) _ hS hδ hφψ⟩

end TaylorData

end LevelTower

end Model

end Singularity
