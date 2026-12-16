/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.IsometricDefs
import Singularity.Flows.Proof.Level.Isometric.TaylorMap
import Mathlib.Algebra.CharP.Subring

/-!
# The Taylor formula at the generic point

This file is part 2 of step F26-2 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.ExistsTaylorData`. A level tower `L` evaluates the series over `P` in `n`
variables bounded on the closed unit polydisc at a generic point `ξ` of the big extension `E`, and
the field `KKj` contains these values and has the orthonormal `p`-basis `εj = ξ(X)`. Its Taylor
map `tayj : KKj → E[[X]]` enters the Taylor data of the input
`Singularity.Model.ExistsIsometricLevel` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3). Here it is computed on the values of `ξ`: the Taylor
expansion at the generic point is the expansion of the series,

`tayj(ξ(f)) = ∑_I ξ(D^(I) f) X^I`,

where `D^(I)` is the divided derivative of order `I`.

## Main definitions

* `Singularity.hasseRingHom`: the ring map `f ↦ ∑_I D^(I) f Y^I` from `R[[X]]` to `R[[X]][[Y]]`.
* `Singularity.unitBoundedSubring`: the series bounded on the closed unit polydisc, a subring.
* `Singularity.Model.LevelTower.tayj`: the Taylor map of `KKj` for the `p`-basis `εj`, with values
  in power series over `E`.

## Main results

* `Singularity.sumFlatten_hasseSeries`: the series `∑_I D^(I) f Y^I` is `f(X + Y)`.
* `Singularity.valuation_coeff_hasseDeriv_le`: the coefficients of `D^(I) f` are at most the
  coefficients of `f`, so divided derivatives of bounded series are bounded.
* `Singularity.eq_sum_pthRootPart`: over a perfect ring of characteristic `p`, every series is
  `∑_c g_c^p X^c` with `c ∈ {0, …, p - 1}^n`; bounded series have bounded `g_c`.
* `Singularity.Model.LevelTower.coeff_tayj_ξ`: the coefficient of `X^I` in `tayj(ξ(f))` is
  `ξ(D^(I) f)`.

## Proof

The map `f ↦ ∑_I D^(I) f Y^I` is a ring map, since after flattening the variables it is the
substitution `f ↦ f(X + Y)`. It preserves boundedness on the unit polydisc, since binomial
coefficients have value at most `1`. Followed by `ξ` on coefficients it is a ring map `β` from the
bounded series to `E[[X]]` with constant terms `ξ` and `β(X_i) = ξ(X_i) + X_i`. The same holds for
`α = tayj ∘ ξ`. The bounded series are generated over their `p`-th powers by the variables, since
`P` is perfect: `f = ∑_c g_c^p X^c` with `g_c = ∑_u (a_{pu + c})^(1/p) X^u`. So `α = β` by the
uniqueness of maps to power series of item F26-2, part 1.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

section Hasse

open Polydisc

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- The series `∑_I D^(I) f Y^I` in new variables `Y` whose coefficient of `Y^I` is the divided
derivative of order `I` of `f`. -/
def hasseSeries (f : MvPowerSeries σ R) : MvPowerSeries σ (MvPowerSeries σ R) :=
  fun I => hasseDeriv I f

theorem coeff_hasseSeries (f : MvPowerSeries σ R) (I : σ →₀ ℕ) :
    coeff I (hasseSeries f) = hasseDeriv I f :=
  rfl

/-- After flattening the variables, `∑_I D^(I) f Y^I` is `f(X + Y)`, with `Y` indexed by `inl`
and `X` by `inr`. -/
theorem sumFlatten_hasseSeries (f : MvPowerSeries σ R) :
    sumFlatten (hasseSeries f) =
      subst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) f := by
  ext n
  obtain ⟨⟨I, J⟩, rfl⟩ := (sumSplit σ σ).symm.surjective n
  rw [coeff_subst_X_inl_add_X_inr, coeff_sumFlatten, AddEquiv.apply_symm_apply]
  dsimp only
  rw [coeff_hasseSeries, coeff_hasseDeriv, add_comm J I]
  simp_rw [add_comm (J _) (I _)]

omit [Fintype σ] in
/-- Flattening the variables is injective. -/
theorem sumFlatten_injective {τ : Type*} :
    Function.Injective (sumFlatten (σ := σ) (τ := τ) (R := R)) := by
  intro F G h
  ext I J
  simpa [coeff_sumFlatten] using congrArg (coeff ((sumSplit σ τ).symm (I, J))) h

theorem hasSubst_X_inl_add_X_inr :
    HasSubst (fun s => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) :=
  hasSubst_of_constantCoeff_zero fun s => by simp

theorem sumFlatten_hasseSeries_eq_substAlgHom (f : MvPowerSeries σ R) :
    sumFlatten (hasseSeries f) = substAlgHom hasSubst_X_inl_add_X_inr f := by
  rw [sumFlatten_hasseSeries, substAlgHom_apply]

/-- The ring map `f ↦ ∑_I D^(I) f Y^I` from `R[[X]]` to `R[[X]][[Y]]`. -/
def hasseRingHom : MvPowerSeries σ R →+* MvPowerSeries σ (MvPowerSeries σ R) where
  toFun := hasseSeries
  map_one' := sumFlatten_injective <| by
    simp only [sumFlatten_hasseSeries_eq_substAlgHom, map_one]
  map_mul' f g := sumFlatten_injective <| by
    simp only [sumFlatten_hasseSeries_eq_substAlgHom, map_mul]
  map_zero' := sumFlatten_injective <| by
    simp only [sumFlatten_hasseSeries_eq_substAlgHom, map_zero]
  map_add' f g := sumFlatten_injective <| by
    simp only [sumFlatten_hasseSeries_eq_substAlgHom, map_add]

theorem hasseRingHom_apply (f : MvPowerSeries σ R) : hasseRingHom f = hasseSeries f :=
  rfl

/-- The divided derivatives of `X_i` are `X_i` and `1`: `∑_I D^(I) X_i Y^I = X_i + Y_i`. -/
theorem hasseRingHom_X (i : σ) : hasseRingHom (X i : MvPowerSeries σ R) = C (X i) + X i := by
  refine sumFlatten_injective ?_
  rw [hasseRingHom_apply, sumFlatten_hasseSeries, subst_X hasSubst_X_inl_add_X_inr, map_add,
    sumFlatten_C_X, sumFlatten_X, add_comm]

end Hasse

section Bounded

open Polydisc

variable {σ P : Type*} [Fintype σ] [Field P] (w : Valuation P ℝ≥0)

/-- The coefficients of a divided derivative are at most the coefficients of the series:
`|(D^(I) f)_J| ≤ |f_(J + I)|`. -/
theorem valuation_coeff_hasseDeriv_le (I J : σ →₀ ℕ) (f : MvPowerSeries σ P) :
    w (coeff J (hasseDeriv I f)) ≤ w (coeff (J + I) f) := by
  have h : ∀ m : ℕ, w (m : P) ≤ 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (w.map_add _ _).trans (max_le ih w.map_one.le)
  rw [coeff_hasseDeriv, map_mul, map_prod]
  exact mul_le_of_le_one_left zero_le (Finset.prod_le_one fun _ _ => h _)

variable {w}

/-- Divided derivatives of series bounded on the closed unit polydisc are bounded. -/
theorem isUnitBounded_hasseDeriv {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (I : σ →₀ ℕ) : IsUnitBounded w (hasseDeriv I f) := by
  unfold IsUnitBounded IsGaussBounded at hf ⊢
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, fun J => ?_⟩
  have h := hM (J + I)
  rw [gaussTerm_one] at h ⊢
  exact (NNReal.coe_le_coe.mpr (valuation_coeff_hasseDeriv_le w I J f)).trans h

omit [Fintype σ] in
/-- The variables are bounded on the closed unit polydisc. -/
theorem isUnitBounded_X (i : σ) : IsUnitBounded w (X i : MvPowerSeries σ P) := by
  have h := isGaussBounded_coe (v := seminormOfValuation w (RingHom.id P)) (fun _ => one_pos)
    (MvPolynomial.X i : MvPolynomial σ P)
  rwa [MvPolynomial.coe_X] at h

variable (σ w)

/-- The series over `P` bounded on the closed unit polydisc for `w`, a subring of `P[[X]]`. -/
def unitBoundedSubring : Subring (MvPowerSeries σ P) :=
  gaussBounded (seminormOfValuation w (RingHom.id P)) (isNonarchimedean_seminormOfValuation w) 1
    fun _ => one_pos

variable {σ w}

omit [Fintype σ] in
theorem mem_unitBoundedSubring {f : MvPowerSeries σ P} :
    f ∈ unitBoundedSubring σ w ↔ IsUnitBounded w f :=
  Iff.rfl

end Bounded

section Decomposition

open Polydisc

variable {σ P : Type*} [Fintype σ] [DecidableEq σ] [Field P] {w : Valuation P ℝ≥0} {p : ℕ}
  [Fact p.Prime] [CharP P p] [PerfectRing P p]

omit [Fintype σ] [DecidableEq σ] [Fact p.Prime] [PerfectRing P p] in
theorem charP_unitBoundedSubring : CharP (unitBoundedSubring σ w) p :=
  have : CharP (MvPowerSeries σ P) p :=
    charP_of_injective_ringHom (C_injective (σ := σ) (R := P)) p
  CharP.subring' (MvPowerSeries σ P) p _

/-- The exponent `c ∈ {0, …, p - 1}^σ` as a finitely supported function. -/
def finExponent (c : σ → Fin p) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (c l : ℕ)

omit [DecidableEq σ] [Fact p.Prime] [CharP P p] [PerfectRing P p] in
theorem prod_X_pow_finExponent (c : σ → Fin p) :
    ∏ l, (X l : MvPowerSeries σ P) ^ (c l : ℕ) = monomial (finExponent c) 1 := by
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one, finExponent, Finsupp.equivFunOnFinite_symm_eq_sum]

variable (p) in
/-- The part `g_c = ∑_u (a_{pu + c})^(1/p) X^u` of a series `f = ∑_u a_u X^u` over a perfect ring,
so that `f = ∑_c g_c^p X^c`. -/
def pthRootPart (c : σ → Fin p) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun u => (frobeniusEquiv P p).symm (coeff (p • u + finExponent c) f)

variable (p) in
/-- The series `∑_u a_{pu + c} X^u` of the coefficients of `f = ∑_u a_u X^u` with exponents
`c` modulo `p`. -/
def coeffPart (c : σ → Fin p) (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun u => coeff (p • u + finExponent c) f

omit [DecidableEq σ] [Fact p.Prime] [CharP P p] [PerfectRing P p] in
theorem coeff_coeffPart (c : σ → Fin p) (f : MvPowerSeries σ P) (u : σ →₀ ℕ) :
    coeff u (coeffPart p c f) = coeff (p • u + finExponent c) f :=
  rfl

omit [DecidableEq σ] in
theorem coeff_pthRootPart (c : σ → Fin p) (f : MvPowerSeries σ P) (u : σ →₀ ℕ) :
    coeff u (pthRootPart p c f) = (frobeniusEquiv P p).symm (coeff (p • u + finExponent c) f) :=
  rfl

omit [DecidableEq σ] in
theorem pthRootPart_pow (c : σ → Fin p) (f : MvPowerSeries σ P) :
    pthRootPart p c f ^ p = expand p (Fact.out : p.Prime).ne_zero (coeffPart p c f) := by
  rw [← map_frobenius_expand p (Fact.out : p.Prime).ne_zero, map_expand]
  refine congrArg (expand p (Fact.out : p.Prime).ne_zero) ?_
  ext u
  rw [coeff_map, coeff_pthRootPart, frobenius_apply_frobeniusEquiv_symm, coeff_coeffPart]

/-- **The decomposition over the `p`-th powers.** Over a perfect ring of characteristic `p` every
series is `f = ∑_c g_c^p X^c`, with `c ∈ {0, …, p - 1}^σ` and `g_c` the part `pthRootPart p c f`. -/
theorem eq_sum_pthRootPart (f : MvPowerSeries σ P) :
    f = ∑ c : σ → Fin p, pthRootPart p c f ^ p * ∏ l, (X l : MvPowerSeries σ P) ^ (c l : ℕ) := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  simp_rw [prod_X_pow_finExponent]
  ext m
  rw [map_sum]
  set r : σ → Fin p := fun l => ⟨m l % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩ with hr_def
  set q : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => m l / p with hq_def
  have hr : p • q + finExponent r = m := by
    ext l
    simp [hq_def, hr_def, finExponent, Nat.div_add_mod]
  rw [Finset.sum_eq_single r]
  · rw [coeff_mul_monomial, ite_eq_left (le_add_self.trans_eq hr), mul_one,
      tsub_eq_of_eq_add hr.symm, pthRootPart_pow, coeff_expand_smul, coeff_coeffPart, hr]
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    rw [coeff_mul_monomial]
    split_ifs with hle
    · rw [mul_one, pthRootPart_pow]
      refine coeff_expand_of_not_dvd p hp0 _ (i := l) fun hdvd => hl (Fin.ext ?_)
      have hcl : (c l : ℕ) ≤ m l := by simpa [finExponent] using Finsupp.le_def.mp hle l
      have h := (Nat.modEq_iff_dvd' hcl).mpr (by simpa [finExponent] using hdvd)
      unfold Nat.ModEq at h
      rw [Nat.mod_eq_of_lt (c l).isLt] at h
      simp [hr_def, h]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ r) h

omit [Fintype σ] [DecidableEq σ] [CharP P p] [PerfectRing P p] in
variable (p) in
theorem valuation_le_max_pow (w : Valuation P ℝ≥0) (b : P) :
    w b ≤ max 1 (w (b ^ p)) := by
  rcases le_or_gt (w b) 1 with h | h
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    rw [map_pow]
    exact le_self_pow₀ h.le (Fact.out : p.Prime).ne_zero

omit [DecidableEq σ] in
/-- The parts `g_c` of a series bounded on the closed unit polydisc are bounded. -/
theorem isUnitBounded_pthRootPart (c : σ → Fin p) {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    IsUnitBounded w (pthRootPart p c f) := by
  unfold IsUnitBounded IsGaussBounded at hf ⊢
  obtain ⟨M, hM⟩ := hf
  refine ⟨max 1 M, fun u => ?_⟩
  have h := hM (p • u + finExponent c)
  rw [gaussTerm_one] at h ⊢
  have key := valuation_le_max_pow p w ((frobeniusEquiv P p).symm (coeff (p • u + finExponent c) f))
  rw [frobeniusEquiv_symm_pow_p] at key
  rw [coeff_pthRootPart]
  calc (w ((frobeniusEquiv P p).symm (coeff (p • u + finExponent c) f)) : ℝ)
      ≤ ((max 1 (w (coeff (p • u + finExponent c) f)) : ℝ≥0) : ℝ) := by exact_mod_cast key
    _ ≤ max 1 M := by
      rw [NNReal.coe_max, NNReal.coe_one]
      exact max_le_max le_rfl h

/-- Over a perfect field of characteristic `p`, the series bounded on the closed unit polydisc are
generated over their `p`-th powers by the variables. -/
theorem mem_frobeniusAdjoin_unitBoundedSubring [CharP (unitBoundedSubring σ w) p]
    (f : unitBoundedSubring σ w) :
    f ∈ frobeniusAdjoin p fun l => (⟨X l, isUnitBounded_X l⟩ : unitBoundedSubring σ w) := by
  refine mem_frobeniusAdjoin.mpr
    ⟨fun c => ⟨pthRootPart p c f.1, isUnitBounded_pthRootPart c f.2⟩, Subtype.ext ?_⟩
  change (unitBoundedSubring σ w).subtype f = (unitBoundedSubring σ w).subtype _
  simp only [map_sum, map_mul, map_pow, taylorMonomial, map_prod, Subring.coe_subtype]
  exact eq_sum_pthRootPart f.1

end Decomposition

section HasseBounded

open Polydisc

variable {σ P : Type*} [Fintype σ] [Field P] {w : Valuation P ℝ≥0}

/-- The underlying function of `Singularity.hasseUnitBounded`. -/
def hasseUnitBoundedFun (f : unitBoundedSubring σ w) : MvPowerSeries σ (unitBoundedSubring σ w) :=
  fun I => ⟨hasseDeriv I f.1, isUnitBounded_hasseDeriv f.2 I⟩

omit [Fintype σ] in
theorem map_subtype_injective :
    Function.Injective (MvPowerSeries.map (σ := σ) (unitBoundedSubring σ w).subtype) := by
  intro F G h
  refine MvPowerSeries.ext fun I => ?_
  exact Subtype.ext (by simpa only [coeff_map, Subring.coe_subtype] using congrArg (coeff I) h)

theorem map_subtype_hasseUnitBoundedFun (f : unitBoundedSubring σ w) :
    MvPowerSeries.map (unitBoundedSubring σ w).subtype (hasseUnitBoundedFun f) =
      hasseRingHom f.1 := by
  ext I
  rw [coeff_map]
  rfl

/-- The ring map `f ↦ ∑_I D^(I) f Y^I` on the series bounded on the closed unit polydisc. -/
def hasseUnitBounded : unitBoundedSubring σ w →+* MvPowerSeries σ (unitBoundedSubring σ w) where
  toFun := hasseUnitBoundedFun
  map_one' := map_subtype_injective <| by
    simp only [map_subtype_hasseUnitBoundedFun, Subring.coe_one, map_one]
  map_mul' f g := map_subtype_injective <| by
    simp only [map_subtype_hasseUnitBoundedFun, Subring.coe_mul, map_mul]
  map_zero' := map_subtype_injective <| by
    simp only [map_subtype_hasseUnitBoundedFun, Subring.coe_zero, map_zero]
  map_add' f g := map_subtype_injective <| by
    simp only [map_subtype_hasseUnitBoundedFun, Subring.coe_add, map_add]

theorem coeff_hasseUnitBounded (f : unitBoundedSubring σ w) (I : σ →₀ ℕ) :
    coeff I (hasseUnitBounded f) = ⟨hasseDeriv I f.1, isUnitBounded_hasseDeriv f.2 I⟩ :=
  rfl

theorem constantCoeff_hasseUnitBounded (f : unitBoundedSubring σ w) :
    constantCoeff (hasseUnitBounded f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hasseUnitBounded]
  exact Subtype.ext (hasseDeriv_zero _)

theorem hasseUnitBounded_X (i : σ) :
    hasseUnitBounded (⟨X i, isUnitBounded_X i⟩ : unitBoundedSubring σ w) =
      C ⟨X i, isUnitBounded_X i⟩ + X i := by
  refine map_subtype_injective ?_
  rw [map_add, map_C, map_X]
  exact (map_subtype_hasseUnitBoundedFun ⟨X i, isUnitBounded_X i⟩).trans (hasseRingHom_X i)

end HasseBounded

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

/-- The evaluation `ξ` at the generic point of a level tower as a ring map on the series bounded
on the closed unit polydisc. -/
def ξHom : unitBoundedSubring (Fin n) w →+* E.Q where
  toFun f := L.ξ ⟨f.1, f.2⟩
  map_one' := (L.ξ_C 1 ⟨1, (unitBoundedSubring (Fin n) w).one_mem⟩ (map_one C).symm).trans
    (map_one E.i)
  map_mul' f g := L.ξ_mul ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f * g).1, (f * g).2⟩ rfl
  map_zero' := (L.ξ_C 0 ⟨0, (unitBoundedSubring (Fin n) w).zero_mem⟩ (map_zero C).symm).trans
    (map_zero E.i)
  map_add' f g := L.ξ_add ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f + g).1, (f + g).2⟩ rfl

theorem ξHom_apply (f : unitBoundedSubring (Fin n) w) : L.ξHom f = L.ξ ⟨f.1, f.2⟩ :=
  rfl

theorem ξ_congr {f g : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}} (h : f.1 = g.1) :
    L.ξ f = L.ξ g :=
  congrArg L.ξ (Subtype.ext h)

/-- The evaluation `ξ` as a ring map to `KKj`. -/
def ξHomKKj : unitBoundedSubring (Fin n) w →+* L.KKj :=
  L.ξHom.codRestrict L.KKj fun _ => L.ξ_mem_KKj _

theorem coe_ξHomKKj (f : unitBoundedSubring (Fin n) w) : (L.ξHomKKj f : E.Q) = L.ξHom f :=
  rfl

theorem ξHom_X (i : Fin n) : L.ξHom ⟨X i, isUnitBounded_X i⟩ = L.εj i :=
  (L.εj_eq i _ rfl).symm

theorem ξHomKKj_X (i : Fin n) : L.ξHomKKj ⟨X i, isUnitBounded_X i⟩ = L.εj i :=
  Subtype.ext (L.ξHom_X i)

variable [hp : Fact p.Prime]

theorem charP_KKj : CharP L.KKj p :=
  (expChar_prime_iff (R := L.KKj) hp.out).mp inferInstance

/-- The Taylor map `KKj → E[[X]]` of the orthonormal `p`-basis `εj` of `KKj`, with values in power
series over `E`. -/
def tayj : L.KKj →+* MvPowerSeries (Fin n) E.Q :=
  haveI := L.charP_KKj
  (L.isOrthonormalPBasis_εj.1.1.isRingPBasis).taylorMap L.KKj.subtype

/-- The Taylor map of `KKj` has constant terms the identity. -/
theorem constantCoeff_tayj (x : L.KKj) : constantCoeff (L.tayj x) = x :=
  haveI := L.charP_KKj
  (L.isOrthonormalPBasis_εj.1.1.isRingPBasis).constantCoeff_taylorMap L.KKj.subtype x

/-- The Taylor map of `KKj` sends `εj_m` to `εj_m + X_m`. -/
theorem tayj_εj (m : Fin n) : L.tayj (L.εj m) = C (L.εj m : E.Q) + X m :=
  haveI := L.charP_KKj
  (L.isOrthonormalPBasis_εj.1.1.isRingPBasis).taylorMap_coord L.KKj.subtype m

/-- The coefficients of the Taylor map of `KKj` are at most the absolute value. -/
theorem valuation_coeff_tayj_le (x : L.KKj) (u : Fin n →₀ ℕ) :
    E.val (coeff u (L.tayj x)) ≤ E.val x :=
  haveI := L.charP_KKj
  (L.isOrthonormalPBasis_εj.1.1.isRingPBasis).valuation_coeff_taylorMap_le L.KKj.subtype
    L.isOrthonormalPBasis_εj x u

variable [CharP P p] [PerfectRing P p]

/-- The Taylor map of `KKj` after `ξ` is the expansion `f ↦ ∑_I ξ(D^(I) f) X^I`. -/
theorem tayj_comp_ξHomKKj :
    L.tayj.comp L.ξHomKKj = (MvPowerSeries.map L.ξHom).comp hasseUnitBounded := by
  have := L.charP_KKj
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP (unitBoundedSubring (Fin n) w) p := charP_unitBoundedSubring
  refine ringHom_mvPowerSeries_ext_of_mem mem_frobeniusAdjoin_unitBoundedSubring (fun f => ?_)
    fun i => ?_
  · change constantCoeff (L.tayj (L.ξHomKKj f)) =
      constantCoeff (MvPowerSeries.map L.ξHom (hasseUnitBounded f))
    rw [L.constantCoeff_tayj, constantCoeff_map, constantCoeff_hasseUnitBounded, L.coe_ξHomKKj]
  · change L.tayj (L.ξHomKKj ⟨X i, isUnitBounded_X i⟩) =
      MvPowerSeries.map L.ξHom (hasseUnitBounded ⟨X i, isUnitBounded_X i⟩)
    rw [L.ξHomKKj_X, L.tayj_εj, hasseUnitBounded_X, map_add, map_C, map_X, L.ξHom_X]

/-- **The Taylor formula at the generic point.** The coefficient of `X^I` in the Taylor expansion
`tayj(ξ(f))` of the value of a bounded series `f` is the value `ξ(D^(I) f)` of its divided
derivative of order `I`. -/
theorem coeff_tayj_ξ (f g : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f})
    (I : Fin n →₀ ℕ) (hg : g.1 = hasseDeriv I f.1) :
    coeff I (L.tayj ⟨L.ξ f, L.ξ_mem_KKj f⟩) = L.ξ g := by
  have h := congrArg (coeff I) (DFunLike.congr_fun L.tayj_comp_ξHomKKj ⟨f.1, f.2⟩)
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_map, coeff_hasseUnitBounded,
    ξHom_apply] at h
  refine h.trans (L.ξ_congr ?_)
  exact hg.symm

end LevelTower

end Model

end Singularity
