/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# Translates of bounded series at a point

This file is part c of step F26-9 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.TaylorDataProjectionSurjective`. The base series of Taylor data are the
translates `W(x + X) - W(x)` of the quotient coordinates `W` at the generic point `x` of the level.
Here the translates are set up for an arbitrary point, given as a ring map `ψ` from the series
bounded on the closed unit polydisc to a field, and they are computed along an Artin-Schreier
tower.

## Main definitions

* `Singularity.Polydisc.substBounded`: substitution of a family with integral coefficients and
  constant terms `0`, as a ring map on the bounded series.
* `Singularity.Polydisc.translate`: the ring map `f ↦ ∑_I ψ(D^(I) f) X^I`, the expansion
  `f(x + X)` at the point `x` given by `ψ`.
* `Singularity.Polydisc.translateFamily`: the translates `f(x + X) - f(x)` of a family.
* `Singularity.Polydisc.IsContractiveEval`: the point `ψ` is contractive, `|ψ(f)| ≤ |f|`, and
  `|ψ(f)|` is at least the absolute value of the constant term of `f`.

## Main results

* `Singularity.Polydisc.ringHom_unitBounded_ext`: two ring maps from the bounded series to power
  series with the same constant terms that agree on the variables are equal.
* `Singularity.Polydisc.translate_substBounded`: **the chain rule**,
  `f(G)(x + X) = f(G(x) + (G(x + X) - G(x)))`.
* `Singularity.Polydisc.translateFamily_artinSchreierSubst`: the translates of an Artin-Schreier
  substitution are the Artin-Schreier substitution itself.
* `Singularity.Polydisc.valuation_det_translateFamily`: the linear part of the translates of a
  unit polydisc automorphism at a contractive point has determinant of absolute value `1`.

## Proof

All maps here are ring maps on the bounded series with values in power series, and such maps are
determined by their constant terms and their values on the variables
(`Singularity.ringHom_mvPowerSeries_ext_of_mem`), since over a perfect field the bounded series
are generated over their `p`-th powers by the variables. For the chain rule both sides have
constant terms `ψ(f(G))`, and both send `X_m` to `G_m(x + X)`. In characteristic `p` the
translate of `X_a^p - π^(p-1) X_a` is `(x_a + X_a)^p - π^(p-1) (x_a + X_a) - (x_a^p - π^(p-1) x_a)
= X_a^p - π^(p-1) X_a`. The linear coefficients of the translates are the values `ψ(∂_b τ_a)`, so
their determinant is the value of the Jacobian determinant, a series with integral coefficients
whose constant term has absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Integral

variable {σ P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The series with integral coefficients, a subring. -/
def integralSubring : Subring (MvPowerSeries σ P) where
  carrier := {f | HasIntegralCoeffs w f}
  mul_mem' ha hb := HasIntegralCoeffs.mul ha hb
  one_mem' := HasIntegralCoeffs.one
  add_mem' {a b} ha hb u := by
    rw [map_add]
    exact (w.map_add _ _).trans (max_le (ha u) (hb u))
  zero_mem' u := by simp
  neg_mem' {a} ha u := by
    rw [map_neg, Valuation.map_neg]
    exact ha u

variable {w}

/-- The determinant of a matrix of series with integral coefficients has integral
coefficients. -/
theorem hasIntegralCoeffs_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (MvPowerSeries σ P)} (hM : ∀ a b, HasIntegralCoeffs w (M a b)) :
    HasIntegralCoeffs w M.det := by
  let N : Matrix ι ι (integralSubring (σ := σ) w) := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have h : (integralSubring (σ := σ) w).subtype N.det = M.det := by
    rw [RingHom.map_det]
    rfl
  rw [← h]
  exact (N.det).2

/-- A series with integral coefficients has sup norm at most `1`. -/
theorem HasIntegralCoeffs.unitNorm_le_one {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) :
    unitNorm w f ≤ 1 :=
  unitNorm_le_of_forall zero_le_one fun t => by exact_mod_cast hf t

/-- A bounded series with sup norm at most `1` has integral coefficients. -/
theorem IsUnitBounded.hasIntegralCoeffs {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (h : unitNorm w f ≤ 1) : HasIntegralCoeffs w f := fun t => by
  have := (hf.coeff_le t).trans h
  exact_mod_cast this

end Integral

section Subst

variable {σ τ P : Type*} [Fintype σ] [Field P] {w : Valuation P ℝ≥0}

/-- Substitution of a family `G` with integral coefficients and constant terms `0`, as a ring map
on the series bounded on the closed unit polydisc. -/
def substBounded (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) :
    unitBoundedSubring σ w →+* unitBoundedSubring τ w :=
  ((substAlgHom (hasSubst_of_constantCoeff_zero fun m => (hG m).2)).toRingHom.comp
    (unitBoundedSubring σ w).subtype).codRestrict _ fun f => by
    have h := (unitNorm_subst_le hG f.2).1
    rw [← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun m => (hG m).2)] at h
    exact h

theorem coe_substBounded (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) (f : unitBoundedSubring σ w) :
    (substBounded G hG f : MvPowerSeries τ P) = subst G f.1 := by
  show substAlgHom (hasSubst_of_constantCoeff_zero fun m => (hG m).2) f.1 = _
  rw [coe_substAlgHom]

theorem substBounded_X (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) (m : σ) :
    (substBounded G hG ⟨X m, Singularity.isUnitBounded_X m⟩ : MvPowerSeries τ P) = G m := by
  rw [coe_substBounded, subst_X (hasSubst_of_constantCoeff_zero fun m => (hG m).2)]

/-- Substitution keeps constant terms. -/
theorem constantCoeff_substBounded (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) (f : unitBoundedSubring σ w) :
    constantCoeff (substBounded G hG f : MvPowerSeries τ P) = constantCoeff f.1 := by
  rw [coe_substBounded, constantCoeff_subst_of_constantCoeff_zero
    (hasSubst_of_constantCoeff_zero fun m => (hG m).2) fun m => (hG m).2]

end Subst

section Translate

variable {σ P Q : Type*} [Fintype σ] [Field P] {w : Valuation P ℝ≥0} [CommRing Q]

/-- The translate at the point `ψ`: the ring map `f ↦ ∑_I ψ(D^(I) f) X^I`, which is `f(x + X)`
when `ψ` is the value at `x`. -/
def translate (ψ : unitBoundedSubring σ w →+* Q) : unitBoundedSubring σ w →+* MvPowerSeries σ Q :=
  (MvPowerSeries.map ψ).comp hasseUnitBounded

theorem coeff_translate (ψ : unitBoundedSubring σ w →+* Q) (f : unitBoundedSubring σ w)
    (I : σ →₀ ℕ) :
    coeff I (translate ψ f) = ψ ⟨hasseDeriv I f.1, isUnitBounded_hasseDeriv f.2 I⟩ := by
  rw [translate, RingHom.comp_apply, coeff_map, coeff_hasseUnitBounded]

/-- The constant term of the translate is the value. -/
theorem constantCoeff_translate (ψ : unitBoundedSubring σ w →+* Q) (f : unitBoundedSubring σ w) :
    constantCoeff (translate ψ f) = ψ f := by
  rw [translate, RingHom.comp_apply, constantCoeff_map, constantCoeff_hasseUnitBounded]

/-- The translate of a variable: `X_i ↦ x_i + X_i`. -/
theorem translate_X (ψ : unitBoundedSubring σ w →+* Q) (i : σ) :
    translate ψ ⟨X i, Singularity.isUnitBounded_X i⟩ =
      C (ψ ⟨X i, Singularity.isUnitBounded_X i⟩) + X i := by
  rw [translate, RingHom.comp_apply, hasseUnitBounded_X, map_add, map_C, map_X]

/-- The translate of a constant is the constant. -/
theorem translate_C (ψ : unitBoundedSubring σ w →+* Q) (c : P) :
    translate ψ ⟨C c, isUnitBounded_C c⟩ = C (ψ ⟨C c, isUnitBounded_C c⟩) := by
  classical
  ext I
  rw [coeff_translate]
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_C]
    exact congrArg ψ (Subtype.ext (hasseDeriv_zero _))
  · have h0 : (⟨hasseDeriv I (C c), isUnitBounded_hasseDeriv (isUnitBounded_C c) I⟩ :
        unitBoundedSubring σ w) = 0 := by
      refine Subtype.ext (MvPowerSeries.ext fun J => ?_)
      have hJ : J + I ≠ 0 := fun h => hI (add_eq_zero.1 h).2
      rw [coeff_hasseDeriv, coeff_C, ite_eq_right_iff.2 fun h => absurd h hJ, mul_zero]
      rfl
    rw [h0, map_zero, coeff_C, ite_eq_right_iff.2 fun h => absurd h hI]

/-- Translates at `φ ∘ ψ` are the images of the translates at `ψ`. -/
theorem translate_comp {Q' : Type*} [CommRing Q'] (φ : Q →+* Q')
    (ψ : unitBoundedSubring σ w →+* Q) (f : unitBoundedSubring σ w) :
    translate (φ.comp ψ) f = MvPowerSeries.map φ (translate ψ f) := by
  ext I
  rw [coeff_map, coeff_translate, coeff_translate, RingHom.comp_apply]

/-- The translates `g_m(x + X) - g_m(x)` of a family `g`, with constant terms `0`. -/
def translateFamily {ι : Type*} (ψ : unitBoundedSubring σ w →+* Q)
    (g : ι → unitBoundedSubring σ w) (m : ι) : MvPowerSeries σ Q :=
  translate ψ (g m) - C (ψ (g m))

theorem constantCoeff_translateFamily {ι : Type*} (ψ : unitBoundedSubring σ w →+* Q)
    (g : ι → unitBoundedSubring σ w) (m : ι) : constantCoeff (translateFamily ψ g m) = 0 := by
  rw [translateFamily, map_sub, constantCoeff_translate, constantCoeff_C, sub_self]

theorem hasSubst_translateFamily {ι : Type*} [Finite ι] (ψ : unitBoundedSubring σ w →+* Q)
    (g : ι → unitBoundedSubring σ w) : HasSubst (translateFamily ψ g) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_translateFamily ψ g)

theorem coeff_translateFamily {ι : Type*} (ψ : unitBoundedSubring σ w →+* Q)
    (g : ι → unitBoundedSubring σ w) (m : ι) {I : σ →₀ ℕ} (hI : I ≠ 0) :
    coeff I (translateFamily ψ g m) =
      ψ ⟨hasseDeriv I (g m).1, isUnitBounded_hasseDeriv (g m).2 I⟩ := by
  classical
  rw [translateFamily, map_sub, coeff_translate, coeff_C, ite_eq_right_iff.2 fun h => absurd h hI,
    sub_zero]

theorem translateFamily_comp {ι Q' : Type*} [CommRing Q'] (φ : Q →+* Q')
    (ψ : unitBoundedSubring σ w →+* Q) (g : ι → unitBoundedSubring σ w) (m : ι) :
    translateFamily (φ.comp ψ) g m = MvPowerSeries.map φ (translateFamily ψ g m) := by
  rw [translateFamily, translateFamily, translate_comp, map_sub, map_C, RingHom.comp_apply]

end Translate

section Chain

variable {σ τ P Q : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [Field P]
  {w : Valuation P ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p] [CommRing Q]
  [CharP Q p]

include p

omit [Fintype τ] in
/-- **Uniqueness.** Two ring maps from the bounded series to power series with the same constant
terms that agree on the variables are equal. -/
theorem ringHom_unitBounded_ext {α β : unitBoundedSubring σ w →+* MvPowerSeries τ Q}
    (h0 : ∀ f, constantCoeff (α f) = constantCoeff (β f))
    (h1 : ∀ i, α ⟨X i, Singularity.isUnitBounded_X i⟩ = β ⟨X i, Singularity.isUnitBounded_X i⟩) :
    α = β :=
  have : CharP (unitBoundedSubring σ w) p := charP_unitBoundedSubring
  ringHom_mvPowerSeries_ext_of_mem (p := p) mem_frobeniusAdjoin_unitBoundedSubring h0 h1

/-- **The chain rule.** For a family `G` with integral coefficients and constant terms `0`, the
translate of `f(G)` at `x` is the translate of `f` at `G(x)` composed with the translates
`G(x + X) - G(x)`. -/
theorem translate_substBounded (ψ : unitBoundedSubring τ w →+* Q) (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) (f : unitBoundedSubring σ w) :
    translate ψ (substBounded G hG f) =
      subst (translateFamily ψ fun m => substBounded G hG ⟨X m, Singularity.isUnitBounded_X m⟩)
        (translate (ψ.comp (substBounded G hG)) f) := by
  set D := translateFamily ψ fun m => substBounded G hG ⟨X m, Singularity.isUnitBounded_X m⟩
  have hD : HasSubst D := hasSubst_translateFamily ψ _
  have hD0 : ∀ m, constantCoeff (D m) = 0 := constantCoeff_translateFamily ψ _
  have key : (translate ψ).comp (substBounded G hG) =
      (substAlgHom hD).toRingHom.comp (translate (ψ.comp (substBounded G hG))) := by
    refine ringHom_unitBounded_ext (p := p) (fun f => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [constantCoeff_translate, constantCoeff_subst_of_constantCoeff_zero hD hD0,
        constantCoeff_translate, RingHom.comp_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [translate_X, subst_add hD, subst_C, subst_X hD]
      simp only [D, translateFamily, RingHom.comp_apply]
      ring
  have h := DFunLike.congr_fun key f
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] at h
  exact h

/-- The chain rule for the translates of families: the translates of `G'(G)` are the translates of
`G'` at `G(x)` composed with the translates of `G`. -/
theorem translateFamily_substBounded {ι : Type*} (ψ : unitBoundedSubring τ w →+* Q)
    (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0)
    (g : ι → unitBoundedSubring σ w) (m : ι) :
    translateFamily ψ (fun m => substBounded G hG (g m)) m =
      subst (translateFamily ψ fun m => substBounded G hG ⟨X m, Singularity.isUnitBounded_X m⟩)
        (translateFamily (ψ.comp (substBounded G hG)) g m) := by
  rw [translateFamily, translateFamily, translate_substBounded (p := p),
    subst_sub (hasSubst_translateFamily ψ _), subst_C, RingHom.comp_apply]

end Chain

section ArtinSchreier

variable {j : ℕ} {P Q : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [Fact p.Prime]
  [Field Q] [CharP Q p]

/-- **Translates of an Artin-Schreier substitution.** In characteristic `p` the translates of
`X_a ↦ X_a^p - π^(p-1) X_a` at every point are the same substitution with `π` replaced by its
value. -/
theorem translateFamily_artinSchreierSubst (ψ : unitBoundedSubring (Fin j) w →+* Q) (a : Fin j)
    (π : P) (g : Fin j → unitBoundedSubring (Fin j) w)
    (hg : ∀ m, (g m : MvPowerSeries (Fin j) P) = artinSchreierSubst p a π m) (m : Fin j) :
    translateFamily ψ g m = artinSchreierSubst p a (ψ ⟨C π, isUnitBounded_C π⟩) m := by
  have : CharP (MvPowerSeries (Fin j) Q) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin j) (R := Q)) p
  set x : unitBoundedSubring (Fin j) w := ⟨X m, Singularity.isUnitBounded_X m⟩
  set c : unitBoundedSubring (Fin j) w := ⟨C π, isUnitBounded_C π⟩
  by_cases hm : m = a
  · have e : g m = x ^ p - c ^ (p - 1) * x := by
      refine Subtype.ext ?_
      rw [hg]
      simp [x, c, artinSchreierSubst, hm, map_pow]
    have hA : artinSchreierSubst p a (ψ c) m = X m ^ p - C (ψ c ^ (p - 1)) * X m := by
      simp [artinSchreierSubst, hm]
    rw [hA, translateFamily, e, map_sub, map_mul, map_pow, map_pow,
      translate_X, translate_C, add_pow_char, ← map_pow, map_sub, map_mul, map_pow, map_pow]
    rw [map_sub, map_mul, map_pow]
    simp only [x, c, map_pow]
    ring
  · have e : g m = x := by
      refine Subtype.ext ?_
      rw [hg]
      simp [x, artinSchreierSubst, hm]
    have hA : artinSchreierSubst p a (ψ c) m = X m := by
      simp [artinSchreierSubst, hm]
    rw [hA, translateFamily, e, translate_X]
    ring

end ArtinSchreier

section Contractive

variable {σ P Q : Type*} [Fintype σ] [Field P] {w : Valuation P ℝ≥0} [Field Q]
  (v : Valuation Q ℝ≥0)

/-- The point `ψ` is contractive: `|ψ(f)|` is at most the sup norm of `f` and at least the
absolute value of the constant term of `f`. Values at a generic point are contractive, and so are
their compositions with substitutions. -/
structure IsContractiveEval (ψ : unitBoundedSubring σ w →+* Q) : Prop where
  valuation_le : ∀ f, (v (ψ f) : ℝ) ≤ unitNorm w f.1
  le_valuation : ∀ f, w (constantCoeff f.1) ≤ v (ψ f)

variable {v}

/-- A contractive point composed with a substitution is contractive. -/
theorem IsContractiveEval.comp_substBounded {τ : Type*} {ψ : unitBoundedSubring τ w →+* Q}
    (hψ : IsContractiveEval v ψ) (G : σ → MvPowerSeries τ P)
    (hG : ∀ m, HasIntegralCoeffs w (G m) ∧ constantCoeff (G m) = 0) :
    IsContractiveEval v (ψ.comp (substBounded G hG)) where
  valuation_le f := by
    refine (hψ.valuation_le _).trans ?_
    rw [coe_substBounded]
    exact (unitNorm_subst_le hG f.2).2
  le_valuation f := by
    rw [← constantCoeff_substBounded G hG f]
    exact hψ.le_valuation _

omit [Fintype σ] in
/-- A contractive point composed with an isometric embedding is contractive. -/
theorem IsContractiveEval.comp_isometry {Q' : Type*} [Field Q'] {v' : Valuation Q' ℝ≥0}
    {ψ : unitBoundedSubring σ w →+* Q} (hψ : IsContractiveEval v ψ) (φ : Q →+* Q')
    (hφ : ∀ x, v' (φ x) = v x) : IsContractiveEval v' (φ.comp ψ) where
  valuation_le f := by
    rw [RingHom.comp_apply, hφ]
    exact hψ.valuation_le f
  le_valuation f := by
    rw [RingHom.comp_apply, hφ]
    exact hψ.le_valuation f

/-- The translates of a family with integral coefficients at a contractive point have integral
coefficients. -/
theorem IsContractiveEval.hasIntegralCoeffs_translateFamily {ι : Type*}
    {ψ : unitBoundedSubring σ w →+* Q} (hψ : IsContractiveEval v ψ)
    (g : ι → unitBoundedSubring σ w) (hg : ∀ m, HasIntegralCoeffs w (g m).1) (m : ι) :
    HasIntegralCoeffs v (translateFamily ψ g m) := fun I => by
  by_cases hI : I = 0
  · rw [hI, coeff_zero_eq_constantCoeff_apply, constantCoeff_translateFamily, map_zero]
    exact zero_le_one
  rw [coeff_translateFamily ψ g m hI]
  have h := (hψ.valuation_le ⟨hasseDeriv I (g m).1, isUnitBounded_hasseDeriv (g m).2 I⟩).trans
    (HasIntegralCoeffs.unitNorm_le_one (f := hasseDeriv I (g m).1)
      fun J => (valuation_coeff_hasseDeriv_le w I J _).trans (hg m _))
  exact_mod_cast h

/-- The linear coefficients of the translates of a family are the values of its first
derivatives. -/
theorem coeff_single_translateFamily [DecidableEq σ] {ι : Type*}
    (ψ : unitBoundedSubring σ w →+* Q) (g : ι → unitBoundedSubring σ w) (m : ι) (b : σ) :
    coeff (Finsupp.single b 1) (translateFamily ψ g m) =
      ψ ⟨hasseDeriv (Finsupp.single b 1) (g m).1,
        isUnitBounded_hasseDeriv (g m).2 (Finsupp.single b 1)⟩ :=
  coeff_translateFamily ψ g m (Finsupp.single_ne_zero.2 one_ne_zero)

omit [Field Q] in
theorem constantCoeff_hasseDeriv (I : σ →₀ ℕ) (f : MvPowerSeries σ P) :
    constantCoeff (hasseDeriv I f) = coeff I f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hasseDeriv]
  simp

/-- **The linear part of translates.** At a contractive point, the translates of a family `g` of
`j` series in `j` variables with integral coefficients whose linear part has determinant of
absolute value `1` again have a linear part with determinant of absolute value `1`. -/
theorem IsContractiveEval.valuation_det_translateFamily {j : ℕ}
    {ψ : unitBoundedSubring (Fin j) w →+* Q} (hψ : IsContractiveEval v ψ)
    (g : Fin j → unitBoundedSubring (Fin j) w) (hg : ∀ m, HasIntegralCoeffs w (g m).1)
    (hdet : w (Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (g a).1)) = 1) :
    v (Matrix.det (Matrix.of fun a b =>
      coeff (Finsupp.single b 1) (translateFamily ψ g a))) = 1 := by
  let M : Matrix (Fin j) (Fin j) (unitBoundedSubring (Fin j) w) := Matrix.of fun a b =>
    ⟨hasseDeriv (Finsupp.single b 1) (g a).1,
      isUnitBounded_hasseDeriv (g a).2 (Finsupp.single b 1)⟩
  have hM : (Matrix.of fun a b => coeff (Finsupp.single b 1) (translateFamily ψ g a)) =
      ψ.mapMatrix M := by
    ext a b
    rw [Matrix.of_apply, coeff_single_translateFamily]
    rfl
  have hcoe : ((M.det : unitBoundedSubring (Fin j) w) : MvPowerSeries (Fin j) P) =
      Matrix.det (Matrix.of fun a b => hasseDeriv (Finsupp.single b 1) (g a).1) := by
    have h := RingHom.map_det (unitBoundedSubring (Fin j) w).subtype M
    exact h
  have hint : HasIntegralCoeffs w (M.det : MvPowerSeries (Fin j) P) := by
    rw [hcoe]
    exact hasIntegralCoeffs_det fun a b J =>
      (valuation_coeff_hasseDeriv_le w _ J _).trans (hg a _)
  have hconst : constantCoeff (M.det : MvPowerSeries (Fin j) P) =
      Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (g a).1) := by
    rw [hcoe, RingHom.map_det]
    congr 1
    ext a b
    simp [constantCoeff_hasseDeriv]
  rw [hM, ← RingHom.map_det]
  refine le_antisymm ?_ ?_
  · have h := (hψ.valuation_le M.det).trans hint.unitNorm_le_one
    exact_mod_cast h
  · have h := hψ.le_valuation M.det
    rwa [hconst, hdet] at h

end Contractive

end Polydisc

end Singularity
