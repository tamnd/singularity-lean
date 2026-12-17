/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisLetter
import Singularity.Charts.Proof.CorankZeroCase

/-!
# Axis data of a configuration

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). In the corank step a configuration
`X` is enriched by new variables `b_l`, one for each formal flow `α_l`, Gauss over `K(a)` of radius
the radius of `α_l`. The enriched configuration `X⁺` has the field `K(b)`, and each of its formal
flows comes with a flow of `Ω` that is the series of `α_l` at the parameter `b_l a_{i₀}`. This file
holds the record of that structure and the casts it needs.

**Casts.** The formal flows of `X⁺` live on `K₀(T, b)`, while the extension of `α_l` to `K(b)`
lives on `K₀(T)(b)`. The two fields are equal but not by definition, so a formal flow is moved
along an equality of fields (`Charts.FormalFlow.cast`), and so is the ring map `α'_l` of a
conclusion (`Charts.castSeriesHom`). Every lemma about a cast is proved by substituting the
equality.

**Axis data.** Axis data of a configuration `Y` (`Charts.Configuration.AxisData`) give, for each
formal flow `α_l`, a variable `T_{var l}` of radius the radius of `α_l` that `α_l` fixes, a flow
`g_{fam l}` of `Y`, and a parameter `a_{par}`, such that `g_{fam l}` is the axis family of `α_l` at
`T_{var l} a_{par}` (`Charts.IsAxisFamily`) on a set `R_l`. The family is stated for a formal flow
`β_l` of a subfield `L` of `K` that extends to `α_l`, and `R_l` holds an affine model of `L`. These
are the inputs that the axis letter of a non-tight family reads (`Charts.IsAxisFamily.moves_eq`,
`Charts.IsAxisFamily.isUnifGradedTrivialAt`).

## Main definitions

* `Charts.FormalFlow.cast`: a formal flow moved along an equality of fields, with its
  coefficients, cap, radius, polynomial models, extensions and fixed elements.
* `Charts.castSeriesHom`: a ring map `L → L⟦X⟧` moved along an equality of fields.
* `Charts.Configuration.AxisData`: axis data of a configuration.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L L' : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

/-- A formal flow of `L`, read as a formal flow of `L'` along `L = L'`. -/
def cast (h : L = L') (F : FormalFlow L) : FormalFlow L' :=
  h ▸ F

variable (h : L = L') (F : FormalFlow L)

theorem seriesCoeff_cast (e : ℕ) (f : Ω) :
    seriesCoeff L' (F.cast h).toAlgHom e f = seriesCoeff L F.toAlgHom e f := by
  subst h
  rfl

@[simp]
theorem cap_cast : (F.cast h).cap = F.cap := by
  subst h
  rfl

@[simp]
theorem radius_cast : (F.cast h).radius = F.radius := by
  subst h
  rfl

/-- An element that the flow fixes is fixed by the cast. -/
theorem cast_fix {x : Ω} (hx : F.toAlgHom (ofAmbient L x) = PowerSeries.C (ofAmbient L x)) :
    (F.cast h).toAlgHom (ofAmbient L' x) = PowerSeries.C (ofAmbient L' x) := by
  subst h
  exact hx

/-- The cast keeps a law constant in `k`. -/
theorem exists_lawConst_cast (hF : ∃ x : k, F.lawConst = algebraMap k L x) :
    ∃ x : k, (F.cast h).lawConst = algebraMap k L' x := by
  subst h
  exact hF

variable {F}

/-- A polynomial model of a formal flow is one of its cast. -/
theorem IsPolynomialModel.cast {D : ℕ} {t : Fin D → Ω} {θ : Ω}
    {P : Polynomial (MvPolynomial (Fin D) k)} (hF : F.IsPolynomialModel t θ P) :
    (F.cast h).IsPolynomialModel t θ P := by
  subst h
  exact hF

/-- A formal flow that extends to `F` extends to its cast. -/
theorem ExtendsTo.cast {M : IntermediateField k Ω} {F₀ : FormalFlow M} (hF : F₀.ExtendsTo F) :
    F₀.ExtendsTo (F.cast h) := by
  subst h
  exact hF

end FormalFlow

/-- A ring map `L → L⟦X⟧`, read on `L'` along `L = L'`. -/
def castSeriesHom (h : L = L') (β : L →+* PowerSeries L) : L' →+* PowerSeries L' :=
  h ▸ β

variable (h : L = L') (β : L →+* PowerSeries L)

theorem seriesCoeff_castSeriesHom (e : ℕ) (f : Ω) :
    seriesCoeff L' (castSeriesHom h β) e f = seriesCoeff L β e f := by
  subst h
  rfl

/-- An element that the ring map fixes is fixed by its cast. -/
theorem castSeriesHom_fix {x : Ω} (hx : β (ofAmbient L x) = PowerSeries.C (ofAmbient L x)) :
    castSeriesHom h β (ofAmbient L' x) = PowerSeries.C (ofAmbient L' x) := by
  subst h
  exact hx

namespace Configuration

/-- **Axis data** of a configuration `Y`: for each formal flow `α_l`, a variable `T_{var l}` fixed
by `α_l` with `|T_{var l}|` the radius of `α_l`, a flow `g_{fam l}` of `Y` and a parameter
`a_{par}`, with `g_{fam l}` the axis family at `T_{var l} a_{par}` on a set `R_l` of a formal flow
`β_l` of a subfield `L ≤ K` that extends to `α_l`. The set `R_l` holds an affine model `A_l` of `L`,
and distinct formal flows have distinct variables. -/
structure AxisData (Y : Configuration k κ) where
  /-- The base field `L`, a subfield of `K`. -/
  L : IntermediateField k Ω
  le : L ≤ Y.field
  /-- The formal flows `β_l` of `L`, which extend to the `α_l`. -/
  β : Fin Y.m → FormalFlow L
  extendsTo : ∀ l, (β l).ExtendsTo (Y.α l)
  /-- The variable `T_{var l}` of `α_l`. -/
  var : Fin Y.m → Fin Y.j
  var_injective : Function.Injective var
  /-- The flow `g_{fam l}` of `α_l`. -/
  fam : Fin Y.m → Fin Y.q
  /-- The index of the parameter `a_{par}`. -/
  par : Fin Y.N
  /-- The set `R_l` on which `g_{fam l}` is an axis family. -/
  R : Fin Y.m → Subalgebra k Ω
  /-- The affine model `A_l ≤ R_l` of `L`. -/
  A : Fin Y.m → Subalgebra k Ω
  model : ∀ l, IsAffineModelIn L (A l)
  model_le : ∀ l, A l ≤ R l
  axis : ∀ l, IsAxisFamily L (β l).toAlgHom (R l) (Y.T (var l)) Y.a par (Y.g (fam l))
  var_norm : ∀ l, absVal (Y.T (var l)) = (Y.α l).radius
  var_fix : ∀ l, (Y.α l).toAlgHom (ofAmbient Y.field (Y.T (var l))) =
    PowerSeries.C (ofAmbient Y.field (Y.T (var l)))

end Configuration

end

end Singularity.Charts
