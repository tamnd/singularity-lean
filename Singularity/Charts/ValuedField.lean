/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Singularity.Statements.StableChart

/-!
# Charts of a valued function field

Definition 8.3.4 of Volume 10 of the handbook, for an abstract field. Let `L` be a field over `k` with a rank one absolute value `|·|` trivial on `k`. This file defines the monomial charts of `L`, their monomials and adapted monomials, monomial denominators, local monomialization, domination, fullness, regular local charts, coordinate translations and the norm-nonincreasing condition, as in the book.

The vocabulary of Statement C, in `Singularity.Statements.StableChart`, is the same vocabulary for subfields `L` of the Hahn field `Ω`, with the absolute value of `Ω`. Statement C needs only that case. This file states the definitions for any `L`, as Section 8.3 does.

## Main definitions

* `Charts.ValuedField.AbsValue`: a rank one absolute value of `L` trivial on `k`, a valuation of `L` with values in `ℝ≥0` that is `1` on the nonzero elements of `k`. Its valuation ring is `AbsValue.ring`, its residue field `AbsValue.ResidueField` (a field over `k`), the residue map `AbsValue.residue`, the rational rank `AbsValue.ratRank` and the residue transcendence degree `AbsValue.residueTrdeg`.
* `Charts.ValuedField.IsAffineModel`, `Charts.ValuedField.chartRing`: an affine model of `L` in the valuation ring (Definition 8.3.1), and the ring `R_A` of a chart, the local ring of its model at the centre.
* `Charts.ValuedField.Chart`, `Charts.ValuedField.IsMonomialChart`: Definition 8.3.4(1).
* `Charts.ValuedField.IsMonomial`, `Charts.ValuedField.IsAdapted`, `Charts.ValuedField.HasMonomialDenominators`: Definition 8.3.4(2).
* `Charts.ValuedField.HasLM`, `Charts.ValuedField.Dominates`, `Charts.ValuedField.IsLogJacobianMatrix`, `Charts.ValuedField.IsFull`: Definition 8.3.4(3). The logarithmic Jacobian is taken in `Ω_{L/k}`.
* `Charts.ValuedField.IsRegularLocalChart`, `Charts.ValuedField.IsCoordinateTranslation`, `Charts.ValuedField.IsNormNonincreasingAt`: Definition 8.3.4(4).

## The choices

The choices are those of `Singularity.Statements.StableChart`, with the absolute value `|·|` of `L` in place of the absolute value of `Ω`, and the residue field `κ_L` of the valuation ring of `|·|` in place of `κ`.

* The absolute value has values in `ℝ≥0`, so it has rank at most one. The definitions do not need it to be nontrivial.
* The ring `R_A` of a chart is the set of quotients `a / s` with `a, s ∈ A` and `s` a unit of the valuation ring (`Singularity.centerLocalRing`), the local ring of `A` at its centre.
* Condition (C1), `m_R = (z, y)`, says: an element of `R` has absolute value less than `1` exactly when it is an `R`-linear combination of the `z_i` and the `y_j`. The residue field of `R` is read in `κ_L`, through the residue map. Condition (C2), that the `|z_i|` are multiplicatively independent, is the linear independence over `ℤ` of the `log |z_i|`.
* The logarithmic Jacobian of `C` with respect to `C'` is the matrix that expresses the logarithmic differentials `dξ_l / n_l` of the coordinates of `C` in those of `C'`, in `Ω_{L/k}`, after a bijection of the coordinates. Fullness asks a bound `ε > 0` for its determinant over all dominating charts, and over all such matrices; the differentials of the coordinates of a monomial chart form a basis of `Ω_{L/k}` (Lemma 20.1.3(c)), so there is exactly one matrix.
* A coordinate translation is a `k`-algebra map `α : L → L⟦X⟧` with constant coefficient the identity, so it fixes `k`, together with its cap, a number in `(0, 1)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u w

namespace Singularity.Charts.ValuedField

variable (k : Type u) [Field k] (L : Type w) [Field L] [Algebra k L]

/-- A rank one absolute value of `L` trivial on `k` (Section 8.3): a valuation `|·|` of `L` with values in `ℝ≥0` with `|c| = 1` for each nonzero `c ∈ k`. -/
structure AbsValue where
  /-- The absolute value. -/
  val : Valuation L ℝ≥0
  /-- The absolute value is trivial on `k`. -/
  map_algebraMap : ∀ c : k, c ≠ 0 → val (algebraMap k L c) = 1

variable {k L} (v : AbsValue k L)

namespace AbsValue

/-- The valuation ring `{f ∈ L : |f| ≤ 1}` of the absolute value. -/
noncomputable def ring : ValuationSubring L :=
  v.val.valuationSubring

theorem mem_ring {f : L} : f ∈ v.ring ↔ v.val f ≤ 1 :=
  Valuation.mem_valuationSubring_iff _ _

theorem algebraMap_mem_ring (c : k) : algebraMap k L c ∈ v.ring := by
  rw [mem_ring]
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]
    exact zero_le_one
  · rw [v.map_algebraMap c hc]

/-- The map `k → O` into the valuation ring. -/
noncomputable def groundHom : k →+* v.ring where
  toFun c := ⟨algebraMap k L c, v.algebraMap_mem_ring c⟩
  map_one' := Subtype.ext (map_one (algebraMap k L))
  map_mul' a b := Subtype.ext (map_mul (algebraMap k L) a b)
  map_zero' := Subtype.ext (map_zero (algebraMap k L))
  map_add' a b := Subtype.ext (map_add (algebraMap k L) a b)

/-- The residue field `κ_L` of the absolute value, the residue field of its valuation ring. -/
def ResidueField : Type w :=
  IsLocalRing.ResidueField v.ring

noncomputable instance : Field v.ResidueField :=
  inferInstanceAs (Field (IsLocalRing.ResidueField v.ring))

/-- The residue field is a field over `k`, through `k → O → κ_L`. -/
noncomputable instance : Algebra k v.ResidueField :=
  ((IsLocalRing.residue v.ring).comp v.groundHom).toAlgebra

open scoped Classical in
/-- The residue `f̄ ∈ κ_L` of an element `f` with `|f| ≤ 1`, and `0` for the other elements. -/
noncomputable def residue (f : L) : v.ResidueField :=
  if h : f ∈ v.ring then IsLocalRing.residue v.ring ⟨f, h⟩ else 0

/-- The rational rank `rr(L)`: the dimension over `ℚ` of the span of the numbers `log |f|`, `f ≠ 0`. -/
noncomputable def ratRank : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ {x : ℝ | ∃ f : L, f ≠ 0 ∧ Real.log (v.val f : ℝ) = x})

/-- The transcendence degree `trdeg_k κ_L` of the residue field. -/
noncomputable def residueTrdeg : Cardinal :=
  Algebra.trdeg k v.ResidueField

end AbsValue

/-- An affine model of `L` (Definition 8.3.1, Section 8.3): an affine model `A` of `L/k` that lies in the valuation ring of `|·|`. -/
def IsAffineModel (A : Subalgebra k L) : Prop :=
  Singularity.IsAffineModel A ∧ ∀ a : A, (a : L) ∈ v.ring

variable (k L) in
/-- The data of a chart `C = (R; z_1, …, z_r; y_1, …, y_c; w_1, …, w_s)` of `L` (Definition 8.3.4(1)): an affine model `model` with `R = R_A`, the monomial coordinates `z`, the non-monomial coordinates `y` and the residue coordinates `w`. -/
structure Chart where
  /-- The affine model `A`, with `R = R_A`. -/
  model : Subalgebra k L
  /-- The number of monomial coordinates. -/
  r : ℕ
  /-- The number of non-monomial coordinates. -/
  c : ℕ
  /-- The number of residue coordinates. -/
  s : ℕ
  /-- The monomial coordinates. -/
  z : Fin r → L
  /-- The non-monomial coordinates. -/
  y : Fin c → L
  /-- The residue coordinates. -/
  w : Fin s → L

namespace Chart

/-- The indices of the coordinates `ξ = (z, y, w)` of a chart. -/
abbrev Idx (C : Chart k L) : Type :=
  Fin C.r ⊕ (Fin C.c ⊕ Fin C.s)

/-- The coordinates `ξ = (z, y, w)` of a chart. -/
def coord (C : Chart k L) : C.Idx → L :=
  Sum.elim C.z (Sum.elim C.y C.w)

/-- The units of size of the coordinates: `n_l = z_l` for a monomial coordinate and `n_l = 1` otherwise. -/
def normalizer (C : Chart k L) : C.Idx → L :=
  Sum.elim C.z fun _ => 1

end Chart

/-- The ring `R = R_A` of a chart: the local ring of its model `A` at the centre of `|·|`, the quotients `a / s` with `a, s ∈ A` and `|s| = 1`. -/
def chartRing (C : Chart k L) : Set L :=
  centerLocalRing v.ring C.model

/-- A regular local chart of `L` (Definition 8.3.4(4)): the ring is `R_A` for an affine model `A`, the coordinates lie in it, (C1) its maximal ideal is generated by `z` and `y`, `z_i ≠ 0`, `|z_i| < 1`, `|y_j| < 1`, the residues of `w` are algebraically independent over `k` and the residue field of `R` is separable algebraic over the field `k(w̄)` they generate, and `r + c + s = trdeg_k L`. -/
structure IsRegularLocalChart (v : AbsValue k L) (C : Chart k L) : Prop where
  model : IsAffineModel v C.model
  z_mem : ∀ i, C.z i ∈ chartRing v C
  y_mem : ∀ j, C.y j ∈ chartRing v C
  w_mem : ∀ l, C.w l ∈ chartRing v C
  z_ne_zero : ∀ i, C.z i ≠ 0
  val_z_lt_one : ∀ i, v.val (C.z i) < 1
  val_y_lt_one : ∀ j, v.val (C.y j) < 1
  maximalIdeal : ∀ f ∈ chartRing v C, v.val f < 1 ↔
    ∃ (g : Fin C.r → L) (h : Fin C.c → L), (∀ i, g i ∈ chartRing v C) ∧
      (∀ j, h j ∈ chartRing v C) ∧ f = ∑ i, g i * C.z i + ∑ j, h j * C.y j
  residue_algebraicIndependent : AlgebraicIndependent k fun l => v.residue (C.w l)
  residue_isSeparable : ∀ f ∈ chartRing v C,
    IsSeparable (IntermediateField.adjoin k (Set.range fun l => v.residue (C.w l))) (v.residue f)
  card_eq_trdeg : ((C.r + C.c + C.s : ℕ) : Cardinal) = Algebra.trdeg k L

/-- A monomial chart of `L` (Definition 8.3.4(1)): a regular local chart with (C2) the values `|z_i|` multiplicatively independent and `r = rr(L)`, and with `s = trdeg_k κ_L` in (C3). Condition (C4) is part of a regular local chart. -/
structure IsMonomialChart (v : AbsValue k L) (C : Chart k L) : Prop extends IsRegularLocalChart v C where
  log_linearIndependent : LinearIndependent ℤ fun i => Real.log (v.val (C.z i) : ℝ)
  r_eq : (C.r : Cardinal) = v.ratRank
  s_eq : (C.s : Cardinal) = v.residueTrdeg

/-- The element `e` is a unit of the ring `R ⊆ L`: `e` and `e⁻¹` lie in `R`. -/
def IsUnitIn (R : Set L) (e : L) : Prop :=
  e ∈ R ∧ e ≠ 0 ∧ e⁻¹ ∈ R

/-- `f` is a monomial of the chart `C` (Definition 8.3.4(2)): `f = e z^m` with `e ∈ R^×` and `m ∈ ℤ^r`. -/
def IsMonomial (C : Chart k L) (f : L) : Prop :=
  ∃ e, IsUnitIn (chartRing v C) e ∧ ∃ m : Fin C.r → ℤ, f = e * ∏ i, C.z i ^ m i

/-- `f` is an adapted monomial of `C` (Definition 8.3.4(2)): a monomial with `f ∈ R` when `|f| ≤ 1`, and `f / (z_1 ⋯ z_r) ∈ R` when `|f| < 1`. -/
def IsAdapted (C : Chart k L) (f : L) : Prop :=
  IsMonomial v C f ∧ (v.val f ≤ 1 → f ∈ chartRing v C) ∧
    (v.val f < 1 → f / ∏ i, C.z i ∈ chartRing v C)

/-- The chart `C` has monomial denominators over the subring `A'` of `L` (Definition 8.3.4(2)): `A' ⊆ R`, and each `f ∈ R` has a monomial `b ∈ A'` of `C` with `f b ∈ A'`. -/
def HasMonomialDenominators (C : Chart k L) (A' : Set L) : Prop :=
  A' ⊆ chartRing v C ∧ ∀ f ∈ chartRing v C, ∃ b ∈ A', IsMonomial v C b ∧ f * b ∈ A'

/-- `L` has local monomialization (Definition 8.3.4(3)): for every affine model `A` of `L` and every finite set `Ψ` of nonzero elements of `L` there is a monomial chart of `L` with monomial denominators over `A` in which every `ψ ∈ Ψ` is an adapted monomial. -/
def HasLM : Prop :=
  ∀ A : Subalgebra k L, IsAffineModel v A → ∀ Ψ : Finset L, (∀ ψ ∈ Ψ, ψ ≠ 0) →
    ∃ C : Chart k L, IsMonomialChart v C ∧ HasMonomialDenominators v C (A : Set L) ∧
      ∀ ψ ∈ Ψ, IsAdapted v C ψ

/-- The chart `C'` dominates the chart `C` (Definition 8.3.4(3)): `C'` has monomial denominators over the ring of `C`, and each monomial coordinate of `C` is a monomial of `C'`. -/
def Dominates (C' C : Chart k L) : Prop :=
  HasMonomialDenominators v C' (chartRing v C) ∧ ∀ i, IsMonomial v C' (C.z i)

/-- The logarithmic Jacobian matrix of the chart `C` with respect to the chart `C'` (Definition 8.3.4(3)), after a bijection `e` of the coordinates of `C` with those of `C'`: the matrix `M` that expresses the logarithmic differentials `dξ_l / n_l` of the coordinates of `C` in the logarithmic differentials `dξ'_m / n'_m` of the coordinates of `C'`, in the module `Ω_{L/k}` of Kähler differentials. -/
def IsLogJacobianMatrix (C C' : Chart k L) (e : C.Idx ≃ C'.Idx) (M : Matrix C.Idx C.Idx L) :
    Prop :=
  ∀ l, (C.normalizer l)⁻¹ • KaehlerDifferential.D k L (C.coord l) =
    ∑ m, M l m • ((C'.normalizer (e m))⁻¹ • KaehlerDifferential.D k L (C'.coord (e m)))

/-- `L` is full (Definition 8.3.4(3)): some monomial chart `C` of `L` has a bound `ε > 0` with `ε ≤ |logJac(C, C')|` for every monomial chart `C'` of `L` that dominates `C`. Here `logJac(C, C')` is the determinant of the logarithmic Jacobian matrix of `C` with respect to `C'` in `Ω_{L/k}`, after any bijection of the coordinates. -/
def IsFull : Prop :=
  ∃ C : Chart k L, IsMonomialChart v C ∧ ∃ ε : ℝ≥0, 0 < ε ∧ ∀ C' : Chart k L,
    IsMonomialChart v C' → Dominates v C' C → ∀ (e : C.Idx ≃ C'.Idx) (M : Matrix C.Idx C.Idx L),
      IsLogJacobianMatrix C C' e M → ε ≤ v.val M.det

/-- The map `α : L → L⟦X⟧` with the number `cap` is a coordinate translation along the coordinate `ξ_l` of the chart `C`, with cap `cap` (Definition 8.3.4(4)): a `k`-algebra map with constant coefficient the identity, so a Hasse-Schmidt map of `L` that fixes `k`, with `α(ξ_l) = ξ_l + n_l X` and `α(ξ_m) = ξ_m` for `m ≠ l`, and `0 < cap < 1`. -/
structure IsCoordinateTranslation (C : Chart k L) (l : C.Idx) (α : L →ₐ[k] PowerSeries L)
    (cap : ℝ) : Prop where
  constantCoeff_eq : ∀ f : L, PowerSeries.constantCoeff (α f) = f
  map_self : α (C.coord l) = PowerSeries.C (C.coord l) + PowerSeries.C (C.normalizer l) * PowerSeries.X
  map_other : ∀ m, m ≠ l → α (C.coord m) = PowerSeries.C (C.coord m)
  cap_pos : 0 < cap
  cap_lt_one : cap < 1

/-- The map `α : L → L⟦X⟧` is norm-nonincreasing at `s` (Definition 8.3.4(4)): `|coeff_e α(f)| s^e ≤ |f|` for all `f ∈ L` and `e ≥ 0`. -/
def IsNormNonincreasingAt (α : L → PowerSeries L) (s : ℝ≥0) : Prop :=
  ∀ f : L, ∀ e : ℕ, v.val (PowerSeries.coeff e (α f)) * s ^ e ≤ v.val f

/-- The logarithmic Jacobian matrix of a chart with respect to itself, with the identity bijection, is the identity matrix. -/
theorem isLogJacobianMatrix_one (C : Chart k L) : IsLogJacobianMatrix C C (Equiv.refl _) 1 := by
  intro l
  simp only [Equiv.refl_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Singularity.Charts.ValuedField
