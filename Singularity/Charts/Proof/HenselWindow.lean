/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Henselization

/-!
# Formal actions and their push at a Gauss tuple

The push step of Statement C (Section 21.3 of Volume 10) evaluates a formal action with several parameters at a Gauss tuple. A formal action of `L` with `m` parameters is a `k`-algebra map `Θ : L → L⟦Y_1, …, Y_m⟧` with constant term the identity. Write `Θ(f) = Σ_e D_e(f) Y^e`. For a tuple `P` of `Ω` the push is `Q_P(f) = Θ(f)(P)`.

This file treats the case where `Θ` is polynomial on a subalgebra `B` that generates `L` as a field. This is the case of the step, where `Θ` is polynomial on the model. Then `Q_P` is polynomial evaluation at `P` on `B`. When `P` is a Gauss tuple of radii `c` over `L`, the Gauss condition and `D_0 = id` give `|Q_P(x)| = max_e |D_e(x)| c^e ≥ |x|`. So `Q_P` is injective on `B`, and it extends to the field of fractions `L` of `B`.

## Main definitions and results

* `Charts.FormalAction L m`: a formal action of `L` with `m` parameters.
* `Charts.FormalAction.IsNormNonincreasingOn`: `|D_e(f)| ρ^e ≤ |f|` for the `f` of a subset of `L`.
* `Charts.FormalAction.IsPolynomialOn`: `Θ(x)` is a polynomial for every `x` of a subalgebra `B`.
* `Charts.FormalAction.polyHom`: the `k`-algebra map `B → L[Y]` that `Θ` induces when it is polynomial on `B`.
* `Charts.FormalAction.absVal_le_absVal_aeval`: for `P` a Gauss tuple over `L`, `|x| ≤ |Θ(x)(P)|`.
* `Charts.FormalAction.isFractionRing`: a subalgebra `B` that generates `L` as a field has `L` as its field of fractions.
* `Charts.FormalAction.push`: the push `Q_P : L → Ω`, a `k`-algebra map, with `Charts.FormalAction.push_apply_of_mem` (on `B` it is evaluation at `P`).

## The choices

The coefficients of `Θ` lie in `L`, as for `Charts.FormalFlow`, so the Gauss condition over `L` applies to `Θ(x)(P)` directly. The push is defined only when `Θ` is polynomial on `B`. The general case, where `Θ(x)` is a power series that converges at `P`, is not needed by the step: there `Θ` is polynomial on the model (condition (Θ4) of the plan).
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A formal action of the subfield `L` with `m` parameters: a `k`-algebra map `Θ : L → L⟦Y_1, …, Y_m⟧` with constant term the identity. -/
structure FormalAction (L : IntermediateField k (HahnSeries ℝ κ)) (m : ℕ) where
  /-- The map `Θ : L → L⟦Y⟧`. -/
  toAlgHom : L →ₐ[k] MvPowerSeries (Fin m) L
  constantCoeff_eq : ∀ f : L, MvPowerSeries.constantCoeff (toAlgHom f) = f

namespace FormalAction

variable {L : IntermediateField k (HahnSeries ℝ κ)} {m : ℕ} (Θ : FormalAction L m)

/-- The action is norm-nonincreasing at the radii `ρ` on the subset `S`: `|D_e(f)| ρ^e ≤ |f|` for every `f ∈ S` and every multi-index `e`. -/
def IsNormNonincreasingOn (S : Set L) (ρ : Fin m → ℝ≥0) : Prop :=
  ∀ f ∈ S, ∀ e : Fin m →₀ ℕ,
    absVal ((MvPowerSeries.coeff e (Θ.toAlgHom f) : L) : HahnSeries ℝ κ) * e.prod (fun i n => ρ i ^ n)
      ≤ absVal (f : HahnSeries ℝ κ)

/-- The action is polynomial on the subalgebra `B`: `Θ(x)` is a polynomial for every `x ∈ B`. -/
def IsPolynomialOn (B : Subalgebra k L) : Prop :=
  ∀ x ∈ B, ∃ p : MvPolynomial (Fin m) L, Θ.toAlgHom x = (p : MvPowerSeries (Fin m) L)

variable {Θ} {B : Subalgebra k L} (hpoly : Θ.IsPolynomialOn B)

/-- The polynomial `Θ(x)`, for `x` in a subalgebra on which `Θ` is polynomial. -/
noncomputable def poly (x : B) : MvPolynomial (Fin m) L :=
  (hpoly x x.2).choose

theorem coe_poly (x : B) : (poly hpoly x : MvPowerSeries (Fin m) L) = Θ.toAlgHom x :=
  (hpoly x x.2).choose_spec.symm

theorem poly_eq {x : B} {p : MvPolynomial (Fin m) L} (h : Θ.toAlgHom x = p) : poly hpoly x = p :=
  MvPolynomial.coe_inj.1 ((coe_poly hpoly x).trans h)

/-- The `k`-algebra map `B → L[Y]` induced by `Θ`, when `Θ` is polynomial on `B`. -/
noncomputable def polyHom : B →ₐ[k] MvPolynomial (Fin m) L where
  toFun := poly hpoly
  map_one' := poly_eq hpoly (by rw [OneMemClass.coe_one, map_one, MvPolynomial.coe_one])
  map_mul' x y := poly_eq hpoly (by
    rw [MulMemClass.coe_mul, map_mul, MvPolynomial.coe_mul, coe_poly, coe_poly])
  map_zero' := poly_eq hpoly (by rw [ZeroMemClass.coe_zero, map_zero, MvPolynomial.coe_zero])
  map_add' x y := poly_eq hpoly (by
    rw [AddMemClass.coe_add, map_add, MvPolynomial.coe_add, coe_poly, coe_poly])
  commutes' a := poly_eq hpoly (by
    rw [Subalgebra.coe_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_apply,
      MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply])

theorem polyHom_apply (x : B) : polyHom hpoly x = poly hpoly x :=
  rfl

theorem coe_polyHom (x : B) : (polyHom hpoly x : MvPowerSeries (Fin m) L) = Θ.toAlgHom x :=
  coe_poly hpoly x

/-- The constant coefficient of the polynomial `Θ(x)` is `x`. -/
theorem coeff_zero_poly (x : B) : (poly hpoly x).coeff 0 = x := by
  rw [← MvPolynomial.coeff_coe, coe_poly, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    Θ.constantCoeff_eq]

/-- **The Gauss lower bound.** For `P` a Gauss tuple over `L` (of any radii), `|x| ≤ |Θ(x)(P)|` for `x ∈ B`, since the constant coefficient of `Θ(x)` is `x`. -/
theorem absVal_le_absVal_aeval {P : Fin m → HahnSeries ℝ κ} {c : Fin m → ℝ≥0}
    (hP : IsGaussTuple L P c) (x : B) :
    absVal ((x : L) : HahnSeries ℝ κ) ≤ absVal (MvPolynomial.aeval P (poly hpoly x)) := by
  rcases eq_or_ne (x : L) 0 with hx | hx
  · rw [hx, IntermediateField.coe_zero, map_zero]
    exact zero_le
  rw [hP]
  have h0 : (0 : Fin m →₀ ℕ) ∈ (poly hpoly x).support := by
    rw [MvPolynomial.mem_support_iff, coeff_zero_poly]
    exact hx
  refine le_trans ?_ (Finset.le_sup (f := fun d => absVal ((poly hpoly x).coeff d : HahnSeries ℝ κ) *
    d.prod fun i e => c i ^ e) h0)
  rw [coeff_zero_poly, Finsupp.prod_zero_index, mul_one]

/-- For `P` a Gauss tuple over `L`, evaluation at `P` is injective on `B`. -/
theorem aeval_poly_injective {P : Fin m → HahnSeries ℝ κ} {c : Fin m → ℝ≥0}
    (hP : IsGaussTuple L P c) :
    Function.Injective (((MvPolynomial.aeval P).restrictScalars k).comp (polyHom hpoly)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : MvPolynomial.aeval P (poly hpoly x) = 0 := hx
  have h := absVal_le_absVal_aeval hpoly hP x
  rw [hx', map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
  exact Subtype.ext (Subtype.ext h)

/-- A subalgebra `B` of `L` that generates `L` as a field has `L` as its field of fractions. -/
theorem isFractionRing {L : IntermediateField k (HahnSeries ℝ κ)} {B : Subalgebra k L}
    (hB : IntermediateField.adjoin k ((B : Set L).image (algebraMap L (HahnSeries ℝ κ))) = L) :
    IsFractionRing B L := by
  refine IsFractionRing.of_field B L fun z => ?_
  have hz : (z : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k
      ((B : Set L).image (algebraMap L (HahnSeries ℝ κ))) := by
    rw [hB]
    exact z.2
  obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  have himage : Algebra.adjoin k ((B : Set L).image (algebraMap L (HahnSeries ℝ κ))) =
      B.map L.val := by
    conv_rhs => rw [← Algebra.adjoin_eq B]
    rw [AlgHom.map_adjoin]
    rfl
  rw [himage] at hr hs
  obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.1 hr
  obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.1 hs
  refine ⟨⟨r', hr'⟩, ⟨s', hs'⟩, Subtype.ext ?_⟩
  rw [hrs, IntermediateField.coe_div]
  rfl

variable [IsFractionRing B L]

/-- **The push** `Q_P : L → Ω` of a formal action that is polynomial on `B`, at a Gauss tuple `P` over `L`: on `B` it is `x ↦ Θ(x)(P)`, and it extends to the field of fractions `L` of `B` since it is injective on `B`. -/
noncomputable def push {P : Fin m → HahnSeries ℝ κ} {c : Fin m → ℝ≥0} (hP : IsGaussTuple L P c) :
    L →ₐ[k] HahnSeries ℝ κ :=
  IsFractionRing.liftAlgHom (K := L) (aeval_poly_injective hpoly hP)

/-- On `B` the push is evaluation of `Θ(x)` at `P`. -/
theorem push_algebraMap {P : Fin m → HahnSeries ℝ κ} {c : Fin m → ℝ≥0} (hP : IsGaussTuple L P c)
    (x : B) : push hpoly hP (algebraMap B L x) = MvPolynomial.aeval P (poly hpoly x) := by
  rw [push, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- On `B` the push is evaluation at `P` of any polynomial equal to `Θ(x)`. -/
theorem push_apply_of_mem {P : Fin m → HahnSeries ℝ κ} {c : Fin m → ℝ≥0} (hP : IsGaussTuple L P c)
    {x : L} (hx : x ∈ B) {p : MvPolynomial (Fin m) L} (hp : Θ.toAlgHom x = p) :
    push hpoly hP x = MvPolynomial.aeval P p := by
  have h := push_algebraMap hpoly hP ⟨x, hx⟩
  rwa [poly_eq hpoly hp] at h

/-- The push of `x ∈ B` has absolute value at least `|x|`. -/
theorem absVal_le_absVal_push {P : Fin m → HahnSeries ℝ κ} {c : Fin m → ℝ≥0}
    (hP : IsGaussTuple L P c) {x : L} (hx : x ∈ B) :
    absVal (x : HahnSeries ℝ κ) ≤ absVal (push hpoly hP x) := by
  have h := absVal_le_absVal_aeval hpoly hP ⟨x, hx⟩
  rwa [← push_algebraMap hpoly hP] at h

end FormalAction

end Singularity.Charts
