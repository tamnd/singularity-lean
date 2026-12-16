/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Charts.HahnModel
import Singularity.Charts.Proof.NearLiftBound
import Singularity.Valuation.EtaleExchange.Exchange

/-!
# Formal actions, their push at a Gauss tuple, and the Hensel window

The push step of Statement C (Section 21.3 of Volume 10) evaluates a formal action with several parameters at a Gauss tuple. A formal action of `L` with `m` parameters is a `k`-algebra map `Θ : L → L⟦Y_1, …, Y_m⟧` with constant term the identity. Write `Θ(f) = Σ_e D_e(f) Y^e`. For a tuple `P` of `Ω` the push is `Q_P(f) = Θ(f)(P)`.

This file treats the case where `Θ` is polynomial on a subalgebra `B` that generates `L` as a field. This is the case of the step, where `Θ` is polynomial on the model. Then `Q_P` is polynomial evaluation at `P` on `B`. When `P` is a Gauss tuple of radii `c` over `L`, the Gauss condition and `D_0 = id` give `|Q_P(x)| = max_e |D_e(x)| c^e ≥ |x|`. So `Q_P` is injective on `B`, and it extends to the field of fractions `L` of `B`.

Lemma HW' (the Hensel window) extends the push to a finite extension `L₁` of `L` inside the henselization `L^h`. When `Θ` is norm-nonincreasing at radii `ρ` on `B` and `c ≤ κ' ρ`, the Gauss condition gives `|Q_P(x)| ≤ κ'^E |x|` for `x ∈ B` with `Θ(x)` of total degree `E`. So for a finite subset of `L` some `κ' > 1` gives `|Q_P(z)| ≤ 2 |z|` on it. Write `L₁ = L(h)` with `g` the minimal polynomial of `h`. The window for the coefficients of a Newton polynomial of `g` at a point `f ∈ L` near `h` lets Newton's method for `g^{Q_P}` converge in `Ω`, to a root `y` in the henselization of `Q_P(L)`, and `h ↦ y` extends `Q_P`. The window depends on `L₁`: it is not uniform on `L^h`.

## Main definitions and results

* `Charts.FormalAction L m`: a formal action of `L` with `m` parameters.
* `Charts.FormalAction.IsNormNonincreasingOn`: `|D_e(f)| ρ^e ≤ |f|` for the `f` of a subset of `L`.
* `Charts.FormalAction.IsPolynomialOn`: `Θ(x)` is a polynomial for every `x` of a subalgebra `B`.
* `Charts.FormalAction.polyHom`: the `k`-algebra map `B → L[Y]` that `Θ` induces when it is polynomial on `B`.
* `Charts.FormalAction.absVal_le_absVal_aeval`: for `P` a Gauss tuple over `L`, `|x| ≤ |Θ(x)(P)|`.
* `Charts.FormalAction.isFractionRing`: a subalgebra `B` that generates `L` as a field has `L` as its field of fractions.
* `Charts.FormalAction.push`: the push `Q_P : L → Ω`, a `k`-algebra map, with `Charts.FormalAction.push_apply_of_mem` (on `B` it is evaluation at `P`).
* `Charts.exists_newton_start`, `Charts.exists_root_of_newton`: Newton's method in `Ω` for a simple root that is a limit of elements of `L`.
* `Charts.FormalAction.absVal_aeval_poly_le`: the degree bound `|Θ(x)(P)| ≤ κ'^E |x|` on `B`.
* `Charts.FormalAction.exists_window`: the window `|Q_P(z)| ≤ 2 |z|` on a finite subset of `L`.
* `Charts.FormalAction.exists_hensel_window`: Lemma HW', the extension `Q₁ : L₁ → Ω` of `Q_P` with `Q₁(L₁) ⊆ Q_P(L)^h`.

## The choices

The coefficients of `Θ` lie in `L`, as for `Charts.FormalFlow`, so the Gauss condition over `L` applies to `Θ(x)(P)` directly. The push is defined only when `Θ` is polynomial on `B`. The general case, where `Θ(x)` is a power series that converges at `P`, is not needed by the step: there `Θ` is polynomial on the model (condition (Θ4) of the plan).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-! ### Newton's method in `Ω` -/

section Newton

open Polynomial

/-- Taylor expansion commutes with a change of coefficients. -/
theorem map_taylor {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (r : R) (p : R[X]) :
    (taylor r p).map φ = taylor (φ r) (p.map φ) := by
  rw [taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_add, map_X, map_C]

/-- The coefficients of a polynomial over `Ω` are bounded. -/
theorem exists_absVal_coeff_le (p : (HahnSeries ℝ κ)[X]) : ∃ K : ℝ≥0, ∀ i, absVal (p.coeff i) ≤ K := by
  refine ⟨(Finset.range (p.natDegree + 1)).sup fun i => absVal (p.coeff i), fun i => ?_⟩
  by_cases hi : i ≤ p.natDegree
  · exact Finset.le_sup (f := fun i => absVal (p.coeff i)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), map_zero]
    exact zero_le

/-- If the coefficients of `p` are at most `K` and `|u| ≤ 1`, then `|p(u) - p(0)| ≤ K |u|`. -/
theorem absVal_eval_sub_coeff_zero_le {p : (HahnSeries ℝ κ)[X]} {K : ℝ≥0}
    (hp : ∀ i, absVal (p.coeff i) ≤ K) {u : HahnSeries ℝ κ} (hu : absVal u ≤ 1) :
    absVal (p.eval u - p.coeff 0) ≤ K * absVal u := by
  have h := congrArg (eval u) (X_mul_divX_add p)
  rw [eval_add, eval_mul, eval_X, eval_C] at h
  rw [← h, add_sub_cancel_right, map_mul, mul_comm (absVal u)]
  exact mul_le_mul_left (absVal_eval_le (fun i => by rw [coeff_divX]; exact hp _) hu) _

/-- If the Taylor coefficients of `G` at `h` are at most `K` and `|u| ≤ 1`, then each Taylor coefficient of `G` at `u + h` is within `K |u|` of the one at `h`. -/
theorem absVal_taylor_coeff_sub_le {G : (HahnSeries ℝ κ)[X]} {h u : HahnSeries ℝ κ} {K : ℝ≥0}
    (hK : ∀ i, absVal ((taylor h G).coeff i) ≤ K) (hu : absVal u ≤ 1) (j : ℕ) :
    absVal ((taylor (u + h) G).coeff j - (taylor h G).coeff j) ≤ K * absVal u := by
  have hb : ∀ i, absVal ((hasseDeriv j (taylor h G)).coeff i) ≤ K := fun i => by
    rw [hasseDeriv_coeff, map_mul]
    exact (mul_le_of_le_one_left zero_le (absVal_natCast_le_one _)).trans (hK _)
  have h := absVal_eval_sub_coeff_zero_le hb hu
  rwa [hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul, ← taylor_coeff,
    taylor_taylor] at h

/-- `|x| ≤ c` gives `-log c ≤ ord x`. -/
theorem le_orderTop_of_absVal_le {x : HahnSeries ℝ κ} {c : ℝ≥0} (hc : 0 < c) (h : absVal x ≤ c) :
    ((-Real.log c : ℝ) : WithTop ℝ) ≤ x.orderTop := by
  rwa [← absVal_single_neg_log (κ := κ) hc, absVal_le_iff,
    HahnSeries.orderTop_single one_ne_zero] at h

/-- `-log c ≤ ord x` gives `|x| ≤ c`. -/
theorem absVal_le_of_le_orderTop {x : HahnSeries ℝ κ} {c : ℝ≥0} (hc : 0 < c)
    (h : ((-Real.log c : ℝ) : WithTop ℝ) ≤ x.orderTop) : absVal x ≤ c := by
  rwa [← absVal_single_neg_log (κ := κ) hc, absVal_le_iff, HahnSeries.orderTop_single one_ne_zero]

/-- `|x| ≤ e^{-r}` gives `r ≤ ord x`. -/
theorem le_orderTop_of_absVal_le_exp {x : HahnSeries ℝ κ} {r : ℝ}
    (h : absVal x ≤ (Real.exp (-r)).toNNReal) : (r : WithTop ℝ) ≤ x.orderTop := by
  have h' := le_orderTop_of_absVal_le (Real.toNNReal_pos.2 (Real.exp_pos _)) h
  rwa [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg] at h'

/-- A limit of elements of a subfield `F` in the sense of the étale exchange lies in the closure `F̄`. -/
theorem mem_limitClosure_of_mem_closureField {F : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (hx : x ∈ T5HenselInClosure.closureField F.toSubfield) :
    x ∈ limitClosure F := by
  intro ε hε
  obtain ⟨b, hb, hlt⟩ := hx (-Real.log (ε / 2 : ℝ≥0))
  exact ⟨b, hb, (absVal_le_of_le_orderTop (half_pos hε) hlt.le).trans_lt (half_lt_self hε)⟩

/-- **The start of Newton's method.** Let `h ∈ F̄` be a simple root of `g ∈ F[X]`. Then there is `f ∈ F` near `h` such that the Newton polynomial `G_f(u) = g(f + u) / g'(f)` has coefficients at most some `M ≥ 1` and `2 |G_f(0)| ≤ e^{-2} / (2M)`. -/
theorem exists_newton_start {F : IntermediateField k (HahnSeries ℝ κ)} {g : F[X]}
    {h : HahnSeries ℝ κ} (hg : aeval h g = 0) (hg' : aeval h (derivative g) ≠ 0)
    (hh : h ∈ limitClosure F) :
    ∃ (f : F) (M : ℝ≥0), 1 ≤ M ∧ (derivative g).eval f ≠ 0 ∧
      (∀ j, absVal (((taylor f g * C ((derivative g).eval f)⁻¹).coeff j : F) : HahnSeries ℝ κ) ≤ M) ∧
      2 * absVal (((taylor f g * C ((derivative g).eval f)⁻¹).coeff 0 : F) : HahnSeries ℝ κ) ≤
        (Real.exp (-(2 + Real.log ((2 * M : ℝ≥0) : ℝ)))).toNNReal := by
  set G := g.map (algebraMap F (HahnSeries ℝ κ))
  set A := taylor h G
  have hA0 : A.coeff 0 = 0 := by rw [taylor_coeff_zero, eval_map, ← aeval_def, hg]
  have hA1 : A.coeff 1 = aeval h (derivative g) := by
    rw [taylor_coeff_one, derivative_map, eval_map, aeval_def]
  obtain ⟨K, hK⟩ := exists_absVal_coeff_le A
  set Dh := absVal (A.coeff 1)
  have hDh : 0 < Dh := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by rw [hA1]; exact hg'))
  have hK0 : 0 < K := hDh.trans_le (hK 1)
  set M : ℝ≥0 := max 1 (K / Dh)
  set η : ℝ≥0 := (Real.exp (-(2 + Real.log ((2 * M : ℝ≥0) : ℝ)))).toNNReal
  have hη : 0 < η := Real.toNNReal_pos.2 (Real.exp_pos _)
  set ε : ℝ≥0 := min 1 (min (Dh / K) (η * Dh / (2 * K)))
  have hε : 0 < ε := lt_min one_pos (lt_min (div_pos hDh hK0)
    (div_pos (mul_pos hη hDh) (mul_pos two_pos hK0)))
  obtain ⟨f, hfF, hf⟩ := hh ε hε
  set u := f - h
  have hu : absVal u < ε := by rw [Valuation.map_sub_swap]; exact hf
  have hu1 : absVal u ≤ 1 := hu.le.trans (min_le_left _ _)
  have huD : absVal u < Dh / K := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have huη : absVal u ≤ η * Dh / (2 * K) := hu.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT : ∀ j, absVal ((taylor f G).coeff j - A.coeff j) ≤ K * absVal u := fun j => by
    have h' := absVal_taylor_coeff_sub_le hK hu1 j
    rwa [sub_add_cancel] at h'
  set f' : F := ⟨f, hfF⟩
  have hcoe : ∀ j, (((taylor f' g).coeff j : F) : HahnSeries ℝ κ) = (taylor f G).coeff j := fun j => by
    change _ = (taylor (algebraMap F (HahnSeries ℝ κ) f') (g.map (algebraMap F (HahnSeries ℝ κ)))).coeff j
    rw [← map_taylor, coeff_map]
    rfl
  set D := (derivative g).eval f'
  have hD1 : ((D : F) : HahnSeries ℝ κ) = (taylor f G).coeff 1 := by
    rw [← hcoe, taylor_coeff_one]
  have hDabs : absVal ((D : F) : HahnSeries ℝ κ) = Dh := by
    rw [hD1]
    refine Valuation.map_eq_of_sub_lt _ ((hT 1).trans_lt ?_)
    calc K * absVal u < K * (Dh / K) := mul_lt_mul_of_pos_left huD hK0
      _ = Dh := mul_div_cancel₀ _ hK0.ne'
  have hD0 : D ≠ 0 := fun h0 => by
    rw [h0, IntermediateField.coe_zero, map_zero] at hDabs
    exact hDh.ne hDabs
  have hc : ∀ j, (((taylor f' g * C D⁻¹).coeff j : F) : HahnSeries ℝ κ) =
      (taylor f G).coeff j * ((D : F) : HahnSeries ℝ κ)⁻¹ := fun j => by
    rw [coeff_mul_C, IntermediateField.coe_mul, IntermediateField.coe_inv, hcoe]
  have hTj : ∀ j, absVal ((taylor f G).coeff j) ≤ K := fun j => by
    rw [← sub_add_cancel ((taylor f G).coeff j) (A.coeff j)]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((hT j).trans (mul_le_of_le_one_right zero_le hu1)) (hK j))
  refine ⟨f', M, le_max_left _ _, hD0, fun j => ?_, ?_⟩
  · rw [hc, map_mul, map_inv₀, hDabs, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (hTj j) zero_le).trans (le_max_right _ _)
  · rw [hc, map_mul, map_inv₀, hDabs]
    have h0 : absVal ((taylor f G).coeff 0) ≤ K * absVal u := by
      simpa [hA0] using hT 0
    calc 2 * (absVal ((taylor f G).coeff 0) * Dh⁻¹) ≤ 2 * (K * (η * Dh / (2 * K)) * Dh⁻¹) := by
          gcongr
          exact h0.trans (mul_le_mul_right huη _)
      _ = η := by
          field_simp

/-- **Newton's method in `Ω`.** Let `Q : F → Ω` be a map of fields, `g ∈ F[X]` and `f ∈ F` with `g'(f) ≠ 0`, and let the Newton polynomial `G_f(u) = g(f + u) / g'(f)` satisfy `|Q(c)| ≤ M` for its coefficients `c` and `|Q(G_f(0))| ≤ e^{-2} / M`, with `M ≥ 1`. Then `g^Q` has a root in the closure of `Q(F)`. -/
theorem exists_root_of_newton {F : IntermediateField k (HahnSeries ℝ κ)}
    (Q : F →ₐ[k] HahnSeries ℝ κ) {g : F[X]} {f : F} (hD : (derivative g).eval f ≠ 0) {M : ℝ≥0}
    (hM : 1 ≤ M)
    (hj : ∀ j, absVal (Q ((taylor f g * C ((derivative g).eval f)⁻¹).coeff j)) ≤ M)
    (h0 : absVal (Q ((taylor f g * C ((derivative g).eval f)⁻¹).coeff 0)) ≤
      (Real.exp (-(2 + Real.log M))).toNNReal) :
    ∃ y ∈ limitClosure Q.fieldRange, g.eval₂ (Q : F →+* HahnSeries ℝ κ) y = 0 := by
  set D := (derivative g).eval f
  set PQ := (taylor f g * C D⁻¹).map (Q : F →+* HahnSeries ℝ κ)
  set S := T5HenselInClosure.closureField Q.fieldRange.toSubfield
  have hS : T5EtaleExchange.IsClosedSub S := T5EtaleExchange.isClosedSub_closureField _
  have hcoeff : ∀ i, PQ.coeff i ∈ S := fun i =>
    T5HenselInClosure.le_closureField _ (by rw [coeff_map]; exact ⟨_, rfl⟩)
  have h1 : PQ.coeff 1 = 1 := by
    rw [coeff_map, coeff_mul_C, taylor_coeff_one, mul_inv_cancel₀ hD, map_one]
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le one_pos (by exact_mod_cast hM)
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  set ρ : ℝ := Real.log M + 1
  have h0' : ((ρ + 1 : ℝ) : WithTop ℝ) ≤ (PQ.coeff 0).orderTop := by
    refine le_orderTop_of_absVal_le_exp ?_
    rw [coeff_map, show -(ρ + 1) = -(2 + Real.log M) by ring]
    exact h0
  have hk : ∀ m : ℕ, 1 ≤ m → ((1 - m * ρ : ℝ) : WithTop ℝ) ≤ (PQ.coeff (m + 1)).orderTop := by
    intro m hm
    refine le_orderTop_of_absVal_le_exp ?_
    rw [coeff_map]
    refine (hj _).trans ?_
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← Real.toNNReal_coe (r := M), ← Real.exp_log hM0]
    exact Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 (by nlinarith))
  obtain ⟨E, hES, hE, -, -⟩ := T5EtaleExchange.exists_root_of_contraction hS PQ hcoeff h1 one_pos h0' hk
  refine ⟨E + Q f, add_mem (mem_limitClosure_of_mem_closureField hES)
    (le_limitClosure _ ⟨f, rfl⟩), ?_⟩
  rw [eval_map, eval₂_mul, eval₂_C, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C] at hE
  exact (mul_eq_zero.1 hE).resolve_right ((_root_.map_ne_zero _).2 (inv_ne_zero hD))

end Newton

namespace FormalAction

open Polynomial

variable {L : IntermediateField k (HahnSeries ℝ κ)} {m : ℕ} {Θ : FormalAction L m} {B : Subalgebra k L}
  (hpoly : Θ.IsPolynomialOn B) {ρ : Fin m → ℝ≥0}

/-- **The window bound.** If `Θ` is norm-nonincreasing at the radii `ρ` on `B` and `c ≤ κ' ρ` with `κ' ≥ 1`, then at a Gauss tuple `P` of radii `c` over `L`, `|Θ(x)(P)| ≤ κ'^E |x|` for `x ∈ B`, where `E` is the total degree of `Θ(x)`. -/
theorem absVal_aeval_poly_le (hρ : Θ.IsNormNonincreasingOn (B : Set L) ρ) {κ' : ℝ≥0} (hκ' : 1 ≤ κ')
    {c : Fin m → ℝ≥0} (hc : ∀ i, c i ≤ κ' * ρ i) {P : Fin m → HahnSeries ℝ κ}
    (hP : IsGaussTuple L P c) (x : B) :
    absVal (MvPolynomial.aeval P (poly hpoly x)) ≤
      κ' ^ (poly hpoly x).totalDegree * absVal ((x : L) : HahnSeries ℝ κ) := by
  rw [hP]
  refine Finset.sup_le fun d hd => ?_
  have h1 : d.prod (fun i e => c i ^ e) ≤ κ' ^ (d.sum fun _ e => e) * d.prod (fun i e => ρ i ^ e) := by
    calc d.prod (fun i e => c i ^ e) ≤ d.prod (fun i e => (κ' * ρ i) ^ e) :=
          Finset.prod_le_prod fun i _ => pow_le_pow_left₀ zero_le (hc i) _
      _ = κ' ^ (d.sum fun _ e => e) * d.prod (fun i e => ρ i ^ e) := by
          simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum]
  have h2 : κ' ^ (d.sum fun _ e => e) ≤ κ' ^ (poly hpoly x).totalDegree :=
    pow_le_pow_right₀ hκ' (MvPolynomial.le_totalDegree hd)
  have h3 := hρ x x.2 d
  rw [← coe_poly hpoly x, MvPolynomial.coeff_coe] at h3
  calc absVal (((poly hpoly x).coeff d : L) : HahnSeries ℝ κ) * d.prod (fun i e => c i ^ e)
      ≤ absVal (((poly hpoly x).coeff d : L) : HahnSeries ℝ κ) *
          (κ' ^ (poly hpoly x).totalDegree * d.prod (fun i e => ρ i ^ e)) :=
        mul_le_mul_right (h1.trans (mul_le_mul_left h2 _)) _
    _ = κ' ^ (poly hpoly x).totalDegree *
          (absVal (((poly hpoly x).coeff d : L) : HahnSeries ℝ κ) * d.prod (fun i e => ρ i ^ e)) := by
        ring
    _ ≤ κ' ^ (poly hpoly x).totalDegree * absVal ((x : L) : HahnSeries ℝ κ) :=
        mul_le_mul_right h3 _

variable [IsFractionRing B L]

/-- The window bound for the push: `|Q_P(x)| ≤ κ'^E |x|` for `x ∈ B` with `Θ(x) = p` of total degree `E`. -/
theorem absVal_push_le (hρ : Θ.IsNormNonincreasingOn (B : Set L) ρ) {κ' : ℝ≥0} (hκ' : 1 ≤ κ')
    {c : Fin m → ℝ≥0} (hc : ∀ i, c i ≤ κ' * ρ i) {P : Fin m → HahnSeries ℝ κ}
    (hP : IsGaussTuple L P c) {x : L} (hx : x ∈ B) {p : MvPolynomial (Fin m) L}
    (hp : Θ.toAlgHom x = p) :
    absVal (push hpoly hP x) ≤ κ' ^ p.totalDegree * absVal (x : HahnSeries ℝ κ) := by
  have h := absVal_aeval_poly_le hpoly hρ hκ' hc hP ⟨x, hx⟩
  rwa [poly_eq hpoly hp, ← push_apply_of_mem hpoly hP hx hp] at h

/-- **The window on a finite set.** For a finite subset `S` of `L` there is `κ' > 1` such that `|Q_P(z)| ≤ 2 |z|` for `z ∈ S` at every Gauss tuple `P` over `L` of radii `c ≤ κ' ρ`. Write `z = b / d` with `b, d ∈ B` and take `κ' = 2^{1/E}`, where `E` bounds the total degrees of the `Θ(b)`. Then `|Q_P(b)| ≤ 2 |b|` and `|Q_P(d)| ≥ |d|`. -/
theorem exists_window (hρ : Θ.IsNormNonincreasingOn (B : Set L) ρ) (S : Finset L) :
    ∃ κ' : ℝ≥0, 1 < κ' ∧ ∀ (c : Fin m → ℝ≥0) (P : Fin m → HahnSeries ℝ κ), (∀ i, c i ≤ κ' * ρ i) →
      ∀ hP : IsGaussTuple L P c, ∀ z ∈ S, absVal (push hpoly hP z) ≤ 2 * absVal (z : HahnSeries ℝ κ) := by
  classical
  choose b d hd hbd using fun z : L => IsFractionRing.div_surjective (A := B) z
  set E := S.sup (fun z => (poly hpoly (b z)).totalDegree) + 1
  have hE0 : E ≠ 0 := Nat.succ_ne_zero _
  have hκ' : 1 < (2 : ℝ≥0) ^ ((E : ℝ)⁻¹) :=
    NNReal.one_lt_rpow one_lt_two (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hE0)))
  refine ⟨_, hκ', fun c P hc hP z hz => ?_⟩
  have hb := absVal_aeval_poly_le hpoly hρ hκ'.le hc hP (b z)
  have hdeg : ((2 : ℝ≥0) ^ ((E : ℝ)⁻¹)) ^ (poly hpoly (b z)).totalDegree ≤ 2 := by
    calc ((2 : ℝ≥0) ^ ((E : ℝ)⁻¹)) ^ (poly hpoly (b z)).totalDegree ≤ ((2 : ℝ≥0) ^ ((E : ℝ)⁻¹)) ^ E :=
          pow_le_pow_right₀ hκ'.le (Nat.le_succ_of_le
            (Finset.le_sup (f := fun z => (poly hpoly (b z)).totalDegree) hz))
      _ = 2 := NNReal.rpow_inv_natCast_pow 2 hE0
  have hdl := absVal_le_absVal_aeval hpoly hP (d z)
  have hd0 : absVal (((d z : B) : L) : HahnSeries ℝ κ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    intro h0
    exact nonZeroDivisors.ne_zero (hd z) (Subtype.ext (Subtype.ext h0))
  rw [← hbd z, map_div₀, push_algebraMap, push_algebraMap, IntermediateField.coe_div, map_div₀,
    map_div₀, mul_div_assoc']
  exact div_le_div₀ zero_le (hb.trans (mul_le_mul_left hdeg _)) (pos_iff_ne_zero.2 hd0) hdl

/-- **Lemma HW' (the Hensel window), in polynomial form.** Let `Θ` be a formal action of `L` that is polynomial and norm-nonincreasing at the radii `ρ` on a subalgebra `B` that generates `L`, and let `L ⊆ L₁ ⊆ L^h` with `L₁` finite over `L`. Then there is `κ' > 1` such that for every Gauss tuple `P` over `L` of radii `c ≤ κ' ρ`, the push `Q = Q_P` (polynomial evaluation at `P` on `B`) extends to `Q₁ : L₁ → Ω` with `Q₁(L₁) ⊆ Q(L)^h`.

Write `L₁ = L(h)` with `g` the minimal polynomial of `h`, which is separable. Since `h` is a limit of elements of `L`, some `f ∈ L` starts Newton's method for `g` (`exists_newton_start`). The window for the finitely many coefficients of the Newton polynomial (`exists_window`) gives `|Q(c)| ≤ 2|c|` for them, so Newton's method for `g^Q` from `Q(f)` converges (`exists_root_of_newton`) to a root `y` in the closure of `Q(L)`. It is separable over `Q(L)`, since `g^Q` is, so `y ∈ Q(L)^h`, and `h ↦ y` defines `Q₁`. -/
theorem exists_hensel_window (Θ : FormalAction L m) (B : Subalgebra k L)
    (hB : IntermediateField.adjoin k ((B : Set L).image (algebraMap L (HahnSeries ℝ κ))) = L)
    (hpoly : Θ.IsPolynomialOn B) (ρ : Fin m → ℝ≥0) (hρ : Θ.IsNormNonincreasingOn (B : Set L) ρ)
    (L₁ : IntermediateField k (HahnSeries ℝ κ)) (hL : L ≤ L₁) (hL₁ : L₁ ≤ henselizationField L)
    (hfin : FiniteDimensional L (IntermediateField.extendScalars hL)) :
    ∃ κ' : ℝ≥0, 1 < κ' ∧ ∀ (c : Fin m → ℝ≥0) (P : Fin m → HahnSeries ℝ κ),
      (∀ i, c i ≤ κ' * ρ i) → IsGaussTuple L P c →
      ∃ (Q : L →ₐ[k] HahnSeries ℝ κ) (Q₁ : L₁ →ₐ[k] HahnSeries ℝ κ),
        (∀ x ∈ B, ∀ p : MvPolynomial (Fin m) L, Θ.toAlgHom x = (p : MvPowerSeries (Fin m) L) →
          Q x = MvPolynomial.aeval P p) ∧
        (∀ x : L, Q₁ ⟨x, hL x.2⟩ = Q x) ∧
        ∀ y : L₁, Q₁ y ∈ henselizationField Q.fieldRange := by
  classical
  have hfr := isFractionRing hB
  set L₁' := IntermediateField.extendScalars hL
  have hsepL : Algebra.IsSeparable L L₁' := ⟨fun x =>
    IsSeparable.of_algHom L (IsScalarTower.toAlgHom L L₁' (HahnSeries ℝ κ))
      (mem_henselizationField.1 (hL₁ x.2)).1⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L L₁'
  have hαi : IsIntegral L α := Algebra.IsIntegral.isIntegral α
  set g := minpoly L α
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable L α
  have hg : aeval (α : HahnSeries ℝ κ) g = 0 := by
    rw [show (α : HahnSeries ℝ κ) = algebraMap L₁' (HahnSeries ℝ κ) α from rfl,
      aeval_algebraMap_apply, minpoly.aeval, map_zero]
  obtain ⟨f, M, hM, hD, hPj, hP0⟩ := exists_newton_start hg (hsep.aeval_derivative_ne_zero hg)
    (mem_henselizationField.1 (hL₁ α.2)).2
  set PL := taylor f g * C ((derivative g).eval f)⁻¹
  obtain ⟨κ', hκ', hwin⟩ := exists_window hpoly hρ ((Finset.range (PL.natDegree + 1)).image PL.coeff)
  refine ⟨κ', hκ', fun c P hc hP => ?_⟩
  set Q := push hpoly hP
  have hQ : ∀ j, absVal (Q (PL.coeff j)) ≤ 2 * absVal ((PL.coeff j : L) : HahnSeries ℝ κ) := by
    intro j
    by_cases hj : j ≤ PL.natDegree
    · exact hwin c P hc hP _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero, map_zero]
      exact zero_le
  obtain ⟨y, hylim, hy⟩ := exists_root_of_newton Q hD (M := 2 * M)
    (one_le_two.trans (le_mul_of_one_le_right zero_le hM))
    (fun j => (hQ j).trans (mul_le_mul_right (hPj j) 2)) ((hQ 0).trans hP0)
  -- `y` is separable over `Q(L)`, since `g^Q` is.
  set φ : L →+* Q.fieldRange :=
    (Q : L →+* HahnSeries ℝ κ).codRestrict Q.fieldRange fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
  have hφ : (algebraMap Q.fieldRange (HahnSeries ℝ κ)).comp φ = (Q : L →+* HahnSeries ℝ κ) :=
    RingHom.ext fun _ => rfl
  have hyh : y ∈ henselizationField Q.fieldRange := by
    refine mem_henselizationField.2 ⟨(hsep.map (f := φ)).of_dvd (minpoly.dvd _ _ ?_), hylim⟩
    rw [aeval_def, eval₂_map, hφ]
    exact hy
  -- `Q₁` sends `α` to `y`.
  let e : AdjoinRoot g ≃ₐ[L] L₁' := (IntermediateField.adjoinRootEquivAdjoin L hαi).trans
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  let Φ : AdjoinRoot g →+* HahnSeries ℝ κ := AdjoinRoot.lift (Q : L →+* HahnSeries ℝ κ) y hy
  have hΦ : ∀ z : L, Φ (e.symm (algebraMap L L₁' z)) = Q z := fun z => by
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    rfl
  let Q₁ : L₁ →ₐ[k] HahnSeries ℝ κ :=
    { toFun := fun z => Φ (e.symm ⟨z, z.2⟩)
      map_one' := by
        change Φ (e.symm 1) = 1
        rw [map_one, map_one]
      map_mul' := fun z w => by
        change Φ (e.symm (⟨z, z.2⟩ * ⟨w, w.2⟩)) = _
        rw [map_mul, map_mul]
      map_zero' := by
        change Φ (e.symm 0) = 0
        rw [map_zero, map_zero]
      map_add' := fun z w => by
        change Φ (e.symm (⟨z, z.2⟩ + ⟨w, w.2⟩)) = _
        rw [map_add, map_add]
      commutes' := fun a => by
        change Φ (e.symm (algebraMap L L₁' (algebraMap k L a))) = _
        rw [hΦ, AlgHom.commutes] }
  refine ⟨Q, Q₁, fun x hx p hp => push_apply_of_mem hpoly hP hx hp, fun x => ?_, fun z => ?_⟩
  · exact hΦ x
  · change Φ (e.symm ⟨z, z.2⟩) ∈ _
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (e.symm ⟨z, z.2⟩)
    rw [← hp, AdjoinRoot.lift_mk, eval₂_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (le_henselizationField _ ⟨p.coeff i, rfl⟩) (pow_mem hyh _)

end FormalAction

end Singularity.Charts
