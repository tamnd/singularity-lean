/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Singularity.Flows.Additive
import Singularity.Flows.Radius
import Singularity.Flows.Taylor

/-!
# The translation along a transcendental element

This file proves Steps 2, 3 and 4 of Example 18.3.9 of Volume 10 in an abstract form. Let `F` be a field and `F(Y)` the rational function field. The translation `θ(g)(t) = g(Y + t)` is a Hasse-Schmidt map of `F(Y)` (`Singularity.RatFuncTranslation.translation`). It is the identity on `F`, it sends `Y` to `Y + t`, its coefficients on polynomials are the Hasse derivatives, and it is iterative.

Let `Ω` be an algebraically closed field with a valuation `v : Ω → ℝ≥0`, let `φ : F → Ω` be a ring map and `y ∈ Ω` an element with `P(y) ≠ 0` for every nonzero `P ∈ F[Y]`. Then `g ↦ g(y)` embeds `F(Y)` in `Ω` (`Singularity.RatFuncTranslation.ev`), and `F(Y)` gets the valuation `|g| = v(g(y))`. Suppose that every root `α ∈ Ω` of every nonzero `P^φ` has `|y - α| > ρ`. Then for each `g ≠ 0` there is `c > ρ` with `|θ_m g| c^m ≤ |g|` for all `m`. So `θ` satisfies (F1) and (F4) at `ρ`. In Example 18.3.9, `F = k(x)`, `Ω` is the Hahn field and `ρ = e^{-1}`.

The proof is Step 3 of the book. Write `g = P/Q` and factor `P^φ = a ∏_i (Y - α_i)` over `Ω`. Then `P^φ(y + t) = a ∏_i ((y - α_i) + t)`. A power series `S` is dominated at `c` (`Singularity.RatFuncTranslation.IsDominated`) if `|S_m| c^m ≤ |S_0|` for all `m`. The factor `(y - α_i) + t` is dominated at each `c ≤ |y - α_i|`, and dominated series are closed under products. A quotient `S = U / T` of dominated series is dominated too, by induction on the index (`Singularity.RatFuncTranslation.IsDominated.of_mul`). So the translate `θ(g)(y) = P^φ(y + t) / Q^φ(y + t)` is dominated at `c`.

Step 4 is the sharpness (F3). If a root `α₀` of `P^φ` is strictly nearer to `y` than the other roots, write `P^φ = (Y - α₀) R`. Then `R(y + t)` is dominated at some `c > |y - α₀|`, so `|P(y)| = |y - α₀| |P'(y)|` (`Singularity.RatFuncTranslation.valuation_eval_eq_mul_derivative`). If such `P` and `α₀` exist with `|y - α₀| ≤ Λ₁` for every `Λ₁ > ρ`, then `θ` is an approximate flow of radius `ρ`.

## Main definitions

* `Singularity.RatFuncTranslation.translation`: the translation `g(Y) ↦ g(Y + t)`, a Hasse-Schmidt map of `F(Y)`.
* `Singularity.RatFuncTranslation.ev`: the embedding `g ↦ g(y)` of `F(Y)` in `Ω`.
* `Singularity.RatFuncTranslation.IsDominated`: `|S_m| c^m ≤ |S_0|` for all `m`.

## Main results

* `Singularity.RatFuncTranslation.translation_coeff_algebraMap`: on a polynomial `P`, `θ_n P = D_n P`.
* `Singularity.RatFuncTranslation.translation_isIterative`: Example 18.3.9(2), the translation is iterative.
* `Singularity.RatFuncTranslation.exists_isDominated`: Example 18.3.9(3), for `g ≠ 0` there is `c > ρ` with `|θ_m g| c^m ≤ |g|` for all `m`.
* `Singularity.RatFuncTranslation.translation_lt` and `Singularity.RatFuncTranslation.translation_tendsto`: (F1) and (F4) at `ρ`.
* `Singularity.RatFuncTranslation.translation_isApproximateFlow` and `Singularity.RatFuncTranslation.translation_radius`: Example 18.3.9(4), the translation is an approximate flow of radius `ρ`.
-/

open Polynomial Filter Topology NNReal

noncomputable section

namespace Singularity

namespace RatFuncTranslation

section Translation

variable {F : Type*} [Field F]

/-- The ring map `F[Y] → F(Y)[[t]]`, `P ↦ P(Y + t) = ∑_n (D_n P) t^n`. -/
def polyTranslate : F[X] →+* PowerSeries (RatFunc F) :=
  (PowerSeries.map (algebraMap F[X] (RatFunc F))).comp
    (Polynomial.coeToPowerSeries.ringHom.comp ((taylorAlgHom X).toRingHom.comp (mapRingHom C)))

theorem coeff_polyTranslate (P : F[X]) (n : ℕ) :
    PowerSeries.coeff n (polyTranslate P) = algebraMap F[X] (RatFunc F) (hasseDeriv n P) := by
  simp only [polyTranslate, RingHom.comp_apply, PowerSeries.coeff_map,
    coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, coe_mapRingHom]
  exact congrArg _ (coeff_taylor_X_map_C P n)

theorem isUnit_polyTranslate (Q : nonZeroDivisors F[X]) : IsUnit (polyTranslate (Q : F[X])) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_polyTranslate, hasseDeriv_zero', isUnit_iff_ne_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors Q.2

/-- The translation `g(Y) ↦ g(Y + t)` of `F(Y)`, as a ring map `F(Y) → F(Y)[[t]]`. -/
def translate : RatFunc F →+* PowerSeries (RatFunc F) :=
  IsLocalization.lift (M := nonZeroDivisors F[X]) isUnit_polyTranslate

theorem translate_algebraMap (P : F[X]) :
    translate (algebraMap F[X] (RatFunc F) P) = polyTranslate P :=
  IsLocalization.lift_eq _ _

theorem constantCoeff_translate (f : RatFunc F) : PowerSeries.constantCoeff (translate f) = f := by
  have h : PowerSeries.constantCoeff.comp translate = RingHom.id (RatFunc F) :=
    IsLocalization.ringHom_ext (nonZeroDivisors F[X]) <| RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, translate_algebraMap,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_polyTranslate, hasseDeriv_zero',
        RingHom.comp_apply, RingHom.id_apply]
  exact RingHom.congr_fun h f

/-- The translation `θ(g)(t) = g(Y + t)`, a Hasse-Schmidt map of `F(Y)`. -/
def translation : HasseSchmidtMap (RatFunc F) :=
  { translate with constantCoeff_apply' := constantCoeff_translate }

theorem translation_toRingHom : (translation (F := F)).toRingHom = translate := rfl

/-- On a polynomial `P`, the coefficient `θ_n P` is the Hasse derivative `D_n P`. -/
theorem translation_coeff_algebraMap (n : ℕ) (P : F[X]) :
    translation.coeff n (algebraMap F[X] (RatFunc F) P) =
      algebraMap F[X] (RatFunc F) (hasseDeriv n P) := by
  rw [HasseSchmidtMap.coeff_apply, translation_toRingHom, translate_algebraMap, coeff_polyTranslate]

/-- The translation is the identity on the constants `F`. -/
theorem translate_algebraMap_C (a : F) :
    translate (algebraMap F[X] (RatFunc F) (C a)) =
      PowerSeries.C (algebraMap F[X] (RatFunc F) (C a)) := by
  ext n
  rw [translate_algebraMap, coeff_polyTranslate, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hasseDeriv_zero']
    simp
  · rw [hasseDeriv_C n a hn, map_zero]
    simp [hn.ne']

/-- The translation sends `Y` to `Y + t`. -/
theorem translate_algebraMap_X :
    translate (algebraMap F[X] (RatFunc F) X) =
      PowerSeries.C (algebraMap F[X] (RatFunc F) X) + PowerSeries.X := by
  ext n
  rw [translate_algebraMap, coeff_polyTranslate, map_add, PowerSeries.coeff_C,
    PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · rw [hasseDeriv_zero']
    simp
  · rw [hasseDeriv_one', derivative_X, map_one]
    simp
  · rw [hasseDeriv_X (n + 1 + 1) (by omega), map_zero]
    simp

/-- Example 18.3.9(2): the translation is iterative, `θ_m θ_l = C(m + l, l) θ_{m + l}`. Both `θ^{(t)} ∘ θ^{(s)}` and `θ^{(s + t)}` are ring maps that agree on `F` and send `Y` to `Y + s + t`. -/
theorem translation_isIterative : (translation (F := F)).IsIterative := by
  have ha : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X (Sum.inl ()) +
      MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) (RatFunc F))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  have h : (extendCoeffwise translate).comp translate =
      (MvPowerSeries.substAlgHom ha).toRingHom.comp translate := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors F[X]) (Polynomial.ringHom_ext
      (fun a => ?_) ?_)
    · simp only [RingHom.comp_apply, translate_algebraMap_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, PowerSeries.C_apply, extendCoeffwise,
        MvPowerSeries.map_C, sumFlatten_C_C, MvPowerSeries.subst_C]
    · simp only [RingHom.comp_apply, translate_algebraMap_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, PowerSeries.C_apply,
        PowerSeries.X_apply, extendCoeffwise, map_add, MvPowerSeries.map_C,
        MvPowerSeries.map_X, sumFlatten_C_C, sumFlatten_C_X, sumFlatten_X,
        MvPowerSeries.subst_C, MvPowerSeries.subst_X ha]
      ring
  rw [HasseSchmidtMap.isIterative_iff]
  intro g
  rw [translation_toRingHom]
  simpa using RingHom.congr_fun h g

end Translation

section Dominated

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0)

/-- The power series `S = ∑ S_m t^m` is dominated at `c` if `|S_m| c^m ≤ |S_0|` for all `m`: its Gauss norm at `c` is reached at the constant term. -/
def IsDominated (c : ℝ≥0) (S : PowerSeries Ω) : Prop :=
  ∀ m, v (PowerSeries.coeff m S) * c ^ m ≤ v (PowerSeries.constantCoeff S)

/-- The ultrametric inequality for a finite sum, with a weight `a`. -/
theorem valuation_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {a g : ℝ≥0}
    (h : ∀ i ∈ s, v (f i) * a ≤ g) : v (∑ i ∈ s, f i) * a ≤ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (mul_le_mul_left (v.map_add _ _) a).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {v}

theorem isDominated_C (c : ℝ≥0) (a : Ω) : IsDominated v c (PowerSeries.C a) := fun m => by
  rw [PowerSeries.coeff_C, PowerSeries.constantCoeff_C]
  split_ifs with h
  · rw [h, pow_zero, mul_one]
  · rw [map_zero, zero_mul]
    exact zero_le

theorem isDominated_one (c : ℝ≥0) : IsDominated v c 1 := by
  simpa using isDominated_C (v := v) c 1

/-- The series `u + t` is dominated at each `c ≤ |u|`. -/
theorem isDominated_X_add_C {c : ℝ≥0} {u : Ω} (h : c ≤ v u) :
    IsDominated v c ((X + C u : Ω[X]) : PowerSeries Ω) := fun m => by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_coe]
  rcases m with _ | _ | m
  · simp
  · simpa using h
  · simp [coeff_X, coeff_C]

theorem IsDominated.mul {c : ℝ≥0} {S T : PowerSeries Ω} (hS : IsDominated v c S)
    (hT : IsDominated v c T) : IsDominated v c (S * T) := fun m => by
  rw [PowerSeries.coeff_mul, map_mul, map_mul]
  refine valuation_sum_mul_le v _ _ fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [map_mul, ← hij, pow_add, mul_mul_mul_comm]
  exact mul_le_mul' (hS _) (hT _)

theorem isDominated_multiset_prod {c : ℝ≥0} (s : Multiset (PowerSeries Ω))
    (h : ∀ S ∈ s, IsDominated v c S) : IsDominated v c s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using isDominated_one (v := v) c
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul (ih fun S hS => h S (Multiset.mem_cons_of_mem hS))

/-- A quotient of dominated series is dominated: if `S T` and `T` are dominated at `c` and `T_0 ≠ 0`, so is `S`. The coefficient `S_m T_0` is `(S T)_m - ∑_{i < m} S_i T_{m - i}`, and induction on `m` bounds each term. -/
theorem IsDominated.of_mul {c : ℝ≥0} {S T : PowerSeries Ω} (hST : IsDominated v c (S * T))
    (hT : IsDominated v c T) (hT0 : PowerSeries.constantCoeff T ≠ 0) : IsDominated v c S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hv : 0 < v (PowerSeries.constantCoeff T) := v.pos_iff.2 hT0
  have key : PowerSeries.coeff m S * PowerSeries.constantCoeff T =
      PowerSeries.coeff m (S * T) -
        ∑ i ∈ Finset.range m, PowerSeries.coeff i S * PowerSeries.coeff (m - i) T := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      add_sub_cancel_left]
  have h0 : v (PowerSeries.constantCoeff (S * T)) =
      v (PowerSeries.constantCoeff S) * v (PowerSeries.constantCoeff T) := by
    rw [map_mul, map_mul]
  refine le_of_mul_le_mul_right ?_ hv
  calc v (PowerSeries.coeff m S) * c ^ m * v (PowerSeries.constantCoeff T)
      = v (PowerSeries.coeff m S * PowerSeries.constantCoeff T) * c ^ m := by
        rw [map_mul]
        ring
    _ ≤ max (v (PowerSeries.coeff m (S * T)))
          (v (∑ i ∈ Finset.range m, PowerSeries.coeff i S * PowerSeries.coeff (m - i) T)) *
          c ^ m := by
        rw [key]
        exact mul_le_mul_left (v.map_sub _ _) _
    _ ≤ v (PowerSeries.constantCoeff S) * v (PowerSeries.constantCoeff T) := by
        rw [max_mul_of_nonneg _ _ zero_le]
        refine max_le ((hST m).trans h0.le) (valuation_sum_mul_le v _ _ fun i hi => ?_)
        have him : i < m := Finset.mem_range.1 hi
        rw [map_mul, ← Nat.add_sub_cancel' him.le, pow_add, Nat.add_sub_cancel_left,
          mul_mul_mul_comm]
        exact mul_le_mul' (ih i him) (hT _)

/-- The series `a ∏_{α ∈ s} ((y - α) + t)`, the polynomial `a ∏_{α ∈ s} (Y - α)` at `y + t`, is dominated at each `c ≤ |y - α|` for all `α ∈ s`. -/
theorem isDominated_taylor_C_mul_prod {c : ℝ≥0} (a y : Ω) (s : Multiset Ω)
    (h : ∀ α ∈ s, c ≤ v (y - α)) :
    IsDominated v c ((taylor y (C a * (s.map fun α => X - C α).prod) : Ω[X]) : PowerSeries Ω) := by
  have hP : taylor y (C a * (s.map fun α => X - C α).prod) =
      C a * (s.map fun α => X + C (y - α)).prod := by
    have ht : ∀ Q, taylor y Q = taylorAlgHom y Q := fun _ => rfl
    rw [ht, map_mul, map_multiset_prod, Multiset.map_map, ← ht, taylor_C]
    congr 2
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, map_sub, ← ht, taylor_X, taylor_C]
    ring
  rw [← coeToPowerSeries.ringHom_apply, hP, map_mul, map_multiset_prod, Multiset.map_map]
  refine IsDominated.mul ?_ (isDominated_multiset_prod _ fun S hS => ?_)
  · rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    exact isDominated_C c _
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hS
    exact isDominated_X_add_C (h α hα)

/-- Over an algebraically closed field, `P(y + t)` is dominated at `c` when `c ≤ |y - α|` for every root `α` of `P`: it is `a ∏_α ((y - α) + t)`. -/
theorem isDominated_taylor [IsAlgClosed Ω] {c : ℝ≥0} (P : Ω[X]) (y : Ω)
    (h : ∀ α ∈ P.roots, c ≤ v (y - α)) : IsDominated v c ((taylor y P : Ω[X]) : PowerSeries Ω) := by
  rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree]
  exact isDominated_taylor_C_mul_prod _ y _ h

end Dominated

section Valued

variable {F : Type*} [Field F] {Ω : Type*} [Field Ω] (φ : F →+* Ω) (y : Ω)
  (hy : ∀ P : F[X], P ≠ 0 → eval₂ φ y P ≠ 0)

/-- The embedding `g ↦ g(y)` of `F(Y)` in `Ω`, for `y` transcendental over `F`. -/
def ev : RatFunc F →+* Ω :=
  IsLocalization.lift (M := nonZeroDivisors F[X]) (g := eval₂RingHom φ y)
    fun Q => isUnit_iff_ne_zero.2 (hy Q (nonZeroDivisors.ne_zero Q.2))

theorem ev_algebraMap (P : F[X]) : ev φ y hy (algebraMap F[X] (RatFunc F) P) = eval₂ φ y P :=
  IsLocalization.lift_eq _ _

theorem ev_algebraMap_self (a : F) : ev φ y hy (algebraMap F (RatFunc F) a) = φ a := by
  rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), ev_algebraMap, Polynomial.algebraMap_eq,
    eval₂_C]

/-- Applied coefficientwise, `g ↦ g(y)` sends the translate `P(Y + t)` to `P^φ(y + t)`. -/
theorem map_ev_translate_algebraMap (P : F[X]) :
    PowerSeries.map (ev φ y hy) (translate (algebraMap F[X] (RatFunc F) P)) =
      ((taylor y (P.map φ) : Ω[X]) : PowerSeries Ω) := by
  ext n
  rw [PowerSeries.coeff_map, translate_algebraMap, coeff_polyTranslate, ev_algebraMap,
    Polynomial.coeff_coe, taylor_coeff, hasseDeriv_map, eval_map]

theorem constantCoeff_map_ev_translate (f : RatFunc F) :
    PowerSeries.constantCoeff (PowerSeries.map (ev φ y hy) (translate f)) = ev φ y hy f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_translate]

variable {φ y hy} {v : Valuation Ω ℝ≥0}

/-- Example 18.3.9, Step 3: if `c ≤ |y - α|` for every root `α` of the numerator and the denominator of `g`, then `θ(g)(y) = g(y + t)` is dominated at `c`. -/
theorem isDominated_translate [IsAlgClosed Ω] {c : ℝ≥0} (f : RatFunc F)
    (h : ∀ α ∈ (f.num.map φ).roots + (f.denom.map φ).roots, c ≤ v (y - α)) :
    IsDominated v c (PowerSeries.map (ev φ y hy) (translate f)) := by
  have hQ : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero
      f.denom_ne_zero)
  have hmul : PowerSeries.map (ev φ y hy) (translate f) *
      PowerSeries.map (ev φ y hy) (translate (algebraMap F[X] (RatFunc F) f.denom)) =
      PowerSeries.map (ev φ y hy) (translate (algebraMap F[X] (RatFunc F) f.num)) := by
    have hf : f * algebraMap F[X] (RatFunc F) f.denom = algebraMap F[X] (RatFunc F) f.num := by
      rw [eq_comm, ← div_eq_iff hQ, RatFunc.num_div_denom]
    rw [← map_mul, ← map_mul, hf]
  refine IsDominated.of_mul
    (T := PowerSeries.map (ev φ y hy) (translate (algebraMap F[X] (RatFunc F) f.denom))) ?_ ?_ ?_
  · rw [hmul, map_ev_translate_algebraMap]
    exact isDominated_taylor _ y fun α hα => h α (Multiset.mem_add.2 (Or.inl hα))
  · rw [map_ev_translate_algebraMap]
    exact isDominated_taylor _ y fun α hα => h α (Multiset.mem_add.2 (Or.inr hα))
  · rw [constantCoeff_map_ev_translate, ev_algebraMap]
    exact hy _ f.denom_ne_zero

/-- A finite multiset of points at distance more than `ρ` from `y` has a common lower bound `c > ρ` for these distances. -/
theorem exists_lt_le_of_multiset (ρ : ℝ≥0) (s : Multiset Ω) (h : ∀ α ∈ s, ρ < v (y - α)) :
    ∃ c, ρ < c ∧ ∀ α ∈ s, c ≤ v (y - α) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨ρ + 1, lt_add_one ρ, fun α hα => absurd hα (Multiset.notMem_zero α)⟩
  | cons a s ih =>
    obtain ⟨c, hc, hcs⟩ := ih fun α hα => h α (Multiset.mem_cons_of_mem hα)
    refine ⟨min c (v (y - a)), lt_min hc (h a (Multiset.mem_cons_self a s)), fun α hα => ?_⟩
    rcases Multiset.mem_cons.1 hα with rfl | hα
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcs α hα)

/-- If the root `α₀` of `P` is strictly nearer to `y` than the other roots, then `|P(y)| = |y - α₀| |P'(y)|`. Write `P = (Y - α₀) R`. Then `P' = R + (Y - α₀) R'`, and `R(y + t)` is dominated at some `c > |y - α₀|`, so `|(y - α₀) R'(y)| < |R(y)|`. -/
theorem valuation_eval_eq_mul_derivative [IsAlgClosed Ω] [DecidableEq Ω] (P : Ω[X]) {α₀ : Ω}
    (hα₀ : α₀ ∈ P.roots) (hfar : ∀ α ∈ P.roots.erase α₀, v (y - α₀) < v (y - α)) :
    v (P.eval y) = v (y - α₀) * v ((derivative P).eval y) := by
  obtain ⟨R, hR⟩ : ∃ R, R = C P.leadingCoeff * ((P.roots.erase α₀).map fun α => X - C α).prod :=
    ⟨_, rfl⟩
  have hPR : P = (X - C α₀) * R := by
    rw [hR]
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      IsAlgClosed.card_roots_eq_natDegree, ← Multiset.cons_erase hα₀, Multiset.map_cons,
      Multiset.prod_cons]
    ring
  obtain ⟨c, hc, hcs⟩ := exists_lt_le_of_multiset (v (y - α₀)) _ hfar
  have hdom : IsDominated v c ((taylor y R : Ω[X]) : PowerSeries Ω) := by
    rw [hR]
    exact isDominated_taylor_C_mul_prod _ y _ hcs
  have h1 := hdom 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.coeff_coe, taylor_coeff_one, taylor_coeff_zero, pow_one] at h1
  have hlt : v ((y - α₀) * (derivative R).eval y) < v (R.eval y) ∨ (derivative R).eval y = 0 := by
    rcases eq_or_ne ((derivative R).eval y) 0 with h0 | h0
    · exact Or.inr h0
    · refine Or.inl ?_
      rw [map_mul, mul_comm]
      exact (mul_lt_mul_of_pos_left hc (v.pos_iff.2 h0)).trans_le h1
  simp only [hPR, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, map_mul]
  congr 1
  rcases hlt with hlt | h0
  · rw [v.map_add_eq_of_lt_left hlt]
  · rw [h0, mul_zero, add_zero]

variable (hy) {ρ : ℝ≥0}

/-- Example 18.3.9(3): if every root `α` of every nonzero `P^φ` has `|y - α| > ρ`, then for each `g` there is `c > ρ` with `|θ_m g| c^m ≤ |g|` for all `m`, where `|g| = v(g(y))`. -/
theorem exists_isDominated [IsAlgClosed Ω]
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α)) (f : RatFunc F) :
    ∃ c, ρ < c ∧ ∀ m, v (ev φ y hy (translation.coeff m f)) * c ^ m ≤ v (ev φ y hy f) := by
  have hd : ∀ P : F[X], ∀ α ∈ (P.map φ).roots, ρ < v (y - α) := fun P α hα => by
    rcases eq_or_ne P 0 with rfl | hP
    · simp at hα
    · exact hdist P hP α hα
  obtain ⟨c, hc, hcs⟩ := exists_lt_le_of_multiset ρ _ fun α hα =>
    (Multiset.mem_add.1 hα).elim (hd _ α) (hd _ α)
  refine ⟨c, hc, fun m => ?_⟩
  have h := isDominated_translate (hy := hy) f hcs m
  rwa [PowerSeries.coeff_map, constantCoeff_map_ev_translate] at h

/-- Example 18.3.9(3), (F1): `|θ_m g| ρ^m < |g|` for `g ≠ 0` and `m > 0`. -/
theorem translation_lt [IsAlgClosed Ω]
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α)) {f : RatFunc F}
    (hf : f ≠ 0) {m : ℕ} (hm : 0 < m) :
    v (ev φ y hy (translation.coeff m f)) * ρ ^ m < v (ev φ y hy f) := by
  obtain ⟨c, hc, h⟩ := exists_isDominated hy hdist f
  have hpos : 0 < v (ev φ y hy f) := v.pos_iff.2 ((_root_.map_ne_zero _).2 hf)
  rcases eq_or_ne (v (ev φ y hy (translation.coeff m f))) 0 with h0 | h0
  · rwa [h0, zero_mul]
  · exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc zero_le hm.ne')
      (pos_iff_ne_zero.2 h0)).trans_le (h m)

/-- Example 18.3.9(3), (F4): `|θ_m g| ρ^m` tends to `0`. -/
theorem translation_tendsto [IsAlgClosed Ω]
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α)) (f : RatFunc F) :
    Tendsto (fun m => v (ev φ y hy (translation.coeff m f)) * ρ ^ m) atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := exists_isDominated hy hdist f
  have hc0 : 0 < c := lt_of_le_of_lt zero_le hc
  have hlim : Tendsto (fun m : ℕ => v (ev φ y hy f) * (ρ / c) ^ m) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((div_lt_one hc0).2 hc)).const_mul (v (ev φ y hy f))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun m => ?_
  calc v (ev φ y hy (translation.coeff m f)) * ρ ^ m
      = v (ev φ y hy (translation.coeff m f)) * c ^ m * (ρ / c) ^ m := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hc0.ne']
    _ ≤ v (ev φ y hy f) * (ρ / c) ^ m := mul_le_mul_left (h m) _

/-- Example 18.3.9, Steps 2 to 4: the translation is an approximate flow of radius `ρ` for `|g| = v(g(y))`. Condition (F3) holds when, for each `Λ₁ > ρ`, some nonzero `P` has a root `α₀` with `|y - α₀| ≤ Λ₁` strictly nearer to `y` than its other roots: then `|P| = |y - α₀| |θ_1 P| ≤ |θ_1 P| Λ₁`. -/
theorem translation_isApproximateFlow [IsAlgClosed Ω] [DecidableEq Ω] (hρ : 0 < ρ)
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α))
    (hsharp : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ ∃ α₀ ∈ (P.map φ).roots, v (y - α₀) ≤ Λ₁ ∧
      ∀ α ∈ (P.map φ).roots.erase α₀, v (y - α₀) < v (y - α)) :
    IsApproximateFlow (v.comap (ev φ y hy)) translate ρ where
  pos := hρ
  constantCoeff_eq := constantCoeff_translate
  lt _ hg _ hm := translation_lt hy hdist hg hm
  almostAdditive := ⟨0, zero_lt_one, fun g l m => by
    have h := translation_isIterative m l g
    rw [HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply, HasseSchmidtMap.coeff_apply,
      translation_toRingHom] at h
    rw [h, sub_self, map_zero, zero_mul, zero_mul]⟩
  sharp Λ₁ hΛ := by
    obtain ⟨P, hP, α₀, hα₀, hle, hfar⟩ := hsharp Λ₁ hΛ
    refine ⟨algebraMap F[X] (RatFunc F) P, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hP), 1, one_pos, ?_⟩
    have h := translation_coeff_algebraMap 1 P
    rw [HasseSchmidtMap.coeff_apply, translation_toRingHom] at h
    rw [Valuation.comap_apply, Valuation.comap_apply, h, ev_algebraMap, ev_algebraMap, pow_one,
      hasseDeriv_one', ← eval_map, ← eval_map, ← derivative_map,
      valuation_eval_eq_mul_derivative _ hα₀ hfar, mul_comm (v (y - α₀))]
    exact mul_le_mul_right hle _

/-- Example 18.3.9: under the hypotheses of `translation_isApproximateFlow`, the radius of the translation is `ρ`. -/
theorem translation_radius [IsAlgClosed Ω] [DecidableEq Ω] (hρ : 0 < ρ)
    (hdist : ∀ P : F[X], P ≠ 0 → ∀ α ∈ (P.map φ).roots, ρ < v (y - α))
    (hsharp : ∀ Λ₁, ρ < Λ₁ → ∃ P : F[X], P ≠ 0 ∧ ∃ α₀ ∈ (P.map φ).roots, v (y - α₀) ≤ Λ₁ ∧
      ∀ α ∈ (P.map φ).roots.erase α₀, v (y - α₀) < v (y - α)) :
    translation.radius (v.comap (ev φ y hy)) = ρ := by
  have h := translation_isApproximateFlow hy hρ hdist hsharp
  refine ((HasseSchmidtMap.isApproxFlow_radius_iff hρ).1 ⟨fun g hg m hm => ?_, fun Λ₁ hΛ => ?_⟩).1
  · rw [HasseSchmidtMap.coeff_apply, translation_toRingHom]
    exact h.lt g hg m hm
  · simp only [HasseSchmidtMap.coeff_apply, translation_toRingHom]
    exact h.sharp Λ₁ hΛ

end Valued

end RatFuncTranslation

end Singularity
