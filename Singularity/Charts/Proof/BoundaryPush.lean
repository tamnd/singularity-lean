/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushHenselization

/-!
# The push at the boundary of the radius

Item RT-2 of the proof of Statement C (Volume 10, Section 21.3, Part 7) extends a tight formal flow of `L` past `L` along a Gauss element `u` whose radius `c` is the radius of the flow itself, not a smaller one. At such a `c` the realization `Q_u(f) = Σ_e coeff_e α(f) u^e` need not converge on all of `L`: norm-nonincreasing at `c` only bounds the terms by `|f|`. This file builds the push at the boundary from a polynomial model `L = k(t, θ)` (`Charts.FormalFlow.IsPolynomialModel`) and shows it is isometric.

**The construction.** It is general: let `R` be a subalgebra of `L` with fraction field `L` on which the coefficients of `α` have size at most `1`, and `u` a Gauss element of radius `c < 1` over `L`. On `R` the series `Q_u(f)` converges; it is a ring map, injective since at a Gauss element its value is at least its constant term `f`. So it extends to a `k`-embedding `Q_u : L → Ω` with `Q_u(n / d) = Q_u(n) / Q_u(d)` (`Charts.FormalFlow.fractionPush`), which moves each element of `R` by at most `c`. For a polynomial model, `R` is the local ring `O` of `k[t, θ]`: the coefficients of `α` stay in `O` (`Charts.FormalFlow.seriesCoeff_mem_localRing`), so they have size at most `1` (`Charts.FormalFlow.IsPolynomialModel.boundaryPush`).

**Isometry.** For `f ∈ R`, `|Q_u(f)| ≥ |f|` by the Gauss property, and `|Q_u(f)| ≤ |f|` since each term has `|coeff_e α(f)| c^e ≤ |f|` when `α` is norm-nonincreasing at `c`, for instance when `c` is at most the radius. Quotients pass to `L`.

## Main definitions and results

* `Charts.FormalFlow.fractionPush`: the push `Q_u` along a Gauss element of radius `c < 1`, for any subalgebra `R` with fraction field `L` on which the coefficients have size at most `1`.
* `Charts.FormalFlow.absVal_fractionPush`: it is isometric where `α` is norm-nonincreasing at `c`.
* `Charts.FormalFlow.IsPolynomialModel.boundaryPush`: the push `Q_u` along a Gauss element of radius `c < 1`, as a `k`-embedding of `L`.
* `Charts.FormalFlow.IsPolynomialModel.boundaryPush_eq_realize`: on `O` it is the realization.
* `Charts.FormalFlow.IsPolynomialModel.absVal_boundaryPush_sub_le`: on `O` it moves elements by at most `c`.
* `Charts.FormalFlow.IsPolynomialModel.absVal_boundaryPush`: for `c` at most the radius it is isometric.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

variable {F : FormalFlow L} {R : Subalgebra k L} {c : ℝ≥0} {u : HahnSeries ℝ κ}

/-- The realization at `u` with `|u| < 1`, as a `k`-algebra map on a subalgebra `R` of `L` on
which the coefficients of the flow have size at most `1`. -/
def subalgebraPush (F : FormalFlow L)
    (hR : ∀ f ∈ R, ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1)
    (hu : absVal u < 1) : R →ₐ[k] Ω where
  toFun x := F.realize u x
  map_one' := F.realize_one u
  map_mul' x y := F.realize_mul_of (F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hR x x.2))
    (F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hR y y.2))
    (F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hR _ (x * y).2))
  map_zero' := F.realize_zero u
  map_add' x y := F.realize_add_of (F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hR x x.2))
    (F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hR y y.2))
    (F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hR _ (x + y).2))
  commutes' a := F.realize_algebraMap u a

/-- At a Gauss element of radius `c < 1` the push on `R` is injective: its value is at least its
constant term. -/
theorem subalgebraPush_injective
    (hR : ∀ f ∈ R, ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) :
    Function.Injective (F.subalgebraPush hR ((hu.absVal_eq 0).trans_lt hc)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := absVal_realizeTerm_le_realize hu
    (F.absValTendsToZero_realizeTerm_of_le_one le_rfl ((hu.absVal_eq 0).trans_lt hc) (hR x x.2)) 0
  rw [realizeTerm_zero] at h
  change F.realize u x = 0 at hx
  rw [hx, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
  exact Subtype.ext (Subtype.ext h)

/-- **The push along a Gauss element.** Let `R` be a subalgebra of `L` with fraction field `L` on
which the coefficients of the flow have size at most `1`, and `u` a Gauss element of radius
`c < 1` over `L`. The `k`-embedding `Q_u : L → Ω` which on `R` is the realization
`Q_u(f) = Σ_e coeff_e α(f) u^e`, so `Q_u(n / d) = Q_u(n) / Q_u(d)` for `n, d ∈ R`. -/
def fractionPush (F : FormalFlow L)
    (hR : ∀ f ∈ R, ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1)
    [IsFractionRing R L] (hc : c < 1) (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) :
    L →ₐ[k] Ω :=
  IsFractionRing.liftAlgHom (K := L) (F.subalgebraPush_injective hR hc hu)

variable (hR : ∀ f ∈ R, ∀ e, absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : HahnSeries ℝ κ) ≤ 1)
  [IsFractionRing R L] (hc : c < 1) (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c)
include hR hc hu

/-- On `R` the push is the realization. -/
theorem fractionPush_eq_realize {f : L} (hf : f ∈ R) : F.fractionPush hR hc hu f = F.realize u f :=
  IsFractionRing.lift_algebraMap (K := L) (F.subalgebraPush_injective hR hc hu) ⟨f, hf⟩

/-- On `R` the push moves each element by at most `c`. -/
theorem absVal_fractionPush_sub_le {f : L} (hf : f ∈ R) :
    absVal (F.fractionPush hR hc hu f - (f : Ω)) ≤ c := by
  have huc : absVal u = c := hu.absVal_eq 0
  have hconv := F.absValTendsToZero_realizeTerm_of_le_one le_rfl (huc.trans_lt hc) (hR f hf)
  have hsub : F.realize u f - f =
      (hconv.family - HahnSeries.SummableFamily.single 0 (f : Ω)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single,
      realize_eq hconv]
  rw [F.fractionPush_eq_realize hR hc hu hf, hsub]
  refine absVal_hsum_le _ fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, AbsValTendsToZero.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, realizeTerm_zero, sub_self, map_zero]
    exact zero_le
  · rw [Pi.single_eq_of_ne he, sub_zero, realizeTerm, map_mul, map_pow, huc]
    calc _ ≤ 1 * c ^ e := mul_le_mul_of_nonneg_right (hR f hf e) zero_le
      _ ≤ c := by
        rw [one_mul]
        exact pow_le_of_le_one zero_le hc.le he

/-- On `R` the push at a radius `c` where the flow is norm-nonincreasing keeps absolute values:
`|Q_u(f)| ≥ |f|` by the Gauss property, and each term has `|coeff_e α(f)| c^e ≤ |f|`. -/
theorem absVal_fractionPush_of_mem (hnni : IsNormNonincreasingAt L F.toAlgHom c) {f : L}
    (hf : f ∈ R) : absVal (F.fractionPush hR hc hu f) = absVal (f : Ω) := by
  have huc : absVal u = c := hu.absVal_eq 0
  have hconv := F.absValTendsToZero_realizeTerm_of_le_one le_rfl (huc.trans_lt hc) (hR f hf)
  rw [F.fractionPush_eq_realize hR hc hu hf]
  refine le_antisymm ?_ ?_
  · rw [realize_eq hconv]
    refine absVal_hsum_le _ fun e => ?_
    rw [AbsValTendsToZero.family_apply, realizeTerm, map_mul, map_pow, huc]
    exact F.absVal_coeff_mul_le hnni f e
  · have h := absVal_realizeTerm_le_realize hu hconv 0
    rwa [realizeTerm_zero] at h

/-- **The push is isometric.** If the flow is norm-nonincreasing at `c`, that is
`|coeff_e α(f)| c^e ≤ |f|`, then `|Q_u(f)| = |f|` for every `f ∈ L`. -/
theorem absVal_fractionPush (hnni : IsNormNonincreasingAt L F.toAlgHom c) (f : L) :
    absVal (F.fractionPush hR hc hu f) = absVal (f : Ω) := by
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  rw [map_div₀, IntermediateField.coe_div, map_div₀, map_div₀,
    F.absVal_fractionPush_of_mem hR hc hu hnni (f := algebraMap R L x) x.2,
    F.absVal_fractionPush_of_mem hR hc hu hnni (f := algebraMap R L y) y.2]

end FormalFlow

namespace FormalFlow.IsPolynomialModel

variable {F : FormalFlow L} {D : ℕ} {t : Fin D → HahnSeries ℝ κ} {θ : HahnSeries ℝ κ}
  {P : Polynomial (MvPolynomial (Fin D) k)} {c : ℝ≥0} {u : HahnSeries ℝ κ}

/-- The local ring of a polynomial model lies in the unit ball. -/
theorem absVal_le_one_of_mem (hF : F.IsPolynomialModel t θ P) {x : Ω}
    (hx : x ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) : absVal x ≤ 1 := by
  obtain ⟨-, -, -, ht1, hθ1, -⟩ := hF
  refine absVal_le_one_of_mem_localRing (fun a ha => absVal_le_one_of_mem_adjoin ?_ ha) hx
  rintro x (rfl | ⟨i, rfl⟩)
  exacts [hθ1, ht1 i]

/-- On the local ring of a polynomial model the coefficients of the flow have size at most `1`. -/
theorem absVal_coeff_le_one (hF : F.IsPolynomialModel t θ P) {f : L}
    (hf : (f : Ω) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) (e : ℕ) :
    absVal ((PowerSeries.coeff e (F.toAlgHom f) : L) : Ω) ≤ 1 := by
  have h := hF.absVal_le_one_of_mem
    (F.seriesCoeff_mem_localRing hF.2.1 hF.2.2.2.2.2.1 hF.2.2.2.2.2.2.1
      (fun i => (hF.2.2.2.2.2.2.2 i).1) hf e)
  simpa only [seriesCoeff, ofAmbient_coe] using h

/-- On the local ring of a polynomial model the realization at `u` with `|u| < 1` converges. -/
theorem absValTendsToZero_realizeTerm_of_mem (hF : F.IsPolynomialModel t θ P)
    (hu : absVal u < 1) {f : L}
    (hf : (f : Ω) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) :
    AbsValTendsToZero (F.realizeTerm u f) :=
  F.absValTendsToZero_realizeTerm_of_le_one le_rfl hu (hF.absVal_coeff_le_one hf)

/-- Every element of `L = k(t, θ)` is a quotient of two elements of `k[t, θ]`. -/
theorem exists_div (hF : F.IsPolynomialModel t θ P) (f : L) :
    ∃ a b : L, (a : Ω) ∈ Algebra.adjoin k (insert θ (Set.range t)) ∧
      (b : Ω) ∈ Algebra.adjoin k (insert θ (Set.range t)) ∧ b ≠ 0 ∧ f = a / b := by
  have hL := hF.2.1
  have hAL : ∀ a ∈ Algebra.adjoin k (insert θ (Set.range t)), a ∈ L := fun a ha => by
    rw [hL]; exact IntermediateField.algebra_adjoin_le_adjoin k _ ha
  have hf : (f : Ω) ∈ IntermediateField.adjoin k (insert θ (Set.range t)) := hL ▸ f.2
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := exists_div_of_mem_adjoin hf
  refine ⟨⟨a, hAL a ha⟩, ⟨b, hAL b hb⟩, ha, hb, fun h => hb0 (congrArg Subtype.val h),
    Subtype.ext ?_⟩
  simpa using hab

/-- `L` is the fraction field of the local ring of the model. -/
theorem isFractionRing (hF : F.IsPolynomialModel t θ P) :
    IsFractionRing ((localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val) L :=
  IsFractionRing.of_field _ L fun z => by
    obtain ⟨a, b, ha, hb, -, hab⟩ := hF.exists_div z
    exact ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩, hab⟩

/-- **The push at the boundary.** For a polynomial model `L = k(t, θ)` of the formal flow `α` and
a Gauss element `u` of radius `c < 1` over `L`, the `k`-embedding `Q_u : L → Ω` which on the
local ring of `k[t, θ]` is the realization `Q_u(f) = Σ_e coeff_e α(f) u^e`. -/
def boundaryPush (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) : L →ₐ[k] Ω :=
  haveI := hF.isFractionRing
  F.fractionPush
    (R := (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val)
    (fun _ hf e => hF.absVal_coeff_le_one hf e) hc hu

/-- On the local ring of the model the push at the boundary is the realization. -/
theorem boundaryPush_eq_realize (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) {f : L}
    (hf : (f : Ω) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) :
    hF.boundaryPush hc hu f = F.realize u f :=
  haveI := hF.isFractionRing
  F.fractionPush_eq_realize
    (R := (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val)
    (fun _ hf e => hF.absVal_coeff_le_one hf e) hc hu hf

/-- On the local ring of the model the push at the boundary moves each element by at most `c`. -/
theorem absVal_boundaryPush_sub_le (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) {f : L}
    (hf : (f : Ω) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) :
    absVal (hF.boundaryPush hc hu f - (f : Ω)) ≤ c :=
  haveI := hF.isFractionRing
  F.absVal_fractionPush_sub_le
    (R := (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val)
    (fun _ hf e => hF.absVal_coeff_le_one hf e) hc hu hf

/-- The push at the boundary agrees with the realization on the local ring of the model and
moves its elements by at most `c`: the hypothesis of the Hensel push
(`Charts.FormalFlow.henselization_adjoin_push_eq`). -/
theorem boundaryPush_spec (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (a : L)
    (ha : (a : Ω) ∈ localRing (Algebra.adjoin k (insert θ (Set.range t)))) :
    hF.boundaryPush hc hu a = F.realize u a ∧ absVal (hF.boundaryPush hc hu a - (a : Ω)) ≤ c :=
  ⟨hF.boundaryPush_eq_realize hc hu ha, hF.absVal_boundaryPush_sub_le hc hu ha⟩

/-- **The push at the boundary is isometric.** For a Gauss element `u` of radius `c` at most the
radius of the flow, `|Q_u(f)| = |f|` for every `f ∈ L`. -/
theorem absVal_boundaryPush (hF : F.IsPolynomialModel t θ P) (hc : c < 1)
    (hu : IsGaussTuple L (fun _ : Fin 1 => u) fun _ => c) (hcr : c ≤ F.radius) (f : L) :
    absVal (hF.boundaryPush hc hu f) = absVal (f : Ω) :=
  haveI := hF.isFractionRing
  F.absVal_fractionPush
    (R := (localRing (Algebra.adjoin k (insert θ (Set.range t)))).comap L.val)
    (fun _ hf e => hF.absVal_coeff_le_one hf e) hc hu
    ((F.isNormNonincreasingAt_iff (hcr.trans F.radius_le_cap)).2 hcr) f

end FormalFlow.IsPolynomialModel

end

end Singularity.Charts
