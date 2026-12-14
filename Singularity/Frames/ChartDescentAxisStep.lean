/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Singularity.Frames.Hartogs.Translate
import Singularity.Algebra.GenericTranslateSnc
import Singularity.Reduction.Snc

/-!
# Chart descent: one axis

Let `W` be a local subring of a field `L` and `ψ : L → L⟦X⟧` a flow in one variable that keeps `W`. Read on `W`, the flow is a ring map `Θ : W → W⟦X⟧` (`axisFlow`), and its generic translate is the localization of `W` at the prime of the `f` such that every coefficient of `ψ f` lies in the maximal ideal of `W` (`axisTranslate`). This file reads the descent of regularity and snc along `Θ`, which is on main for an abstract local ring, in subrings of `L`. It is step G18c′-2 of the chart descent of Statement P (item PC.7g): the descent along `d` axes iterates it.

* Every flow in one variable that keeps `W` keeps the translate (`preserves_axisTranslate`): for `b ∈ W` outside the prime, `ψ b` has the unit `b` as constant term.
* An element of `W` lies in the maximal ideal of the translate exactly when every coefficient of `ψ f` lies in the maximal ideal of `W` (`coe_mem_maxSet_axisTranslate_iff`).
* If `ψ a = a U` with `U` a series over `W`, and the radical of `(a)` is snc in the translate, then it is snc in `W` (`isSncAt_radical_of_axisTranslate`).

## Main definitions

* `axisFlow`: a flow in one variable that keeps `W`, read as a ring map `W → W⟦X⟧`.
* `axisTranslate`: the generic translate of `W` under that flow, a local subring of `L`.

## Main results

* `mem_axisTranslate_iff`, `coe_mem_maxSet_axisTranslate_iff`, `preserves_axisTranslate`.
* `isSncAt_radical_of_axisTranslate`: snc descends along one axis.
-/

open PowerSeries IsLocalRing Ideal Singularity.Hartogs

universe u

namespace Singularity.Charts.ValuedField

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- A series over `L` whose coefficients lie in `A`, read as a series over `A`. -/
private noncomputable def seriesOver (A : Subring L) (F : PowerSeries L) (hF : ∀ n, coeff n F ∈ A) :
    PowerSeries A :=
  PowerSeries.mk fun n => ⟨coeff n F, hF n⟩

private theorem map_seriesOver (A : Subring L) (F : PowerSeries L) (hF : ∀ n, coeff n F ∈ A) :
    PowerSeries.map A.subtype (seriesOver A F hF) = F := by
  ext n
  rw [coeff_map, seriesOver, coeff_mk]
  rfl

private theorem map_subtype_inj {A : Subring L} {F G : PowerSeries A}
    (h : PowerSeries.map A.subtype F = PowerSeries.map A.subtype G) : F = G := by
  ext n
  have h' := congrArg (coeff n) h
  rw [coeff_map, coeff_map] at h'
  exact h'

/-- The coefficients of a product of series over `A` lie in `A`. -/
private theorem coeff_mul_mem {A : Subring L} {F G : PowerSeries L} (hF : ∀ n, coeff n F ∈ A)
    (hG : ∀ n, coeff n G ∈ A) (n : ℕ) : coeff n (F * G) ∈ A := by
  rw [coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hF x.1) (hG x.2)

/-- A flow `ψ` in one variable that keeps a subring `A`, read as a ring map `A → A⟦X⟧`. -/
noncomputable def axisFlow (ψ : L →ₐ[k] PowerSeries L) {A : Subring L}
    (hψA : ∀ f ∈ A, ∀ n, coeff n (ψ f) ∈ A) : A →+* PowerSeries A where
  toFun f := seriesOver A (ψ f) (hψA f f.2)
  map_one' := map_subtype_inj (by rw [map_seriesOver, OneMemClass.coe_one, map_one, map_one])
  map_mul' f g := map_subtype_inj (by
    rw [map_mul, map_seriesOver, map_seriesOver, map_seriesOver, MulMemClass.coe_mul, map_mul])
  map_zero' := map_subtype_inj (by rw [map_seriesOver, ZeroMemClass.coe_zero, map_zero, map_zero])
  map_add' f g := map_subtype_inj (by
    rw [map_add, map_seriesOver, map_seriesOver, map_seriesOver, AddMemClass.coe_add, map_add])

private theorem coeff_axisFlow {ψ : L →ₐ[k] PowerSeries L} {A : Subring L}
    (hψA : ∀ f ∈ A, ∀ n, coeff n (ψ f) ∈ A) (f : A) (n : ℕ) :
    ((coeff n (axisFlow ψ hψA f) : A) : L) = coeff n (ψ f) := by
  change (coeff n (PowerSeries.mk fun n => (⟨coeff n (ψ f), hψA f f.2 n⟩ : A)) : L) = _
  rw [coeff_mk]

/-- The generic translate of a local subring `W` under a flow `ψ` in one variable that keeps it: the
localization of `W` at the prime of the `f` such that every coefficient of `ψ f` lies in the
maximal ideal of `W`. -/
noncomputable abbrev axisTranslate (ψ : L →ₐ[k] PowerSeries L) (W : LocalSubring L)
    (hψW : ∀ f ∈ W.toSubring, ∀ n, coeff n (ψ f) ∈ W.toSubring) : LocalSubring L :=
  LocalSubring.ofPrime W.toSubring (Algebra.translatePrime (axisFlow ψ hψW))

variable {ψ : L →ₐ[k] PowerSeries L} {W : LocalSubring L}
  {hψW : ∀ f ∈ W.toSubring, ∀ n, coeff n (ψ f) ∈ W.toSubring}

theorem le_axisTranslate : W.toSubring ≤ (axisTranslate ψ W hψW).toSubring :=
  LocalSubring.le_ofPrime _ _

/-- The elements of the translate are the fractions `a / b` with `a, b ∈ W` and `b` outside the
prime. -/
theorem mem_axisTranslate_iff {x : L} : x ∈ (axisTranslate ψ W hψW).toSubring ↔
    ∃ a b : W.toSubring, b ∉ Algebra.translatePrime (axisFlow ψ hψW) ∧ (a : L) = b * x := by
  set T := Algebra.translatePrime (axisFlow ψ hψW)
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective T.primeCompl y
    exact ⟨a, s, s.2, (IsLocalization.lift_mk'_spec (g := W.toSubring.subtype) _ a _ s).1 rfl⟩
  · rintro ⟨a, b, hb, h⟩
    exact ⟨IsLocalization.mk' (Localization.AtPrime T) a ⟨b, hb⟩,
      (IsLocalization.lift_mk'_spec _ _ _ _).2 h⟩

/-- An element `f` of `W` lies in the maximal ideal of the translate exactly when every coefficient
of `ψ f` lies in the maximal ideal of `W`. -/
theorem coe_mem_maxSet_axisTranslate_iff (f : W.toSubring) :
    (f : L) ∈ maxSet (axisTranslate ψ W hψW) ↔ ∀ n, coeff n (ψ f) ∈ maxSet W := by
  rw [coe_mem_maxSet_iff (⟨f, le_axisTranslate f.2⟩ : (axisTranslate ψ W hψW).toSubring)]
  refine (IsLocalization.AtPrime.to_map_mem_maximal_iff (axisTranslate ψ W hψW).toSubring
    (Algebra.translatePrime (axisFlow ψ hψW)) f).trans ?_
  rw [Algebra.mem_translatePrime_iff]
  refine forall_congr' fun n => ?_
  rw [← coe_mem_maxSet_iff, coeff_axisFlow]

/-- An element of `W` outside the prime is a unit of the translate. -/
private theorem isUnit_of_not_mem {b : W.toSubring}
    (hb : b ∉ Algebra.translatePrime (axisFlow ψ hψW)) :
    IsUnit (⟨b, le_axisTranslate b.2⟩ : (axisTranslate ψ W hψW).toSubring) := by
  by_contra h
  exact hb ((IsLocalization.AtPrime.to_map_mem_maximal_iff (axisTranslate ψ W hψW).toSubring _ b).1
    ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))

/-- Every flow `χ` in one variable that keeps `W` keeps the translate: for `f = a / b`, the series
`χ b` has the unit `b` as constant term, so `χ f = χ a (χ b)⁻¹` is a series over the translate. -/
theorem preserves_axisTranslate {χ : L →ₐ[k] PowerSeries L} (hχ0 : ∀ f, constantCoeff (χ f) = f)
    (hχW : ∀ f ∈ W.toSubring, ∀ n, coeff n (χ f) ∈ W.toSubring) :
    ∀ f ∈ (axisTranslate ψ W hψW).toSubring, ∀ n,
      coeff n (χ f) ∈ (axisTranslate ψ W hψW).toSubring := by
  intro f hf
  set W' := (axisTranslate ψ W hψW).toSubring
  obtain ⟨a, b, hb, hab⟩ := mem_axisTranslate_iff.1 hf
  have hW : ∀ g ∈ W.toSubring, ∀ n, coeff n (χ g) ∈ W' := fun g hg n =>
    le_axisTranslate (hχW g hg n)
  have hu : IsUnit (seriesOver W' (χ b) (hW b b.2)) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
    convert isUnit_of_not_mem hb using 1
    exact Subtype.ext (by
      rw [seriesOver, coeff_mk]
      exact (coeff_zero_eq_constantCoeff_apply _).trans (hχ0 _))
  obtain ⟨H, hH⟩ := isUnit_iff_exists_inv.1 hu
  have hbH : χ b * PowerSeries.map W'.subtype H = 1 := by
    rw [← map_seriesOver W' (χ b) (hW b b.2), ← map_mul, hH, map_one]
  have hf' : χ f = χ a * PowerSeries.map W'.subtype H := by
    rw [hab, map_mul, mul_comm (χ b), mul_assoc, hbH, mul_one]
  intro n
  rw [hf']
  exact coeff_mul_mem (fun m => hW a a.2 m) (fun m => by rw [coeff_map]; exact (coeff m H).2) n

/-- **Snc descends along one axis.** Let `W` be an F-finite Noetherian local subring of a field of
characteristic `p`, `ψ` a flow in one variable that keeps `W`, and `a ≠ 0` in `W` with `ψ a = a U`
for a series `U` over `W`. If the radical of `(a)` is snc in the translate, it is snc in `W`. -/
theorem isSncAt_radical_of_axisTranslate [IsNoetherianRing W.toSubring] {p : ℕ} [Fact p.Prime]
    [CharP W.toSubring p] (hF : IsFFinite W.toSubring p) (hψ0 : ∀ f, constantCoeff (ψ f) = f)
    {a : W.toSubring} (ha : a ≠ 0)
    (hψa : ∃ U : PowerSeries L, (∀ n, coeff n U ∈ W.toSubring) ∧ ψ a = C (a : L) * U)
    (h : IsSncAt (span {(⟨a, le_axisTranslate a.2⟩ : (axisTranslate ψ W hψW).toSubring)}).radical) :
    IsSncAt (span {a}).radical := by
  set Θ := axisFlow ψ hψW
  set T := Algebra.translatePrime Θ
  have hΘ : ∀ f, constantCoeff (Θ f) = f := fun f => Subtype.ext (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_axisFlow, coeff_zero_eq_constantCoeff_apply,
      hψ0])
  obtain ⟨U, hU, hψU⟩ := hψa
  have hπ : ∀ f ∈ span {a}, ∀ n, coeff n (Θ f) ∈ (span {a}).radical := by
    intro f hf n
    obtain ⟨r, rfl⟩ := mem_span_singleton'.1 hf
    have hv : coeff n (ψ ((r : L) * a)) = coeff n (ψ r * U) * a := by
      rw [map_mul ψ, hψU, mul_left_comm, coeff_C_mul, mul_comm]
    refine le_radical (mem_span_singleton'.2 ⟨⟨coeff n (ψ r * U),
      coeff_mul_mem (hψW r r.2) hU n⟩, Subtype.ext ?_⟩)
    show coeff n (ψ r * U) * (a : L) = ((coeff n (Θ (r * a)) : W.toSubring) : L)
    rw [coeff_axisFlow, MulMemClass.coe_mul, hv]
  set e := LocalSubring.ofPrimeEquiv W.toSubring T
  have he : e.toRingEquiv.symm ⟨a, le_axisTranslate a.2⟩ =
      algebraMap W.toSubring (Localization.AtPrime T) a :=
    e.toRingEquiv.symm_apply_eq.2 (e.commutes a).symm
  refine Algebra.isSncAt_radical_of_translate hF hΘ ha hπ ?_
  convert IsSncAt.map_ringEquiv e.toRingEquiv.symm h using 1
  rw [IsLocalization.map_radical T.primeCompl, Ideal.map_symm, Ideal.comap_radical,
    ← Ideal.map_symm, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, he]

end Singularity.Charts.ValuedField
