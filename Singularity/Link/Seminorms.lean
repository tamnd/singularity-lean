/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Singularity.Link.IdealNorm

/-!
# Bounded multiplicative seminorms on a ring

This file proves Lemma 7.4.2(1) of Volume 10 and the part of Proposition 7.1.5 that builds a point of `X^beth` from a bounded seminorm on an affine open set.

## Main results

* `Singularity.isCompact_range_coe_boundedSeminorm`: Lemma 7.4.2(1). The multiplicative seminorms on a ring `A` bounded by `1`, as functions `A → ℝ`, form a compact set for the product topology. It is closed by `Singularity.isClosed_range_coe_boundedSeminorm`, since the conditions on a function are closed (`Singularity.mem_range_coe_boundedSeminorm_iff`).
* `Singularity.centreIdeal`: the centre `{f | v f < 1}` of a seminorm `v` bounded by `1`, a prime ideal (Definition 7.1.1(3)).
* `Singularity.extendAtCentre`: a seminorm `v` bounded by `1` extends to the localization `A_p` at its centre `p` by `v(a / s) = v(a)`. The extension is bounded by `1` and smaller than `1` on the non-units, so it is a point of `X^beth` with centre `p` (Proposition 7.1.5(4)).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalization

namespace Singularity

variable {A : Type*} [CommRing A]

section Cube

/-- The map from the multiplicative seminorms on `A` bounded by `1` to the functions `A → ℝ`. -/
abbrev boundedSeminormCoe (A : Type*) [CommRing A] :
    {v : MulRingSeminorm A // ∀ x, v x ≤ 1} → A → ℝ :=
  fun v => v.1

/-- A function `t : A → ℝ` is a multiplicative seminorm bounded by `1` if and only if `t 0 = 0`,
`t 1 = 1`, `t (f g) = t f t g`, `t (f + g) ≤ max (t f) (t g)` and `0 ≤ t ≤ 1`. -/
theorem mem_range_coe_boundedSeminorm_iff {t : A → ℝ} :
    t ∈ Set.range (boundedSeminormCoe A) ↔
      t 0 = 0 ∧ t 1 = 1 ∧ (∀ f g, t (f * g) = t f * t g) ∧
        (∀ f g, t (f + g) ≤ max (t f) (t g)) ∧ ∀ f, 0 ≤ t f ∧ t f ≤ 1 := by
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact ⟨map_zero v, map_one v, map_mul v, seminorm_add_le_max v hv,
      fun f => ⟨apply_nonneg v f, hv f⟩⟩
  · rintro ⟨h0, h1, hmul, hadd, hb⟩
    have hsq : t (-1) * t (-1) = 1 := by rw [← hmul, neg_mul_neg, one_mul, h1]
    have hneg1 : t (-1) = 1 := by
      have := (hb (-1)).1
      nlinarith
    let w : MulRingSeminorm A :=
      { toFun := t
        map_zero' := h0
        add_le' := fun f g => (hadd f g).trans (max_le_add_of_nonneg (hb f).1 (hb g).1)
        neg' := fun f => by rw [neg_eq_neg_one_mul, hmul, hneg1, one_mul]
        map_one' := h1
        map_mul' := hmul }
    exact ⟨⟨w, fun f => (hb f).2⟩, rfl⟩

/-- The multiplicative seminorms bounded by `1` form a closed set of functions `A → ℝ`. -/
theorem isClosed_range_coe_boundedSeminorm :
    IsClosed (Set.range (boundedSeminormCoe A)) := by
  rw [show Set.range (boundedSeminormCoe A) = {t | t 0 = 0 ∧ t 1 = 1 ∧
      (∀ f g, t (f * g) = t f * t g) ∧ (∀ f g, t (f + g) ≤ max (t f) (t g)) ∧
        ∀ f, 0 ≤ t f ∧ t f ≤ 1} from Set.ext fun _ => mem_range_coe_boundedSeminorm_iff]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_eq (continuous_apply 1) continuous_const).inter
    ((isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_eq (continuous_apply (f * g)) ((continuous_apply f).mul (continuous_apply g))).inter
    ((isClosed_iInter fun f => isClosed_iInter fun g =>
      isClosed_le (continuous_apply (f + g)) ((continuous_apply f).max (continuous_apply g))).inter
    (isClosed_iInter fun f => (isClosed_le continuous_const (continuous_apply f)).inter
      (isClosed_le (continuous_apply f) continuous_const)))))

/-- Lemma 7.4.2(1): the multiplicative seminorms bounded by `1` form a compact set of functions
`A → ℝ`, a closed subset of the cube `[0, 1]^A`. -/
theorem isCompact_range_coe_boundedSeminorm :
    IsCompact (Set.range (boundedSeminormCoe A)) :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_range_coe_boundedSeminorm (by
      rintro _ ⟨⟨v, hv⟩, rfl⟩ f -
      exact ⟨apply_nonneg v f, hv f⟩)

end Cube

section Centre

variable (v : MulRingSeminorm A) (hv : ∀ x, v x ≤ 1)

/-- The centre of a multiplicative seminorm `v` bounded by `1`: the ideal `{f | v f < 1}`. -/
def centreIdeal : Ideal A where
  carrier := {f | v f < 1}
  add_mem' ha hb := (seminorm_add_le_max v hv _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg v f) (hv c)).trans_lt hf

theorem mem_centreIdeal {f : A} : f ∈ centreIdeal v hv ↔ v f < 1 :=
  Iff.rfl

/-- The centre of a multiplicative seminorm bounded by `1` is a prime ideal. -/
instance centreIdeal_isPrime : (centreIdeal v hv).IsPrime where
  ne_top' := (Ideal.ne_top_iff_one _).mpr (by simp [mem_centreIdeal])
  mem_or_mem' {a b} h := by
    simp only [mem_centreIdeal, map_mul] at h ⊢
    by_contra! hab
    exact (one_le_mul_of_one_le_of_one_le hab.1 hab.2).not_gt h

/-- A seminorm bounded by `1` is `1` outside its centre. -/
theorem eq_one_of_notMem_centreIdeal {s : A} (hs : s ∉ centreIdeal v hv) : v s = 1 :=
  le_antisymm (hv s) (not_lt.mp hs)

end Centre

section Extend

variable (v : MulRingSeminorm A) (hv : ∀ x, v x ≤ 1) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.AtPrime S (centreIdeal v hv)]

/-- If `y s = a` in the localization at the centre, with `s` outside the centre, then `v a` does not
depend on the choice of `a` and `s`. -/
theorem eq_of_mul_algebraMap_eq {y : S} {a a' : A} {s s' : (centreIdeal v hv).primeCompl}
    (h : y * algebraMap A S s = algebraMap A S a) (h' : y * algebraMap A S s' = algebraMap A S a') :
    v a = v a' := by
  have hs : ∀ s : (centreIdeal v hv).primeCompl, v s = 1 := fun s =>
    eq_one_of_notMem_centreIdeal v hv s.2
  have heq : algebraMap A S (s' * a) = algebraMap A S (s * a') := by
    rw [map_mul, map_mul, ← h, ← h']
    ring
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (centreIdeal v hv).primeCompl S).mp heq
  have := congrArg v hc
  simpa [map_mul, hs] using this

/-- The extension of a seminorm `v` bounded by `1` to the localization at its centre:
`v(a / s) = v(a)`. -/
noncomputable def extendAtCentre : MulRingSeminorm S where
  toFun y := v (sec (centreIdeal v hv).primeCompl y).1
  map_zero' := by
    rw [eq_of_mul_algebraMap_eq v hv S (sec_spec (centreIdeal v hv).primeCompl (0 : S))
      (s' := 1) (a' := 0) (by simp), map_zero]
  add_le' y z := by
    have hy := sec_spec (centreIdeal v hv).primeCompl y
    have hz := sec_spec (centreIdeal v hv).primeCompl z
    have hyz := sec_spec (centreIdeal v hv).primeCompl (y + z)
    generalize sec (centreIdeal v hv).primeCompl y = p at hy ⊢
    generalize sec (centreIdeal v hv).primeCompl z = q at hz ⊢
    have hs : ∀ s : (centreIdeal v hv).primeCompl, v s = 1 := fun s =>
      eq_one_of_notMem_centreIdeal v hv s.2
    rw [eq_of_mul_algebraMap_eq v hv S hyz (s' := p.2 * q.2) (a' := p.1 * q.2 + q.1 * p.2) (by
      rw [Submonoid.coe_mul, map_mul, map_add, map_mul, map_mul, ← hy, ← hz]
      ring)]
    refine (seminorm_add_le_max v hv _ _).trans ?_
    rw [map_mul, map_mul, hs, hs, mul_one, mul_one]
    exact max_le_add_of_nonneg (apply_nonneg v _) (apply_nonneg v _)
  neg' y := by
    have hy := sec_spec (centreIdeal v hv).primeCompl y
    have hny := sec_spec (centreIdeal v hv).primeCompl (-y)
    generalize sec (centreIdeal v hv).primeCompl y = p at hy ⊢
    rw [eq_of_mul_algebraMap_eq v hv S hny (s' := p.2) (a' := -p.1)
      (by rw [map_neg, ← hy, neg_mul]), map_neg_eq_map]
  map_one' := by
    rw [eq_of_mul_algebraMap_eq v hv S (sec_spec (centreIdeal v hv).primeCompl (1 : S))
      (s' := 1) (a' := 1) (by simp), map_one]
  map_mul' y z := by
    have hy := sec_spec (centreIdeal v hv).primeCompl y
    have hz := sec_spec (centreIdeal v hv).primeCompl z
    have hyz := sec_spec (centreIdeal v hv).primeCompl (y * z)
    generalize sec (centreIdeal v hv).primeCompl y = p at hy ⊢
    generalize sec (centreIdeal v hv).primeCompl z = q at hz ⊢
    rw [eq_of_mul_algebraMap_eq v hv S hyz (s' := p.2 * q.2) (a' := p.1 * q.1) (by
      rw [Submonoid.coe_mul, map_mul, map_mul, ← hy, ← hz]
      ring), map_mul]

/-- If `y s = a` with `s` outside the centre, then the extension takes the value `v a` at `y`. -/
theorem extendAtCentre_eq {y : S} {a : A} {s : (centreIdeal v hv).primeCompl}
    (h : y * algebraMap A S s = algebraMap A S a) : extendAtCentre v hv S y = v a :=
  eq_of_mul_algebraMap_eq v hv S (sec_spec (centreIdeal v hv).primeCompl y) h

/-- The extension agrees with `v` on `A`. -/
@[simp]
theorem extendAtCentre_algebraMap (a : A) : extendAtCentre v hv S (algebraMap A S a) = v a :=
  extendAtCentre_eq v hv S (s := 1) (by simp)

/-- The extension is bounded by `1`. -/
theorem extendAtCentre_le_one (y : S) : extendAtCentre v hv S y ≤ 1 :=
  hv _

/-- The extension is smaller than `1` at the non-units of the localization. -/
theorem extendAtCentre_lt_one {y : S} (hy : ¬IsUnit y) : extendAtCentre v hv S y < 1 := by
  have h := sec_spec (centreIdeal v hv).primeCompl y
  rw [extendAtCentre_eq v hv S h]
  by_contra ha
  refine hy (isUnit_of_mul_isUnit_left
    (y := algebraMap A S (sec (centreIdeal v hv).primeCompl y).2) ?_)
  rw [h]
  exact IsLocalization.map_units S (⟨_, ha⟩ : (centreIdeal v hv).primeCompl)

end Extend

end Singularity
