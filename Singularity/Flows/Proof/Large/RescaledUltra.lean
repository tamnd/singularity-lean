/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# The rescaled ultralimit of a sequence of valued fields

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step ET2 (the
distance bound of a wound frame). Let `ι` be an index type, let `w n` be a valuation on a field
`H n` with values in `ℝ≥0` for each `n : ι`, let `t n > 0` and let `U` be an ultrafilter on `ι`.
Rescale the value of `x n` to `w n (x n) ^ (1 / t n)`. The families whose rescaled values are
bounded along `U` form a ring, the growth subring, and those whose rescaled values tend to zero
along `U` form a maximal ideal of it. The quotient `Lim w t U` is a field with a valuation `limVal`,
the limit along `U` of the rescaled values. A family of subfields `K n` gives the limit subring of
`Lim w t U`.

This is the pattern of `Large/Ultra.lean` (the case `H n = P`, `t n = 1`) for a varying field and
a rescaling. The positivity of `t` is the instance `Fact (∀ n, 0 < t n)`. Step ET2 uses the index
type `ℕ`; the norm form for an arbitrary index type with `t n = 1` is in `Large/RescaledNorm.lean`.

## Main results

- `Singularity.LargeField.Rescaled.scaled`: the rescaled value, multiplicative and ultrametric.
- `Singularity.LargeField.Rescaled.growth` and `infinitesimal`: the growth subring and its maximal
  ideal of rescaled infinitesimals.
- `Singularity.LargeField.Rescaled.nu` and `tendsto_nu`: the limit of the rescaled values.
- `Singularity.LargeField.Rescaled.Lim`: the rescaled ultralimit, a field.
- `Singularity.LargeField.Rescaled.limVal`: the valuation of `Lim w t U`, with `tendsto_limVal`.
- `Singularity.LargeField.Rescaled.eventually_lt_one_of_limVal_lt_one`: an element of rescaled
  value less than one has value less than one along `U`.
- `Singularity.LargeField.Rescaled.limitSubring`: the limit of a sequence of subfields, with
  `mk_mem_limitSubring`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology
open scoped NNReal

namespace Singularity.LargeField.Rescaled

universe u

variable {ι : Type*} {H : ι → Type u} [∀ n, Field (H n)] (w : ∀ n, Valuation (H n) ℝ≥0) (t : ι → ℝ)

/-- The value of `x n` rescaled by the exponent `1 / t n`. -/
noncomputable def scaled (x : ∀ n, H n) (n : ι) : ℝ≥0 :=
  w n (x n) ^ (t n)⁻¹

section Scaled

variable {w t}

theorem scaled_mul (x y : ∀ n, H n) (n : ι) :
    scaled w t (x * y) n = scaled w t x n * scaled w t y n := by
  show w n (x n * y n) ^ (t n)⁻¹ = _
  rw [map_mul, NNReal.mul_rpow]
  rfl

theorem scaled_one (n : ι) : scaled w t 1 n = 1 := by
  show w n 1 ^ (t n)⁻¹ = 1
  rw [map_one, NNReal.one_rpow]

theorem scaled_neg (x : ∀ n, H n) (n : ι) : scaled w t (-x) n = scaled w t x n := by
  show w n (-x n) ^ (t n)⁻¹ = _
  rw [Valuation.map_neg]
  rfl

theorem scaled_inv (x : ∀ n, H n) (n : ι) : scaled w t x⁻¹ n = (scaled w t x n)⁻¹ := by
  show w n (x n)⁻¹ ^ (t n)⁻¹ = _
  rw [map_inv₀, NNReal.inv_rpow]
  rfl

theorem scaled_eq_zero {x : ∀ n, H n} {n : ι} (ht : 0 < t n) (h : x n = 0) :
    scaled w t x n = 0 := by
  show w n (x n) ^ (t n)⁻¹ = 0
  rw [h, map_zero, NNReal.zero_rpow (inv_ne_zero ht.ne')]

theorem scaled_add_le {n : ι} (ht : 0 < t n) (x y : ∀ n, H n) :
    scaled w t (x + y) n ≤ max (scaled w t x n) (scaled w t y n) := by
  have hm := NNReal.monotone_rpow_of_nonneg (inv_nonneg.2 ht.le)
  exact (hm ((w n).map_add (x n) (y n))).trans_eq (hm.map_max)

theorem scaled_le_iff {x : ∀ n, H n} {n : ι} (ht : 0 < t n) {C : ℝ≥0} :
    scaled w t x n ≤ C ↔ w n (x n) ≤ C ^ t n :=
  NNReal.rpow_inv_le_iff ht

end Scaled

variable [hpos : Fact (∀ n, 0 < t n)] (U : Ultrafilter ι)

/-- The growth subring: the sequences whose rescaled values are bounded along `U`. -/
def growth : Subring (∀ n, H n) where
  carrier := {x | ∃ C : ℝ≥0, ∀ᶠ n in (U : Filter ι), scaled w t x n ≤ C}
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C * D, (hC.and hD).mono fun n h => (scaled_mul x y n).trans_le (mul_le_mul' h.1 h.2)⟩
  one_mem' := ⟨1, Eventually.of_forall fun n => (scaled_one n).le⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨max C D, (hC.and hD).mono fun n h =>
      (scaled_add_le (hpos.out n) x y).trans (max_le_max h.1 h.2)⟩
  zero_mem' := ⟨0, Eventually.of_forall fun n => (scaled_eq_zero (hpos.out n) rfl).le⟩
  neg_mem' := by
    rintro x ⟨C, hC⟩
    exact ⟨C, hC.mono fun n h => (scaled_neg x n).trans_le h⟩

theorem mem_growth {x : ∀ n, H n} :
    x ∈ growth w t U ↔ ∃ C : ℝ≥0, ∀ᶠ n in (U : Filter ι), scaled w t x n ≤ C :=
  Iff.rfl

/-- A sequence with `w n (x n) ≤ C ^ t n` along `U` lies in the growth subring. -/
theorem mem_growth_of_le {x : ∀ n, H n} {C : ℝ≥0}
    (h : ∀ᶠ n in (U : Filter ι), w n (x n) ≤ C ^ t n) : x ∈ growth w t U :=
  ⟨C, h.mono fun n hn => (scaled_le_iff (hpos.out n)).2 hn⟩

/-- The limit along `U` of the rescaled values of a sequence. -/
noncomputable def nu (x : ∀ n, H n) : ℝ≥0 :=
  limUnder (U : Filter ι) fun n => scaled w t x n

theorem tendsto_nu {x : ∀ n, H n} (hx : x ∈ growth w t U) :
    Tendsto (fun n => scaled w t x n) U (𝓝 (nu w t U x)) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := C)).ultrafilter_le_nhds
    (U.map fun n => scaled w t x n) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact Filter.mem_map.2 (show ∀ᶠ n in (U : Filter ι), scaled w t x n ∈ Set.Icc 0 C from
        hC.mono fun n h => ⟨zero_le, h⟩))
  exact tendsto_nhds_limUnder ⟨r, by rwa [Ultrafilter.coe_map] at hr⟩

omit hpos in
theorem nu_eq {x : ∀ n, H n} {r : ℝ≥0} (h : Tendsto (fun n => scaled w t x n) U (𝓝 r)) :
    nu w t U x = r :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨r, h⟩) h

/-- The rescaled infinitesimals: the sequences whose rescaled values tend to zero along `U`. -/
def infinitesimal : Ideal (growth w t U) where
  carrier := {x | Tendsto (fun n => scaled w t (x : ∀ n, H n) n) U (𝓝 0)}
  zero_mem' := tendsto_const_nhds.congr fun n => (scaled_eq_zero (hpos.out n) rfl).symm
  add_mem' {a b} ha hb := by
    have h := (show Tendsto (fun n => scaled w t (a : ∀ n, H n) n) U (𝓝 0) from ha).max hb
    rw [max_self] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
      fun n => scaled_add_le (hpos.out n) (a : ∀ n, H n) b
  smul_mem' c x hx := by
    obtain ⟨C, hC⟩ := c.2
    have h := (show Tendsto (fun n => scaled w t (x : ∀ n, H n) n) U (𝓝 0) from hx).const_mul C
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => zero_le) (hC.mono fun n hn => ?_)
    show scaled w t ((c : ∀ n, H n) * (x : ∀ n, H n)) n ≤ C * scaled w t (x : ∀ n, H n) n
    rw [scaled_mul]
    exact mul_le_mul_of_nonneg_right hn zero_le

theorem mem_infinitesimal {x : growth w t U} :
    x ∈ infinitesimal w t U ↔ Tendsto (fun n => scaled w t (x : ∀ n, H n) n) U (𝓝 0) :=
  Iff.rfl

instance : (infinitesimal w t U).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · have h : Tendsto (fun _ : ι => (1 : ℝ≥0)) U (𝓝 0) :=
      (show Tendsto (fun n => scaled w t (1 : ∀ n, H n) n) U (𝓝 0) from h).congr scaled_one
    exact one_ne_zero (tendsto_const_nhds_iff.1 h)
  · set c := nu w t U x with hc
    have hx' := tendsto_nu w t U x.2
    have hc0 : c ≠ 0 := fun h0 => hx ((mem_infinitesimal w t U).2 (by rw [← h0]; exact hx'))
    have hev : ∀ᶠ n in (U : Filter ι), c / 2 < scaled w t x n :=
      hx'.eventually (lt_mem_nhds (NNReal.half_lt_self hc0))
    have hy : (x : ∀ n, H n)⁻¹ ∈ growth w t U :=
      ⟨(c / 2)⁻¹, hev.mono fun n hn => by
        rw [scaled_inv]
        exact inv_anti₀ (half_pos (pos_iff_ne_zero.2 hc0)) hn.le⟩
    set y : growth w t U := ⟨_, hy⟩
    have h1 : 1 - x * y ∈ infinitesimal w t U := by
      refine (mem_infinitesimal w t U).2 (tendsto_const_nhds.congr' (hev.mono fun n hn => ?_))
      have hxn : (x : ∀ n, H n) n ≠ 0 := fun h0 => by
        rw [scaled_eq_zero (hpos.out n) h0] at hn
        exact (not_lt.2 zero_le) hn
      refine (scaled_eq_zero (hpos.out n) ?_).symm
      show 1 - (x : ∀ n, H n) n * ((x : ∀ n, H n) n)⁻¹ = 0
      rw [mul_inv_cancel₀ hxn, sub_self]
    have := J.add_mem (hle h1) (J.mul_mem_left y hxJ)
    rwa [mul_comm y x, sub_add_cancel] at this

/-- The rescaled ultralimit of the fields `H n` along `U`. -/
abbrev Lim := growth w t U ⧸ infinitesimal w t U

noncomputable instance : Field (Lim w t U) := Ideal.Quotient.field _

theorem nu_le_of_sub_mem {x y : growth w t U} (h : x - y ∈ infinitesimal w t U) :
    nu w t U x ≤ nu w t U y := by
  have h : Tendsto (fun n => scaled w t ((x : ∀ n, H n) - y) n) U (𝓝 0) := h
  have := le_of_tendsto_of_tendsto' (tendsto_nu w t U x.2) ((tendsto_nu w t U y.2).max h)
    fun n => by
      calc scaled w t x n = scaled w t ((y : ∀ n, H n) + ((x : ∀ n, H n) - y)) n := by
            rw [add_sub_cancel]
        _ ≤ _ := scaled_add_le (hpos.out n) _ _
  rwa [max_eq_left zero_le] at this

theorem nu_eq_of_sub_mem {x y : growth w t U} (h : x - y ∈ infinitesimal w t U) :
    nu w t U x = nu w t U y :=
  le_antisymm (nu_le_of_sub_mem w t U h)
    (nu_le_of_sub_mem w t U (by rw [← neg_sub]; exact neg_mem h))

/-- The valuation of the rescaled ultralimit as a function. -/
noncomputable def limValFun (x : Lim w t U) : ℝ≥0 :=
  nu w t U (Ideal.Quotient.mk_surjective x).choose

theorem limValFun_mk (x : growth w t U) :
    limValFun w t U (Ideal.Quotient.mk _ x) = nu w t U x :=
  nu_eq_of_sub_mem w t U (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_surjective _).choose_spec)

/-- The valuation of the rescaled ultralimit: the limit along `U` of the rescaled values. -/
noncomputable def limVal : Valuation (Lim w t U) ℝ≥0 where
  toFun := limValFun w t U
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (infinitesimal w t U)), limValFun_mk]
    exact nu_eq w t U (tendsto_const_nhds.congr fun n => (scaled_eq_zero (hpos.out n) rfl).symm)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (infinitesimal w t U)), limValFun_mk]
    exact nu_eq w t U (tendsto_const_nhds.congr fun n => (scaled_one n).symm)
  map_mul' x y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, limValFun_mk, limValFun_mk, limValFun_mk]
    exact nu_eq w t U (((tendsto_nu w t U x.2).mul (tendsto_nu w t U y.2)).congr fun n =>
      (scaled_mul (x : ∀ n, H n) y n).symm)
  map_add_le_max' x y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, limValFun_mk, limValFun_mk, limValFun_mk]
    exact le_of_tendsto_of_tendsto' (tendsto_nu w t U (x + y).2)
      ((tendsto_nu w t U x.2).max (tendsto_nu w t U y.2)) fun n =>
        scaled_add_le (hpos.out n) (x : ∀ n, H n) y

theorem limVal_mk (x : growth w t U) : limVal w t U (Ideal.Quotient.mk _ x) = nu w t U x :=
  limValFun_mk w t U x

/-- The rescaled values of a sequence tend along `U` to the valuation of its class. -/
theorem tendsto_limVal (x : growth w t U) :
    Tendsto (fun n => w n ((x : ∀ n, H n) n) ^ (t n)⁻¹) U
      (𝓝 (limVal w t U (Ideal.Quotient.mk _ x))) := by
  rw [limVal_mk]
  exact tendsto_nu w t U x.2

/-- An element whose class has valuation less than `r` has rescaled value less than `r` along
`U`. -/
theorem eventually_scaled_lt_of_limVal_lt {x : growth w t U} {r : ℝ≥0}
    (h : limVal w t U (Ideal.Quotient.mk _ x) < r) :
    ∀ᶠ n in (U : Filter ι), scaled w t x n < r :=
  (tendsto_limVal w t U x).eventually (gt_mem_nhds h)

/-- An element whose class has valuation less than one has value less than one along `U`. -/
theorem eventually_lt_one_of_limVal_lt_one {x : growth w t U}
    (h : limVal w t U (Ideal.Quotient.mk _ x) < 1) :
    ∀ᶠ n in (U : Filter ι), w n ((x : ∀ n, H n) n) < 1 :=
  (eventually_scaled_lt_of_limVal_lt w t U h).mono fun n hn => lt_of_not_ge fun h1 =>
    (not_le.2 hn) (NNReal.one_le_rpow h1 (inv_nonneg.2 (hpos.out n).le))

/-- The sequences of the growth subring that lie in `K n` along `U`. -/
def eventuallyIn (K : ∀ n, Subfield (H n)) : Subring (growth w t U) where
  carrier := {x | ∀ᶠ n in (U : Filter ι), (x : ∀ n, H n) n ∈ K n}
  mul_mem' hx hy := (hx.and hy).mono fun n h => (K n).mul_mem h.1 h.2
  one_mem' := Eventually.of_forall fun n => (K n).one_mem
  add_mem' hx hy := (hx.and hy).mono fun n h => (K n).add_mem h.1 h.2
  zero_mem' := Eventually.of_forall fun n => (K n).zero_mem
  neg_mem' hx := hx.mono fun n h => (K n).neg_mem h

/-- The limit subring of a sequence of subfields `K n`: the classes of the sequences of the growth
subring that lie in `K n` along `U`. -/
def limitSubring (K : ∀ n, Subfield (H n)) : Subring (Lim w t U) :=
  (eventuallyIn w t U K).map (Ideal.Quotient.mk _)

theorem mk_mem_limitSubring {K : ∀ n, Subfield (H n)} {x : growth w t U}
    (hx : ∀ᶠ n in (U : Filter ι), (x : ∀ n, H n) n ∈ K n) :
    Ideal.Quotient.mk _ x ∈ limitSubring w t U K :=
  Subring.mem_map.2 ⟨x, hx, rfl⟩

end Singularity.LargeField.Rescaled
