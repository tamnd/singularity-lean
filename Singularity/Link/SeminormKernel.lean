/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Proposition 7.1.3(1): the kernel of a multiplicative seminorm

Let `|·|` be a multiplicative seminorm on a commutative ring `A`. Proposition 7.1.3(1) of
Volume 10 says that its kernel `𝔭 = {f : |f| = 0}` is a prime ideal and that there is exactly one
absolute value on `κ(𝔭) = Frac(A/𝔭)` whose composite with `A → κ(𝔭)` is `|·|`.

We prove the extension for any field `K` with a homomorphism `φ : A → K` whose kernel is the kernel
of `|·|` and such that every element of `K` is a quotient `φ a / φ b`; the residue field
`𝔭.ResidueField` of the prime `𝔭` is such a field. The absolute value is `|a / b| = |a| / |b|`,
and it is ultrametric when `|·|` is.

## Main results

* `Singularity.seminormKer`: the kernel of a multiplicative seminorm, a prime ideal
  (`Singularity.seminormKer_isPrime`).
* `Singularity.existsUnique_absoluteValue_of_ker_eq`: the extension to such a field `K`, unique.
* `Singularity.existsUnique_absoluteValue_residueField`: Proposition 7.1.3(1), the extension to
  `κ(𝔭)`, ultrametric when the seminorm is.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

variable {A : Type*} [CommRing A] (v : MulRingSeminorm A)

/-- The kernel `{f : |f| = 0}` of a multiplicative seminorm. -/
def seminormKer : Ideal A where
  carrier := {f | v f = 0}
  add_mem' {a b} ha hb := le_antisymm
    ((map_add_le_add v a b).trans (by
      change v a = 0 at ha
      change v b = 0 at hb
      rw [ha, hb, add_zero]))
    (apply_nonneg v _)
  zero_mem' := map_zero v
  smul_mem' c x hx := by
    change v x = 0 at hx
    change v (c * x) = 0
    rw [map_mul, hx, mul_zero]

theorem mem_seminormKer {f : A} : f ∈ seminormKer v ↔ v f = 0 := Iff.rfl

/-- **Proposition 7.1.3(1)** of Volume 10, first part: the kernel of a multiplicative seminorm is a
prime ideal. -/
instance seminormKer_isPrime : (seminormKer v).IsPrime where
  ne_top' h := by
    have h1 : (1 : A) ∈ seminormKer v := h ▸ Submodule.mem_top
    rw [mem_seminormKer, map_one] at h1
    exact one_ne_zero h1
  mem_or_mem' {a b} h := by
    rw [mem_seminormKer, map_mul] at h
    exact mul_eq_zero.1 h

/-- A multiplicative seminorm takes the same value at two elements whose difference is in its
kernel. -/
theorem seminorm_eq_of_sub_mem {a b : A} (h : a - b ∈ seminormKer v) : v a = v b := by
  rw [mem_seminormKer] at h
  have h' : v (b - a) = 0 := by rw [← neg_sub, map_neg_eq_map, h]
  apply le_antisymm
  · calc v a = v (b + (a - b)) := by rw [add_sub_cancel]
      _ ≤ v b + v (a - b) := map_add_le_add v _ _
      _ = v b := by rw [h, add_zero]
  · calc v b = v (a + (b - a)) := by rw [add_sub_cancel]
      _ ≤ v a + v (b - a) := map_add_le_add v _ _
      _ = v a := by rw [h', add_zero]

section Extension

variable {v} {K : Type*} [Field K] {φ : A →+* K} (hker : ∀ a, φ a = 0 ↔ v a = 0)
include hker

theorem seminorm_ne_zero_of_map_ne_zero {b : A} (hb : φ b ≠ 0) : v b ≠ 0 :=
  fun h => hb ((hker b).2 h)

/-- The quotient `|a| / |b|` does not depend on the representation `z = φ a / φ b`. -/
theorem seminorm_div_eq {z : K} {a b a' b' : A} (hb : φ b ≠ 0) (hb' : φ b' ≠ 0)
    (h : z * φ b = φ a) (h' : z * φ b' = φ a') : v a / v b = v a' / v b' := by
  have hv : v (a * b') = v (a' * b) := by
    apply seminorm_eq_of_sub_mem
    rw [mem_seminormKer, ← hker, map_sub, map_mul, map_mul, ← h, ← h']
    ring
  rw [map_mul, map_mul] at hv
  rw [div_eq_div_iff (seminorm_ne_zero_of_map_ne_zero hker hb)
    (seminorm_ne_zero_of_map_ne_zero hker hb'), hv]

variable (hφ : ∀ z : K, ∃ a b, φ b ≠ 0 ∧ z * φ b = φ a)
include hφ

variable (v) in
/-- The value `|z| = |a| / |b|` for `z = φ a / φ b`. -/
noncomputable def extendValue (z : K) : ℝ :=
  v (hφ z).choose / v (hφ z).choose_spec.choose

theorem extendValue_eq {z : K} {a b : A} (hb : φ b ≠ 0) (h : z * φ b = φ a) :
    extendValue v hφ z = v a / v b :=
  seminorm_div_eq hker (hφ z).choose_spec.choose_spec.1 hb
    (hφ z).choose_spec.choose_spec.2 h

/-- The extension of the seminorm to `K`, as an absolute value. -/
noncomputable def extendAbsoluteValue : AbsoluteValue K ℝ where
  toFun := extendValue v hφ
  map_mul' z z' := by
    obtain ⟨a, b, hb, h⟩ := hφ z
    obtain ⟨a', b', hb', h'⟩ := hφ z'
    rw [extendValue_eq hker hφ hb h, extendValue_eq hker hφ hb' h',
      extendValue_eq hker hφ (b := b * b') (a := a * a') (by rw [map_mul]; exact mul_ne_zero hb hb')
        (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul]
    ring
  nonneg' z := by
    obtain ⟨a, b, hb, h⟩ := hφ z
    rw [extendValue_eq hker hφ hb h]
    exact div_nonneg (apply_nonneg v _) (apply_nonneg v _)
  eq_zero' z := by
    obtain ⟨a, b, hb, h⟩ := hφ z
    rw [extendValue_eq hker hφ hb h, div_eq_zero_iff, ← hker, ← h]
    constructor
    · rintro (h1 | h1)
      · exact (mul_eq_zero.1 h1).resolve_right hb
      · exact absurd ((hker b).2 h1) hb
    · rintro rfl
      exact Or.inl (zero_mul _)
  add_le' z z' := by
    obtain ⟨a, b, hb, h⟩ := hφ z
    obtain ⟨a', b', hb', h'⟩ := hφ z'
    have hbb : φ (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
    rw [extendValue_eq hker hφ hb h, extendValue_eq hker hφ hb' h',
      extendValue_eq hker hφ (a := a * b' + a' * b) hbb
        (by rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
    have hvb := seminorm_ne_zero_of_map_ne_zero hker hb
    have hvb' := seminorm_ne_zero_of_map_ne_zero hker hb'
    have hpos : 0 < v (b * b') := by
      rw [map_mul]
      exact mul_pos (lt_of_le_of_ne (apply_nonneg v _) (Ne.symm hvb))
        (lt_of_le_of_ne (apply_nonneg v _) (Ne.symm hvb'))
    rw [div_add_div _ _ hvb hvb', map_mul v b b']
    refine div_le_div_of_nonneg_right ?_ (by rw [← map_mul]; exact hpos.le)
    calc v (a * b' + a' * b) ≤ v (a * b') + v (a' * b) := map_add_le_add v _ _
      _ = v a * v b' + v b * v a' := by rw [map_mul, map_mul, mul_comm (v a')]

theorem extendAbsoluteValue_apply {z : K} {a b : A} (hb : φ b ≠ 0) (h : z * φ b = φ a) :
    extendAbsoluteValue hker hφ z = v a / v b :=
  extendValue_eq hker hφ hb h

theorem extendAbsoluteValue_map (a : A) : extendAbsoluteValue hker hφ (φ a) = v a := by
  rw [extendAbsoluteValue_apply hker hφ (a := a) (b := 1) (by rw [map_one]; exact one_ne_zero)
    (by rw [map_one, mul_one]), map_one, div_one]

/-- The extension is ultrametric when the seminorm is. -/
theorem isNonarchimedean_extendAbsoluteValue (hv : IsNonarchimedean v) :
    IsNonarchimedean (extendAbsoluteValue hker hφ) := by
  intro z z'
  obtain ⟨a, b, hb, h⟩ := hφ z
  obtain ⟨a', b', hb', h'⟩ := hφ z'
  have hbb : φ (b * b') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb'
  rw [extendAbsoluteValue_apply hker hφ hb h, extendAbsoluteValue_apply hker hφ hb' h',
    extendAbsoluteValue_apply hker hφ (a := a * b' + a' * b) hbb
      (by rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']; ring)]
  have hvb := seminorm_ne_zero_of_map_ne_zero hker hb
  have hvb' := seminorm_ne_zero_of_map_ne_zero hker hb'
  have e1 : v a / v b = v (a * b') / v (b * b') := by
    rw [map_mul, map_mul, mul_div_mul_right _ _ hvb']
  have e2 : v a' / v b' = v (a' * b) / v (b * b') := by
    rw [map_mul, map_mul, mul_comm (v b), mul_div_mul_right _ _ hvb]
  have hpos : 0 < v (b * b') := by
    rw [map_mul]
    exact mul_pos (lt_of_le_of_ne (apply_nonneg v _) (Ne.symm hvb))
      (lt_of_le_of_ne (apply_nonneg v _) (Ne.symm hvb'))
  rw [e1, e2]
  rcases le_total (v (a * b')) (v (a' * b)) with hle | hle
  · refine le_sup_of_le_right ?_
    gcongr
    exact (hv _ _).trans (sup_le hle le_rfl)
  · refine le_sup_of_le_left ?_
    gcongr
    exact (hv _ _).trans (sup_le le_rfl hle)

/-- **Proposition 7.1.3(1)** of Volume 10 for a field `K` generated by `A`: there is exactly one
absolute value on `K` whose composite with `φ` is the seminorm. -/
theorem existsUnique_absoluteValue_of_ker_eq :
    ∃! w : AbsoluteValue K ℝ, ∀ a, w (φ a) = v a := by
  refine ⟨extendAbsoluteValue hker hφ, extendAbsoluteValue_map hker hφ, fun w hw => ?_⟩
  ext z
  obtain ⟨a, b, hb, h⟩ := hφ z
  rw [extendAbsoluteValue_apply hker hφ hb h, ← hw a, ← hw b, ← h, map_mul,
    mul_div_cancel_right₀ _ ((w.ne_zero_iff).2 hb)]

end Extension

/-- Every element of the residue field `κ(𝔭)` is a quotient `a / b` of elements of `A` with
`b ∉ 𝔭`. -/
theorem exists_mul_algebraMap_eq_residueField (p : Ideal A) [p.IsPrime] (z : p.ResidueField) :
    ∃ a b, algebraMap A p.ResidueField b ≠ 0 ∧
      z * algebraMap A p.ResidueField b = algebraMap A p.ResidueField a := by
  obtain ⟨⟨r, q⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ p)) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (q : A ⧸ p)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← Ideal.algebraMap_quotient_residueField_mk, hb]
    exact (map_ne_zero_iff _ (Ideal.injective_algebraMap_quotient_residueField p)).2
      (nonZeroDivisors.coe_ne_zero q)
  · rw [← Ideal.algebraMap_quotient_residueField_mk, hb, ← Ideal.algebraMap_quotient_residueField_mk]
    exact hz

/-- **Proposition 7.1.3(1)** of Volume 10. The kernel `𝔭` of a multiplicative seminorm `|·|` on
`A` is prime, and there is exactly one absolute value on the residue field `κ(𝔭) = Frac(A/𝔭)`
whose composite with `A → κ(𝔭)` is `|·|`. It is ultrametric when `|·|` is. -/
theorem existsUnique_absoluteValue_residueField :
    ∃! w : AbsoluteValue (seminormKer v).ResidueField ℝ,
      (∀ a, w (algebraMap A (seminormKer v).ResidueField a) = v a) ∧
        (IsNonarchimedean v → IsNonarchimedean w) := by
  have hker : ∀ a, algebraMap A (seminormKer v).ResidueField a = 0 ↔ v a = 0 := fun a =>
    Ideal.algebraMap_residueField_eq_zero
  have hφ := exists_mul_algebraMap_eq_residueField (seminormKer v)
  obtain ⟨w, hw, huniq⟩ := existsUnique_absoluteValue_of_ker_eq hker hφ
  refine ⟨w, ⟨hw, fun hv => ?_⟩, fun w' hw' => huniq w' hw'.1⟩
  have : w = extendAbsoluteValue hker hφ := (huniq _ (extendAbsoluteValue_map hker hφ)).symm
  rw [this]
  exact isNonarchimedean_extendAbsoluteValue hker hφ hv

end Singularity
