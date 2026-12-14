/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Singularity.Algebra.Hensel

/-!
# Roots of units in a henselian local ring

Let `R` be a henselian local ring and let `d` be a natural number such that `d` is a unit in `R`. This file proves that each element of `1 + m` has exactly one `d`-th root in `1 + m`, where `m` is the maximal ideal of `R`. If the residue field of `R` is separably closed, for example algebraically closed, then each unit of `R` is a `d`-th power and `R` has a primitive `d`-th root of unity. The main result is the root step: let `Ω` be a domain that contains `R`, let `y ∈ Ω` and let `u` be a unit of `R` with `y ^ d = u`. Then `y ∈ R`.

This is the ring form of Volume 9, Lemma 3.55.10 of the handbook (units and roots), which is used in the proof of Lemma 3.55.17 (the value group from the support). The statement is a step for the milestone HR2. It gives the algebraic core of the statement on the value group from the support, an item of the acceptance list of the milestone, which is used for Target T2 of the milestone HR2 (the tame part of the transcendence defect 1). This file does not prove Target T2 or Target T3 of the milestone HR2. They are proved in Lean in `Singularity/Valuation/T2Proof.lean` and `Singularity/Valuation/T3Main.lean`.

## Main definitions

None.

## Main results

* `Singularity.exists_pow_eq_of_pow_sub_mem`: if `c` is a unit and `c ^ d - a ∈ m`, then there is `b` with `b ^ d = a` and `b - c ∈ m`.
* `Singularity.eq_of_pow_eq_of_sub_mem`: if `c` is a unit, `b ^ d = b' ^ d`, `b - c ∈ m` and `b' - c ∈ m`, then `b = b'`. This holds in each local ring.
* `Singularity.exists_pow_eq_of_sub_one_mem`: each `a ∈ 1 + m` has a `d`-th root in `1 + m` (part 2 of Lemma 3.55.10, the existence).
* `Singularity.eq_of_pow_eq_of_sub_one_mem` and `Singularity.existsUnique_pow_eq_of_sub_one_mem`: this root is unique (part 2 of Lemma 3.55.10, the uniqueness).
* `Singularity.exists_pow_eq_of_isUnit`: if the residue field is separably closed, then each unit of `R` is a `d`-th power.
* `Singularity.exists_isPrimitiveRoot_of_henselian`: if the residue field is separably closed, then `R` has a primitive `d`-th root of unity.
* `Singularity.mem_range_algebraMap_of_pow_eq_algebraMap`: if the residue field is separably closed, `Ω` is a domain, `R → Ω` is injective, `u` is a unit of `R` and `y ^ d = u` in `Ω`, then `y ∈ R` (the ring form of part 3 of Lemma 3.55.10).
* `Singularity.mem_range_algebraMap_of_pow_eq_mul_pow`: the same for a field `Ω` and `y ^ d = u z ^ d` with `z ∈ R` not zero. This is the form "`z` has the same value as `y`" of part 3 of Lemma 3.55.10.

## The proof

The polynomial `f = X ^ d - a` has the derivative `d X ^ (d - 1)`. At a unit `c` this is a unit, because `d` is a unit. So the henselian property gives a root `b` of `f` with `b - c ∈ m` when `c ^ d - a ∈ m`. Two roots that are congruent to `c` modulo `m` are equal by `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`. For a unit `u`, a `d`-th root of the residue of `u` in the separably closed residue field (`IsSepClosed.exists_pow_nat_eq`) lifts to a unit `c` with `c ^ d - u ∈ m`. A primitive `d`-th root of unity of the residue field (`HasEnoughRootsOfUnity.exists_isPrimitiveRoot`) lifts in the same way to a root `ζ` of `X ^ d - 1`. It is primitive, because `ζ ^ l = 1` gives the same equation in the residue field. For the main result, take `b` with `b ^ d = u`. Then `(y / b) ^ d = 1` in `Ω`. The image of `ζ` is a primitive `d`-th root of unity in `Ω` (`IsPrimitiveRoot.map_of_injective`), so `y / b` is a power of it (`IsPrimitiveRoot.eq_pow_of_pow_eq_one`), and `y = ζ ^ i b` is in `R`.

## The choices

The handbook asks that the residue field is algebraically closed. The proofs need only a separably closed residue field, and an algebraically closed field is separably closed (the instance `IsSepClosed.of_isAlgClosed`). The hypothesis that `d` is prime to the characteristic is written as `IsUnit (d : R)`. In a local ring this is the same as `(d : k) ≠ 0` in the residue field `k`. The handbook works with a henselian valued field `N` and its valuation ring. Here `R` is any henselian local ring, so the valuation ring of `N` is one case. The handbook states part 3 for a valued field extension `Ω` of `N` and `z ∈ N` with the value of `y`. Here this is the hypothesis that `y ^ d / z ^ d` is a unit of `R`.

## What is not proved

* Part 1 of Lemma 3.55.10 (each unit is `c (1 + μ)` with `c` in the field `k` and `μ ∈ m`) is not proved. It needs a coefficient field `k` in `R`.
* The valued field form of part 3 is not proved. The step from "`y` and `z` have the same value" to "`y ^ d / z ^ d` is a unit of the valuation ring" is not formalized.
* Lemma 3.55.17 of Volume 9 (the value group from the support) is not proved.
* This file does not prove Target T2 or Target T3 of the milestone HR2. They are proved in Lean in `Singularity/Valuation/T2Proof.lean` and `Singularity/Valuation/T3Main.lean`.

## References

* Volume 9, Lemma 3.55.10 and Lemma 3.55.17 of the singularity handbook.
* Mathlib, `Mathlib.RingTheory.Henselian` (henselian local rings, and `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`).
* Mathlib, `Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed` (roots of unity in a separably closed field).
-/

open Polynomial IsLocalRing

namespace Singularity

section LocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- If `d` is a unit in a local ring, then `d ≠ 0`. -/
theorem ne_zero_of_isUnit_natCast {d : ℕ} (hd : IsUnit (d : R)) : d ≠ 0 := by
  rintro rfl
  rw [Nat.cast_zero] at hd
  exact not_isUnit_zero hd

/-- If `d` is a unit in a local ring `R`, then `d` is not zero in the residue field of `R`. -/
theorem neZero_natCast_residue {d : ℕ} (hd : IsUnit (d : R)) : NeZero (d : ResidueField R) := by
  have h := (hd.map (residue R)).ne_zero
  rw [map_natCast] at h
  exact ⟨h⟩

omit [IsLocalRing R] in
/-- If `d` and `c` are units, then the derivative of `X ^ d - a` at `c` is a unit. The derivative is `d c ^ (d - 1)`. -/
theorem isUnit_derivative_X_pow_sub_C_eval {d : ℕ} (hd : IsUnit (d : R)) (a : R) {c : R}
    (hc : IsUnit c) : IsUnit ((X ^ d - C a).derivative.eval c) := by
  rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow,
    eval_X]
  exact hd.mul (hc.pow _)

/-- **Uniqueness of a `d`-th root near a unit.** Let `R` be a local ring and let `d` be a unit in `R`. If `c` is a unit, `b ^ d = b' ^ d`, `b - c ∈ m` and `b' - c ∈ m`, then `b = b'`. Both are roots of `X ^ d - b ^ d`, the difference `b - b'` is in `m`, and the derivative at `b` is a unit. -/
theorem eq_of_pow_eq_of_sub_mem {d : ℕ} (hd : IsUnit (d : R)) {b b' c : R} (hc : IsUnit c)
    (h : b ^ d = b' ^ d) (hb : b - c ∈ maximalIdeal R) (hb' : b' - c ∈ maximalIdeal R) :
    b = b' := by
  have hr : ∀ x : R, (X ^ d - C (b ^ d)).eval x = x ^ d - b ^ d := fun x => by
    rw [eval_sub, eval_pow, eval_X, eval_C]
  have hbb' : b - b' ∈ maximalIdeal R := by
    have := Ideal.sub_mem _ hb hb'
    rwa [sub_sub_sub_cancel_right] at this
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := X ^ d - C (b ^ d))
    (by rw [hr, sub_self]) (by rw [hr, h, sub_self]) ((mem_maximalIdeal _).mp hbb')
    (Singularity.Algebra.isUnit_derivative_eval_of_sub_mem _
      (isUnit_derivative_X_pow_sub_C_eval hd _ hc) hb)

/-- **Uniqueness of a `d`-th root in `1 + m`** (Volume 9, Lemma 3.55.10, part 2, the uniqueness). Let `R` be a local ring and let `d` be a unit in `R`. If `b ^ d = b' ^ d`, `b - 1 ∈ m` and `b' - 1 ∈ m`, then `b = b'`. -/
theorem eq_of_pow_eq_of_sub_one_mem {d : ℕ} (hd : IsUnit (d : R)) {b b' : R}
    (h : b ^ d = b' ^ d) (hb : b - 1 ∈ maximalIdeal R) (hb' : b' - 1 ∈ maximalIdeal R) :
    b = b' :=
  eq_of_pow_eq_of_sub_mem hd isUnit_one h hb hb'

end LocalRing

section Henselian

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

/-- **A `d`-th root near a unit.** Let `R` be a henselian local ring and let `d` be a unit in `R`. If `c` is a unit and `c ^ d - a ∈ m`, then there is `b` with `b ^ d = a` and `b - c ∈ m`. This is the henselian property for `X ^ d - a` at `c`. -/
theorem exists_pow_eq_of_pow_sub_mem {d : ℕ} (hd : IsUnit (d : R)) {a c : R} (hc : IsUnit c)
    (h : c ^ d - a ∈ maximalIdeal R) : ∃ b : R, b ^ d = a ∧ b - c ∈ maximalIdeal R := by
  obtain ⟨b, hb, hbc⟩ := HenselianLocalRing.is_henselian (X ^ d - C a)
    (monic_X_pow_sub_C a (ne_zero_of_isUnit_natCast hd)) c
    (by rw [eval_sub, eval_pow, eval_X, eval_C]; exact h)
    (isUnit_derivative_X_pow_sub_C_eval hd a hc)
  refine ⟨b, ?_, hbc⟩
  have hb' := hb.eq_zero
  rwa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hb'

/-- **A `d`-th root in `1 + m`** (Volume 9, Lemma 3.55.10, part 2, the existence). Let `R` be a henselian local ring and let `d` be a unit in `R`. If `a - 1 ∈ m`, then there is `b` with `b ^ d = a` and `b - 1 ∈ m`. -/
theorem exists_pow_eq_of_sub_one_mem {d : ℕ} (hd : IsUnit (d : R)) {a : R}
    (ha : a - 1 ∈ maximalIdeal R) : ∃ b : R, b ^ d = a ∧ b - 1 ∈ maximalIdeal R :=
  exists_pow_eq_of_pow_sub_mem hd isUnit_one (by
    rw [one_pow, ← neg_sub]
    exact neg_mem ha)

/-- **Exactly one `d`-th root in `1 + m`** (Volume 9, Lemma 3.55.10, part 2). Let `R` be a henselian local ring and let `d` be a unit in `R`. Each `a` with `a - 1 ∈ m` has exactly one `d`-th root `b` with `b - 1 ∈ m`. -/
theorem existsUnique_pow_eq_of_sub_one_mem {d : ℕ} (hd : IsUnit (d : R)) {a : R}
    (ha : a - 1 ∈ maximalIdeal R) : ∃! b : R, b ^ d = a ∧ b - 1 ∈ maximalIdeal R := by
  obtain ⟨b, hb, hb1⟩ := exists_pow_eq_of_sub_one_mem hd ha
  exact ⟨b, ⟨hb, hb1⟩, fun b' ⟨hb', hb'1⟩ =>
    eq_of_pow_eq_of_sub_one_mem hd (hb'.trans hb.symm) hb'1 hb1⟩

/-- **A lift of a `d`-th root from the residue field.** Let `R` be a henselian local ring, let `d` be a unit in `R` and let `a` be a unit of `R`. If `z` is a `d`-th root of the residue of `a`, then `a` has a `d`-th root `b` in `R` with residue `z`. -/
theorem exists_pow_eq_of_residue_pow_eq {d : ℕ} (hd : IsUnit (d : R)) {a : R} (ha : IsUnit a)
    (z : ResidueField R) (hz : z ^ d = residue R a) :
    ∃ b : R, b ^ d = a ∧ residue R b = z := by
  obtain ⟨c, rfl⟩ := residue_surjective z
  have hc : IsUnit c := by
    have h1 : IsUnit (residue R c ^ d) := by
      rw [hz]
      exact ha.map (residue R)
    rw [isUnit_pow_iff (ne_zero_of_isUnit_natCast hd)] at h1
    exact IsUnit.of_map (residue R) c h1
  obtain ⟨b, hb, hbc⟩ := exists_pow_eq_of_pow_sub_mem (a := a) hd hc (by
    rw [← residue_eq_zero_iff, map_sub, map_pow, hz, sub_self])
  refine ⟨b, hb, ?_⟩
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact hbc

/-- **Each unit is a `d`-th power.** Let `R` be a henselian local ring with a separably closed residue field, for example an algebraically closed residue field, and let `d` be a unit in `R`. Then each unit `u` of `R` is a `d`-th power. A `d`-th root of the residue of `u` lifts to `R` by the henselian property. -/
theorem exists_pow_eq_of_isUnit [IsSepClosed (ResidueField R)] {d : ℕ} (hd : IsUnit (d : R))
    {u : R} (hu : IsUnit u) : ∃ b : R, b ^ d = u := by
  have := neZero_natCast_residue hd
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (residue R u) d
  obtain ⟨b, hb, -⟩ := exists_pow_eq_of_residue_pow_eq hd hu z hz
  exact ⟨b, hb⟩

/-- **A primitive root of unity.** Let `R` be a henselian local ring with a separably closed residue field, for example an algebraically closed residue field, and let `d` be a unit in `R`. Then `R` has a primitive `d`-th root of unity. A primitive `d`-th root of unity of the residue field lifts to a root `ζ` of `X ^ d - 1`, and `ζ` is primitive because `ζ ^ l = 1` gives the same equation in the residue field. -/
theorem exists_isPrimitiveRoot_of_henselian [IsSepClosed (ResidueField R)] {d : ℕ}
    (hd : IsUnit (d : R)) : ∃ ζ : R, IsPrimitiveRoot ζ d := by
  have := neZero_natCast_residue hd
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (ResidueField R) d
  obtain ⟨ζ, hζ, hres⟩ := exists_pow_eq_of_residue_pow_eq hd isUnit_one ζ₀
    (by rw [map_one]; exact hζ₀.pow_eq_one)
  refine ⟨ζ, hζ, fun l hl => hζ₀.dvd_of_pow_eq_one l ?_⟩
  rw [← hres, ← map_pow, hl, map_one]

/-- **A `d`-th root of a unit is in `R`** (Volume 9, Lemma 3.55.10, part 3, in ring form). Let `R` be a henselian local ring with a separably closed residue field, for example an algebraically closed residue field, and let `d` be a unit in `R`. Let `Ω` be a domain with an injective map `R → Ω`. If `y ∈ Ω` and `y ^ d = u` for a unit `u` of `R`, then `y ∈ R`. Take `b ∈ R` with `b ^ d = u`. Then `y / b` is a `d`-th root of unity in `Ω`, so it is a power of the image of a primitive `d`-th root of unity of `R`. -/
theorem mem_range_algebraMap_of_pow_eq_algebraMap [IsSepClosed (ResidueField R)] {Ω : Type*}
    [CommRing Ω] [IsDomain Ω] [Algebra R Ω] (hinj : Function.Injective (algebraMap R Ω))
    {d : ℕ} (hd : IsUnit (d : R)) {u : R} (hu : IsUnit u) {y : Ω}
    (hy : y ^ d = algebraMap R Ω u) : y ∈ (algebraMap R Ω).range := by
  have : NeZero d := ⟨ne_zero_of_isUnit_natCast hd⟩
  obtain ⟨b, hb⟩ := exists_pow_eq_of_isUnit hd hu
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_henselian hd
  have hbu : IsUnit b := by
    have h1 : IsUnit (b ^ d) := by
      rw [hb]
      exact hu
    exact (isUnit_pow_iff (NeZero.ne d)).mp h1
  obtain ⟨v, rfl⟩ := hbu
  have hw : (y * algebraMap R Ω ((v⁻¹ : Rˣ) : R)) ^ d = 1 := by
    rw [mul_pow, hy, ← map_pow, ← map_mul, ← hb, ← mul_pow, Units.mul_inv, one_pow, map_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective hinj).eq_pow_of_pow_eq_one hw
  refine RingHom.mem_range.mpr ⟨ζ ^ i * v, ?_⟩
  rw [map_mul, map_pow, hi, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

/-- **A root with the value of an element of `R`** (Volume 9, Lemma 3.55.10, part 3). Let `R` be a henselian local ring with a separably closed residue field, for example an algebraically closed residue field, and let `d` be a unit in `R`. Let `Ω` be a field with an injective map `R → Ω`. Let `y ∈ Ω`, let `z ∈ R` be not zero and let `u` be a unit of `R` with `y ^ d = u z ^ d`. Then `y ∈ R`. This is the form "`z` has the same value as `y`" of the handbook: `y / z` is a `d`-th root of the unit `u`. -/
theorem mem_range_algebraMap_of_pow_eq_mul_pow [IsSepClosed (ResidueField R)] {Ω : Type*}
    [Field Ω] [Algebra R Ω] (hinj : Function.Injective (algebraMap R Ω)) {d : ℕ}
    (hd : IsUnit (d : R)) {u z : R} (hu : IsUnit u) (hz : z ≠ 0) {y : Ω}
    (hy : y ^ d = algebraMap R Ω u * algebraMap R Ω z ^ d) : y ∈ (algebraMap R Ω).range := by
  have hz' : algebraMap R Ω z ≠ 0 := fun h =>
    hz (hinj (by rw [h, map_zero] : algebraMap R Ω z = algebraMap R Ω 0))
  have hw : (y / algebraMap R Ω z) ^ d = algebraMap R Ω u := by
    rw [div_pow, hy, mul_div_cancel_right₀ _ (pow_ne_zero _ hz')]
  obtain ⟨x, hx⟩ := RingHom.mem_range.mp (mem_range_algebraMap_of_pow_eq_algebraMap hinj hd hu hw)
  refine RingHom.mem_range.mpr ⟨x * z, ?_⟩
  rw [map_mul, hx, div_mul_cancel₀ _ hz']

end Henselian

end Singularity
