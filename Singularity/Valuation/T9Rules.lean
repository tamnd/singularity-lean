/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Transfer

/-!
# The rules of states and the transport of a state of `E` to `F`

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It proves box E1 (the rules (U), (C) and (D) after Volume 9, Definition 3.45.2 of the handbook) and box E2 (the transport of monomials and of divisibility along the map `E → F`) of the proof tree of Theorem 3.58.7.

Let `A` be the ring of a state of `K` for the valuation subring `V`. The rules are the following.

* (U) An element of `A` of value `1` is a unit of `A`. In additive notation the value is `0`.
* (C) Let `a, b ∈ K` be nonzero and comparable for divisibility in `A`, with `v(b) ≤ v(a)`. Then `a` divides `b` in `A`.
* (D) If `A ⊆ A'` for the ring `A'` of another state, then each unit of `A` is a unit of `A'`.

Rule (U) is `Singularity.IsState.isUnit_of_valuation_eq_one` and `Singularity.IsState.inv_mem` of `PropertyMLocalUniformization.lean`. Rule (C) for `b = 1` is `Singularity.IsState.mem_of_dividesIn` there. The file imports `T2Transfer.lean`, which imports `PropertyMLocalUniformization.lean`. This file proves rule (C) in the general form and rule (D) for a ring map. Rule (D) does not need the valuation: a ring map sends a unit to a unit.

## Main results

* `Singularity.T9Rules.isUnit_mk_of_inv_mem` and `Singularity.T9Rules.inv_mem_of_isUnit`: an element `x ≠ 0` of a subalgebra `A` of a field is a unit of `A` if and only if `x⁻¹ ∈ A`.
* `Singularity.T9Rules.isState_dividesIn_of_div_mem` and `Singularity.T9Rules.isState_dividesIn_of_valuation_le`: rule (C).
* `Singularity.T9Rules.inv_mem_of_mem_of_valuation_eq_one`: rule (U) for an element of the field.
* `Singularity.T9Rules.inv_mem_map`: rule (D) along the map `E → F`.
* `Singularity.IsMonomial.mul`, `Singularity.IsMonomial.inv`, `Singularity.IsMonomial.div`, `Singularity.IsMonomial.zpow` and `Singularity.IsMonomial.prod_zpow`: the monomials of `(A, D)` form a group, if the elements of `D` are not zero.
* `Singularity.T9Rules.isMonomial_of_mem`: each element of `D` is a monomial of `(A, D)`.
* `Singularity.IsMonomial.map`: a monomial of a state `(R, D)` of `E` maps to a monomial of `(R', D')` if `R` maps into `R'` and each element of `D` maps to a monomial of `(R', D')`.
* `Singularity.DividesIn.map` and `Singularity.IsTotallyOrderedByDivisibility.map`: divisibility goes along the map `E → F`.

## Notes

The valuation of `E` is `W.comap (algebraMap E F)`, as in `Singularity.PropertyMPseudoLimitStep`. The file does not use the valuation of `E` directly: membership in `W.comap (algebraMap E F)` is membership of the image in `W` (`ValuationSubring.mem_comap`).

## References

* The handbook, Volume 9, Definition 3.45.2 with the rules (U), (C) and (D), Lemma 3.45.17, and Section 3.58 (Theorem 3.58.7).
-/

namespace Singularity

namespace T9Rules

/-! ### Units of a subalgebra of a field -/

section Units

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

/-- An element `x ≠ 0` of `A` with `x⁻¹ ∈ A` is a unit of `A`. -/
theorem isUnit_mk_of_inv_mem {x : K} (hx : x ∈ A) (hinv : x⁻¹ ∈ A) (h0 : x ≠ 0) :
    IsUnit (⟨x, hx⟩ : A) :=
  isUnit_iff_exists_inv.mpr ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

/-- The inverse in `K` of a unit of `A` lies in `A`. -/
theorem inv_mem_of_isUnit {a : A} (h : IsUnit a) : (a : K)⁻¹ ∈ A := by
  obtain ⟨w, hw⟩ := h.exists_right_inv
  have haw : (a : K) * (w : K) = 1 := congrArg Subtype.val hw
  rw [inv_eq_of_mul_eq_one_right haw]
  exact w.2

/-- A unit of `A` is not zero in `K`. -/
theorem ne_zero_of_isUnit {a : A} (h : IsUnit a) : (a : K) ≠ 0 := by
  obtain ⟨w, hw⟩ := h.exists_right_inv
  have haw : (a : K) * (w : K) = 1 := congrArg Subtype.val hw
  exact left_ne_zero_of_mul_eq_one haw

end Units

/-! ### The rules (U), (C) and (D) -/

section Rules

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}
  {A : Subalgebra k K} {D : Finset A}

/-- **Rule (U)** for an element of the field. If `x ∈ A` has value `1`, then `x⁻¹ ∈ A`. -/
theorem inv_mem_of_mem_of_valuation_eq_one (h : IsState V A D) {x : K} (hx : x ∈ A)
    (hx1 : V.valuation x = 1) : x⁻¹ ∈ A :=
  h.inv_mem hx hx1

/-- **Rule (C).** Let `a, b ∈ K` be nonzero, with `b / a ∈ V`, and let one of them divide the other in the ring `A` of a state. Then `a` divides `b` in `A`, that is `b / a ∈ A`. -/
theorem isState_dividesIn_of_div_mem (h : IsState V A D) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : b / a ∈ V) (hc : DividesIn A a b ∨ DividesIn A b a) : DividesIn A a b := by
  refine h.mem_of_dividesIn hab (div_ne_zero hb ha) ?_
  rcases hc with hc | hc
  · exact Or.inr (by show b / a / 1 ∈ A; rwa [div_one])
  · exact Or.inl (by show 1 / (b / a) ∈ A; rwa [one_div_div])

/-- **Rule (C) with values.** Let `a, b ∈ K` be nonzero, with `v(b) ≤ v(a)`, and let one of them divide the other in the ring `A` of a state. Then `a` divides `b` in `A`. In additive notation the hypothesis is `ν(a) ≤ ν(b)`. -/
theorem isState_dividesIn_of_valuation_le (h : IsState V A D) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : V.valuation b ≤ V.valuation a) (hc : DividesIn A a b ∨ DividesIn A b a) :
    DividesIn A a b := by
  refine isState_dividesIn_of_div_mem h ha hb ?_ hc
  rw [← V.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ hab zero_le

variable {E F : Type*} [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]

/-- **Rule (D)** along the map `E → F`. Let `R` be a subalgebra of `E` and `R'` a subalgebra of `F`, and let `R` map into `R'`. If `u ∈ R` and `u⁻¹ ∈ R`, then the inverse of the image of `u` lies in `R'`. -/
theorem inv_mem_map {R : Subalgebra k E} {R' : Subalgebra k F}
    (hR : ∀ a ∈ R, algebraMap E F a ∈ R') {u : E} (hu : u⁻¹ ∈ R) :
    (algebraMap E F u)⁻¹ ∈ R' := by
  rw [← map_inv₀]
  exact hR _ hu

end Rules

/-! ### The group of monomials -/

section Monomials

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K} {D : Finset A}

/-- An element `x ≠ 0` of `A` with `x⁻¹ ∈ A` is a monomial of `(A, D)`. -/
theorem isMonomial_of_inv_mem {x : K} (hx : x ∈ A) (hinv : x⁻¹ ∈ A) (h0 : x ≠ 0) :
    IsMonomial A D x :=
  isMonomial_of_isUnit (u := ⟨x, hx⟩) D (isUnit_mk_of_inv_mem hx hinv h0)

/-- **The product of two monomials.** If the elements of `D` are not zero, then the product of two monomials of `(A, D)` is a monomial. -/
theorem _root_.Singularity.IsMonomial.mul (hD : ∀ x ∈ D, (x : K) ≠ 0) {s s' : K} (hs : IsMonomial A D s)
    (hs' : IsMonomial A D s') : IsMonomial A D (s * s') := by
  obtain ⟨u, hu, a, rfl⟩ := hs
  obtain ⟨u', hu', a', rfl⟩ := hs'
  refine ⟨u * u', hu.mul hu', a + a', ?_⟩
  have hprod : ∏ x ∈ D, (x : K) ^ (a + a') x =
      (∏ x ∈ D, (x : K) ^ a x) * ∏ x ∈ D, (x : K) ^ a' x := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Pi.add_apply, zpow_add₀ (hD x hx)]
  rw [hprod]
  push_cast
  ring

/-- **The inverse of a monomial.** The inverse of a monomial of `(A, D)` is a monomial. -/
theorem _root_.Singularity.IsMonomial.inv {s : K} (hs : IsMonomial A D s) : IsMonomial A D s⁻¹ := by
  obtain ⟨u, hu, a, rfl⟩ := hs
  have hinv : (u : K)⁻¹ ∈ A := inv_mem_of_isUnit hu
  have hu0 : (u : K) ≠ 0 := ne_zero_of_isUnit hu
  refine ⟨⟨(u : K)⁻¹, hinv⟩, isUnit_mk_of_inv_mem hinv (by rw [inv_inv]; exact u.2)
    (inv_ne_zero hu0), -a, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Pi.neg_apply, zpow_neg]

/-- **The quotient of two monomials.** If the elements of `D` are not zero, then the quotient of two monomials of `(A, D)` is a monomial. -/
theorem _root_.Singularity.IsMonomial.div (hD : ∀ x ∈ D, (x : K) ≠ 0) {s s' : K} (hs : IsMonomial A D s)
    (hs' : IsMonomial A D s') : IsMonomial A D (s / s') := by
  rw [div_eq_mul_inv]
  exact hs.mul hD hs'.inv

/-- **A power of a monomial.** If the elements of `D` are not zero, then each power of a monomial of `(A, D)` with exponent in `ℕ` is a monomial. -/
theorem _root_.Singularity.IsMonomial.pow (hD : ∀ x ∈ D, (x : K) ≠ 0) {s : K} (hs : IsMonomial A D s) (n : ℕ) :
    IsMonomial A D (s ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isMonomial_one A D
  | succ n ih => rw [pow_succ]; exact ih.mul hD hs

/-- **A power of a monomial with exponent in `ℤ`.** If the elements of `D` are not zero, then each power of a monomial of `(A, D)` with exponent in `ℤ` is a monomial. -/
theorem _root_.Singularity.IsMonomial.zpow (hD : ∀ x ∈ D, (x : K) ≠ 0) {s : K} (hs : IsMonomial A D s) (n : ℤ) :
    IsMonomial A D (s ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hs.pow hD n
  | negSucc n => rw [zpow_negSucc]; exact (hs.pow hD (n + 1)).inv

/-- **A product of powers of monomials.** If the elements of `D` are not zero, then a finite product of powers of monomials of `(A, D)` is a monomial. -/
theorem _root_.Singularity.IsMonomial.prod_zpow (hD : ∀ x ∈ D, (x : K) ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → K)
    (e : ι → ℤ) (hf : ∀ i ∈ s, IsMonomial A D (f i)) :
    IsMonomial A D (∏ i ∈ s, f i ^ e i) :=
  Finset.prod_induction _ (IsMonomial A D) (fun _ _ ha hb => ha.mul hD hb) (isMonomial_one A D)
    fun i hi => (hf i hi).zpow hD (e i)

/-- **An element of `D` is a monomial.** Each element `y` of `D` is a monomial of `(A, D)`, with the exponent `1` at `y` and `0` elsewhere. -/
theorem isMonomial_of_mem {y : A} (hy : y ∈ D) : IsMonomial A D (y : K) := by
  classical
  refine ⟨1, isUnit_one, fun x => if x = y then 1 else 0, ?_⟩
  have h : ∀ x ∈ D, (x : K) ^ (if x = y then (1 : ℤ) else 0) = if x = y then (x : K) else 1 := by
    intro x _
    split_ifs <;> simp
  rw [Finset.prod_congr rfl h, Finset.prod_ite_eq' D y]
  simp [hy]

end Monomials

/-! ### The transport along the map `E → F` -/

section Transport

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  {R : Subalgebra k E} {D : Finset R} {R' : Subalgebra k F} {D' : Finset R'}

/-- **A monomial goes along the map `E → F`.** Let `R` map into `R'`, let the elements of `D'` be nonzero, and let each element of `D` map to a monomial of `(R', D')`. Then each monomial of `(R, D)` maps to a monomial of `(R', D')`. This is rule (D) for monomials. -/
theorem _root_.Singularity.IsMonomial.map (hR : ∀ a ∈ R, algebraMap E F a ∈ R') (hD' : ∀ y ∈ D', (y : F) ≠ 0)
    (hD : ∀ x ∈ D, IsMonomial R' D' (algebraMap E F x)) {s : E} (hs : IsMonomial R D s) :
    IsMonomial R' D' (algebraMap E F s) := by
  obtain ⟨u, hu, a, rfl⟩ := hs
  rw [map_mul, map_prod]
  have hu0 : (u : E) ≠ 0 := ne_zero_of_isUnit hu
  have hunit : IsMonomial R' D' (algebraMap E F u) :=
    isMonomial_of_inv_mem (hR _ u.2) (inv_mem_map hR (inv_mem_of_isUnit hu))
      ((map_ne_zero _).mpr hu0)
  refine hunit.mul hD' ?_
  simp only [map_zpow₀]
  exact IsMonomial.prod_zpow hD' D (fun x => algebraMap E F x) a fun x hx => hD x hx

/-- **Divisibility goes along the map `E → F`.** If `a` divides `b` in `R` and `R` maps into `R'`, then the image of `a` divides the image of `b` in `R'`. -/
theorem _root_.Singularity.DividesIn.map (hR : ∀ a ∈ R, algebraMap E F a ∈ R') {a b : E} (h : DividesIn R a b) :
    DividesIn R' (algebraMap E F a) (algebraMap E F b) := by
  show algebraMap E F b / algebraMap E F a ∈ R'
  rw [← map_div₀]
  exact hR _ h

/-- **A totally ordered set goes along the map `E → F`.** If `S` is totally ordered by divisibility in `R` and `R` maps into `R'`, then the image of `S` is totally ordered by divisibility in `R'`. -/
theorem _root_.Singularity.IsTotallyOrderedByDivisibility.map [DecidableEq F]
    (hR : ∀ a ∈ R, algebraMap E F a ∈ R') {S : Finset E}
    (h : IsTotallyOrderedByDivisibility R S) :
    IsTotallyOrderedByDivisibility R' (S.image (algebraMap E F)) := by
  intro s hs s' hs'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hs'
  rcases h x hx x' hx' with h1 | h1
  · exact Or.inl (h1.map hR)
  · exact Or.inr (h1.map hR)

end Transport

end T9Rules

end Singularity
