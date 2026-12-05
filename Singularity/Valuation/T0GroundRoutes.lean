/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Routes to the kernel G: the elementary lemmas

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes some elementary results of Section 14.10 of the handbook, "Routes to the kernel G". The kernel G (`Singularity.LocalUniformizationOfAlgClosedFour`) moves local uniformization in transcendence degree 4 from the algebraically closed fields to all fields of characteristic `p`. It is open. This file does not prove it, and it does not prove a layer of it.

## Main results

* Lemma 14.10.6 (descent along a derivation with a slice). Let `B` be a commutative ring with `p = 0` in `B`, let `E` be a derivation of `B`, and let `x ∈ B` with `E x = 1`. Let `∇` be an additive map of a `B`-module `V` with `∇ (b • v) = E b • v + b • ∇ v` and `∇^p = 0`.
  * `constants E` is the subring `B₀ = ker E`, and `flatSections E D hD` is the `B₀`-submodule `V₀ = ker ∇`.
  * `existsUnique_expansion`: each `v` is `∑_{j < p} x^j • v_j` with unique `v_j ∈ V₀`.
  * `coeff_eq_slice`: the coefficients are `v_j = (1/j!) P(∇^j v)`, with `P = slice p D x`.
  * `slice_flat`: `P(u) ∈ V₀` for each `u`.
  * `sliceBasis`, `sliceBasis_apply`, `free_of_slice`: if also `E^p = 0`, then `B` is a free `B₀`-module with the basis `1, x, ..., x^(p-1)`.
  * `pow_mem_constants`: `x^p ∈ B₀`.
* Proposition 14.10.4, parts 1 and 2 (a Galois extension of the constants acts freely).
  * `eq_refl_of_inertia`: an automorphism of `F₂ = F[k₂]` over `F` that maps `k₂` into `k₂` and acts trivially on `A₂ / q₂` for a prime ideal `q₂` of a stable subring `A₂ ⊇ k₂` is the identity.
  * `eq_refl_of_valuation_inertia`: the same for the valuation ring of `ν₂` and its maximal ideal.
* Lemma 14.10.9 (the ring of constants of a model), parts 1, 3, 4 and 5, for a subring `A'` of a field `F'` and a subfield `F` with `F'^p ⊆ F`.
  * `pow_mem_inf`: part 1, `b^p ∈ A = A' ∩ F` for `b ∈ A'`.
  * `exists_frac_inf`: part 3, each element of `F` is a fraction of two elements of `A`.
  * `prime_eq_of_inf`: part 4, first claim, two prime ideals of `A'` with the same trace on `A` are equal.
  * `exists_localization_inf`: part 5, `R' ∩ F ⊆ R₀`.
* Proposition 14.10.11, parts 1 and 2 (the inert case), for a valuation ring `𝒪_{ν'}` of `F'`, a subfield `F`, a prime `p`, `a ∈ F ∩ 𝒪_{ν'}` and `α` with `α^p = a`. The inert case is the hypothesis that `ā ≠ b̄^p` for each `b ∈ 𝒪_{ν'} ∩ F`. The subfield `residueImage` of `κ_{ν'}` is the copy of `κ_ν`.
  * `pow_ne_of_inert`: `a ∉ F^p`.
  * `valuation_sum`, `valuation_sum_eq_sup'`: `ν'(∑_j c_j α^j) = min_j ν(c_j)` for `c_j ∈ F`.
  * `minpoly_residue`: the minimal polynomial of `ᾱ` over `κ_ν` is `X^p - ā`.
  * `sum_mem_iff`, `coeff_unique`, `mem_iff_exists_sum`: `𝒪_{ν'} = 𝒪_ν[α]`, with unique coefficients in `𝒪_ν`.
  * `exists_valuation_eq`: the value group of `ν'` is `Γ`.
  * `exists_residue_eq_sum`: `κ_{ν'} = κ_ν(ᾱ)`.
  * `derivation_mem`: `D'(𝒪_{ν'}) ⊆ 𝒪_{ν'}`.

## What is not formalized

Lemma 14.10.9, part 2 (finiteness) and the localization claims of part 4 are not in this file. Proposition 14.10.4, parts 3 and 4, need regular local rings and the theorem on flat local homomorphisms ([Mat, Theorem 23.7]), and they are not in this file. Proposition 14.10.11, parts 3 and 4, are about finitely generated models and uniformizing models, and they are not in this file. In Proposition 14.10.11, part 2, the hypothesis `F' = F(α)` is the hypothesis that each element of `F'` is `∑_{j < p} c_j α^j` with `c_j ∈ F`. The free basis is stated as the existence and the uniqueness of the coefficients.

## References

* Volume 9, Section 14.10 of the handbook (Lemma 14.10.6, Proposition 14.10.4, Lemma 14.10.9 and Proposition 14.10.11).
-/

namespace Singularity.T0GroundRoutes

open Finset

/-! ### Lemma 14.10.6 -/

section Slice

variable {R B V : Type*} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup V] [Module B V]

/-- The ring of constants `B₀ = ker E` of a derivation `E` of `B` (Lemma 14.10.6). -/
def constants (E : Derivation R B B) : Subring B where
  carrier := {b | E b = 0}
  mul_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a * b) = 0 by
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := show E 1 = 0 from E.map_one_eq_zero
  add_mem' := fun {a b} (ha : E a = 0) (hb : E b = 0) => show E (a + b) = 0 by
    rw [map_add, ha, hb, add_zero]
  zero_mem' := show E 0 = 0 from map_zero E
  neg_mem' := fun {a} (ha : E a = 0) => show E (-a) = 0 by rw [map_neg, ha, neg_zero]

theorem mem_constants {E : Derivation R B B} {b : B} : b ∈ constants E ↔ E b = 0 := Iff.rfl

/-- The kernel `V₀ = ker ∇` of an additive map `∇` of `V` with the Leibniz rule over `E`. It is a submodule over the ring of constants `B₀` (Lemma 14.10.6). -/
def flatSections (E : Derivation R B B) (D : V →+ V)
    (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) : Submodule (constants E) V where
  carrier := {v | D v = 0}
  add_mem' := fun {u v} (hu : D u = 0) (hv : D v = 0) => show D (u + v) = 0 by
    rw [map_add, hu, hv, add_zero]
  zero_mem' := show D 0 = 0 from map_zero D
  smul_mem' := fun c v (hv : D v = 0) => show D ((c : B) • v) = 0 by
    rw [hD, mem_constants.1 c.2, hv, zero_smul, smul_zero, add_zero]

theorem mem_flatSections {E : Derivation R B B} {D : V →+ V}
    {hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v} {v : V} :
    v ∈ flatSections E D hD ↔ D v = 0 := Iff.rfl

/-- The inverse of `i!` in `B`. It is `0` if `i!` is not a unit. -/
noncomputable def invFact (B : Type*) [CommRing B] (i : ℕ) : B := Ring.inverse (i.factorial : B)

/-- The slice map `P(u) = ∑_{i < p} ((-x)^i / i!) ∇^i(u)` of Lemma 14.10.6. -/
noncomputable def slice (p : ℕ) (D : V →+ V) (x : B) (u : V) : V :=
  ∑ i ∈ range p, (invFact B i * (-x) ^ i) • (⇑D)^[i] u

variable {p : ℕ}

theorem isUnit_natCast_of_coprime (hpB : (p : B) = 0) {n : ℕ} (h : Nat.Coprime n p) :
    IsUnit (n : B) := by
  have h1 := congrArg (Int.cast : ℤ → B) (Nat.gcd_eq_gcd_ab n p)
  rw [Nat.Coprime.gcd_eq_one h] at h1
  push_cast at h1
  rw [hpB, zero_mul, add_zero] at h1
  exact IsUnit.of_mul_eq_one _ h1.symm

theorem isUnit_factorial (hp : p.Prime) (hpB : (p : B) = 0) {i : ℕ} (hi : i < p) :
    IsUnit (i.factorial : B) :=
  isUnit_natCast_of_coprime hpB (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
    (by rw [hp.dvd_factorial]; omega)))

theorem invFact_mul_factorial (hp : p.Prime) (hpB : (p : B) = 0) {i : ℕ} (hi : i < p) :
    invFact B i * (i.factorial : B) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_factorial hp hpB hi)

theorem derivation_inverse (E : Derivation R B B) {u : B} (hu : E u = 0) :
    E (Ring.inverse u) = 0 := by
  by_cases h : IsUnit u
  · have h1 : E (u * Ring.inverse u) = 0 := by rw [Ring.mul_inverse_cancel u h, E.map_one_eq_zero]
    rw [Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul] at h1
    have h2 := congrArg (Ring.inverse u * ·) h1
    simpa [← mul_assoc, Ring.inverse_mul_cancel u h] using h2
  · rw [Ring.inverse_non_unit u h, map_zero]

theorem iterate_natCast_mul (E : Derivation R B B) (n : ℕ) (y : B) (i : ℕ) :
    (⇑E)^[i] ((n : B) * y) = (n : B) * (⇑E)^[i] y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz,
      E.map_natCast, smul_zero, add_zero, smul_eq_mul, ih]

/-- Fact (a) of the proof of Lemma 14.10.6: `E^i(x^j) = j (j - 1) ... (j - i + 1) x^(j - i)`. -/
theorem iterate_pow (E : Derivation R B B) {x : B} (hx : E x = 1) (j i : ℕ) :
    (⇑E)^[i] (x ^ j) = (j.descFactorial i : B) * x ^ (j - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, E.map_natCast, smul_zero, add_zero,
      smul_eq_mul, Derivation.leibniz_pow, hx, Nat.descFactorial_succ, Nat.sub_sub]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_mul]
    ring

variable {E : Derivation R B B} {D : V →+ V}

/-- Fact (b) of the proof of Lemma 14.10.6: `∇^i(b • w) = E^i(b) • w` for `w ∈ V₀`. -/
theorem iterate_smul_flat (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) {w : V}
    (hw : D w = 0) (b : B) (i : ℕ) : (⇑D)^[i] (b • w) = (⇑E)^[i] b • w := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, hw, smul_zero, add_zero, ih]

theorem iterate_sum (D : V →+ V) (m : ℕ) {ι : Type*} (s : Finset ι) (f : ι → V) :
    (⇑D)^[m] (∑ j ∈ s, f j) = ∑ j ∈ s, (⇑D)^[m] (f j) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [Function.iterate_succ_apply']

theorem iterate_apply_zero (D : V →+ V) (n : ℕ) : (⇑D)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem slice_sum (x : B) {ι : Type*} (s : Finset ι) (f : ι → V) :
    slice p D x (∑ j ∈ s, f j) = ∑ j ∈ s, slice p D x (f j) := by
  simp only [slice, iterate_sum, Finset.smul_sum]
  exact Finset.sum_comm

theorem slice_zero (x : B) : slice p D x 0 = 0 := by
  simp [slice]

theorem slice_smul_flat (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) {w : V}
    (hw : D w = 0) (x b : B) :
    slice p D x (b • w) = (∑ i ∈ range p, invFact B i * (-x) ^ i * (⇑E)^[i] b) • w := by
  simp only [slice, iterate_smul_flat hD hw, smul_smul, Finset.sum_smul]

/-- The scalar identity behind the coefficient formula of Lemma 14.10.6. -/
theorem sum_slice_coeff (hp : p.Prime) (hpB : (p : B) = 0) (E : Derivation R B B) {x : B}
    (hx : E x = 1) {j m : ℕ} (hj : j < p) :
    ∑ i ∈ range p, invFact B i * (-x) ^ i * (⇑E)^[i] ((⇑E)^[m] (x ^ j)) =
      if j = m then (m.factorial : B) else 0 := by
  rcases lt_or_ge j m with hjm | hjm
  · have h0 : j.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.2 hjm
    rw [ite_eq_right (by omega)]
    apply Finset.sum_eq_zero
    intro i _
    rw [iterate_pow E hx, iterate_natCast_mul, h0, Nat.cast_zero, zero_mul, mul_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjm
    have key : ∀ i ∈ range p, invFact B i * (-x) ^ i * (⇑E)^[i] ((⇑E)^[m] (x ^ (m + n))) =
        ((m + n).descFactorial m : B) * ((-x) ^ i * x ^ (n - i) * (n.choose i : B)) := by
      intro i hi
      rw [mem_range] at hi
      rw [iterate_pow E hx, iterate_natCast_mul, iterate_pow E hx, Nat.add_sub_cancel_left,
        Nat.descFactorial_eq_factorial_mul_choose n i, Nat.cast_mul]
      have h1 := invFact_mul_factorial hp hpB hi
      linear_combination
        ((m + n).descFactorial m : B) * (-x) ^ i * x ^ (n - i) * (n.choose i : B) * h1
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    have hsub : ∑ i ∈ range p, (-x) ^ i * x ^ (n - i) * (n.choose i : B) =
        ∑ i ∈ range (n + 1), (-x) ^ i * x ^ (n - i) * (n.choose i : B) := by
      symm
      apply Finset.sum_subset
      · intro i hi
        rw [mem_range] at hi ⊢
        omega
      · intro i _ hi
        rw [mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [hsub, ← add_pow, neg_add_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.descFactorial_self]
    · rw [zero_pow (by omega), mul_zero, ite_eq_right (by omega)]

/-- The coefficient computation of Lemma 14.10.6: if `v = ∑_{j < p} x^j • v_j` with `v_j ∈ V₀`, then `P(∇^m v) = m! • v_m`. -/
theorem slice_iterate_expansion (hp : p.Prime) (hpB : (p : B) = 0)
    (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) {x : B} (hx : E x = 1)
    (c : Fin p → V) (hc : ∀ j, D (c j) = 0) (m : Fin p) :
    slice p D x ((⇑D)^[m] (∑ j : Fin p, x ^ (j : ℕ) • c j)) = ((m : ℕ).factorial : B) • c m := by
  rw [iterate_sum, slice_sum]
  have h : ∀ j : Fin p, slice p D x ((⇑D)^[m] (x ^ (j : ℕ) • c j)) =
      (if (j : ℕ) = m then ((m : ℕ).factorial : B) else 0) • c j := by
    intro j
    rw [iterate_smul_flat hD (hc j), slice_smul_flat hD (hc j), sum_slice_coeff hp hpB E hx j.2]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_eq_single m]
  · rw [ite_eq_left rfl]
  · intro j _ hjm
    rw [ite_eq_right (fun h => hjm (Fin.ext h)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ m) h

/-- **Lemma 14.10.6, the coefficients.** If `v = ∑_{j < p} x^j • v_j` with `v_j ∈ V₀`, then `v_j = (1/j!) P(∇^j v)`. -/
theorem coeff_eq_slice (hp : p.Prime) (hpB : (p : B) = 0)
    (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) {x : B} (hx : E x = 1)
    (c : Fin p → V) (hc : ∀ j, D (c j) = 0) {v : V} (hv : v = ∑ j : Fin p, x ^ (j : ℕ) • c j)
    (m : Fin p) : c m = invFact B m • slice p D x ((⇑D)^[m] v) := by
  rw [hv, slice_iterate_expansion hp hpB hD hx c hc m, smul_smul,
    invFact_mul_factorial hp hpB m.2, one_smul]

/-- The existence part of Lemma 14.10.6, by induction on the order of nilpotency of `∇` at `v`. -/
theorem exists_expansion_of_iterate (hp : p.Prime) (hpB : (p : B) = 0)
    (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) {x : B} (hx : E x = 1) :
    ∀ k : ℕ, k ≤ p → ∀ v : V, (⇑D)^[k] v = 0 →
      ∃ c : ℕ → V, (∀ j, D (c j) = 0) ∧ v = ∑ j ∈ range k, x ^ j • c j := by
  intro k
  induction k with
  | zero =>
    intro _ v hv
    exact ⟨fun _ => 0, fun _ => map_zero D, by simpa using hv⟩
  | succ k ih =>
    intro hk v hv
    rw [Function.iterate_succ_apply] at hv
    obtain ⟨c, hc, hDv⟩ := ih (by omega) (D v) hv
    have hEr : ∀ j : ℕ, E (Ring.inverse ((j + 1 : ℕ) : B)) = 0 :=
      fun j => derivation_inverse E (E.map_natCast _)
    have hrc : ∀ j, D (Ring.inverse ((j + 1 : ℕ) : B) • c j) = 0 := fun j => by
      rw [hD, hEr, hc, zero_smul, smul_zero, add_zero]
    have hstep : ∀ j ∈ range k,
        D (x ^ (j + 1) • (Ring.inverse ((j + 1 : ℕ) : B) • c j)) = x ^ j • c j := by
      intro j hj
      rw [mem_range] at hj
      have hu : ((j + 1 : ℕ) : B) * Ring.inverse ((j + 1 : ℕ) : B) = 1 :=
        Ring.mul_inverse_cancel _ (isUnit_natCast_of_coprime hpB (Nat.Coprime.symm
          ((Nat.Prime.coprime_iff_not_dvd hp).2
            (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)))))
      rw [hD, hrc, smul_zero, add_zero, Derivation.leibniz_pow, hx]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one]
      rw [smul_smul]
      congr 1
      linear_combination x ^ j * hu
    refine ⟨fun j => Nat.casesOn (motive := fun _ => V) j
      (v - ∑ j ∈ range k, x ^ (j + 1) • (Ring.inverse ((j + 1 : ℕ) : B) • c j))
      (fun j => Ring.inverse ((j + 1 : ℕ) : B) • c j), ?_, ?_⟩
    · intro j
      cases j with
      | zero =>
        show D (v - ∑ j ∈ range k, x ^ (j + 1) • (Ring.inverse ((j + 1 : ℕ) : B) • c j)) = 0
        rw [map_sub, map_sum, Finset.sum_congr rfl hstep, ← hDv, sub_self]
      | succ j => exact hrc j
    · rw [Finset.sum_range_succ']
      show v = ∑ j ∈ range k, x ^ (j + 1) • (Ring.inverse ((j + 1 : ℕ) : B) • c j) +
        x ^ 0 • (v - ∑ j ∈ range k, x ^ (j + 1) • (Ring.inverse ((j + 1 : ℕ) : B) • c j))
      rw [pow_zero, one_smul]
      abel

/-- **Lemma 14.10.6 (descent along a derivation with a slice).** Let `p` be a prime, let `B` be a commutative ring with `p = 0` in `B`, let `E` be a derivation of `B` and let `x ∈ B` with `E x = 1`. Let `V` be a `B`-module and let `∇ : V → V` be additive with `∇ (b • v) = E b • v + b • ∇ v` and `∇^p = 0`. Then each `v ∈ V` has exactly one expression `v = ∑_{j < p} x^j • v_j` with `∇ v_j = 0`. -/
theorem existsUnique_expansion (hp : p.Prime) (hpB : (p : B) = 0)
    (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) (hDp : ∀ v, (⇑D)^[p] v = 0)
    {x : B} (hx : E x = 1) (v : V) :
    ∃! c : Fin p → V, (∀ j, D (c j) = 0) ∧ v = ∑ j : Fin p, x ^ (j : ℕ) • c j := by
  obtain ⟨c, hc, hv⟩ := exists_expansion_of_iterate hp hpB hD hx p le_rfl v (hDp v)
  have hv' : v = ∑ j : Fin p, x ^ (j : ℕ) • c j := by
    rw [hv]
    exact Finset.sum_range (fun j => x ^ j • c j)
  refine ⟨fun j => c j, ⟨fun j => hc j, hv'⟩, ?_⟩
  rintro c' ⟨hc', hv''⟩
  funext m
  exact (coeff_eq_slice hp hpB hD hx c' hc' hv'' m).trans
    (coeff_eq_slice hp hpB hD hx (fun j => c j) (fun j => hc j) hv' m).symm

/-- Lemma 14.10.6: the slice `P(u)` lies in `V₀` for each `u ∈ V`. -/
theorem slice_flat (hp : p.Prime) (hpB : (p : B) = 0)
    (hD : ∀ (b : B) (v : V), D (b • v) = E b • v + b • D v) (hDp : ∀ v, (⇑D)^[p] v = 0)
    {x : B} (hx : E x = 1) (u : V) : D (slice p D x u) = 0 := by
  obtain ⟨c, ⟨hc, hv⟩, -⟩ := existsUnique_expansion hp hpB hD hDp hx u
  have h0 := coeff_eq_slice hp hpB hD hx c hc hv ⟨0, hp.pos⟩
  simp only [Function.iterate_zero, id, invFact, Nat.factorial_zero, Nat.cast_one,
    Ring.inverse_one, one_smul] at h0
  rw [← h0]
  exact hc _

/-- The derivation `E` as an additive map, the case `V = B` and `∇ = E` of Lemma 14.10.6. -/
def derivationHom (E : Derivation R B B) : B →+ B := (E : B →ₗ[R] B).toAddMonoidHom

theorem derivationHom_apply (E : Derivation R B B) (b : B) : derivationHom E b = E b := rfl

theorem derivationHom_leibniz (E : Derivation R B B) (b c : B) :
    derivationHom E (b • c) = E b • c + b • derivationHom E c := by
  simp only [derivationHom_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem linearIndependent_pow (hp : p.Prime) (hpB : (p : B) = 0) {x : B} (hx : E x = 1) :
    LinearIndependent (constants E) (fun j : Fin p => x ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  have hflat : ∀ j, derivationHom E ((g j : B)) = 0 := fun j => (g j).2
  have hsum : (0 : B) = ∑ j : Fin p, x ^ (j : ℕ) • (g j : B) := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (g j : B) * x ^ (j : ℕ) = x ^ (j : ℕ) * (g j : B)
    exact mul_comm _ _
  have h := coeff_eq_slice hp hpB (derivationHom_leibniz E) hx (fun j => (g j : B)) hflat hsum m
  rw [iterate_apply_zero, slice_zero, smul_zero] at h
  exact Subtype.ext h

theorem span_pow (hp : p.Prime) (hpB : (p : B) = 0) (hEp : ∀ b, (⇑E)^[p] b = 0) {x : B}
    (hx : E x = 1) :
    ⊤ ≤ Submodule.span (constants E) (Set.range fun j : Fin p => x ^ (j : ℕ)) := by
  intro y _
  obtain ⟨c, ⟨hc, hy⟩, -⟩ :=
    existsUnique_expansion hp hpB (derivationHom_leibniz E) hEp hx y
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun j => ⟨c j, hc j⟩, ?_⟩
  rw [hy]
  refine Finset.sum_congr rfl fun j _ => ?_
  show c j * x ^ (j : ℕ) = x ^ (j : ℕ) * c j
  exact mul_comm _ _

/-- **Lemma 14.10.6, the case `V = B`.** If also `E^p = 0`, then `B` is a free module over the ring of constants `B₀ = ker E` with the basis `1, x, ..., x^(p-1)`. -/
noncomputable def sliceBasis (hp : p.Prime) (hpB : (p : B) = 0) (hEp : ∀ b, (⇑E)^[p] b = 0)
    {x : B} (hx : E x = 1) : Module.Basis (Fin p) (constants E) B :=
  Module.Basis.mk (linearIndependent_pow hp hpB hx) (span_pow hp hpB hEp hx)

theorem sliceBasis_apply (hp : p.Prime) (hpB : (p : B) = 0) (hEp : ∀ b, (⇑E)^[p] b = 0)
    {x : B} (hx : E x = 1) (j : Fin p) : sliceBasis hp hpB hEp hx j = x ^ (j : ℕ) :=
  Module.Basis.mk_apply _ _ _

theorem free_of_slice (hp : p.Prime) (hpB : (p : B) = 0) (hEp : ∀ b, (⇑E)^[p] b = 0)
    {x : B} (hx : E x = 1) : Module.Free (constants E) B :=
  Module.Free.of_basis (sliceBasis hp hpB hEp hx)

/-- Lemma 14.10.6: `x^p` is a constant. -/
theorem pow_mem_constants (hpB : (p : B) = 0) (E : Derivation R B B) (x : B) :
    x ^ p ∈ constants E := by
  show E (x ^ p) = 0
  rw [Derivation.leibniz_pow, nsmul_eq_mul, hpB, zero_mul]

end Slice

/-! ### Proposition 14.10.4, parts 1 and 2 -/

section Galois

variable {F₂ : Type*} [Field F₂]

/-- An automorphism of `F₂` that fixes `F` and `k₂` pointwise is the identity, when `F` and `k₂` generate `F₂`. -/
theorem eq_refl_of_fix (F k₂ : Subfield F₂) (hgen : F ⊔ k₂ = ⊤) (σ : F₂ ≃+* F₂)
    (hσF : ∀ c ∈ F, σ c = c) (hσk : ∀ c ∈ k₂, σ c = c) : σ = RingEquiv.refl F₂ := by
  have hcl : Subfield.closure ((F : Set F₂) ∪ k₂) = ⊤ := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq, hgen]
  have h := RingHom.eq_of_eqOn_of_field_closure_eq_top hcl (f := σ.toRingHom)
    (g := RingHom.id F₂) (by
      rintro b (hb | hb)
      · exact hσF b hb
      · exact hσk b hb)
  ext b
  exact RingHom.congr_fun h b

/-- **Proposition 14.10.4, part 1.** Let `F₂ = F[k₂]`, and let `σ` be an automorphism of `F₂` over `F` that maps `k₂` into itself. Let `A₂ ⊇ k₂` be a subring with `σ(A₂) ⊆ A₂`, and let `q₂` be a prime ideal of `A₂` with `σ(b) - b ∈ q₂` for each `b ∈ A₂`. Then `σ` is the identity. The hypothesis `σ(q₂) = q₂` of the handbook is not needed. -/
theorem eq_refl_of_inertia (F k₂ : Subfield F₂) (hgen : F ⊔ k₂ = ⊤) (σ : F₂ ≃+* F₂)
    (hσF : ∀ c ∈ F, σ c = c) (hσk : ∀ c ∈ k₂, σ c ∈ k₂) (A₂ : Subring F₂)
    (hk : ∀ c ∈ k₂, c ∈ A₂) (hσA : ∀ b ∈ A₂, σ b ∈ A₂) (q : Ideal A₂) (hq : q.IsPrime)
    (hin : ∀ b (hb : b ∈ A₂), (⟨σ b - b, A₂.sub_mem (hσA b hb) hb⟩ : A₂) ∈ q) :
    σ = RingEquiv.refl F₂ := by
  refine eq_refl_of_fix F k₂ hgen σ hσF fun c hc => ?_
  by_contra hne
  have hd : σ c - c ∈ k₂ := k₂.sub_mem (hσk c hc) hc
  have hd0 : σ c - c ≠ 0 := sub_ne_zero.2 hne
  have hunit : IsUnit (⟨σ c - c, A₂.sub_mem (hσA c (hk c hc)) (hk c hc)⟩ : A₂) :=
    IsUnit.of_mul_eq_one ⟨(σ c - c)⁻¹, hk _ (k₂.inv_mem hd)⟩
      (Subtype.ext (mul_inv_cancel₀ hd0))
  exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q (hin c (hk c hc)) hunit)

/-- **Proposition 14.10.4, part 2.** Let `F₂ = F[k₂]`, and let `σ` be an automorphism of `F₂` over `F` that maps `k₂` into itself. Let `O` be a valuation ring of `F₂` that contains `k₂`, with `σ(O) ⊆ O`, and assume that `σ` induces the identity on the residue field of `O`. Then `σ` is the identity. -/
theorem eq_refl_of_valuation_inertia (F k₂ : Subfield F₂) (hgen : F ⊔ k₂ = ⊤)
    (σ : F₂ ≃+* F₂) (hσF : ∀ c ∈ F, σ c = c) (hσk : ∀ c ∈ k₂, σ c ∈ k₂)
    (O : ValuationSubring F₂) (hk : ∀ c ∈ k₂, c ∈ O) (hσO : ∀ b ∈ O, σ b ∈ O)
    (hres : ∀ b (hb : b ∈ O),
      (⟨σ b - b, sub_mem (hσO b hb) hb⟩ : O) ∈ IsLocalRing.maximalIdeal O) :
    σ = RingEquiv.refl F₂ := by
  refine eq_refl_of_fix F k₂ hgen σ hσF fun c hc => ?_
  by_contra hne
  have hd : σ c - c ∈ k₂ := k₂.sub_mem (hσk c hc) hc
  have hd0 : σ c - c ≠ 0 := sub_ne_zero.2 hne
  have hunit : IsUnit (⟨σ c - c, sub_mem (hσO c (hk c hc)) (hk c hc)⟩ : O) :=
    IsUnit.of_mul_eq_one ⟨(σ c - c)⁻¹, hk _ (k₂.inv_mem hd)⟩
      (Subtype.ext (mul_inv_cancel₀ hd0))
  exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 (hres c (hk c hc))) hunit

end Galois

/-! ### Lemma 14.10.9 -/

section Constants

variable {F' : Type*} [Field F'] {p : ℕ}

/-- **Lemma 14.10.9, part 1.** If `F'^p ⊆ F`, then `b^p ∈ A = A' ∩ F` for each `b ∈ A'`. -/
theorem pow_mem_inf (F : Subfield F') (hpow : ∀ b : F', b ^ p ∈ F) (A' : Subring F') {b : F'}
    (hb : b ∈ A') : b ^ p ∈ A' ⊓ F.toSubring :=
  Subring.mem_inf.2 ⟨A'.pow_mem hb p, hpow b⟩

/-- The computation of Lemma 14.10.9, parts 3 and 5: if `y = b / s ∈ F` with `b, s ∈ A'`, then `y = (b s^(p-1)) / s^p` with `b s^(p-1)` and `s^p` in `A = A' ∩ F`. -/
theorem frac_inf (F : Subfield F') (hpow : ∀ b : F', b ^ (p + 1) ∈ F) (A' : Subring F')
    {y b s : F'} (hy : y ∈ F) (hb : b ∈ A') (hs : s ∈ A') (hs0 : s ≠ 0) (hys : y = b / s) :
    b * s ^ p ∈ A' ⊓ F.toSubring ∧ s ^ (p + 1) ∈ A' ⊓ F.toSubring ∧ y = b * s ^ p / s ^ (p + 1) := by
  have e : b * s ^ p = b / s * s ^ (p + 1) := by
    rw [pow_succ', ← mul_assoc, div_mul_cancel₀ b hs0]
  refine ⟨Subring.mem_inf.2 ⟨A'.mul_mem hb (A'.pow_mem hs _), ?_⟩,
    pow_mem_inf F hpow A' hs, ?_⟩
  · rw [e, ← hys]
    exact F.mul_mem hy (hpow s)
  · rw [eq_div_iff (pow_ne_zero _ hs0), e, hys]

/-- **Lemma 14.10.9, part 3, `Frac A = F`.** Let `A'` be a subring of `F'` with fraction field `F'`, and let `F` be a subfield with `F'^p ⊆ F` and `p ≥ 1`. Then each element of `F` is `a / t` with `a, t ∈ A = A' ∩ F` and `t ≠ 0`. -/
theorem exists_frac_inf (hp : 0 < p) (F : Subfield F') (hpow : ∀ b : F', b ^ p ∈ F)
    (A' : Subring F') (hfrac : ∀ z : F', ∃ b ∈ A', ∃ s ∈ A', s ≠ 0 ∧ z = b / s) {y : F'}
    (hy : y ∈ F) : ∃ a ∈ A' ⊓ F.toSubring, ∃ t ∈ A' ⊓ F.toSubring, t ≠ 0 ∧ y = a / t := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, hb, s, hs, hs0, hys⟩ := hfrac y
  obtain ⟨h1, h2, h3⟩ := frac_inf F hpow A' hy hb hs hs0 hys
  exact ⟨_, h1, _, h2, pow_ne_zero _ hs0, h3⟩

/-- **Lemma 14.10.9, part 4, first claim.** If `F'^p ⊆ F` and `p ≥ 1`, then two prime ideals of a subring `A'` of `F'` with the same trace on `A = A' ∩ F` are equal. So `q'` is the only prime ideal of `A'` over `q`. -/
theorem prime_eq_of_inf (hp : 0 < p) (F : Subfield F') (hpow : ∀ b : F', b ^ p ∈ F)
    {A' : Subring F'} (P Q : Ideal A') (hP : P.IsPrime) (hQ : Q.IsPrime)
    (h : ∀ b : A', (b : F') ∈ F → (b ∈ P ↔ b ∈ Q)) : P = Q := by
  have hbF : ∀ b : A', ((b ^ p : A') : F') ∈ F := fun b => by simpa using hpow (b : F')
  ext b
  constructor
  · intro hb
    exact hQ.mem_of_pow_mem p ((h _ (hbF b)).1 (P.pow_mem_of_mem hb p hp))
  · intro hb
    exact hP.mem_of_pow_mem p ((h _ (hbF b)).2 (Q.pow_mem_of_mem hb p hp))

/-- **Lemma 14.10.9, part 5, `R' ∩ F ⊆ R₀`.** Let `q'` be a prime ideal of a subring `A'` of `F'`, and let `F'^p ⊆ F` with `p ≥ 1`. If `y ∈ F` is `b / s` with `b ∈ A'` and `s ∈ A' \ q'`, then `y = a / t` with `a ∈ A = A' ∩ F` and `t ∈ A \ q'`. So `R' ∩ F` lies in the localization `R₀ = A_q` with `q = q' ∩ A`. The other inclusion is clear. -/
theorem exists_localization_inf (hp : 0 < p) (F : Subfield F') (hpow : ∀ b : F', b ^ p ∈ F)
    (A' : Subring F') (Q : Ideal A') (hQ : Q.IsPrime) {y b s : F'} (hy : y ∈ F) (hb : b ∈ A')
    (hs : s ∈ A') (hsQ : (⟨s, hs⟩ : A') ∉ Q) (hs0 : s ≠ 0) (hys : y = b / s) :
    ∃ a ∈ A' ⊓ F.toSubring, ∃ (t : F') (ht : t ∈ A' ⊓ F.toSubring),
      (⟨t, (Subring.mem_inf.1 ht).1⟩ : A') ∉ Q ∧ y = a / t := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨h1, h2, h3⟩ := frac_inf F hpow A' hy hb hs hs0 hys
  refine ⟨_, h1, _, h2, fun ht => hsQ (hQ.mem_of_pow_mem (q + 1) ?_), h3⟩
  have e : (⟨s, hs⟩ : A') ^ (q + 1) = ⟨s ^ (q + 1), (Subring.mem_inf.1 h2).1⟩ :=
    Subtype.ext (by simp)
  rw [e]
  exact ht

end Constants

/-! ### Proposition 14.10.11 -/

section Inert

open Polynomial IsLocalRing

variable {F' : Type*} [Field F'] (O' : ValuationSubring F') (F : Subfield F')

/-- The image of `𝒪_ν = 𝒪_{ν'} ∩ F` in the residue field `κ_{ν'}`. It is a copy of the residue field `κ_ν` of `ν = ν'|_F` (Proposition 14.10.11). -/
def residueImage : Subfield (ResidueField O') where
  carrier := {r | ∃ b : O', (b : F') ∈ F ∧ residue O' b = r}
  zero_mem' := ⟨0, F.zero_mem, map_zero _⟩
  one_mem' := ⟨1, F.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨b + c, F.add_mem hb hc, map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨b * c, F.mul_mem hb hc, map_mul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨-b, F.neg_mem hb, map_neg _ _⟩
  inv_mem' := by
    rintro _ ⟨b, hb, rfl⟩
    by_cases hu : IsUnit b
    · obtain ⟨c, hc⟩ := hu.exists_right_inv
      have hc' : (b : F') * c = 1 := by
        have := congrArg Subtype.val hc
        simpa using this
      refine ⟨c, ?_, ?_⟩
      · rw [eq_inv_of_mul_eq_one_right hc']
        exact F.inv_mem hb
      · exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, hc, map_one])
    · refine ⟨0, F.zero_mem, ?_⟩
      rw [map_zero, (residue_eq_zero_iff b).2 ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu)),
        inv_zero]

variable {p : ℕ} {a α : F'}

/-- If `c^p ∈ 𝒪_{ν'}` with `p ≠ 0`, then `c ∈ 𝒪_{ν'}`. -/
theorem mem_of_pow_mem (hp : p ≠ 0) {c : F'} (h : c ^ p ∈ O') : c ∈ O' := by
  rw [← O'.valuation_le_one_iff] at h ⊢
  by_contra hc
  rw [map_pow] at h
  exact absurd h (not_le.2 (one_lt_pow' (not_le.1 hc) hp))

/-- **Proposition 14.10.11, part 1, first claim.** Let `a ∈ 𝒪_ν`, and assume that the residue `ā` is not a `p`-th power in `κ_ν`, that is, `ā ≠ b̄^p` for each `b ∈ 𝒪_{ν'} ∩ F`. Then `a ∉ F^p`. -/
theorem pow_ne_of_inert (hp : p ≠ 0) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) {c : F'}
    (hc : c ∈ F) : c ^ p ≠ a := by
  intro h
  have hcO : c ∈ O' := mem_of_pow_mem O' hp (h ▸ haO)
  apply hinert ⟨c, hcO⟩ hc
  rw [← map_pow]
  congr 1
  exact Subtype.ext (by simpa using h)

/-- **Proposition 14.10.11, part 2, the residue field.** In the inert case, the minimal polynomial of the residue `ᾱ` of `α` over `κ_ν` is `X^p - ā`. So `κ_ν(ᾱ)` has degree `p` over `κ_ν`. -/
theorem minpoly_residue (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (hαO : α ∈ O') :
    minpoly (residueImage O' F) (residue O' ⟨α, hαO⟩) =
      X ^ p - C (⟨residue O' ⟨a, haO⟩, ⟨a, haO⟩, haF, rfl⟩ : residueImage O' F) := by
  refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (monic_X_pow_sub_C _ hp.ne_zero)).symm
  · refine X_pow_sub_C_irreducible_of_prime hp fun b hb => ?_
    obtain ⟨b', hb'F, hb'⟩ := b.2
    apply hinert b' hb'F
    rw [hb']
    exact congrArg Subtype.val hb
  · rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, ← map_pow]
    change residue O' _ = residue O' _
    congr 1
    exact Subtype.ext (by simpa using hα)

/-- The key step of Proposition 14.10.11, part 1. In the inert case, if `e_j ∈ 𝒪_{ν'} ∩ F` and `e_m = 1` for one index `m`, then `ν'(∑_j e_j α^j) = 0`, that is, the multiplicative valuation is `1`. -/
theorem valuation_sum_eq_one (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (e : Fin p → F') (heF : ∀ j, e j ∈ F) (heO : ∀ j, e j ∈ O') (m : Fin p) (hm : e m = 1) :
    O'.valuation (∑ j, e j * α ^ (j : ℕ)) = 1 := by
  have hαO : α ∈ O' := mem_of_pow_mem O' hp.ne_zero (hα ▸ haO)
  let ebar : Fin p → residueImage O' F := fun j =>
    ⟨residue O' ⟨e j, heO j⟩, ⟨e j, heO j⟩, heF j, rfl⟩
  let Q : (residueImage O' F)[X] := ∑ j : Fin p, C (ebar j) * X ^ (j : ℕ)
  let s : O' := ∑ j : Fin p, (⟨e j, heO j⟩ : O') * (⟨α, hαO⟩ : O') ^ (j : ℕ)
  have hs : (s : F') = ∑ j, e j * α ^ (j : ℕ) := by
    simp only [s, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  have hQ : aeval (residue O' ⟨α, hαO⟩) Q = residue O' s := by
    simp only [Q, s, map_sum, map_mul, map_pow, aeval_C, aeval_X]
    rfl
  have hQm : Q.coeff m = 1 := by
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m (fun j _ hj => ite_eq_right (fun h => hj (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ m) h), ite_eq_left rfl]
    apply Subtype.ext
    change residue O' ⟨e m, heO m⟩ = 1
    rw [← map_one (residue O')]
    congr 1
    exact Subtype.ext hm
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hQm
    exact zero_ne_one hQm
  have hres : residue O' s ≠ 0 := by
    intro h0
    have hdeg := minpoly.degree_le_of_ne_zero (residueImage O' F) (residue O' ⟨α, hαO⟩) hQ0
      (by rw [hQ, h0])
    rw [minpoly_residue O' F hp haF haO hinert hα hαO, degree_X_pow_sub_C hp.pos] at hdeg
    exact lt_irrefl _ (hdeg.trans_lt (degree_sum_fin_lt ebar))
  have hu : IsUnit s := by
    by_contra hu
    exact hres ((residue_eq_zero_iff s).2 ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu)))
  rw [← hs]
  exact (O'.valuation_eq_one_iff s).1 hu

/-- **Proposition 14.10.11, part 1, second claim**, in the form with a maximal index. In the inert case, for `c_0, ..., c_{p-1} ∈ F` there is an index `m` with `ν(c_m) = min_j ν(c_j)` and `ν'(∑_j c_j α^j) = ν(c_m)`. The multiplicative valuation reverses the order, so `min` becomes `max`. -/
theorem valuation_sum (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (c : Fin p → F') (hcF : ∀ j, c j ∈ F) :
    ∃ m, (∀ j, O'.valuation (c j) ≤ O'.valuation (c m)) ∧
      O'.valuation (∑ j, c j * α ^ (j : ℕ)) = O'.valuation (c m) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => O'.valuation (c j))
    ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
  refine ⟨m, fun j => hm j (Finset.mem_univ j), ?_⟩
  by_cases h0 : c m = 0
  · have hall : ∀ j, c j = 0 := fun j => by
      have h1 := hm j (Finset.mem_univ j)
      rw [h0, map_zero] at h1
      exact (Valuation.zero_iff _).1 (le_antisymm h1 zero_le)
    simp [hall]
  · have hpos : 0 < O'.valuation (c m) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
    have key := valuation_sum_eq_one O' F hp haF haO hinert hα (fun j => c j / c m)
      (fun j => F.div_mem (hcF j) (hcF m))
      (fun j => (O'.valuation_le_one_iff _).1 (by
        rw [map_div₀, div_le_one₀ hpos]
        exact hm j (Finset.mem_univ j)))
      m (div_self h0)
    have hsum : ∑ j, c j * α ^ (j : ℕ) = c m * ∑ j, c j / c m * α ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [hsum, map_mul, key, mul_one]

/-- **Proposition 14.10.11, part 1, second claim.** In the inert case, for `c_0, ..., c_{p-1} ∈ F`, `ν'(∑_j c_j α^j) = min_j ν(c_j)`. For the multiplicative valuation this is the maximum. -/
theorem valuation_sum_eq_sup' (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (c : Fin p → F') (hcF : ∀ j, c j ∈ F) :
    O'.valuation (∑ j, c j * α ^ (j : ℕ)) =
      Finset.univ.sup' ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩ (fun j => O'.valuation (c j)) := by
  obtain ⟨m, hm, h⟩ := valuation_sum O' F hp haF haO hinert hα c hcF
  rw [h]
  exact le_antisymm (Finset.le_sup' (fun j => O'.valuation (c j)) (Finset.mem_univ m))
    (Finset.sup'_le _ _ fun j _ => hm j)

/-- In the inert case, `∑_j c_j α^j` with `c_j ∈ F` lies in `𝒪_{ν'}` if and only if each `c_j` lies in `𝒪_ν` (Proposition 14.10.11, part 2). -/
theorem sum_mem_iff (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (c : Fin p → F') (hcF : ∀ j, c j ∈ F) :
    ∑ j, c j * α ^ (j : ℕ) ∈ O' ↔ ∀ j, c j ∈ O' := by
  obtain ⟨m, hm, h⟩ := valuation_sum O' F hp haF haO hinert hα c hcF
  rw [← O'.valuation_le_one_iff, h]
  exact ⟨fun h1 j => (O'.valuation_le_one_iff _).1 ((hm j).trans h1),
    fun h1 => (O'.valuation_le_one_iff _).2 (h1 m)⟩

/-- In the inert case, the coefficients `c_j ∈ F` of `∑_j c_j α^j` are unique. So `1, α, ..., α^(p-1)` are linearly independent over `F` and over `𝒪_ν` (Proposition 14.10.11, part 2). -/
theorem coeff_unique (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (c d : Fin p → F') (hcF : ∀ j, c j ∈ F) (hdF : ∀ j, d j ∈ F)
    (h : ∑ j, c j * α ^ (j : ℕ) = ∑ j, d j * α ^ (j : ℕ)) : c = d := by
  obtain ⟨m, hm, hv⟩ := valuation_sum O' F hp haF haO hinert hα (fun j => c j - d j)
    (fun j => F.sub_mem (hcF j) (hdF j))
  have h0 : ∑ j, (c j - d j) * α ^ (j : ℕ) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self]
  rw [h0, map_zero] at hv
  funext j
  have h1 := hm j
  rw [← hv] at h1
  exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))

/-- **Proposition 14.10.11, part 2, `𝒪_{ν'} = 𝒪_ν[α]`.** Assume the inert case and that each element of `F'` is `∑_{j < p} c_j α^j` with `c_j ∈ F`, that is, `F' = F(α)`. Then an element of `F'` lies in `𝒪_{ν'}` if and only if it is `∑_{j < p} c_j α^j` with `c_j ∈ 𝒪_ν = 𝒪_{ν'} ∩ F`. With `coeff_unique`, this says that `𝒪_{ν'}` is a free `𝒪_ν`-module with the basis `1, α, ..., α^(p-1)`. -/
theorem mem_iff_exists_sum (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (z : F') :
    z ∈ O' ↔ ∃ c : Fin p → F', (∀ j, c j ∈ F ∧ c j ∈ O') ∧ z = ∑ j, c j * α ^ (j : ℕ) := by
  constructor
  · intro hz
    obtain ⟨c, hcF, rfl⟩ := hspan z
    exact ⟨c, fun j => ⟨hcF j, (sum_mem_iff O' F hp haF haO hinert hα c hcF).1 hz j⟩, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (sum_mem_iff O' F hp haF haO hinert hα c fun j => (hc j).1).2 fun j => (hc j).2

/-- **Proposition 14.10.11, part 2, the value group.** With the hypotheses of `mem_iff_exists_sum`, each value of `ν'` is a value of `ν`. So the value group of `ν'` is `Γ`. -/
theorem exists_valuation_eq (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (z : F') : ∃ c ∈ F, O'.valuation z = O'.valuation c := by
  obtain ⟨c, hcF, rfl⟩ := hspan z
  obtain ⟨m, -, h⟩ := valuation_sum O' F hp haF haO hinert hα c hcF
  exact ⟨c m, hcF m, h⟩

/-- **Proposition 14.10.11, part 2, `κ_{ν'} = κ_ν(ᾱ)`.** With the hypotheses of `mem_iff_exists_sum`, the residue of each element of `𝒪_{ν'}` is `∑_{j < p} ē_j ᾱ^j` with `ē_j ∈ κ_ν`. With `minpoly_residue`, this gives `κ_{ν'} = κ_ν(ᾱ)` of degree `p` over `κ_ν`. -/
theorem exists_residue_eq_sum (hp : p.Prime) (haF : a ∈ F) (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (hαO : α ∈ O')
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (z : O') : ∃ e : Fin p → residueImage O' F,
      residue O' z = ∑ j, (e j : ResidueField O') * residue O' ⟨α, hαO⟩ ^ (j : ℕ) := by
  obtain ⟨c, hc, hz⟩ := (mem_iff_exists_sum O' F hp haF haO hinert hα hspan z).1 z.2
  refine ⟨fun j => ⟨residue O' ⟨c j, (hc j).2⟩, ⟨c j, (hc j).2⟩, (hc j).1, rfl⟩, ?_⟩
  have hz' : z = ∑ j, (⟨c j, (hc j).2⟩ : O') * (⟨α, hαO⟩ : O') ^ (j : ℕ) := Subtype.ext (by
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    exact hz)
  rw [hz', map_sum]
  simp only [map_mul, map_pow]

/-- **Proposition 14.10.11, part 2, `D'(𝒪_{ν'}) ⊆ 𝒪_{ν'}`.** With the hypotheses of `mem_iff_exists_sum`, let `D` be a derivation of `F'` with `D(F) = 0` and `D(α) ∈ 𝒪_{ν'}`, for example the derivation `D'` with `D'(α) = 1`. Then `D` maps `𝒪_{ν'}` into `𝒪_{ν'}`. -/
theorem derivation_mem {R : Type*} [CommRing R] [Algebra R F'] (hp : p.Prime) (haF : a ∈ F)
    (haO : a ∈ O')
    (hinert : ∀ b : O', (b : F') ∈ F → residue O' b ^ p ≠ residue O' ⟨a, haO⟩) (hα : α ^ p = a)
    (hspan : ∀ z : F', ∃ c : Fin p → F', (∀ j, c j ∈ F) ∧ z = ∑ j, c j * α ^ (j : ℕ))
    (D : Derivation R F' F') (hDF : ∀ c ∈ F, D c = 0) (hDα : D α ∈ O') {z : F'} (hz : z ∈ O') :
    D z ∈ O' := by
  have hαO : α ∈ O' := mem_of_pow_mem O' hp.ne_zero (hα ▸ haO)
  obtain ⟨c, hc, rfl⟩ := (mem_iff_exists_sum O' F hp haF haO hinert hα hspan z).1 hz
  rw [map_sum]
  refine sum_mem fun j _ => ?_
  rw [D.leibniz, D.leibniz_pow, hDF _ (hc j).1, smul_zero, add_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  exact mul_mem (hc j).2 (mul_mem (natCast_mem O' _) (mul_mem (pow_mem hαO _) hDα))

end Inert

end Singularity.T0GroundRoutes
