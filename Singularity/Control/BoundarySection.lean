/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundaryValuation

/-!
# Boundary sections of a log regular local ring

This file proves Lemma 9.1.8 of Volume 10 of the handbook. Let `R` be a Noetherian local ring with a log chart `(Q, e)` for an ideal `P`. A boundary section of `R` is an element `g` with `V(g) ⊆ V(P)`, that is `P ⊆ √(g)`. Lemma 9.1.8 says that every boundary section is `u e^a` with `u` a unit and `a ∈ Q`, that `a` is unique, and that if `P` is principal then `P = (e^a₁)` for an interior element `a₁` of `Q`.

The book assumes that `R` contains a field. The proof here covers the case where `R` has prime characteristic `p`, the only case the volume uses: every local ring it applies the lemma to is a local ring of a scheme over a field of characteristic `p`. This is a deviation from the book's statement.

## The proof

We follow the book. For each form `λ` positive on `Q ∖ 0`, Step 1 of the proof of Theorem 9.1.4 gives the valuation `v_λ` of `R` with `v_λ(u e^a) = λ(a)` and `v_λ(fg) = v_λ(f) + v_λ(g)` (`Singularity.Control.BoundaryValuation`). Since `√P = √(e^(a₀))` for an interior element `a₀`, a boundary section `g` divides some `e^b`: `g h = e^b`. Then `v_λ(g) + v_λ(h) = λ(b)` for every `λ`, and as `v_(λ + μ) ≥ v_λ + v_μ` for `g` and for `h`, the map `λ ↦ v_λ(g)` is additive on positive forms. So it is `λ ↦ λ(a)` for a vector `a`. Both `a` and `b - a` are nonnegative on every positive form, so they lie in `Q`, and `e^a` divides `g` and `e^(b - a)` divides `h`. Cancelling `e^b` makes the quotients units. The exponent is unique since `λ(a) = v_λ(u e^a)` for every positive `λ`.

## Main results

* `LogChart.exists_eq_unit_mul_mono`: Lemma 9.1.8, a boundary section is `u e^a`.
* `LogChart.eq_of_unit_mul_mono_eq`: Lemma 9.1.8, the exponent `a` is unique.
* `LogChart.span_eq_span_mono`: a boundary section generates the same ideal as a monomial.
* `LogChart.exists_add_eq_of_dvd`: `e^a ∣ e^b` only if `b = a + c` with `c ∈ Q`.
* `LogChart.exists_isInteriorElement_of_eq_span`: Lemma 9.1.8, if `P` is principal then `P = (e^a₁)` with `a₁` interior.
-/

open IsLocalRing
open scoped nonZeroDivisors

universe u

namespace Singularity

namespace LogChart

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}
  (C : LogChart R P)

section CharP

variable (p : ℕ) [Fact p.Prime] [CharP R p]
include p

/-- If `g h = e^b`, then `g = u e^a` for a unit `u` and some `a ∈ Q` (the proof of Lemma 9.1.8). The levels `v_λ(g)` are additive in `λ` and so are `λ(a)` for a vector `a`; then `a` and `b - a` lie in `Q`, `e^a ∣ g` and `e^(b - a) ∣ h`, and the quotients are units. -/
theorem exists_eq_unit_mul_mono_of_mul_eq {g h : R} {b : C.monoid} (hgh : g * h = C.mono b) :
    ∃ (u : Rˣ) (a : C.monoid), g = u * C.mono a := by
  have hb0 : C.mono b ≠ 0 := nonZeroDivisors.ne_zero (C.mono_mem b)
  have hg : g ≠ 0 := by
    rintro rfl
    exact hb0 (by rw [← hgh, zero_mul])
  have hh : h ≠ 0 := by
    rintro rfl
    exact hb0 (by rw [← hgh, mul_zero])
  have hpos : ∀ ℓ μ : Fin C.rank → ℤ, (∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) →
      (∀ a ∈ C.monoid, a ≠ 0 → 0 < μ ⬝ᵥ a) → ∀ a ∈ C.monoid, a ≠ 0 → 0 < (ℓ + μ) ⬝ᵥ a :=
    fun ℓ μ hℓ hμ a ha h0 => by
      rw [add_dotProduct]
      exact add_pos (hℓ a ha h0) (hμ a ha h0)
  have hsum : ∀ ℓ : Fin C.rank → ℤ, (∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) →
      C.level ℓ g + C.level ℓ h = ℓ ⬝ᵥ (b : Fin C.rank → ℤ) := fun ℓ hℓ => by
    rw [← level_mul hℓ p hg hh, hgh, ← level_unit_mul_mono hℓ p 1 b, Units.val_one, one_mul]
  obtain ⟨ℓ₀, hℓ₀⟩ := C.exists_pos_dotProduct
  obtain ⟨a, ha⟩ := exists_eq_dotProduct_of_add
    (Λ := {ℓ | ∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a}) (fun ℓ hℓ μ hμ => hpos ℓ μ hℓ hμ) hℓ₀
    (C.exists_pos_add_nsmul hℓ₀) (fun ℓ => C.level ℓ g) fun ℓ hℓ μ hμ => by
      have h1 := level_add_le p hℓ hμ hg
      have h2 := level_add_le p hℓ hμ hh
      have h3 := hsum _ (hpos ℓ μ hℓ hμ)
      rw [add_dotProduct, ← hsum ℓ hℓ, ← hsum μ hμ] at h3
      linarith
  have hlh : ∀ ℓ : Fin C.rank → ℤ, (∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) →
      C.level ℓ h = ℓ ⬝ᵥ ((b : Fin C.rank → ℤ) - a) := fun ℓ hℓ => by
    rw [dotProduct_sub, ← ha ℓ hℓ, ← hsum ℓ hℓ]
    ring
  have haQ : a ∈ C.monoid :=
    C.mem_monoid_of_forall_nonneg fun ℓ hℓ => ha ℓ hℓ ▸ level_nonneg g
  have hbaQ : (b : Fin C.rank → ℤ) - a ∈ C.monoid :=
    C.mem_monoid_of_forall_nonneg fun ℓ hℓ => hlh ℓ hℓ ▸ level_nonneg h
  obtain ⟨g₁, hg₁⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_mono_of_forall p ⟨a, haQ⟩ fun ℓ hℓ => ha ℓ hℓ ▸ (level_spec hℓ p hg).1)
  obtain ⟨h₁, hh₁⟩ := Ideal.mem_span_singleton'.mp
    (mem_span_mono_of_forall p ⟨_, hbaQ⟩ fun ℓ hℓ => hlh ℓ hℓ ▸ (level_spec hℓ p hh).1)
  have hmono : C.mono ⟨a, haQ⟩ * C.mono ⟨_, hbaQ⟩ = C.mono b := by
    rw [← C.mono_add]
    congr 1
    ext1
    simp
  have hunit : g₁ * h₁ = 1 := by
    refine (mul_cancel_right_mem_nonZeroDivisors (C.mono_mem b)).mp ?_
    rw [one_mul]
    conv_rhs => rw [← hgh, ← hg₁, ← hh₁]
    rw [← hmono]
    ring
  exact ⟨Units.mkOfMulEqOne g₁ h₁ hunit, ⟨a, haQ⟩, by rw [Units.val_mkOfMulEqOne, hg₁]⟩

/-- `u e^a = u' e^b` implies `a = b`: `λ(a) = v_λ(u e^a) = λ(b)` for every positive form `λ`, so `b - a` and `a - b` lie in `Q`. -/
theorem eq_of_unit_mul_mono_eq_of_charP {u u' : Rˣ} {a b : C.monoid}
    (h : (u : R) * C.mono a = u' * C.mono b) : a = b := by
  have heq : ∀ ℓ : Fin C.rank → ℤ, (∀ a ∈ C.monoid, a ≠ 0 → 0 < ℓ ⬝ᵥ a) →
      ℓ ⬝ᵥ ((b : Fin C.rank → ℤ) - a) = 0 := fun ℓ hℓ => by
    rw [dotProduct_sub, ← level_unit_mul_mono hℓ p u a, h, level_unit_mul_mono hℓ p u' b,
      sub_self]
  have h1 : (b : Fin C.rank → ℤ) - a ∈ C.monoid :=
    C.mem_monoid_of_forall_nonneg fun ℓ hℓ => (heq ℓ hℓ).ge
  have h2 : -((b : Fin C.rank → ℤ) - a) ∈ C.monoid :=
    C.mem_monoid_of_forall_nonneg fun ℓ hℓ => by rw [dotProduct_neg, heq ℓ hℓ, neg_zero]
  exact Subtype.ext (sub_eq_zero.mp (C.eq_zero_of_neg_mem h1 h2)).symm

end CharP

variable {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0)
include hp

/-- **Lemma 9.1.8**, for `R` of prime characteristic `p`: a `g` with `V(g) ⊆ V(P)` is `u e^a` with `u` a unit and `a ∈ Q`. Since `√P = √(e^(a₀))`, `g` divides a power `e^b` of `e^(a₀)`. -/
theorem exists_eq_unit_mul_mono {g : R} (hP : P ≤ (Ideal.span {g}).radical) :
    ∃ (u : Rˣ) (a : C.monoid), g = u * C.mono a := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  obtain ⟨a₀, h₀, he⟩ := C.radical_eq
  have h1 : C.mono ⟨a₀, h₀.1⟩ ∈ P.radical :=
    he ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _)
  obtain ⟨N, hN⟩ : C.mono ⟨a₀, h₀.1⟩ ∈ (Ideal.span {g}).radical := by
    simpa [Ideal.radical_idem] using Ideal.radical_mono hP h1
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.mp hN
  exact C.exists_eq_unit_mul_mono_of_mul_eq p (h := h) (b := N • ⟨a₀, h₀.1⟩)
    (by rw [C.mono_nsmul, ← hh, mul_comm])

/-- **Lemma 9.1.8**, for `R` of prime characteristic `p`: the exponent of a boundary section is unique. -/
theorem eq_of_unit_mul_mono_eq {u u' : Rˣ} {a b : C.monoid}
    (h : (u : R) * C.mono a = u' * C.mono b) : a = b :=
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  C.eq_of_unit_mul_mono_eq_of_charP p h

/-- A `g` with `V(g) ⊆ V(P)` generates the same ideal as a monomial `e^a`. -/
theorem span_eq_span_mono {g : R} (hP : P ≤ (Ideal.span {g}).radical) :
    ∃ a : C.monoid, Ideal.span {g} = Ideal.span {C.mono a} := by
  obtain ⟨u, a, rfl⟩ := C.exists_eq_unit_mul_mono hp hP
  exact ⟨a, by rw [mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]⟩

/-- `e^a ∣ e^b` only if `b = a + c` for some `c ∈ Q`. -/
theorem exists_add_eq_of_dvd {a b : C.monoid} (h : C.mono a ∣ C.mono b) :
    ∃ c : C.monoid, b = a + c := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  obtain ⟨r, hr⟩ := h
  obtain ⟨u, c, rfl⟩ := C.exists_eq_unit_mul_mono_of_mul_eq p (h := C.mono a) (b := b)
    (by rw [hr, mul_comm])
  refine ⟨c, (C.eq_of_unit_mul_mono_eq hp (u := u) (u' := 1) ?_).symm⟩
  rw [Units.val_one, one_mul, hr, C.mono_add]
  ring

/-- Lemma 9.1.8, last statement: if `P` is principal, then `P = (e^a₁)` for an interior element `a₁` of `Q`. -/
theorem exists_isInteriorElement_of_eq_span {g : R} (hPg : P = Ideal.span {g}) :
    ∃ (a₁ : Fin C.rank → ℤ) (h : IsInteriorElement C.monoid a₁),
      P = Ideal.span {C.mono ⟨a₁, h.1⟩} := by
  obtain ⟨a₀, h₀, hrad⟩ := C.radical_eq
  obtain ⟨a₁, ha₁⟩ := C.span_eq_span_mono hp (by rw [hPg]; exact Ideal.le_radical)
  have hmem : C.mono a₁ ∈ (Ideal.span {C.mono ⟨a₀, h₀.1⟩}).radical := by
    rw [← hrad]
    exact Ideal.le_radical (hPg.ge (ha₁.ge (Ideal.mem_span_singleton_self _)))
  obtain ⟨N, hN⟩ := hmem
  rw [← C.mono_nsmul, Ideal.mem_span_singleton] at hN
  obtain ⟨c, hc⟩ := C.exists_add_eq_of_dvd hp hN
  refine ⟨a₁, ⟨a₁.2, fun b hb => ?_⟩, hPg.trans ha₁⟩
  obtain ⟨M, hM⟩ := h₀.2 b hb
  have hc' : N • (a₁ : Fin C.rank → ℤ) = a₀ + c := by simpa using congrArg Subtype.val hc
  refine ⟨M * N, ?_⟩
  have : (M * N) • (a₁ : Fin C.rank → ℤ) - b = M • (c : Fin C.rank → ℤ) + (M • a₀ - b) := by
    rw [mul_smul, hc', smul_add]
    abel
  rw [this]
  exact add_mem (AddSubmonoid.nsmul_mem _ c.2 M) hM

end LogChart

end Singularity
