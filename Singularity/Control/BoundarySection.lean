/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRegular

/-!
# Boundary sections of a log regular local ring

This file proves Lemma 9.1.8 of Volume 10 of the handbook from a theorem of Kato. Let `R` be a Noetherian local ring with a log chart `(Q, e)` for an ideal `P`. A boundary section of `R` is an element `g` with `V(g) ⊆ V(P)`, that is `P ⊆ √(g)`. Lemma 9.1.8 says that every nonzero boundary section is `u e^a` with `u` a unit and `a ∈ Q`, that `a` is unique, and that if `P` is principal then `P = (e^a₁)` for an interior element `a₁` of `Q`.

The book proves the first two statements from the structure of the completion of `R`, which is Step 1 of the proof of Theorem 9.1.4. They are also the theorem of Kato that the log structure of a log regular scheme is the sheaf of functions that are units off the boundary [Kat94, (11.6)]. The chart of `R` gives the log structure `Q ⊕ R^×`, since no `e^a` with `a ≠ 0` is a unit, so the theorem says that `(a, u) ↦ u e^a` is a bijection from `Q × R^×` onto the boundary sections of `R`. The package does not prove it. This file states it as the named hypothesis `KatoBoundarySections` and derives the rest of Lemma 9.1.8 from it: a monomial `e^a` divides `e^b` only if `b - a ∈ Q`, and the last statement of the lemma.

## Main definitions

* `KatoBoundarySections`: Kato's theorem, every boundary section of a log regular local ring is `u e^a` with `u` a unit, and `a` is unique.

## Main results

* `LogChart.exists_eq_unit_mul_mono`: Lemma 9.1.8, a nonzero boundary section is `u e^a`.
* `LogChart.eq_of_unit_mul_mono_eq`: Lemma 9.1.8, the exponent `a` is unique.
* `LogChart.span_eq_span_mono`: a nonzero boundary section generates the same ideal as a monomial.
* `LogChart.exists_add_eq_of_dvd`: `e^a ∣ e^b` only if `b = a + c` with `c ∈ Q`.
* `LogChart.exists_isInteriorElement_of_eq_span`: Lemma 9.1.8, if `P` is principal then `P = (e^a₁)` with `a₁` interior.
-/

open IsLocalRing
open scoped nonZeroDivisors

universe u

namespace Singularity

/-- Kato's theorem on the log structure of a log regular local ring ([Kat94, (11.6)]; Lemma 9.1.8 of the handbook, whose proof uses Step 1 of the proof of Theorem 9.1.4), as a named hypothesis. Let `R` be a Noetherian local ring with a log chart `(Q, e)` for `P`. Then every nonzero `g ∈ R` with `P ⊆ √(g)` is `u e^a` for a unit `u` and some `a ∈ Q`, and `u e^a = e^b` only if `a = b`. It is not proved here. -/
def KatoBoundarySections : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (P : Ideal R)
    (C : LogChart R P),
    (∀ g : R, g ≠ 0 → P ≤ (Ideal.span {g}).radical → ∃ (u : Rˣ) (a : C.monoid), g = u * C.mono a) ∧
    ∀ (u : Rˣ) (a b : C.monoid), u * C.mono a = C.mono b → a = b

namespace LogChart

variable (hK : KatoBoundarySections.{u}) {R : Type u} [CommRing R] [IsLocalRing R]
  [IsNoetherianRing R] {P : Ideal R} (C : LogChart R P)
include hK

/-- Lemma 9.1.8: a nonzero `g` with `V(g) ⊆ V(P)` is `u e^a` with `u` a unit and `a ∈ Q`. -/
theorem exists_eq_unit_mul_mono {g : R} (hg : g ≠ 0) (hP : P ≤ (Ideal.span {g}).radical) :
    ∃ (u : Rˣ) (a : C.monoid), g = u * C.mono a :=
  (hK R P C).1 g hg hP

/-- Lemma 9.1.8: the exponent of a boundary section is unique. -/
theorem eq_of_unit_mul_mono_eq {u u' : Rˣ} {a b : C.monoid}
    (h : (u : R) * C.mono a = u' * C.mono b) : a = b := by
  refine (hK R P C).2 (u'⁻¹ * u) a b ?_
  rw [Units.val_mul, mul_assoc, h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_mul]

/-- A nonzero `g` with `V(g) ⊆ V(P)` generates the same ideal as a monomial `e^a`. -/
theorem span_eq_span_mono {g : R} (hg : g ≠ 0) (hP : P ≤ (Ideal.span {g}).radical) :
    ∃ a : C.monoid, Ideal.span {g} = Ideal.span {C.mono a} := by
  obtain ⟨u, a, rfl⟩ := C.exists_eq_unit_mul_mono hK hg hP
  exact ⟨a, by rw [mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]⟩

/-- `e^a ∣ e^b` only if `b = a + c` for some `c ∈ Q`. -/
theorem exists_add_eq_of_dvd {a b : C.monoid} (h : C.mono a ∣ C.mono b) :
    ∃ c : C.monoid, b = a + c := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact zero_notMem_nonZeroDivisors (hr ▸ C.mono_mem b)
  have hP : P ≤ (Ideal.span {r}).radical :=
    (C.le_radical_span_mono b).trans (Ideal.radical_mono
      (Ideal.span_singleton_le_span_singleton.2 ⟨C.mono a, by rw [hr, mul_comm]⟩))
  obtain ⟨u, c, rfl⟩ := C.exists_eq_unit_mul_mono hK hr0 hP
  refine ⟨c, (C.eq_of_unit_mul_mono_eq hK (u := u) (u' := 1) ?_).symm⟩
  rw [Units.val_one, one_mul, hr, C.mono_add]
  ring

/-- Lemma 9.1.8, last statement: if `P` is principal, then `P = (e^a₁)` for an interior element `a₁` of `Q`. -/
theorem exists_isInteriorElement_of_eq_span {g : R} (hPg : P = Ideal.span {g}) :
    ∃ (a₁ : Fin C.rank → ℤ) (h : IsInteriorElement C.monoid a₁),
      P = Ideal.span {C.mono ⟨a₁, h.1⟩} := by
  obtain ⟨a₀, h₀, hrad⟩ := C.radical_eq
  have hg : g ≠ 0 := by
    rintro rfl
    have h1 : C.mono ⟨a₀, h₀.1⟩ ∈ P.radical := by
      rw [hrad]
      exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
    obtain ⟨n, hn⟩ := h1
    have hn' := hPg.le hn
    rw [Ideal.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hn'
    exact zero_notMem_nonZeroDivisors (hn' ▸ pow_mem (C.mono_mem _) n)
  obtain ⟨a₁, ha₁⟩ := C.span_eq_span_mono hK hg (by rw [hPg]; exact Ideal.le_radical)
  have hmem : C.mono a₁ ∈ (Ideal.span {C.mono ⟨a₀, h₀.1⟩}).radical := by
    rw [← hrad]
    exact Ideal.le_radical (hPg.ge (ha₁.ge (Ideal.mem_span_singleton_self _)))
  obtain ⟨N, hN⟩ := hmem
  rw [← C.mono_nsmul, Ideal.mem_span_singleton] at hN
  obtain ⟨c, hc⟩ := C.exists_add_eq_of_dvd hK hN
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
