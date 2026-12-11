/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundarySection

/-!
# Monomials go to monomials

This file proves (G.1) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue
#1432), Step 1 of the proof of (G). Let `φ : A → B` be a local map of Noetherian local rings of
characteristic `p`, log regular for `P_A` and `P_B` with charts `C_A` and `C_B`, such that the
boundary of `B` is the inverse image of the boundary of `A`: `P_B ⊆ √(P_A B)`. Then `φ` sends
monomials to units times monomials: `φ(x^a) = ε_a y^{h(a)}` for a monoid map `h : Q_A → Q_B` and
units `ε_a` of `B`, and `h(a) ≠ 0` for `a ≠ 0`.

## Main results

* `Singularity.LogChart.exists_map_mono_eq`: the monoid map `h` and the units `ε_a`.

## The proof

Let `a₀` be the interior element of `Q_A` with `√P_A = √(x^{a₀})`. Some `n a₀ - a` lies in `Q_A`,
so `x^a` divides `x^{n a₀}` and `P_A ⊆ √(x^a)`. Hence `P_B ⊆ √(φ(x^a))`, and Lemma 9.1.8 of
Volume 10 of the handbook (`LogChart.exists_eq_unit_mul_mono`) writes `φ(x^a)` as a unit times a
monomial. The exponent is unique (`LogChart.eq_of_unit_mul_mono_eq`), which makes `h` additive.
If `h(a) = 0`, then `φ(x^a)` is a unit, so `x^a` is a unit since `φ` is local, which is false for
`a ≠ 0`.
-/

universe u

namespace Singularity

namespace LogChart

variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  [IsNoetherianRing B] {P_A : Ideal A} {P_B : Ideal B}

/-- A monomial `x^a` of a log chart contains the boundary in its radical: `P ⊆ √(x^a)`. -/
theorem le_radical_span_mono (C : LogChart A P_A) (a : C.monoid) :
    P_A ≤ (Ideal.span {C.mono a}).radical := by
  obtain ⟨a₀, h₀, he⟩ := C.radical_eq
  obtain ⟨n, hn⟩ := h₀.2 a a.2
  have hmono : C.mono ⟨a₀, h₀.1⟩ ^ n = C.mono a * C.mono ⟨_, hn⟩ := by
    rw [← C.mono_nsmul, ← C.mono_add]
    congr 1
    ext1
    simp
  have h1 : Ideal.span {C.mono ⟨a₀, h₀.1⟩} ≤ (Ideal.span {C.mono a}).radical := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact ⟨n, Ideal.mem_span_singleton.mpr ⟨_, hmono⟩⟩
  calc P_A ≤ P_A.radical := Ideal.le_radical
    _ = (Ideal.span {C.mono ⟨a₀, h₀.1⟩}).radical := he
    _ ≤ (Ideal.span {C.mono a}).radical := Ideal.radical_le_radical_iff.mpr h1

variable {p : ℕ} [Fact p.Prime] (hp : (p : B) = 0)
include hp

/-- **(G.1), monomials go to monomials.** Let `φ : A → B` be a local map of local rings with log
charts `C_A` for `P_A` and `C_B` for `P_B`, with `B` Noetherian of characteristic `p`, such that
`P_B ⊆ √(P_A B)`. Then there are a monoid map `h : Q_A → Q_B` and units `ε_a` of `B` with
`φ(x^a) = ε_a y^{h(a)}`, and `h(a) ≠ 0` for `a ≠ 0`. This is Step 1 of the proof of (G) on issue
#1432, from Lemma 9.1.8 of Volume 10 of the handbook. -/
theorem exists_map_mono_eq (C_A : LogChart A P_A) (C_B : LogChart B P_B) (φ : A →+* B)
    [IsLocalHom φ] (hP : P_B ≤ (P_A.map φ).radical) :
    ∃ (h : C_A.monoid →+ C_B.monoid) (ε : C_A.monoid → Bˣ),
      (∀ a, φ (C_A.mono a) = ε a * C_B.mono (h a)) ∧ ∀ a, a ≠ 0 → h a ≠ 0 := by
  have hrad : ∀ a : C_A.monoid, P_B ≤ (Ideal.span {φ (C_A.mono a)}).radical := fun a => by
    have h1 : P_A.map φ ≤ (Ideal.span {φ (C_A.mono a)}).radical := by
      calc P_A.map φ ≤ ((Ideal.span {C_A.mono a}).radical).map φ :=
            Ideal.map_mono (le_radical_span_mono C_A a)
        _ ≤ ((Ideal.span {C_A.mono a}).map φ).radical := Ideal.map_radical_le φ
        _ = (Ideal.span {φ (C_A.mono a)}).radical := by
            rw [Ideal.map_span, Set.image_singleton]
    exact hP.trans (Ideal.radical_le_radical_iff.mpr h1)
  choose ε f hf using fun a => C_B.exists_eq_unit_mul_mono hp (hrad a)
  have hf0 : f 0 = 0 := by
    refine (C_B.eq_of_unit_mul_mono_eq hp (u := ε 0) (u' := 1) ?_)
    rw [← hf 0, C_A.mono_zero, map_one, Units.val_one, one_mul, C_B.mono_zero]
  have hfadd : ∀ a b, f (a + b) = f a + f b := fun a b => by
    refine (C_B.eq_of_unit_mul_mono_eq hp (u := ε (a + b)) (u' := ε a * ε b) ?_)
    rw [← hf, C_A.mono_add, map_mul, hf a, hf b, C_B.mono_add, Units.val_mul]
    ring
  refine ⟨⟨⟨f, hf0⟩, hfadd⟩, ε, hf, fun a ha h0 => C_A.not_isUnit a ha ?_⟩
  have h0' : f a = 0 := h0
  have hu : IsUnit (φ (C_A.mono a)) := by
    rw [hf a, h0', C_B.mono_zero, mul_one]
    exact (ε a).isUnit
  exact (isUnit_map_iff φ _).mp hu

end LogChart

end Singularity
