/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Control
import Singularity.Statements.FFinite

/-!
# Log regular points

This file develops Definition 9.1.1 of Volume 10 of the handbook, log regular local rings in chart form, and states Kato's theorem that the log regular locus is open (Proposition 9.1.2(a)).

The chart `LogChart R P` of `Singularity.Statements.Control` records a toric monoid `Q`, the monomials `e^a` for `a ∈ Q`, and regular parameters of `R / I_Q`. The first facts below are the remarks after Definition 9.1.1: `Q` has no units, `e^a` divides `e^b` when `b - a ∈ Q`, condition 3 of the definition holds for one interior element exactly when it holds for all of them, and the boundary ideal `P` lies in the radical of every `e^a R`, so `V(e^a) ⊆ V(P)`.

Kato's theorem (Proposition 9.1.2, [Kat94], [Niz06, Section 4]) is not proved here. It is the statement `KatoOpenness`, a named hypothesis, and `isOpen_logRegularLocus` takes it as one.

## Main definitions

* `IsLogRegularAt π x`: the local ring of `W` at `x` is log regular for the ideal sheaf `π`.
* `logRegularLocus π`: the set of these points.
* `KatoOpenness p`: Kato's theorem, the log regular locus of a normal integral scheme of finite type over an F-finite field is open.

## Main results

* `LogChart.mono_nsmul`: `e^(n a) = (e^a)^n`.
* `LogChart.eq_zero_of_neg_mem`: `Q ∩ (-Q) = 0`.
* `LogChart.mono_dvd`: `e^a ∣ e^b` when `b - a ∈ Q`.
* `LogChart.radical_eq_of_isInteriorElement`: condition 3 holds for every interior element.
* `LogChart.le_radical_span_mono`: `P ⊆ √(e^a R)` for every `a ∈ Q`.
* `isOpen_logRegularLocus`: the log regular locus is open, given Kato's theorem.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LogChart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P)

/-- `e^(n a) = (e^a)^n`. -/
theorem mono_nsmul (n : ℕ) (a : C.monoid) : C.mono (n • a) = C.mono a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, C.mono_zero]
  | succ n ih => rw [succ_nsmul, C.mono_add, ih, pow_succ]

/-- The monoid of a chart has no units: if `a` and `-a` lie in `Q`, then `a = 0`, because `e^a e^(-a) = 1` would make `e^a` a unit. -/
theorem eq_zero_of_neg_mem {a : Fin C.rank → ℤ} (ha : a ∈ C.monoid) (hna : -a ∈ C.monoid) :
    a = 0 := by
  by_contra h
  have hsum : (⟨a, ha⟩ + ⟨-a, hna⟩ : C.monoid) = 0 := Subtype.ext (by simp)
  have hu : IsUnit (C.mono ⟨a, ha⟩) :=
    IsUnit.of_mul_eq_one (C.mono ⟨-a, hna⟩) (by rw [← C.mono_add, hsum, C.mono_zero])
  exact C.not_isUnit ⟨a, ha⟩ (fun h' => h (congrArg Subtype.val h')) hu

/-- `e^a` divides `e^b` in `R` when `b - a ∈ Q`. -/
theorem mono_dvd {a b : C.monoid} (h : (b : Fin C.rank → ℤ) - a ∈ C.monoid) :
    C.mono a ∣ C.mono b :=
  ⟨C.mono ⟨_, h⟩, by rw [← C.mono_add]; exact congrArg C.mono (Subtype.ext (by simp))⟩

/-- For an interior element `a₀` and any `b ∈ Q`, a power of `e^(a₀)` lies in `e^b R`. -/
theorem exists_pow_mem_span {a₀ : Fin C.rank → ℤ} (h₀ : IsInteriorElement C.monoid a₀)
    (b : C.monoid) : ∃ n : ℕ, C.mono ⟨a₀, h₀.1⟩ ^ n ∈ Ideal.span {C.mono b} := by
  obtain ⟨n, hn⟩ := h₀.2 b b.2
  refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
  rw [← C.mono_nsmul]
  exact C.mono_dvd (by simpa using hn)

/-- For an interior element `a₀` and any `b ∈ Q`, `√(e^(a₀) R) ⊆ √(e^b R)`. -/
theorem radical_span_le {a₀ : Fin C.rank → ℤ} (h₀ : IsInteriorElement C.monoid a₀)
    (b : C.monoid) :
    (Ideal.span {C.mono ⟨a₀, h₀.1⟩}).radical ≤ (Ideal.span {C.mono b}).radical := by
  rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
  exact C.exists_pow_mem_span h₀ b

/-- Condition 3 of Definition 9.1.1 holds for every interior element: `√P = √(e^(a₁) R)` for every interior `a₁` of `Q`. -/
theorem radical_eq_of_isInteriorElement {a₁ : Fin C.rank → ℤ}
    (h₁ : IsInteriorElement C.monoid a₁) :
    P.radical = (Ideal.span {C.mono ⟨a₁, h₁.1⟩}).radical := by
  obtain ⟨a₀, h₀, he⟩ := C.radical_eq
  rw [he]
  exact le_antisymm (C.radical_span_le h₀ _) (C.radical_span_le h₁ _)

/-- The boundary ideal lies in the radical of every `e^a R`, `a ∈ Q`: in `Spec R`, `V(e^a) ⊆ V(P)`. -/
theorem le_radical_span_mono (b : C.monoid) : P ≤ (Ideal.span {C.mono b}).radical := by
  obtain ⟨a₀, h₀, he⟩ := C.radical_eq
  calc P ≤ P.radical := Ideal.le_radical
    _ = _ := he
    _ ≤ _ := C.radical_span_le h₀ b

end LogChart

variable {W : Scheme.{u}}

/-- The local ring of `W` at `x` is log regular for the ideal sheaf `π` (Definition 9.1.1): it has a log chart for the stalk of `π`. -/
def IsLogRegularAt (π : W.IdealSheafData) (x : W) : Prop :=
  IsLogRegular (W.presheaf.stalk x) (stalkIdeal π x)

/-- The log regular locus of `W` for `π`: the points at which `W` is log regular for `π`. -/
def logRegularLocus (π : W.IdealSheafData) : Set W :=
  {x | IsLogRegularAt π x}

/-- Kato's theorem, Proposition 9.1.2(a) ([Kat94]; [Niz06, Section 4]), as a named hypothesis: for a scheme `W` of finite type over an F-finite field of characteristic `p` whose local rings are integrally closed domains, and an ideal sheaf `π ≠ 0`, the log regular locus of `W` for `π` is open. It is not proved here. -/
def KatoOpenness (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
  ∀ (W : Scheme.{u}) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : W, IsDomain (W.presheaf.stalk x)) → (∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) →
    ∀ π : W.IdealSheafData, π ≠ ⊥ → IsOpen (logRegularLocus π)

/-- Proposition 9.1.2(a), first sentence: the log regular locus is open, given Kato's theorem. -/
theorem isOpen_logRegularLocus {p : ℕ} [Fact p.Prime] (hK : KatoOpenness.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) : IsOpen (logRegularLocus π) :=
  hK k hk W f hd hn π hπ

end Singularity
