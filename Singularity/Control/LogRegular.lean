/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Control
import Singularity.Statements.FFinite

/-!
# Log regular points

This file develops Definition 9.1.1 of Volume 10 of the handbook, log regular local rings in chart form, and proves that the log regular locus is open (Proposition 9.1.2(a)) from Appendix A.3.2.

The chart `LogChart R P` of `Singularity.Statements.Control` records a toric monoid `Q`, the monomials `e^a` for `a ∈ Q`, and regular parameters of `R / I_Q`. The first facts below are the remarks after Definition 9.1.1: `Q` has no units, `e^a` divides `e^b` when `b - a ∈ Q`, condition 3 of the definition holds for one interior element exactly when it holds for all of them, and the boundary ideal `P` lies in the radical of every `e^a R`, so `V(e^a) ⊆ V(P)`.

Appendix A.3.2 (charts spread out, [Kat94, (7.1), (11.6)]), together with the openness of A.3.1(b), is the statement `KatoChartNear`, proved in characteristic `p` as `Singularity.katoChartNear` (`Control/LogChartNear.lean`): a chart at `x` extends to sections on a neighbourhood `V₀`, and on a smaller neighbourhood `V` every point is log regular and every boundary section is a unit times a monomial of the chart. The openness of the log regular locus, `isOpen_logRegularLocus`, follows.

## Main definitions

* `IsLogRegularAt π x`: the local ring of `W` at `x` is log regular for the ideal sheaf `π`.
* `logRegularLocus π`: the set of these points.
* `KatoChartNear p`: Appendix A.3.2 with the openness of A.3.1(b): near a log regular point, the monomials of a chart are regular functions, every point is log regular, and every boundary section is a unit times a monomial.

## Main results

* `LogChart.mono_nsmul`: `e^(n a) = (e^a)^n`.
* `LogChart.eq_zero_of_mem_of_neg_mem`: `Q ∩ (-Q) = 0`.
* `LogChart.mono_dvd`: `e^a ∣ e^b` when `b - a ∈ Q`.
* `LogChart.radical_eq_of_isInteriorElement`: condition 3 holds for every interior element.
* `LogChart.le_radical_span_mono`: `P ⊆ √(e^a R)` for every `a ∈ Q`.
* `LogChart.mono_mem_maximalIdeal`, `LogChart.param_mem_maximalIdeal`: the `e^a`, `a ≠ 0`, and the `y_l` lie in the maximal ideal.
* `isOpen_logRegularLocus`: the log regular locus is open, given `KatoChartNear`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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
theorem eq_zero_of_mem_of_neg_mem {a : Fin C.rank → ℤ} (ha : a ∈ C.monoid) (hna : -a ∈ C.monoid) :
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

/-- The monomials `e^a`, `a ≠ 0`, lie in the maximal ideal. -/
theorem mono_mem_maximalIdeal {a : C.monoid} (ha : a ≠ 0) : C.mono a ∈ maximalIdeal R := by
  rw [C.maximalIdeal_eq]
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩)

/-- The parameters `y_l` lie in the maximal ideal. -/
theorem param_mem_maximalIdeal (l : Fin C.dim) : C.param l ∈ maximalIdeal R := by
  rw [C.maximalIdeal_eq]
  exact Ideal.mem_sup_right (Ideal.subset_span ⟨l, rfl⟩)

end LogChart

variable {W : Scheme.{u}}

/-- The local ring of `W` at `x` is log regular for the ideal sheaf `π` (Definition 9.1.1): it has a log chart for the stalk of `π`. -/
def IsLogRegularAt (π : W.IdealSheafData) (x : W) : Prop :=
  IsLogRegular (W.presheaf.stalk x) (stalkIdeal π x)

/-- The log regular locus of `W` for `π`: the points at which `W` is log regular for `π`. -/
def logRegularLocus (π : W.IdealSheafData) : Set W :=
  {x | IsLogRegularAt π x}

/-- Charts spread out, Appendix A.3.2 of Volume 10 of the handbook ([Kat94, (7.1), (11.6)]; [Niz06, Proposition 2.6]), with the openness of A.3.1(b), as a named hypothesis. Let `W` be a scheme of finite type over an F-finite field of characteristic `p` whose local rings are integrally closed domains, `π ≠ 0` an ideal sheaf on `W`, and `C = (Q, e)` a log chart of the local ring of `W` at `x` for `π`. Then there is an open neighbourhood `V₀` of `x` on which every `e^a`, `a ∈ Q`, is a regular function, with `e^0 = 1` and `e^(a + b) = e^a e^b`. A.3.2 takes the log structure `N` on `V₀` associated with `a ↦ e^a`, and says: if `(V₀, N)` is log regular at `z ∈ V₀`, then the local ring at `z` is log regular for `π` and every boundary section of it has the form `u e^a` with `u` a unit and `a ∈ Q`. The set of such `z` contains `x`, and by the openness of the log regular locus of `N` (A.3.1(b)) it contains an open neighbourhood `V` of `x`. This is the statement here: every `z ∈ V` is log regular for `π`, and every nonzero `g` in the local ring at `z` with `π_z ⊆ √(g)` is `u e^a`. The book cites it (Appendix A.3.2, [Kat94, (7.1), (11.6)], [Niz06, Proposition 2.6]) and does not prove it. It is proved as `Singularity.katoChartNear` in `Control/LogChartNear.lean`. -/
def KatoChartNear (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
  ∀ (W : Scheme.{u}) (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ x : W, IsDomain (W.presheaf.stalk x)) → (∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) →
    ∀ π : W.IdealSheafData, π ≠ ⊥ →
    ∀ (x : W) (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)),
      ∃ (V₀ : W.Opens) (hx : x ∈ V₀) (e : C.monoid → Γ(W, V₀)),
        (∀ a, (W.presheaf.germ V₀ x hx).hom (e a) = C.mono a) ∧ e 0 = 1 ∧
        (∀ a b, e (a + b) = e a * e b) ∧
        ∃ V : W.Opens, x ∈ V ∧ ∃ hV : V ≤ V₀, ∀ (z : W) (hz : z ∈ V), IsLogRegularAt π z ∧
          ∀ g : W.presheaf.stalk z, g ≠ 0 → stalkIdeal π z ≤ (Ideal.span {g}).radical →
            ∃ (u : (W.presheaf.stalk z)ˣ) (a : C.monoid),
              g = u * (W.presheaf.germ V₀ z (hV hz)).hom (e a)

/-- Proposition 9.1.2(a), first sentence: the log regular locus is open, given A.3.2 with the openness of A.3.1(b) (`KatoChartNear`). Every point `x` of the locus has a chart, and `KatoChartNear` gives an open neighbourhood of `x` inside the locus. -/
theorem isOpen_logRegularLocus {p : ℕ} [Fact p.Prime] (hK : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (f : W ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] (hd : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (hn : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {π : W.IdealSheafData}
    (hπ : π ≠ ⊥) : IsOpen (logRegularLocus π) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨C⟩ : Nonempty (LogChart (W.presheaf.stalk x) (stalkIdeal π x)) := hx
  obtain ⟨V₀, hx₀, e, he, he₀, hadd, V, hxV, hVV₀, hV⟩ := hK k hk W f hd hn π hπ x C
  exact ⟨V, fun z hz => (hV z hz).1, V.isOpen, hxV⟩

end Singularity
