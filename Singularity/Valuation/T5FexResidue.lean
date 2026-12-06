/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FexSpecialStates
import Singularity.Algebra.MonomialParameter
import Singularity.Algebra.Regular
import Mathlib.RingTheory.Ideal.Height

/-!
# Theorem 9.90.7 and Proposition 9.87.21 at `F_ex`, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It treats the two conditions (H1b) and (H1c) of Corollary 9.87.23 for the fine special states of the field `F_ex`, for `m = 2`. It states Theorem 9.90.7 ((QF) gives (H1b)) as a named statement, and it proves the part of Proposition 9.87.21 that gives (H1c): a parameter of `T` that is a unit times an element of `T ∩ F` satisfies (H1c).

## Main definitions

* `IsIntegralOverSubring`: an element of `HahnSeries ℝ k` is a root of a monic polynomial over a subring `C`.
* `FexSetting.IsQuasiFiniteOver`: the ring `R_V` of `Vₙ` is the localization `(C')_𝔫` of the integral closure `C'` of `C` in `Vₙ` at a prime `𝔫`. In the form of the file: `C' ⊆ R_V`, and each element of `R_V` is `a/s` with `a, s ∈ C'` and `s` a unit of `R_V`.
* `FexSetting.QuasiFiniteResidue`: **Theorem 9.90.7** as a named statement. For a fine pair `(R_V, π)` with `R_V = (C')_𝔫` and a subring `C ⊆ U` that contains the numbers `Eᵢ`, (H1b) holds.

## Main results

* `isOnlyHeightOnePrimeOver_of_eq_mul`: **Proposition 9.87.21, the direction that gives (H1c).** Let `A` be a domain, let `dA` be a prime, `d ≠ 0`, and let `d = uf` with `u` a unit and `f ∈ S₀`. Then `dA` is the only prime of height one of `A` over `dA ∩ S₀`.
* `isPrime_span_of_mem_params` and `ne_zero_of_mem_params`: a parameter `d` of a state generates a prime, and `d ≠ 0`.
* `FexSetting.h1c_of_forall_mem_F`: (H1c) holds for a state `(T, D_T)` of `Gₙ` whose parameters lie in `F`.

## References

* The handbook, Volume 9, Section 9.87 (Proposition 9.87.21) and Section 9.90 (Definition 9.90.8 and Theorem 9.90.7).
-/

open IntermediateField Polynomial HahnSeries IsLocalRing

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5RegimeANonempty T5CoefficientCriterion
  T5DescentStates

universe u

/-! ### Proposition 9.87.21 and (H1c) -/

section Parameters

theorem enat_eq_zero_of_add_one_le_one {a : ℕ∞} (h : a + 1 ≤ 1) : a = 0 := by
  induction a using ENat.recTopCoe with
  | top => simp at h
  | coe a =>
    have h1 : a + 1 ≤ 1 := by exact_mod_cast h
    have h2 : a = 0 := by omega
    simp [h2]

/-- **Proposition 9.87.21, the direction that gives (H1c).** Let `A` be a domain, let `dA` be a prime with `d ≠ 0`, and let `d = uf` with `u` a unit of `A` and `f ∈ S₀`. Then `dA` is the only prime of height one of `A` over `dA ∩ S₀`. Indeed such a prime `𝔮` contains `f`, so it contains `dA`. If `dA ⊊ 𝔮`, then `dA` has height `0`, so `dA = 0`. -/
theorem isOnlyHeightOnePrimeOver_of_eq_mul {A : Type*} [CommRing A] [IsDomain A] {S₀ : Set A}
    {d u f : A} (hprime : (Ideal.span {d}).IsPrime) (hd : d ≠ 0) (hu : IsUnit u) (hf : f ∈ S₀)
    (hduf : d = u * f) : IsOnlyHeightOnePrimeOver S₀ d := by
  intro q hq hh hS
  have hfd : f ∈ Ideal.span {d} := by
    rw [Ideal.mem_span_singleton]
    obtain ⟨v, rfl⟩ := hu
    exact ⟨(↑v⁻¹ : A), by rw [hduf, mul_comm (v : A) f, mul_assoc, Units.mul_inv, mul_one]⟩
  have hfq : f ∈ q := (hS f hf).2 hfd
  have hdq : d ∈ q := hduf ▸ q.mul_mem_left u hfq
  have hle : Ideal.span {d} ≤ q := (Ideal.span_singleton_le_iff_mem q).2 hdq
  by_contra hne
  have hlt : Ideal.span {d} < q := lt_of_le_of_ne hle (Ne.symm hne)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hh] at h1
  have h0 := enat_eq_zero_of_add_one_le_one h1
  rw [Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot] at h0
  exact hd h0

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- A member of a regular system of parameters is not in `𝔪²` (Nakayama's lemma). -/
theorem notMem_sq_of_isRegularSystemOfParameters {s : Finset R}
    (hs : IsRegularSystemOfParameters s) {x : R} (hx : x ∈ s) : x ∉ maximalIdeal R ^ 2 := by
  have h1 : (maximalIdeal R).spanFinrank ≤ s.card := by
    rw [← hs.1]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet).trans_eq
      (Set.ncard_coe_finset s)
  have h2 : ((s.card : ℕ) : WithBot ℕ∞) ≤ ((maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    hs.2 ▸ ringKrullDim_le_spanFinrank_maximalIdeal R
  have h3 : s.card ≤ (maximalIdeal R).spanFinrank := by exact_mod_cast h2
  set t : Fin s.card → R := fun i => (s.equivFin.symm i : R) with ht
  have hrange : Set.range t = (s : Set R) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hy
      exact ⟨s.equivFin ⟨y, hy⟩, by simp [ht]⟩
  have hx' : x = t (s.equivFin ⟨x, hx⟩) := by simp [ht]
  rw [hx']
  exact Singularity.Algebra.notMem_maximalIdeal_sq_of_span_eq t (by rw [hrange]; exact hs.1)
    (le_antisymm h1 h3) _

/-- A member `d` of the first part of a regular system of parameters `D ∪ s` lies in `𝔪 \ 𝔪²`. The instance of `DecidableEq` is implicit, so that it is the one of the union. -/
theorem mem_maximalIdeal_of_mem_union {inst : DecidableEq R} {D s : Finset R}
    (hs : IsRegularSystemOfParameters (D ∪ s)) {d : R} (hd : d ∈ D) :
    d ∈ maximalIdeal R ∧ d ∉ maximalIdeal R ^ 2 := by
  have hds : d ∈ D ∪ s := Finset.mem_union_left s hd
  exact ⟨hs.1 ▸ Ideal.subset_span (Finset.mem_coe.2 hds),
    notMem_sq_of_isRegularSystemOfParameters hs hds⟩

end Parameters

section States

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A parameter `d` of a state `(A, D)` generates a prime ideal of `A`: `d ∈ 𝔪 \ 𝔪²` in a regular local ring. -/
theorem isPrime_span_of_mem_params {V : ValuationSubring K} {A : Subalgebra k K} {D : Finset A}
    (h : IsState V A D) {d : A} (hd : d ∈ D) : (Ideal.span {d}).IsPrime := by
  obtain ⟨hreg, -, -, -, -, s, -, hs⟩ := h
  obtain ⟨hm, h2⟩ := mem_maximalIdeal_of_mem_union hs hd
  have := (Singularity.Algebra.quotient_span_singleton hm h2).1
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing (A ⧸ Ideal.span {d})
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

/-- A parameter `d` of a state is not `0`, since `0 ∈ 𝔪²`. -/
theorem ne_zero_of_mem_params {V : ValuationSubring K} {A : Subalgebra k K} {D : Finset A}
    (h : IsState V A D) {d : A} (hd : d ∈ D) : d ≠ 0 := by
  obtain ⟨hreg, -, -, -, -, s, -, hs⟩ := h
  have h2 := (mem_maximalIdeal_of_mem_union hs hd).2
  rintro rfl
  exact h2 (zero_mem _)

/-- **(H1c) for parameters in `T^× ⋅ S₀`.** Let `(A, D)` be a state, and let `d ∈ D` be `uf` with `u` a unit of `A` and `f ∈ S₀`. Then `dA` is the only prime of height one of `A` over `dA ∩ S₀` (Proposition 9.87.21). -/
theorem isOnlyHeightOnePrimeOver_of_mem_params {V : ValuationSubring K} {A : Subalgebra k K}
    {D : Finset A} (h : IsState V A D) {S₀ : Set A} {d u f : A} (hd : d ∈ D) (hu : IsUnit u)
    (hf : f ∈ S₀) (hduf : d = u * f) : IsOnlyHeightOnePrimeOver S₀ d := by
  obtain ⟨hreg, -⟩ := id h
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing A
  exact isOnlyHeightOnePrimeOver_of_eq_mul (isPrime_span_of_mem_params h hd)
    (ne_zero_of_mem_params h hd) hu hf hduf

end States

/-! ### Theorem 9.90.7 -/

section Integral

variable {k : Type u} [Field k]

/-- The element `y` is integral over the subring `C` of `HahnSeries ℝ k`: it is a root of a monic polynomial over `C`. -/
def IsIntegralOverSubring (C : Subring (HahnSeries ℝ k)) (y : HahnSeries ℝ k) : Prop :=
  ∃ f : C[X], f.Monic ∧ f.eval₂ C.subtype y = 0

end Integral

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k) [CharP k p]

/-- **The quasi-finite form `R_V = (C')_𝔫`** (Theorem 9.90.7 and Definition 9.90.8). Let `C'` be the integral closure of `C` in `Vₙ`. Then `C' ⊆ R_V`, and each element of `R_V` is `a/s` with `a, s ∈ C'` and `s` a unit of `R_V`. This says that `R_V` is the localization of `C'` at the prime `𝔫 = 𝔪_{R_V} ∩ C'`. -/
def IsQuasiFiniteOver (n : ℕ) (C : Subring (HahnSeries ℝ k)) (RV : Subalgebra k (S.levelField n)) :
    Prop :=
  (∀ y : S.levelField n, IsIntegralOverSubring C (y : HahnSeries ℝ k) → y ∈ RV) ∧
    ∀ x ∈ RV, ∃ a s : S.levelField n, IsIntegralOverSubring C (a : HahnSeries ℝ k) ∧
      IsIntegralOverSubring C (s : HahnSeries ℝ k) ∧ s ∈ RV ∧ s⁻¹ ∈ RV ∧ x * s = a

/-- **Theorem 9.90.7 (quasi-finite states satisfy (H1b)).** Let `(R_V, π)` be a fine pair of level `n`, and let `(T, D_V)` be the special state over it. Suppose that `R_V = (C')_𝔫` for a subring `C ⊆ U` that contains all numbers `Eᵢ`, where `C'` is the integral closure of `C` in `Vₙ`. Then `ρ(T ∩ F) = R_V`, that is, (H1b) holds. The handbook states it for `π ∈ U^×`. Here `π ∈ K₀`. This is a named statement, not an axiom. -/
def QuasiFiniteResidue : Prop :=
  ∀ (n : ℕ) (π : HahnSeries ℝ k) (RV : Subalgebra k (S.levelField n)) (DV : Finset RV)
    (T : Subalgebra k (S.levelExt n)) (DT : Finset T), S.IsFineLevel n π →
    S.ContainsFineCoeffs n π RV → S.IsSpecialState n π RV DV T DT →
    ∀ C : Subring (HahnSeries ℝ k), (∀ x ∈ C, x ∈ S.U) → (∀ i, S.fineCoeff n π i ∈ C) →
      S.IsQuasiFiniteOver n C RV → S.H1b n π RV T

/-- **(H1c) for parameters in `F`** (Proposition 9.87.21). Let `(T, D_T)` be a state of `Gₙ` whose parameters lie in `F`. Then (H1c) holds. -/
theorem h1c_of_forall_mem_F {n : ℕ} {T : Subalgebra k (S.levelExt n)} {DT : Finset T}
    (hT : IsState (S.W.comap (algebraMap (S.levelExt n) S.Om)) T DT)
    (hF : ∀ d ∈ DT, S.extHom n (d : S.levelExt n) ∈ S.F) : S.H1c n T DT := fun d hd =>
  isOnlyHeightOnePrimeOver_of_mem_params hT hd isUnit_one (hF d hd) (one_mul d).symm

end FexSetting

end T5ExchangeFailureHahn

end Singularity
