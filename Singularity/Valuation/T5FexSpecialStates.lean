/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FexLevels
import Singularity.Valuation.T5DescentStates
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Fine special states of `F_ex` and the conditions (H1a), (H1b) and (H1c), for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It states the fine special states of the field `F_ex` of Setting 9.71.6, for `m = 2`, and the three conditions on them of Sections 9.87 and 9.90 of the handbook. It states Corollary 9.87.23 (the conditional form of M(`F_ex`)) as a named statement, and it proves that M(`F_ex`) gives SD(`Gₙ/F_ex`) for every level `n` (the last sentence of Corollary 9.87.23).

## Main definitions

* `FexSetting.valV`: the valuation of `Vₙ = K₀(rₙ)`, the restriction of the order of `HahnSeries ℝ k`.
* `FexSetting.chartOmega`: the chart variable `ω = (t₁ - bₙ)/π`.
* `FexSetting.H1a`: (H1a), the condition `ν(π) ≥ χₙ₋₁ = max_{w ≠ 0} ν(P(w))` of Definition 9.87.13, with `P(w) = Bₙ,ₙ(w)` for `w ∈ Wₙ`.
* `FexSetting.IsFineLevel`: the level `n ≥ 2` and the element `π ∈ K₀` with (H1a) and `ν(π) < ν(t₁ - bₙ)`.
* `FexSetting.fineCoeff`: the numbers `Eᵢ` of Lemma 9.87.12, the elementary symmetric functions of the elements `-π/P(w)`, `w ∈ Wₙ \ {0}`.
* `IsLocalizedPolynomial`: a ring `R'` is the localization of a polynomial ring `A[y]` at the ideal `(𝔪_A, y)`, for a local ring `A`. The elements of `R'` are the fractions `p(y)/q(y)` with `q(0)` a unit of `A`.
* `FexSetting.IsSpecialState`: the special state `(T, D_V)` of level `n` over the state `(R_V, D_V)` of `Vₙ`, with `T = R_V[ω]_{(𝔪, ω)}` (Theorem 9.85.14, Step 4).
* `FexSetting.IsFineSpecialState`: Definition 9.87.13. A special state is fine if `π ∈ K₀`, (H1a) holds, and `R_V` contains the numbers `Eᵢ`.
* `FexSetting.H1b`: (H1b), the residue map `ρ : T → T/ωT = R_V` maps `T ∩ F` onto `R_V`.
* `IsOnlyHeightOnePrimeOver` and `FexSetting.H1c`: (H1c), for each `d ∈ D_V` the ideal `dT` is the only prime of height one of `T` over `dT ∩ (T ∩ F)`.
* `FexSetting.ConditionalPropertyM`: **Corollary 9.87.23** as a named statement. If each problem of `F_ex` is solved by a fine special state with (H1b) and (H1c), then M(`F_ex`) holds.

## Main results

* `FexSetting.stateDescent_levelExt`: M(`F_ex`) gives SD(`Gₙ/F_ex`) for every `n`, as in the last sentence of the proof of Corollary 9.87.23 (Proposition 9.86.6, part 2).

## The choices

The rings of `Vₙ`, `K₀` and `Gₙ` are compared inside `HahnSeries ℝ k`. The special ring `T = R_V[ω]_{(𝔪, ω)}` is given by its elements: `z ∈ T` if and only if `z q(ω) = p(ω)` for polynomials `p` and `q` over `R_V` with `q(0)` a unit of `R_V`. The parameters of `T` and of `R_V` are compared by their images in `HahnSeries ℝ k`. The residue map `ρ` is not defined as a map. (H1b) says that each `a ∈ R_V` is `z - ωy` with `z ∈ T ∩ F` and `y ∈ T`, which is `ρ(z) = a`. The handbook defines a special state for a given problem, with the numbers `λ` and `γ₀` of Steps 1 and 2 of the proof of Theorem 9.85.14. Here the problem enters only through `T5DescentStates.SolvesIn`.

## References

* The handbook, Volume 9, Section 9.85 (Theorem 9.85.14), Section 9.86 (Proposition 9.86.6), Section 9.87 (Lemma 9.87.12, Definition 9.87.13 and Corollary 9.87.23) and Section 9.90 (the fine pairs).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5RegimeANonempty T5CoefficientCriterion
  T5DescentStates

universe u

section Generic

variable {k : Type u} [Field k]

/-- **A localized polynomial ring.** The `k`-subalgebra `R'` of the field `L` is the localization of `A[y]` at the ideal `(𝔪_A, y)`, for a local ring `A`, inside `HahnSeries ℝ k`: `z ∈ R'` if and only if `z q(y) = p(y)` for polynomials `p` and `q` over `A` with `q(0)` a unit of `A`. Here `ι` embeds `L` and `φ` embeds `A`. -/
def IsLocalizedPolynomial {L A : Type*} [Field L] [Algebra k L] [CommRing A] (R' : Subalgebra k L)
    (ι : L →+* HahnSeries ℝ k) (φ : A →+* HahnSeries ℝ k) (y : HahnSeries ℝ k) : Prop :=
  ∀ z : L, z ∈ R' ↔
    ∃ f g : A[X], IsUnit (g.coeff 0) ∧ ι z * g.eval₂ φ y = f.eval₂ φ y

/-- **The only prime of height one over a trace.** The ideal `dA` is the only prime `𝔮` of height one of `A` with `𝔮 ∩ S₀ = dA ∩ S₀`. -/
def IsOnlyHeightOnePrimeOver {A : Type*} [CommRing A] (S₀ : Set A) (d : A) : Prop :=
  ∀ q : Ideal A, q.IsPrime → q.height = 1 → (∀ x ∈ S₀, x ∈ q ↔ x ∈ Ideal.span {d}) →
    q = Ideal.span {d}

end Generic

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k) [CharP k p]

/-- The valuation of `Vₙ = K₀(rₙ)`: the restriction of the order of `HahnSeries ℝ k`. -/
noncomputable def valV (n : ℕ) : ValuationSubring (S.levelField n) :=
  vsAlong k (algebraMap (S.levelField n) (HahnSeries ℝ k))

/-- The embedding of `Gₙ ⊆ Ω` into `HahnSeries ℝ k`. -/
noncomputable def extHom (n : ℕ) : S.levelExt n →+* HahnSeries ℝ k :=
  (algebraMap S.Om (HahnSeries ℝ k)).comp (algebraMap (S.levelExt n) S.Om)

/-- The embedding of a `k`-subalgebra `R` of `Vₙ` into `HahnSeries ℝ k`. -/
noncomputable def levelHom {n : ℕ} (R : Subalgebra k (S.levelField n)) : R →+* HahnSeries ℝ k :=
  (algebraMap (S.levelField n) (HahnSeries ℝ k)).comp R.val.toRingHom

/-- The chart variable `ω = (t₁ - bₙ)/π` of a special state. -/
noncomputable def chartOmega (n : ℕ) (π : HahnSeries ℝ k) : HahnSeries ℝ k :=
  (S.t₁ - S.levelPoint n) / π

/-- **(H1a)**, the condition `ν(π) ≥ χₙ₋₁ = max_{w ≠ 0} ν(P(w))` of Definition 9.87.13, with `P(w) = Bₙ,ₙ(w)` for `w ∈ Wₙ`. By Theorem 9.87.8 a special state is isolated only if it holds. -/
def H1a (n : ℕ) (π : HahnSeries ℝ k) : Prop :=
  ∀ w ∈ S.levelRoots n, w ≠ 0 → (S.toFexData.Bop n n w).orderTop ≤ π.orderTop

/-- **A fine level.** The level `n ≥ 2` and the element `π ∈ K₀`, `π ≠ 0`, satisfy (H1a) and `ν(π) < ν(t₁ - bₙ)`. These are the conditions on `π` of Definition 9.87.13 and of a fine pair of Section 9.90. -/
def IsFineLevel (n : ℕ) (π : HahnSeries ℝ k) : Prop :=
  2 ≤ n ∧ π ∈ K0 k ∧ π ≠ 0 ∧ S.H1a n π ∧ π.orderTop < (S.t₁ - S.levelPoint n).orderTop

open Classical in
/-- **The numbers `Eᵢ` of Lemma 9.87.12.** `∏_{w ≠ 0} (1 - πY/P(w)) = ∑ᵢ Eᵢ Yⁱ`, so `Eᵢ` is the elementary symmetric function of degree `i` of the elements `-π/P(w)`, `w ∈ Wₙ \ {0}`. -/
noncomputable def fineCoeff (n : ℕ) (π : HahnSeries ℝ k) (i : ℕ) : HahnSeries ℝ k :=
  (((S.levelRoots n).filter (· ≠ 0)).val.map fun w => -π / S.toFexData.Bop n n w).esymm i

/-- The ring `R` of `Vₙ` contains the numbers `Eᵢ`. -/
def ContainsFineCoeffs (n : ℕ) (π : HahnSeries ℝ k) (R : Subalgebra k (S.levelField n)) : Prop :=
  ∀ i, ∃ y : R, ((y : S.levelField n) : HahnSeries ℝ k) = S.fineCoeff n π i

/-- **A special state** (Theorem 9.85.14, Step 4, with `V = Vₙ` and `b = bₙ`). `(R_V, D_V)` is a state of `Vₙ`, the ring `T` of `Gₙ` is `R_V[ω]_{(𝔪, ω)}` with `ω = (t₁ - bₙ)/π`, and the parameters `D_T` of `T` are the parameters `D_V` of `R_V`. -/
def IsSpecialState (n : ℕ) (π : HahnSeries ℝ k) (RV : Subalgebra k (S.levelField n))
    (DV : Finset RV) (T : Subalgebra k (S.levelExt n)) (DT : Finset T) : Prop :=
  IsState (S.valV n) RV DV ∧ IsLocalizedPolynomial T (S.extHom n) (S.levelHom RV) (S.chartOmega n π) ∧
    (fun d : T => S.extHom n d) '' (DT : Set T) = (fun d : RV => S.levelHom RV d) '' (DV : Set RV)

/-- **A fine special state** (Definition 9.87.13). A special state of level `n ≥ 2` with `π ∈ K₀`, (H1a), `ν(π) < ν(t₁ - bₙ)`, and the numbers `Eᵢ` in `R_V`. -/
def IsFineSpecialState (n : ℕ) (π : HahnSeries ℝ k) (RV : Subalgebra k (S.levelField n))
    (DV : Finset RV) (T : Subalgebra k (S.levelExt n)) (DT : Finset T) : Prop :=
  S.IsFineLevel n π ∧ S.ContainsFineCoeffs n π RV ∧ S.IsSpecialState n π RV DV T DT

/-- **(H1b)**, the residue condition `ρ(T ∩ F) = R_V` of Corollary 9.87.23. The residue map `ρ : T → T/ωT = R_V` sends `z` to `a` when `z - a ∈ ωT`. So (H1b) says: each `a ∈ R_V` is `z - ωy` with `z ∈ T ∩ F` and `y ∈ T`. -/
def H1b (n : ℕ) (π : HahnSeries ℝ k) (RV : Subalgebra k (S.levelField n))
    (T : Subalgebra k (S.levelExt n)) : Prop :=
  ∀ a ∈ RV, ∃ z ∈ T, S.extHom n z ∈ S.F ∧ ∃ y ∈ T,
    S.extHom n z - algebraMap (S.levelField n) (HahnSeries ℝ k) a = S.chartOmega n π * S.extHom n y

/-- **(H1c)**, the condition on the parameters of Corollary 9.87.23. For each `d ∈ D_V`, the ideal `dT` is the only prime of height one of `T` over `dT ∩ (T ∩ F)`. -/
def H1c (n : ℕ) (T : Subalgebra k (S.levelExt n)) (DT : Finset T) : Prop :=
  ∀ d ∈ DT, IsOnlyHeightOnePrimeOver {x : T | S.extHom n (x : S.levelExt n) ∈ S.F} d

/-- **Corollary 9.87.23 (conditional M(`F_ex`)).** Suppose that every problem `(A₀, D₀, Σ)` of `F_ex` is solved by a fine special state `(T, D_V)` of some level `n ≥ 2` with (H1b) and (H1c). Then M(`F_ex`) holds. The handbook proves it from Theorem 9.87.18, Proposition 9.87.21, Proposition 9.86.8, part 3, and (T6). This is a named statement, not an axiom. -/
def ConditionalPropertyM : Prop :=
  (∀ (A₀ : Subalgebra k S.F) (D₀ : Finset A₀), IsState S.V A₀ D₀ → ∀ P : Finset S.F,
    (∀ s ∈ P, s ≠ 0) → ∃ (n : ℕ) (π : HahnSeries ℝ k) (RV : Subalgebra k (S.levelField n))
      (DV : Finset RV) (T : Subalgebra k (S.levelExt n)) (DT : Finset T),
      S.IsFineSpecialState n π RV DV T DT ∧ SolvesIn S.W (S.levelExt n) D₀ P T DT ∧
        S.H1b n π RV T ∧ S.H1c n T DT) →
    HasPropertyM k S.V

/-- **SD(`Gₙ/F_ex`) from M(`F_ex`)** (Proposition 9.86.6, part 2, as used in Corollary 9.87.23). If M(`F_ex`) holds, then each problem of `F_ex` is solved by a state of `F_ex`, so SD(`Gₙ/F_ex`) holds for every `n`. -/
theorem stateDescent_levelExt (hM : HasPropertyM k S.V) (n : ℕ) :
    StateDescent k S.W (S.levelExt n) := by
  intro A₀ D₀ hA₀ P hP _
  rw [S.comap_W] at hA₀ ⊢
  exact (hasPropertyM_iff.1 hM).2 A₀ D₀ hA₀ P hP

end FexSetting

end T5ExchangeFailureHahn

end Singularity
