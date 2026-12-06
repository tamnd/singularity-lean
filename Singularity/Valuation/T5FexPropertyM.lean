/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5FexResidue

/-!
# M(`F_ex`) for `m = 2` from chart states, for Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678). It assembles the proof of Theorem 9.92.5 of the handbook (Theorem 3.4 of the q65 research notes): for `m = 2`, the property M holds for the field `F_ex` of Setting 9.71.6, and SD(`Gₙ/F_ex`) holds for every level `n`. The proof follows the handbook. It takes the large steps as named statements, each one a result of the handbook, and it proves the assembly and (H1c).

## Main definitions

* `FexSetting.valK0`, `k0Hom`: the valuation ring of `K₀ = k(x₁, x₂)` and the embedding of a ring of `K₀` into `HahnSeries ℝ k`.
* `FexSetting.IsChartCentre`: the centre `c` and the scale `μ` of a chart (Lemma 9.92.1, part 1).
* `FexSetting.chartVar`, `FexSetting.chartEta`, `chartBase`: the chart coordinate `ξ = (rₙ - c)/μ`, the element `η = (t₂ - α)/μ^N` of Lemma 9.92.2, and the ring `C_η = R_K[η]`.
* The named statements, which are not axioms:
  * `FexSetting.LevelStateExists`: the field `Vₙ` has a state ((T6) of Section 9.86).
  * `FexSetting.FineSpecialStatesSolve`: **Proposition 9.87.14**, in the form of its proof.
  * `FexSetting.ChartStatesExist`: **Lemma 9.92.1**.
  * `FexSetting.ChartStateQuasiFinite`: **Proposition 9.92.3**, parts 1 and 3.

## Main results

* `FexSetting.hasPropertyM_fex`: **Theorem 9.92.5.** M(`F_ex`) holds for `m = 2`. The hypotheses are Corollary 9.87.23, Theorem 9.90.7, Proposition 9.87.14, (T6), Lemma 9.92.1 and Proposition 9.92.3. Proposition 9.87.21, which gives (H1c), is proved.
* `FexSetting.stateDescent_fex`: SD(`Gₙ/F_ex`) for every level `n`.

## The choices

Lemma 9.92.1 also says that the chart state is later than the given state of `Vₙ`. The proof of Theorem 9.92.5 does not use this, so it is not in `ChartStatesExist`. The numbers `Eᵢ` lie in `K₀` by Lemma 9.87.12, which is not proved here. So the sets `Σ_V` and `Σ_K` that contain them are given by the named statements.

## References

* The handbook, Volume 9, Section 9.85 (Theorem 9.85.14), Section 9.86 ((T6)), Section 9.87 (Proposition 9.87.14, Proposition 9.87.21 and Corollary 9.87.23), Section 9.90 (Theorem 9.90.7) and Section 9.92 (Lemma 9.92.1, Lemma 9.92.2, Proposition 9.92.3 and Theorem 9.92.5).
-/

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5RegimeANonempty T5CoefficientCriterion
  T5DescentStates

universe u

section Base

variable {k : Type u} [Field k]

/-- The valuation ring of `K₀ = k(x₁, x₂)`: the restriction of the order of `HahnSeries ℝ k`. -/
noncomputable def valK0 : ValuationSubring (K0 k) :=
  vsAlong k (algebraMap (K0 k) (HahnSeries ℝ k))

/-- The embedding of a `k`-subalgebra `R` of `K₀` into `HahnSeries ℝ k`. -/
noncomputable def k0Hom (R : Subalgebra k (K0 k)) : R →+* HahnSeries ℝ k :=
  (algebraMap (K0 k) (HahnSeries ℝ k)).comp R.val.toRingHom

theorem k0Hom_mem (R : Subalgebra k (K0 k)) (e : R) : k0Hom R e ∈ K0 k :=
  (e : K0 k).2

/-- The ring `C_η = R_K[η]` of Proposition 9.92.3, as a subring of `HahnSeries ℝ k`. -/
noncomputable def chartBase (R : Subalgebra k (K0 k)) (η : HahnSeries ℝ k) :
    Subring (HahnSeries ℝ k) :=
  Subring.closure (insert η (Set.range (k0Hom R)))

end Base

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k) [CharP k p]

/-- **A chart centre** (Lemma 9.92.1, part 1). The elements `c` and `μ ≠ 0` of `K₀` satisfy `ν(μ) < ν(w)` for each root `w ≠ 0` of `Dₙ`, and the chart coordinate `ξ = (rₙ - c)/μ` has a positive value. In the handbook `ν(μ) = γ_ι < μₙ < ν(w)`. -/
def IsChartCentre (n : ℕ) (c μ : HahnSeries ℝ k) : Prop :=
  c ∈ K0 k ∧ μ ∈ K0 k ∧ μ ≠ 0 ∧ (∀ w ∈ S.levelRoots n, w ≠ 0 → μ.orderTop < w.orderTop) ∧
    μ.orderTop < (S.levelRoot n - c).orderTop

/-- The chart coordinate `ξ = (rₙ - c)/μ` of Lemma 9.92.1. -/
noncomputable def chartVar (n : ℕ) (c μ : HahnSeries ℝ k) : HahnSeries ℝ k :=
  (S.levelRoot n - c) / μ

/-- The element `η = (t₂ - α)/μ^N` of Lemma 9.92.2, with `α = Rₙ(0) + Dₙ(c)` and `N` the degree of `Dₙ`. -/
noncomputable def chartEta (n : ℕ) (c μ : HahnSeries ℝ k) : HahnSeries ℝ k :=
  (S.t₂ - (aeval 0 (S.levelPoly n) + S.addMap n c)) / μ ^ (S.addPoly n).natDegree

theorem chartEta_mem_U {n : ℕ} {c μ : HahnSeries ℝ k} (hc : c ∈ K0 k) (hμ : μ ∈ K0 k) :
    S.chartEta n c μ ∈ S.U :=
  div_mem (sub_mem S.t₂_mem_U (add_mem (S.K0_le_U (S.aeval_zero_levelPoly_mem_K0 n))
    (S.K0_le_U (S.addMap_mem_K0 n hc)))) (pow_mem (S.K0_le_U hμ) _)

/-- The ring `C_η = R_K[η]` lies in `U`, since `η ∈ U` and `R_K ⊆ K₀ ⊆ U`. -/
theorem chartBase_le_U {n : ℕ} {c μ : HahnSeries ℝ k} (hc : c ∈ K0 k) (hμ : μ ∈ K0 k)
    (R : Subalgebra k (K0 k)) : ∀ x ∈ chartBase R (S.chartEta n c μ), x ∈ S.U := by
  have hle : chartBase R (S.chartEta n c μ) ≤ S.U.toSubfield.toSubring := by
    rw [chartBase, Subring.closure_le]
    rintro _ (rfl | ⟨e, rfl⟩)
    · exact S.chartEta_mem_U hc hμ
    · exact S.K0_le_U (k0Hom_mem R e)
  exact fun x hx => hle hx

/-- **(T6), the existence of states of `Vₙ`** (Section 9.86, from Corollary 9.85.15 and Remark 9.85.16). M(`Vₙ`) holds for `n ≥ 2`, so `Vₙ` has a state. This is a named statement, not an axiom. -/
def LevelStateExists : Prop :=
  ∀ n, 2 ≤ n → ∃ (AV : Subalgebra k (S.levelField n)) (DA : Finset AV), IsState (S.valV n) AV DA

/-- **Proposition 9.87.14 (fine special states exist), in the form of its proof.** Each problem `(A₀, D₀, P)` of `F_ex` has a level `n ≥ 2`, an element `π ∈ K₀` in the fine window, and a finite set `Σ_V` of nonzero elements of `Vₙ` (the elements `s_V`, the numbers `c_{P,i}` of Lemma 9.85.12 and the nonzero `Eᵢ`) with this property. For each state `(R_V, D_V)` of `Vₙ` in which every element of `Σ_V` is a monomial and `Σ_V` is totally ordered by divisibility, `R_V` contains the numbers `Eᵢ`, and the special state `(T, D_V)` over it solves the problem (Steps 3 and 4 of the proof of Theorem 9.85.14 and Lemma 9.85.12). The handbook notes after Definition 9.87.13 that any such state of `Vₙ` may serve. This is a named statement, not an axiom. -/
def FineSpecialStatesSolve : Prop :=
  ∀ (A₀ : Subalgebra k S.F) (D₀ : Finset A₀), IsState S.V A₀ D₀ → ∀ P : Finset S.F,
    (∀ s ∈ P, s ≠ 0) → ∃ (n : ℕ) (π : HahnSeries ℝ k), S.IsFineLevel n π ∧
      ∃ SV : Finset (S.levelField n), (∀ s ∈ SV, s ≠ 0) ∧
        ∀ (RV : Subalgebra k (S.levelField n)) (DV : Finset RV), IsState (S.valV n) RV DV →
          (∀ s ∈ SV, IsMonomial RV DV s) → IsTotallyOrderedByDivisibility RV SV →
            S.ContainsFineCoeffs n π RV ∧ ∃ (T : Subalgebra k (S.levelExt n)) (DT : Finset T),
              S.IsSpecialState n π RV DV T DT ∧ SolvesIn S.W (S.levelExt n) D₀ P T DT

open Classical in
/-- **Lemma 9.92.1 (chart states of `Vₙ`).** Let `n ≥ 2`, let `(A_V, D_A)` be a state of `Vₙ`, and let `Σ_V` be a finite set of nonzero elements of `Vₙ`. Then there is a chart centre `(c, μ)` with this property. For each finite set `Σ_K` of nonzero elements of `K₀` there are a state `(R_K, D_K)` of `K₀`, in which each element of `Σ_K` is a monomial and `Σ_K ∪ {1}` is totally ordered by divisibility (part 4), and the chart state `(R_V, D_V)` of `Vₙ` with `R_V = R_K[ξ]_{(𝔪_K, ξ)}` and `D_V = D_K` (part 2), in which each element of `Σ_V` is a monomial and `Σ_V` is totally ordered by divisibility (part 3). This is a named statement, not an axiom. -/
def ChartStatesExist : Prop :=
  ∀ n, 2 ≤ n → ∀ (AV : Subalgebra k (S.levelField n)) (DA : Finset AV),
    IsState (S.valV n) AV DA → ∀ SV : Finset (S.levelField n), (∀ s ∈ SV, s ≠ 0) →
      ∃ c μ : HahnSeries ℝ k, S.IsChartCentre n c μ ∧
        ∀ SK : Finset (K0 k), (∀ s ∈ SK, s ≠ 0) →
          ∃ (RK : Subalgebra k (K0 k)) (DK : Finset RK), IsState valK0 RK DK ∧
            (∀ s ∈ SK, IsMonomial RK DK s) ∧ IsTotallyOrderedByDivisibility RK (insert 1 SK) ∧
            ∃ (RV : Subalgebra k (S.levelField n)) (DV : Finset RV), IsState (S.valV n) RV DV ∧
              IsLocalizedPolynomial RV (algebraMap (S.levelField n) (HahnSeries ℝ k)) (k0Hom RK)
                (S.chartVar n c μ) ∧
              (fun d : RV => S.levelHom RV d) '' (DV : Set RV) =
                (fun d : RK => k0Hom RK d) '' (DK : Set RK) ∧
              (∀ s ∈ SV, IsMonomial RV DV s) ∧ IsTotallyOrderedByDivisibility RV SV

open Classical in
/-- **Proposition 9.92.3 ((QF) for chart states), parts 1 and 3.** Let `(c, μ)` be a chart centre and let `π` be in the fine window of level `n`. There is a finite set `Σ_K` of nonzero elements of `K₀` (the element `1`, the nonzero coefficients `a_d` of Lemma 9.92.2 and the nonzero `Eᵢ`) with this property. Let `(R_K, D_K)` be a state of `K₀` in which each element of `Σ_K` is a monomial and `Σ_K ∪ {1}` is totally ordered by divisibility, and let `R_V = R_K[ξ]_{(𝔪_K, ξ)}` be a state of `Vₙ`. Then the numbers `Eᵢ` lie in `C_η = R_K[η]` (part 1), and `R_V = (C'_η)_𝔫` for the integral closure `C'_η = R_K[ξ]` of `C_η` in `Vₙ` (parts 2 and 3). This is a named statement, not an axiom. -/
def ChartStateQuasiFinite : Prop :=
  ∀ (n : ℕ) (c μ π : HahnSeries ℝ k), S.IsChartCentre n c μ → S.IsFineLevel n π →
    ∃ SK : Finset (K0 k), (∀ s ∈ SK, s ≠ 0) ∧
      ∀ (RK : Subalgebra k (K0 k)) (DK : Finset RK), IsState valK0 RK DK →
        (∀ s ∈ SK, IsMonomial RK DK s) → IsTotallyOrderedByDivisibility RK (insert 1 SK) →
        ∀ (RV : Subalgebra k (S.levelField n)) (DV : Finset RV), IsState (S.valV n) RV DV →
          IsLocalizedPolynomial RV (algebraMap (S.levelField n) (HahnSeries ℝ k)) (k0Hom RK)
            (S.chartVar n c μ) →
          (∀ i, S.fineCoeff n π i ∈ chartBase RK (S.chartEta n c μ)) ∧
            S.IsQuasiFiniteOver n (chartBase RK (S.chartEta n c μ)) RV

/-- **Theorem 9.92.5 (M(`F_ex`) for `m = 2`; Theorem 3.4 of the q65 research notes).** Each problem of `F_ex` is solved by a fine special state over a chart state, with (H1b) and (H1c), so M(`F_ex`) holds. The proof follows the handbook. Proposition 9.87.14 gives the level `n`, the element `π` and the set `Σ_V`. (T6) gives a state of `Vₙ`. Lemma 9.92.1 gives the chart centre and, for the set `Σ_K` of Proposition 9.92.3, the chart state `(R_V, D_V)` with `D_V = D_K`. Proposition 9.87.14 then gives the fine special state `(T, D_V)` that solves the problem. Theorem 9.90.7 with Proposition 9.92.3 gives (H1b). (H1c) holds by Proposition 9.87.21, since `D_V = D_K ⊆ K₀ ⊆ F`. Corollary 9.87.23 gives M(`F_ex`). -/
theorem hasPropertyM_fex (h23 : S.ConditionalPropertyM) (h7 : S.QuasiFiniteResidue)
    (h14 : S.FineSpecialStatesSolve) (h6 : S.LevelStateExists) (h1 : S.ChartStatesExist)
    (h3 : S.ChartStateQuasiFinite) : HasPropertyM k S.V := by
  apply h23
  intro A₀ D₀ hA₀ P hP
  obtain ⟨n, π, hfine, SV, hSV0, hSV⟩ := h14 A₀ D₀ hA₀ P hP
  obtain ⟨AV, DA, hAV⟩ := h6 n hfine.1
  obtain ⟨c, μ, hcμ, hK⟩ := h1 n hfine.1 AV DA hAV SV hSV0
  obtain ⟨SK, hSK0, hQF⟩ := h3 n c μ π hcμ hfine
  obtain ⟨RK, DK, hRK, hSKm, hSKt, RV, DV, hRV, hloc, hDV, hSVm, hSVt⟩ := hK SK hSK0
  obtain ⟨hE, hqf⟩ := hQF RK DK hRK hSKm hSKt RV DV hRV hloc
  obtain ⟨hcoef, T, DT, hspec, hsolve⟩ := hSV RV DV hRV hSVm hSVt
  refine ⟨n, π, RV, DV, T, DT, ⟨hfine, hcoef, hspec⟩, hsolve, ?_, ?_⟩
  · exact h7 n π RV DV T DT hfine hcoef hspec _ (S.chartBase_le_U hcμ.1 hcμ.2.1 RK) hE hqf
  · refine S.h1c_of_forall_mem_F hsolve.1 fun d hd => ?_
    have hd' : S.extHom n (d : S.levelExt n) ∈ (fun d : T => S.extHom n d) '' (DT : Set T) :=
      ⟨d, Finset.mem_coe.2 hd, rfl⟩
    rw [hspec.2.2, hDV] at hd'
    obtain ⟨e, -, he⟩ := hd'
    rw [← he]
    exact S.U_le_F (S.K0_le_U (k0Hom_mem RK e))

/-- **SD(`Gₙ/F_ex`) for every level `n`** (Theorem 9.92.5, last sentence). Under the hypotheses of `hasPropertyM_fex`, each problem of `F_ex` that is solved by a state of `Gₙ` is solved by a state of `F_ex`. -/
theorem stateDescent_fex (h23 : S.ConditionalPropertyM) (h7 : S.QuasiFiniteResidue)
    (h14 : S.FineSpecialStatesSolve) (h6 : S.LevelStateExists) (h1 : S.ChartStatesExist)
    (h3 : S.ChartStateQuasiFinite) (n : ℕ) : StateDescent k S.W (S.levelExt n) :=
  S.stateDescent_levelExt (S.hasPropertyM_fex h23 h7 h14 h6 h1 h3) n

end FexSetting

end T5ExchangeFailureHahn

end Singularity
