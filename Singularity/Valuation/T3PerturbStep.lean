/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3FrobeniusLink
import Singularity.Valuation.T3QuotedInputs

/-!
# The perturbation step of Theorem 7.4.19

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves the step of the proof of Theorem 7.4.19 of Volume 9 of the handbook (Theorem 6.9.9) in the case `d = m + 1` that moves the generators `y` into `F_n`, from the perturbation of generators, which is the named statement `Singularity.T3QuotedInputs.PerturbationOfGenerators` (Theorem 3.52.6). It also proves the case `d ≤ m` from HR(`E_n`), which is the conclusion of Theorem 7.3.12 for `E_n`.

## Main results

* `Singularity.T3PerturbStep.hrWith_of_perturbation`: the case `d = m + 1`, the step after Proposition 7.4.18. Let `ζ = (T', y_1, ..., y_m)` be algebraically independent over `k`, let `y` have free values, let the values of `c` be an analytic bound for `ζ`, and let `L ⊆ h_Ω(k(ζ))` with `T' ∈ L` and each `y_i` a limit of elements of `L`. Then there is `y' ∈ L^m` with `ν(y'_i) = ν(y_i)` such that HR(`L`) holds with `(y', T')`.
* `Singularity.T3PerturbStep.hrWith_map_of_perturbation`: in the same situation, HR(`φ_n(L)`) holds with `(φ_n(y'), φ_n(T'))`. For `L = F_n` this is HR(`E_n`).
* `Singularity.T3PerturbStep.exists_hrWith_of_exists_hrWith_map`: the case `d ≤ m`. HR(`φ_n(L)`) gives HR(`L`). For `L = F_n` and `φ_n(F_n) = E_n` this is the step from HR(`E_n`) to HR(`F_n`).
* `Singularity.T3PerturbStep.hasFreeValues_of_valuation_eq`: free values depend only on the values.
* `Singularity.T3PerturbStep.exists_close`: an element that is a limit of `A` has an element of `A` nearer than two given bounds.

## The proof

For the case `d = m + 1`, take `y'_i ∈ L` with `ν(y'_i - y_i) > max(ν(c_{i+1}), ν(y_i))`. This is (F5) of the handbook, the density of `F_n` in `H`, in the form of the hypothesis that each `y_i` is a limit of elements of `L`. Then `ν(y'_i) = ν(y_i)`, so `y'` has free values. Put `ζ' = (T', y'_1, ..., y'_m)`. Then `ζ' ∈ H^{m+1}`, `ν(ζ'_0 - ζ_0) = ∞ > ν(c_0)`, and `ν(ζ'_i - ζ_i) > ν(c_i)` for `i ≥ 1`. The perturbation of generators gives `h_Ω(k(ζ')) = h_Ω(k(ζ))`. So `L ⊆ h_Ω(k(y', T'))`, and HR(`L`) holds with `(y', T')`. Lemma 7.4.12, part 4 (`T3FrobeniusLink.hrWith_frobenius_iff`), carries this to `φ_n(L)`. For the case `d ≤ m`, Lemma 7.4.12, part 4 (`T3FrobeniusLink.exists_hrWith_frobenius_iff`), carries HR from `φ_n(L)` back to `L`.

## The scope

* The analytic bound `c` of `ζ` is a hypothesis. In the handbook it comes from Theorem 7.2.15 for `F_n`, together with Proposition 7.2.14, Lemma 3.52.10 and the definitions of Section 3.52. The library has the claim of Theorem 7.2.15 that each `Λ_i` is finite (`T3AnalyticBound.exists_pos_le_valuation_sub`), in the setting of a valuation with values in `ℝ≥0`. The step from the finite numbers `Λ_i` to an analytic bound in the sense of `T3QuotedInputs.IsAnalyticBound` is not in the library. So Theorem 7.4.19 in the case `d = m + 1` is not proved here. This file proves the step that comes after the bound.
* The data `T'`, `y` and `H = h_Ω(k(T', y))` with `F_n ⊆ H` are the output of Proposition 7.4.18 with `B = F_n`. Proposition 7.4.18 is not in the library.
* In the case `d ≤ m`, HR(`E_n`) is the hypothesis. It is the conclusion of Theorem 7.3.12 for `E_n`, which is box B4 and is not used here. So the case `d ≤ m` of Theorem 7.4.19 is proved with Theorem 7.3.12 as an explicit hypothesis.
* The quoted perturbation of generators (Theorem 3.52.6) is not proved. It is a hypothesis of the main theorems, by its name.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.12, Proposition 7.4.18 and Theorem 7.4.19.
* The handbook, Volume 9, Section 6.9: Lemma 6.9.1, Proposition 6.9.8 and Theorem 6.9.9.
* The handbook, Volume 9, Section 3.52: Definition 3.52.3 and Theorem 3.52.6.
-/

open IntermediateField

namespace Singularity

namespace T3PerturbStep

open T1DescentAssembly T3QuotedInputs T3FrobeniusLink

universe u

section Values

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- **Free values depend only on the values.** If `ν(y'_i) = ν(y_i)` for each `i` and `y` has free values, then `y'` has free values. -/
theorem hasFreeValues_of_valuation_eq {m : ℕ} {y y' : Fin m → Ω}
    (h : ∀ i, W.valuation (y' i) = W.valuation (y i)) (hy : HasFreeValues W y) :
    HasFreeValues W y' := fun a ha => hy a (by
  simp only [laurentMonomial, map_prod, map_zpow₀, h] at ha ⊢
  exact ha)

/-- **A near element of `A`.** Let `y ≠ 0` be a limit of elements of `A`, and let `c ≠ 0`. Then there is `a ∈ A` with `ν(a - y) > ν(c)` and `ν(a - y) > ν(y)`. -/
theorem exists_close {A : Set Ω} {y c : Ω} (hy : IsLimit W A y) (hy0 : y ≠ 0) (hc : c ≠ 0) :
    ∃ a ∈ A, W.valuation (a - y) < W.valuation c ∧ W.valuation (a - y) < W.valuation y := by
  rcases le_total (W.valuation c) (W.valuation y) with h | h
  · obtain ⟨a, ha, hlt⟩ := hy c hc
    rw [Valuation.map_sub_swap] at hlt
    exact ⟨a, ha, hlt, hlt.trans_le h⟩
  · obtain ⟨a, ha, hlt⟩ := hy y hy0
    rw [Valuation.map_sub_swap] at hlt
    exact ⟨a, ha, hlt.trans_le h, hlt⟩

end Values

section Perturb

variable (hP : PerturbationOfGenerators.{u}) {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω] (W : ValuationSubring Ω)

include hP in
/-- **The perturbation step** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d = m + 1`, the step after Proposition 7.4.18). Assume the perturbation of generators `PerturbationOfGenerators` (Theorem 3.52.6), and let the valuation of `Ω` have rank one. Let `ζ = (T', y_1, ..., y_m)` be algebraically independent over `k`, with a value of `k(ζ)` that is not `0`, let the `y_i` be nonzero with free values, and let the values of the nonzero elements `c_i` be an analytic bound for `ζ`. Let `L ⊆ h_Ω(k(ζ))` be a field with `T' ∈ L` such that each `y_i` is a limit of elements of `L`. Then there is `y' ∈ L^m` with `ν(y'_i) = ν(y_i)` such that HR(`L`) holds with `(y', T')`. -/
theorem hrWith_of_perturbation (hW : ringKrullDim W = 1) {m : ℕ} {L : Subfield Ω} {t : Ω}
    (ht : t ∈ L) {y : Fin m → Ω} (hy0 : ∀ i, y i ≠ 0) (hy : HasFreeValues W y)
    (hind : AlgebraicIndependent k (Fin.cons t y : Fin (m + 1) → Ω))
    (hnt : ∃ a ∈ adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → Ω)), a ≠ 0 ∧
      W.valuation a ≠ 1)
    {c : Fin (m + 1) → Ω} (hc0 : ∀ i, c i ≠ 0)
    (hc : IsAnalyticBound k W (Fin.cons t y : Fin (m + 1) → Ω) c)
    (hLH : ∀ a ∈ L,
      a ∈ henselization W.valuation (adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → Ω))))
    (hdense : ∀ i, IsLimit W L (y i)) :
    ∃ y' : Fin m → Ω, (∀ i, W.valuation (y' i) = W.valuation (y i)) ∧ HRWith k W L y' t := by
  choose y' hy'L hy'c hy'y using fun i => exists_close W (hdense i) (hy0 i) (hc0 i.succ)
  have hval : ∀ i, W.valuation (y' i) = W.valuation (y i) := fun i =>
    Valuation.map_eq_of_sub_lt _ (hy'y i)
  obtain ⟨-, hH⟩ := hP k Ω W hW m (Fin.cons t y) c (Fin.cons t y') hind hnt hc
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hLH t ht
      · simpa only [Fin.cons_succ] using hLH _ (hy'L j))
    (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, sub_self, map_zero]
        exact zero_lt_iff.2 (W.valuation.ne_zero_iff.2 (hc0 0))
      · simpa only [Fin.cons_succ] using hy'c j)
  refine ⟨y', hval, ⟨hy'L, ht, fun i => ?_, hasFreeValues_of_valuation_eq W hval hy, ?_⟩⟩
  · rw [← W.valuation.ne_zero_iff, hval i]
    exact W.valuation.ne_zero_iff.2 (hy0 i)
  · intro a ha
    rw [← Fin.range_cons, hH]
    exact hLH a ha

variable {p : ℕ} [Fact p.Prime] [CharP Ω p] [CharP k p] [PerfectRing k p]

include hP in
/-- **HR(`E_n`) from the perturbation step** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the last step of the case `d = m + 1`). In the situation of `hrWith_of_perturbation`, there is `y' ∈ L^m` with `ν(y'_i) = ν(y_i)` such that HR(`φ_n(L)`) holds with `(φ_n(y'), φ_n(T'))`, where `φ_n(u) = u ^ p ^ n`. For `L = F_n` the field `φ_n(F_n)` is `E_n`. -/
theorem hrWith_map_of_perturbation (hW : ringKrullDim W = 1) {m : ℕ} {L : Subfield Ω} {t : Ω}
    (ht : t ∈ L) {y : Fin m → Ω} (hy0 : ∀ i, y i ≠ 0) (hy : HasFreeValues W y)
    (hind : AlgebraicIndependent k (Fin.cons t y : Fin (m + 1) → Ω))
    (hnt : ∃ a ∈ adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → Ω)), a ≠ 0 ∧
      W.valuation a ≠ 1)
    {c : Fin (m + 1) → Ω} (hc0 : ∀ i, c i ≠ 0)
    (hc : IsAnalyticBound k W (Fin.cons t y : Fin (m + 1) → Ω) c)
    (hLH : ∀ a ∈ L,
      a ∈ henselization W.valuation (adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → Ω))))
    (hdense : ∀ i, IsLimit W L (y i)) (n : ℕ) :
    ∃ y' : Fin m → Ω, (∀ i, y' i ∈ L) ∧ (∀ i, W.valuation (y' i) = W.valuation (y i)) ∧
      HRWith k W (L.map (iterateFrobenius Ω p n)) (fun i => y' i ^ p ^ n) (t ^ p ^ n) := by
  obtain ⟨y', hval, h⟩ :=
    hrWith_of_perturbation hP W hW ht hy0 hy hind hnt hc0 hc hLH hdense
  exact ⟨y', h.mem_y, hval, (hrWith_frobenius_iff n).1 h⟩

/-- **The case `d ≤ m`** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d ≤ m`). Let HR(`φ_n(L)`) hold, where `φ_n(u) = u ^ p ^ n`. Then HR(`L`) holds. For `L = F_n` we have `φ_n(F_n) = E_n`, and HR(`E_n`) is the conclusion of Theorem 7.3.12 for `E_n`. So this is the step from Theorem 7.3.12 to HR(`F_n`). -/
theorem exists_hrWith_of_exists_hrWith_map {m : ℕ} {L : Subfield Ω} (n : ℕ)
    (h : ∃ (y : Fin m → Ω) (t : Ω), HRWith k W (L.map (iterateFrobenius Ω p n)) y t) :
    ∃ (y : Fin m → Ω) (t : Ω), HRWith k W L y t :=
  (exists_hrWith_frobenius_iff n).2 h

end Perturb

end T3PerturbStep

end Singularity
