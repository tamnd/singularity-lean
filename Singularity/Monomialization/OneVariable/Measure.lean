/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.Valuation.Henselization
import Singularity.Charts.RadiusPos
import Singularity.Valuation.HahnAlgClosed.Basic
import Singularity.Valuation.HenselizationClosure

/-!
# Potential, root degree sum and measure

Definition 15.1.2 of Volume 10 of the handbook. For a state `(l, U)` and a non-zero `ψ ∈ l[Y]`, the potential `pot(l, U, ψ)` counts the zeros of `ψ` in the disc `B_l(U)` with multiplicity, the root degree sum `rds(l, ψ)` adds the degrees `[l^h(τ) : l^h]` over all zeros `τ` of `ψ` in `Ω` with multiplicity, and the measure is `μ(l, U, ψ) = (2 pot(l, U, ψ) + [|U| = 1], rds(l, ψ))`, ordered lexicographically.

The zeros of `ψ` in `Ω` with multiplicity are the multiset `Polynomial.roots` of the image of `ψ` in `Ω[Y]`. The henselization `l^h` is `henselizationIn l`, the field `Singularity.henselization` of `Singularity/Valuation/T1Henselization.lean` (Definition 4.5.1) for the absolute value of `Ω`, a subfield over `k`, and `[l^h(τ) : l^h]` is the degree of the minimal polynomial of `τ` over `l^h`, the full degree with its inseparable part.

## Main definitions

* `henselizationIn l`: the henselization `l^h` of `l` inside `Ω`, as a subfield over `k`.
* `pot F U ψ`: Definition 15.1.2, the potential, the number of zeros of `ψ` in `B_F(U)`.
* `rootDegreeSum l ψ`: Definition 15.1.2, the root degree sum `rds(l, ψ)`.
* `measure l U ψ`: Definition 15.1.2, the measure `μ(l, U, ψ)` in `ℕ ×ₗ ℕ`.

## Main results

* `exists_absVal_sub_lt_of_mem_henselizationIn`: Proposition 13.3.2 (H1), for `Ω` algebraically closed, `l^h` lies in the closure of `l` in `Ω`.
* `mem_henselizationIn_of_forall_absVal_sub_lt`: Proposition 13.3.2 (H1), for `Ω` algebraically closed, an element of the closure of `l` separable over `l` lies in `l^h`.
* `mem_henselizationIn_iff`: Proposition 13.3.2 (H1), for `Ω` algebraically closed, `l^h` is the set of the elements of the closure of `l` that are separable over `l`.
* `Singularity.Charts.henselization_eq_henselizationIn`: for `Ω` algebraically closed, the henselization of Definition 20.2.5 (a), `Singularity.Charts.henselization l`, is `henselizationIn l`.
* `henselizationIn_mono`: Proposition 13.3.2, `F ⊆ F'` gives `F^h ⊆ F'^h`.
* `distance_henselizationIn`: Lemma 15.1.3(b), `dist(U, l^h) = dist(U, l)`.
* `IsState.disc_henselizationIn`: Lemma 15.1.3(c), `B_l(U) = B_{l^h}(U)`.
* `measure_wellFounded`: Lemma 15.1.4, `ℕ ×ₗ ℕ` is well ordered, so the measure cannot decrease forever.

## The proof of (H1)

The book proves (H1) with the completion of `l`, which is henselian since the valuation has rank one. Here the closure of `l` in `Ω` plays its part: the value group of `Ω` is a subgroup of `ℝ`, so it is archimedean, and then the closure of `l` in `Ω` is a henselian field (`Singularity.henselianLocalRing_valuationClosure`, Hensel's lemma by the Newton method), so it contains `l^h` by the minimality of the henselization (`Singularity.henselizationOver_le_valuationClosure`). The converse is the book's argument: if `z` in the closure is separable over `l` and not in `l^h`, it has a conjugate `z' ≠ z` over `l^h`, the conjugates are at the same distance from each element of `l` since `l^h` is henselian, and an element `c ∈ l` closer to `z` than `z'` gives a contradiction (`Singularity.mem_henselizationOver_of_isValuationLimit`).

## Choices

The book takes `Ω` algebraically closed (Proposition 14.1.1(a)), and (H1) needs this. For an arbitrary `κ` the inclusion fails: for `k = κ = ℚ` and `l = ℚ(t)`, the only cube root of unity in `Ω` is `1`, so every `l`-automorphism of the separable closure of `l` in `Ω` fixes `t^{1/3}`, which therefore lies in `henselizationIn l`, while `|t^{1/3} - c| ≥ e^{-1/3}` for every `c ∈ l`. So the lemmas that use (H1) ask that `Ω` be algebraically closed. This holds when `κ` is algebraically closed (Proposition 14.1.1(a), the instance `Singularity.T5HahnAlgClosed.instIsAlgClosedHahnSeries`), and it makes the separable closure of `l` in `Ω` a Galois extension of `l` and `henselizationIn l` the henselization of the book.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The henselization `l^h` of the subfield `l` inside `Ω` (Definition 4.5.1), for the valuation ring of the absolute value of `Ω`, as a subfield of `Ω` over `k`. -/
noncomputable def henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) :
    IntermediateField k (HahnSeries ℝ κ) :=
  Singularity.henselization Charts.absVal l

/-- `l^h` is the henselization `Singularity.henselization` of `l` for the absolute value of `Ω`. -/
theorem henselizationIn_eq (l : IntermediateField k (HahnSeries ℝ κ)) :
    henselizationIn l = Singularity.henselization Charts.absVal l :=
  rfl

/-- The subfield `l` lies in its henselization `l^h`. -/
theorem le_henselizationIn (l : IntermediateField k (HahnSeries ℝ κ)) : l ≤ henselizationIn l :=
  fun x hx => IntermediateField.algebraMap_mem
    (henselizationOver (F := l) Charts.absVal.valuationSubring)
    (⟨x, hx⟩ : l)

/-- Proposition 13.3.2, for subfields `F ⊆ F'` of `Ω`: `F^h ⊆ F'^h`. -/
theorem henselizationIn_mono {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F') :
    henselizationIn F ≤ henselizationIn F' :=
  henselizationOver_mono _ h

/-- An element of `Ω` transcendental over `l` does not lie in `l^h`, which is separable algebraic over `l`. -/
theorem not_mem_henselizationIn {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}
    (hU : Transcendental l U) : U ∉ henselizationIn l := by
  intro h
  obtain ⟨x, -, rfl⟩ := (IntermediateField.mem_map _).1
    ((IntermediateField.mem_restrictScalars k).1 h)
  exact hU (mem_separableClosure_iff.1 x.2).isIntegral.isAlgebraic

open scoped Classical in
/-- Definition 15.1.2, the potential `pot(F, U, ψ)`: the number of zeros of `ψ` in the disc `B_F(U)`, counted with multiplicity. -/
noncomputable def pot (F : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial F) : ℕ :=
  Multiset.card (((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots).filter (· ∈ disc F U))

/-- Definition 15.1.2, the root degree sum `rds(l, ψ) = ∑_τ [l^h(τ) : l^h]` over the zeros `τ` of `ψ` in `Ω`, counted with multiplicity, where the degree includes the inseparable degree. -/
noncomputable def rootDegreeSum (l : IntermediateField k (HahnSeries ℝ κ)) (ψ : Polynomial l) :
    ℕ :=
  (((ψ.map (algebraMap l (HahnSeries ℝ κ))).roots).map fun τ =>
    (minpoly (henselizationIn l) τ).natDegree).sum

open scoped Classical in
/-- Definition 15.1.2, the measure `μ(l, U, ψ) = (2 pot(l, U, ψ) + [|U| = 1], rds(l, ψ))`, ordered lexicographically. The first entry is the first measure entry. -/
noncomputable def measure (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial l) : ℕ ×ₗ ℕ :=
  toLex (2 * pot l U ψ + if Charts.absVal U = 1 then 1 else 0, rootDegreeSum l ψ)

variable {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

open Charts in
/-- **Proposition 13.3.2 (H1)**, the inclusion `l^h ⊆ \hat l`. Let `Ω` be algebraically closed. Then every element `c` of the henselization `l^h` of `l` in `Ω` is a limit of elements of `l`: for every `ε > 0` there is `c' ∈ l` with `|c - c'| < ε`. The value group of `Ω` is a subgroup of `ℝ`, so it is archimedean, and the closure of `l` in `Ω` is a henselian field that contains `l^h` (`Singularity.henselizationOver_le_valuationClosure`). -/
theorem exists_absVal_sub_lt_of_mem_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    {c : HahnSeries ℝ κ} (hc : c ∈ henselizationIn l) {ε : NNReal} (hε : 0 < ε) :
    ∃ c' ∈ l, absVal (c - c') < ε := by
  set W := (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) NNReal)
  have harch : ∀ e y : HahnSeries ℝ κ, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun e y he hy => by
    rw [← map_one W.valuation, ← hW.lt_iff_lt, map_one] at he
    obtain ⟨n, hn⟩ :=
      exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy)) he
    refine ⟨n, ?_⟩
    rw [← map_pow, ← hW.lt_iff_lt, map_pow]
    exact hn
  set t : HahnSeries ℝ κ := HahnSeries.single (1 : ℝ) (1 : κ)
  have ht : absVal t < 1 :=
    absVal_lt_one_of_order_pos (by rw [HahnSeries.order_single one_ne_zero]; exact one_pos)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht
  have hy0 : t ^ n ≠ 0 := pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)
  obtain ⟨c', hc'⟩ := henselizationOver_le_valuationClosure (F := l) W harch
    ((IntermediateField.mem_restrictScalars k).1 hc) (t ^ n) hy0
  refine ⟨c', c'.2, ?_⟩
  rw [← hW.lt_iff_lt, map_pow] at hc'
  exact hc'.trans hn

open Charts in
/-- **Proposition 13.3.2 (H1)**, the inclusion of the separable part of `\hat l` in `l^h`. Let `Ω` be algebraically closed. If `z ∈ Ω` is separable over `l` and is a limit of elements of `l`, that is, for every `ε > 0` there is `c ∈ l` with `|z - c| < ε`, then `z` lies in the henselization `l^h` of `l` in `Ω`. Over the henselian field `l^h` the conjugates of `z` are at the same distance from `l`, so `z` has no conjugate other than itself (`Singularity.mem_henselizationOver_of_isValuationLimit`). -/
theorem mem_henselizationIn_of_forall_absVal_sub_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {z : HahnSeries ℝ κ} (hs : IsSeparable l z)
    (hz : ∀ ε : NNReal, 0 < ε → ∃ c ∈ l, absVal (z - c) < ε) : z ∈ henselizationIn l := by
  set W := (absVal : Valuation (HahnSeries ℝ κ) NNReal).valuationSubring
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) NNReal)
  refine (IntermediateField.mem_restrictScalars k).2
    (mem_henselizationOver_of_isValuationLimit (F := l) W hs fun y hy => ?_)
  obtain ⟨c, hc, hzc⟩ := hz (absVal y) (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy))
  exact ⟨⟨c, hc⟩, (hW.lt_iff_lt).1 hzc⟩

/-- **Proposition 13.3.2 (H1)**, for `Ω` algebraically closed: `l^h` is the set of the elements of `Ω` that are separable over `l` and lie in the closure `\hat l` of `l`. -/
theorem mem_henselizationIn_iff [IsAlgClosed (HahnSeries ℝ κ)] {z : HahnSeries ℝ κ} :
    z ∈ henselizationIn l ↔
      IsSeparable l z ∧ ∀ ε : NNReal, 0 < ε → ∃ c ∈ l, Charts.absVal (z - c) < ε := by
  refine ⟨fun h => ⟨?_, fun _ hε => exists_absVal_sub_lt_of_mem_henselizationIn h hε⟩,
    fun h => mem_henselizationIn_of_forall_absVal_sub_lt h.1 h.2⟩
  obtain ⟨x, -, rfl⟩ := (IntermediateField.mem_map _).1
    ((IntermediateField.mem_restrictScalars k).1 h)
  exact mem_separableClosure_iff.1 x.2

/-- Definition 20.2.5 (a) and Definition 4.5.1 agree. Let `Ω` be algebraically closed. The henselization `Singularity.Charts.henselization l` of `Singularity/Statements/StableChart.lean`, the elements of `Ω` separable algebraic over `l` that are limits of elements of `l` (Definition 20.2.5 (a)), is the henselization `henselizationIn l` of Definition 4.5.1, the fixed field of the decomposition group. This is Proposition 13.3.2 (H1), `mem_henselizationIn_iff`. -/
theorem _root_.Singularity.Charts.henselization_eq_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)]
    (l : IntermediateField k (HahnSeries ℝ κ)) :
    Charts.henselization l = (henselizationIn l : Set (HahnSeries ℝ κ)) :=
  Set.ext fun _ => mem_henselizationIn_iff.symm

/-- Lemma 15.1.3(b), for `Ω` algebraically closed: `dist(U, l^h) = dist(U, l)`, so no `c ∈ l^h` has `|U - c| < δ`. It follows from (H1), `exists_absVal_sub_lt_of_mem_henselizationIn`. The book states it for a state `(l, U)`; it holds for every `U ∈ Ω`. -/
theorem distance_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)] :
    distance (henselizationIn l) U = distance l U :=
  distance_eq_of_isDense (le_henselizationIn l) fun _ hc _ hε =>
    exists_absVal_sub_lt_of_mem_henselizationIn hc hε

/-- Lemma 15.1.3(c), for a state `(l, U)` and `Ω` algebraically closed: `B_l(U) = B_{l^h}(U)`. It follows from (H1), `exists_absVal_sub_lt_of_mem_henselizationIn`. -/
theorem IsState.disc_henselizationIn [IsAlgClosed (HahnSeries ℝ κ)] (h : IsState l U) :
    disc l U = disc (henselizationIn l) U :=
  disc_eq_of_isDense (le_henselizationIn l)
    (fun _ hc _ hε => exists_absVal_sub_lt_of_mem_henselizationIn hc hε)
    (not_mem_henselizationIn h.transcendental)

/-- Lemma 15.1.4, the lexicographic order on `ℕ²`, where the measure takes its values, is well founded. -/
theorem measure_wellFounded : WellFounded (α := ℕ ×ₗ ℕ) (· < ·) :=
  wellFounded_lt

end Singularity.Monomialization
