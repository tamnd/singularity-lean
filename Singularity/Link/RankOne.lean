/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.Valuation.ValuationSubring
import Singularity.Link.Analytification

/-!
# Proposition 7.1.4: points of `X^an` are valuations of rank at most one

Proposition 7.1.4 of Volume 10. A point `w` of `X^an` over a point `ξ` is an ultrametric absolute
value `|·|_w` on the residue field `κ(ξ)`. It gives a valuation `v_w` of `κ(ξ)`, written
multiplicatively with values `|a|_w` in `ℝ≥0`.

1. The valuation ring of `v_w` is `{a : |a|_w ≤ 1}`, it contains `k` when `|·|_w` is trivial on `k`,
   and `v_w` has rank at most one: its value group lies in `ℝ≥0`.
2. Every valuation of `κ(ξ)` of rank at most one is equivalent to `v_w` for a point `w` over `ξ`.
   If the valuation is trivial on `k`, then so is `|·|_w`.
3. Two points `w`, `w'` over `ξ` give equivalent valuations, equivalently the same valuation ring, if
   and only if `|·|_{w'} = |·|_w^t` for a real `t > 0`.

The book states this for `ξ` the generic point of an integral `X`, with `κ(ξ)` the function field,
and applies it to other points through the closure of `ξ`; the statements below hold at every point.
A valuation has rank at most one in Mathlib's sense `Valuation.RankLeOne` when its value group comes
with an order embedding into `ℝ≥0`; for a valuation of rank one in the sense of Definition 4.1.2 such
an embedding exists (`Valuation.nonempty_rankOne_iff_mulArchimedean`).

## Main definitions and results

* `Singularity.absValuation v hv`: the valuation `a ↦ v a` of an ultrametric absolute value `v`.
* `Singularity.mem_valuationSubring_absValuation`: its valuation ring is `{a : v a ≤ 1}`, and it has
  rank at most one (an instance of `Valuation.RankLeOne`); Proposition 7.1.4(1).
* `Singularity.isEquiv_absValuation_absoluteValueOfRankLeOne`: every valuation of rank at most one
  is equivalent to the valuation of an ultrametric absolute value; Proposition 7.1.4(2).
* `Singularity.valuationSubring_absValuation_eq_iff`: Proposition 7.1.4(3).
* `Singularity.AnPoint.valuation`, `Singularity.AnPoint.exists_isEquiv_valuation`: the same for
  points of `X^an`.
* `Singularity.AnPoint.exists_isEquiv_valuation_of_isTrivialOn`: Proposition 7.1.4(2) with `k`, the
  point `w` can be taken trivial on `k`.
-/

open AlgebraicGeometry
open scoped NNReal

universe u

namespace Singularity

section Field

variable {K : Type*} [Field K]

/-- The valuation `a ↦ v a` of an ultrametric absolute value `v`, with values in `ℝ≥0`. -/
noncomputable def absValuation (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    Valuation K ℝ≥0 where
  toFun a := (⟨v a, v.nonneg a⟩ : ℝ≥0)
  map_zero' := NNReal.eq v.map_zero
  map_one' := NNReal.eq v.map_one
  map_mul' a b := NNReal.eq (v.map_mul a b)
  map_add_le_max' a b := by
    rcases le_total (v a) (v b) with h | h
    · exact le_max_of_le_right (NNReal.coe_le_coe.1 ((hv a b).trans (sup_le h le_rfl)))
    · exact le_max_of_le_left (NNReal.coe_le_coe.1 ((hv a b).trans (sup_le le_rfl h)))

variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)

@[simp]
theorem coe_absValuation (a : K) : (absValuation v hv a : ℝ) = v a := rfl

theorem absValuation_le_iff {a b : K} :
    absValuation v hv a ≤ absValuation v hv b ↔ v a ≤ v b :=
  NNReal.coe_le_coe.symm

/-- **Proposition 7.1.4(1)** of Volume 10: the valuation ring of `v_w` is `{a : |a|_w ≤ 1}`. -/
theorem mem_valuationSubring_absValuation {a : K} :
    a ∈ (absValuation v hv).valuationSubring ↔ v a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, coe_absValuation, NNReal.coe_one]

/-- Proposition 7.1.4(1): the valuation ring of `v_w` contains `k` when `|·|_w` is trivial on `k`. -/
theorem algebraMap_mem_valuationSubring_absValuation {k : Type*} [Field k] [Algebra k K]
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) (c : k) :
    algebraMap k K c ∈ (absValuation v hv).valuationSubring := by
  rw [mem_valuationSubring_absValuation]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, v.map_zero]
    exact zero_le_one
  · exact (hk c hc).le

/-- Proposition 7.1.4(1): `v_w` has rank at most one, its value group lies in `ℝ≥0`. -/
noncomputable instance : (absValuation v hv).RankLeOne where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono

theorem isEquiv_absValuation_iff (v' : AbsoluteValue K ℝ) (hv' : IsNonarchimedean v') :
    (absValuation v hv).IsEquiv (absValuation v' hv') ↔ v.IsEquiv v' := by
  unfold Valuation.IsEquiv AbsoluteValue.IsEquiv
  simp only [absValuation_le_iff]

/-- **Proposition 7.1.4(3)** of Volume 10: two ultrametric absolute values have the same valuation
ring, that is equivalent valuations, if and only if one is a positive real power of the other. -/
theorem valuationSubring_absValuation_eq_iff (v' : AbsoluteValue K ℝ)
    (hv' : IsNonarchimedean v') :
    (absValuation v hv).valuationSubring = (absValuation v' hv').valuationSubring ↔
      ∃ t : ℝ, 0 < t ∧ ∀ a, v a ^ t = v' a := by
  rw [← Valuation.isEquiv_iff_valuationSubring, isEquiv_absValuation_iff,
    AbsoluteValue.isEquiv_iff_exists_rpow_eq]
  exact exists_congr fun t => and_congr_right fun _ => funext_iff

section RankLeOne

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation K Γ₀) [ν.RankLeOne]

theorem rankLeOne_hom_add_le (a b : K) :
    Valuation.RankLeOne.hom' ν (ν.restrict (a + b)) ≤
      max (Valuation.RankLeOne.hom' ν (ν.restrict a))
        (Valuation.RankLeOne.hom' ν (ν.restrict b)) := by
  have hmono : StrictMono (Valuation.RankLeOne.hom' ν) := Valuation.RankLeOne.strictMono'
  rw [← hmono.monotone.map_max]
  exact hmono.monotone (ν.restrict.map_add a b)

/-- The absolute value `a ↦ φ(ν a)` given by a valuation `ν` of rank at most one, with `φ` the
embedding of its value group into `ℝ≥0`. -/
noncomputable def absoluteValueOfRankLeOne : AbsoluteValue K ℝ where
  toFun a := (Valuation.RankLeOne.hom' ν (ν.restrict a) : ℝ)
  map_mul' a b := by simp only [map_mul, NNReal.coe_mul]
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by rw [NNReal.coe_eq_zero, map_eq_zero, Valuation.zero_iff]
  add_le' a b := by
    rw [← NNReal.coe_add, NNReal.coe_le_coe]
    exact (rankLeOne_hom_add_le ν a b).trans (max_le le_self_add le_add_self)

theorem isNonarchimedean_absoluteValueOfRankLeOne :
    IsNonarchimedean (absoluteValueOfRankLeOne ν) := fun a b =>
  (NNReal.coe_le_coe.2 (rankLeOne_hom_add_le ν a b)).trans_eq (NNReal.coe_max _ _)

/-- **Proposition 7.1.4(2)** of Volume 10: a valuation of rank at most one is equivalent to the
valuation of an ultrametric absolute value. -/
theorem isEquiv_absValuation_absoluteValueOfRankLeOne :
    (absValuation _ (isNonarchimedean_absoluteValueOfRankLeOne ν)).IsEquiv ν := by
  intro a b
  rw [absValuation_le_iff]
  change (Valuation.RankLeOne.hom' ν (ν.restrict a) : ℝ) ≤
    Valuation.RankLeOne.hom' ν (ν.restrict b) ↔ _
  have hmono : StrictMono (Valuation.RankLeOne.hom' ν) := Valuation.RankLeOne.strictMono'
  rw [NNReal.coe_le_coe, hmono.le_iff_le, Valuation.restrict_le_iff]

end RankLeOne

end Field

namespace AnPoint

variable {X : Scheme.{u}}

/-- The valuation `v_w` of `κ(ξ_w)` given by a point `w` of `X^an`, with values `|a|_w` in
`ℝ≥0`. -/
noncomputable def valuation (w : AnPoint X) : Valuation (X.residueField w.point) ℝ≥0 :=
  absValuation w.absValue w.isNonarchimedean

/-- Proposition 7.1.4(1): `v_w` has rank at most one. -/
noncomputable instance (w : AnPoint X) : w.valuation.RankLeOne :=
  inferInstanceAs (absValuation w.absValue w.isNonarchimedean).RankLeOne

/-- **Proposition 7.1.4(1)** of Volume 10: the valuation ring of `v_w` is `{a : |a|_w ≤ 1}`. -/
theorem mem_valuationSubring_valuation (w : AnPoint X) {a : X.residueField w.point} :
    a ∈ w.valuation.valuationSubring ↔ w.absValue a ≤ 1 :=
  mem_valuationSubring_absValuation _ _

/-- **Proposition 7.1.4(2)** of Volume 10: every valuation of `κ(ξ)` of rank at most one is
equivalent to `v_w` for a point `w` of `X^an` over `ξ`. -/
theorem exists_isEquiv_valuation (ξ : X) {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (ν : Valuation (X.residueField ξ) Γ₀) [ν.RankLeOne] :
    ∃ (a : AbsoluteValue (X.residueField ξ) ℝ) (ha : IsNonarchimedean a),
      (AnPoint.mk ξ a ha).valuation.IsEquiv ν :=
  ⟨absoluteValueOfRankLeOne ν, isNonarchimedean_absoluteValueOfRankLeOne ν,
    isEquiv_absValuation_absoluteValueOfRankLeOne ν⟩

/-- **Proposition 7.1.4(2)** of Volume 10, trivial on `k`: if `v_w` is equivalent to a valuation
`ν` of `κ(ξ)` trivial on a field `k`, then `|c|_w = 1` for every nonzero `c ∈ k`. -/
theorem absValue_algebraMap_eq_one_of_isEquiv {ξ : X} {a : AbsoluteValue (X.residueField ξ) ℝ}
    {ha : IsNonarchimedean a} {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {ν : Valuation (X.residueField ξ) Γ₀} (h : (AnPoint.mk ξ a ha).valuation.IsEquiv ν)
    {k : Type*} [Field k] [Algebra k (X.residueField ξ)] [ν.IsTrivialOn k] {c : k}
    (hc : c ≠ 0) : a (algebraMap k (X.residueField ξ) c) = 1 := by
  have : (AnPoint.mk ξ a ha).valuation.IsTrivialOn k := (h.isTrivialOn_iff (A := k)).2 ‹_›
  have h1 := Valuation.IsTrivialOn.eq_one (v := (AnPoint.mk ξ a ha).valuation) c hc
  simpa [AnPoint.valuation] using congrArg (fun r : ℝ≥0 => (r : ℝ)) h1

/-- **Proposition 7.1.4(2)** of Volume 10 over a field `k`: every valuation of `κ(ξ)` of rank at
most one and trivial on `k` is equivalent to `v_w` for a point `w` of `X^an` over `ξ` whose absolute
value is trivial on `k`. -/
theorem exists_isEquiv_valuation_of_isTrivialOn (ξ : X) {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (ν : Valuation (X.residueField ξ) Γ₀) [ν.RankLeOne]
    (k : Type*) [Field k] [Algebra k (X.residueField ξ)] [ν.IsTrivialOn k] :
    ∃ (a : AbsoluteValue (X.residueField ξ) ℝ) (ha : IsNonarchimedean a),
      (AnPoint.mk ξ a ha).valuation.IsEquiv ν ∧
        ∀ c : k, c ≠ 0 → a (algebraMap k (X.residueField ξ) c) = 1 := by
  obtain ⟨a, ha, h⟩ := exists_isEquiv_valuation ξ ν
  exact ⟨a, ha, h, fun c hc => absValue_algebraMap_eq_one_of_isEquiv h hc⟩

/-- **Proposition 7.1.4(3)** of Volume 10: two points over `ξ` have the same valuation ring if and
only if `|·|_{w'} = |·|_w^t` for a real `t > 0`. -/
theorem valuationSubring_valuation_eq_iff (ξ : X) (a a' : AbsoluteValue (X.residueField ξ) ℝ)
    (ha : IsNonarchimedean a) (ha' : IsNonarchimedean a') :
    (AnPoint.mk ξ a ha).valuation.valuationSubring =
        (AnPoint.mk ξ a' ha').valuation.valuationSubring ↔
      ∃ t : ℝ, 0 < t ∧ ∀ f, a f ^ t = a' f :=
  valuationSubring_absValuation_eq_iff a ha a' ha'

end AnPoint

end Singularity
